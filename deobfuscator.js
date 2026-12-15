const fs = require('fs');
const parser = require('@babel/parser');
const traverse = require('@babel/traverse').default;
const generator = require('@babel/generator').default;
const t = require('@babel/types');
const vm = require('vm');

function traverseAtPath(node, visitors, path) {
    traverse(node, visitors, path.scope, undefined, path);
}

function foldConstantExpressions(ast) {
    let folded_count = 0;
    const string_methods = new Set(['at', 'charAt', 'charCodeAt', 'codePointAt', 'concat', 'endsWith', 'includes', 'indexOf', 'lastIndexOf', 'padEnd', 'padStart', 'repeat', 'replace', 'replaceAll', 'slice', 'split', 'startsWith', 'substr', 'substring', 'toLowerCase', 'toUpperCase', 'trim', 'trimEnd', 'trimStart', 'valueOf']);
    const number_methods = new Set(['toExponential', 'toFixed', 'toPrecision', 'toString', 'valueOf']);
    const primitive_value = (path, depth = 0) => {
        if (depth > 20) return { confident: false };
        if (path.isRegExpLiteral()) {
            try {
                return { confident: true, value: new RegExp(path.node.pattern, path.node.flags) };
            } catch (_) {
                return { confident: false };
            }
        }
        try {
            const result = path.evaluate();
            if (!result || !result.confident) return { confident: false };
            const value = result.value;
            if (value === null || value === undefined || ['string', 'number', 'boolean', 'bigint'].includes(typeof value)) return { confident: true, value };
        } catch (_) {}
        if (path.isCallExpression()) return static_call_value(path, depth + 1);
        return { confident: false };
    };
    const static_call_value = (path, depth = 0) => {
        if (depth > 20) return { confident: false };
        const callee = path.node.callee;
        const arguments_paths = path.get('arguments');
        if (arguments_paths.some(argument => argument.isSpreadElement())) return { confident: false };
        const arguments_values = arguments_paths.map(argument => primitive_value(argument, depth + 1));
        if (arguments_values.some(value => !value.confident)) return { confident: false };
        const values = arguments_values.map(value => value.value);
        try {
            if (t.isMemberExpression(callee)) {
                const object_node = callee.object;
                const object = primitive_value(path.get('callee.object'), depth + 1);
                const property = callee.computed ? primitive_value(path.get('callee.property'), depth + 1) : { confident: t.isIdentifier(callee.property), value: t.isIdentifier(callee.property) ? callee.property.name : undefined };
                if (t.isIdentifier(object_node, { name: 'String' }) && !path.scope.getBinding('String') && property.confident && ['fromCharCode', 'fromCodePoint'].includes(property.value) && values.every(value => typeof value === 'number')) {
                    const result = String[property.value](...values);
                    if (result.length <= 1000000) return { confident: true, value: result };
                    return { confident: false };
                }
                if (!object.confident || !property.confident || typeof property.value !== 'string') return { confident: false };
                let result;
                if (typeof object.value === 'string' && string_methods.has(property.value)) {
                    result = String.prototype[property.value].apply(object.value, values);
                } else if (typeof object.value === 'number' && number_methods.has(property.value)) {
                    result = Number.prototype[property.value].apply(object.value, values);
                } else if (typeof object.value === 'boolean' && ['toString', 'valueOf'].includes(property.value) && values.length === 0) {
                    result = Boolean.prototype[property.value].apply(object.value, values);
                } else {
                    return { confident: false };
                }
                if (typeof result === 'string' && result.length > 1000000) return { confident: false };
                if (Array.isArray(result) && result.length > 4096) return { confident: false };
                if (typeof result === 'number' && (!Number.isFinite(result) || Object.is(result, -0))) return { confident: false };
                if (result === null || result === undefined || ['string', 'number', 'boolean', 'bigint'].includes(typeof result) || Array.isArray(result) && result.every(item => typeof item === 'string')) return { confident: true, value: result };
                return { confident: false };
            }
            if (t.isIdentifier(callee, { name: 'BigInt' }) && !path.scope.getBinding('BigInt') && values.length === 1 && (values[0] === null || ['string', 'number', 'boolean', 'bigint'].includes(typeof values[0]))) {
                return { confident: true, value: BigInt(values[0]) };
            }
            if (t.isIdentifier(callee) && !path.scope.getBinding(callee.name)) {
                if (callee.name === 'String' && values.length <= 1 && values.every(value => value === null || ['string', 'number', 'boolean', 'bigint'].includes(typeof value))) return { confident: true, value: values.length ? String(values[0]) : '' };
                if (callee.name === 'Number' && values.length <= 1 && values.every(value => value === null || ['string', 'number', 'boolean', 'bigint'].includes(typeof value))) {
                    const result = values.length ? Number(values[0]) : 0;
                    if (Number.isFinite(result) && !Object.is(result, -0)) return { confident: true, value: result };
                }
                if (callee.name === 'Boolean' && values.length <= 1) return { confident: true, value: Boolean(values[0]) };
                if (callee.name === 'parseInt' && values.length > 0 && values.length <= 2 && values.every(value => value === null || ['string', 'number', 'boolean'].includes(typeof value))) {
                    const result = parseInt(...values);
                    if (Number.isFinite(result) && !Object.is(result, -0)) return { confident: true, value: result };
                }
                if (callee.name === 'parseFloat' && values.length === 1 && (values[0] === null || ['string', 'number', 'boolean'].includes(typeof values[0]))) {
                    const result = parseFloat(values[0]);
                    if (Number.isFinite(result) && !Object.is(result, -0)) return { confident: true, value: result };
                }
            }
        } catch (_) {}
        return { confident: false };
    };
    const static_value_node = value => {
        if (value === undefined) return t.unaryExpression('void', t.numericLiteral(0), true);
        if (value === null) return t.nullLiteral();
        if (typeof value === 'bigint') return t.bigIntLiteral(value);
        if (Array.isArray(value)) return t.arrayExpression(value.map(static_value_node));
        if (typeof value === 'number' && (!Number.isFinite(value) || Object.is(value, -0))) return null;
        if (['string', 'number', 'boolean'].includes(typeof value)) return t.valueToNode(value);
        return null;
    };
    const fold = path => {
        if (t.isUnaryExpression(path.node, { operator: '-' }) && t.isNumericLiteral(path.node.argument)) return;
        if (t.isUnaryExpression(path.node, { operator: 'void' }) && t.isNumericLiteral(path.node.argument, { value: 0 })) return;
        let result = { confident: false };
        try {
            const evaluated = path.evaluate();
            if (evaluated && evaluated.confident && (evaluated.value === null || evaluated.value === undefined || ['string', 'number', 'boolean', 'bigint'].includes(typeof evaluated.value))) {
                result = { confident: true, value: evaluated.value };
            }
        } catch (_) {
        }
        if (!result.confident && path.isCallExpression()) result = static_call_value(path);
        if (!result || !result.confident) return;
        const replacement = static_value_node(result.value);
        if (!replacement) return;
        path.replaceWith(replacement);
        folded_count++;
    };
    traverse(ast, {
        UnaryExpression: { exit: fold },
        BinaryExpression: { exit: fold },
        LogicalExpression: { exit: fold },
        ConditionalExpression: { exit: fold },
        TemplateLiteral: { exit: fold },
        CallExpression: { exit: fold }
    });
    return folded_count;
}

function removeUnusedDecoderBindings(ast) {
    const names = ['aZA', 'In', 'fM', 'acn', 'fW', 'bbJ', 'aKd', 'bX', 'azD', 'Xn', 'aia', 'aVH'];
    let removed_count = 0;
    let changed = true;
    while (changed) {
        changed = false;
        traverse(ast, {
            Function(path) {
                if (!path.node.id || path.node.id.name !== 'FOThff') return;
                path.scope.crawl();
                for (const name of names) {
                    const binding = path.scope.getBinding(name);
                    if (!binding) continue;
                    const has_external_references = binding.referencePaths.some(reference => {
                        let current = reference;
                        while (current && current !== binding.path) current = current.parentPath;
                        return current !== binding.path;
                    });
                    if (has_external_references) continue;
                    if (binding.path.isVariableDeclarator() || binding.path.isFunctionDeclaration()) {
                        binding.path.remove();
                        removed_count++;
                        changed = true;
                    }
                }
                path.scope.crawl();
            }
        });
    }
    return removed_count;
}

function defaultAtob(value) {
    return Buffer.from(value, 'base64').toString('binary');
}

function findFunctionNodeByName(ast, name) {
    let node = null;
    traverse(ast, {
        FunctionDeclaration(path) {
            if (node) return;
            if (path.node.id && path.node.id.name === name) {
                node = path.node;
                path.stop();
            }
        },
        VariableDeclarator(path) {
            if (node) return;
            if (t.isIdentifier(path.node.id, { name }) && (t.isFunctionExpression(path.node.init) || t.isArrowFunctionExpression(path.node.init))) {
                node = path.node.init;
                path.stop();
            }
        }
    });
    return node;
}

function findFirstArrayNode(node) {
    let array = null;
    t.traverseFast(node, child => {
        if (!array && t.isArrayExpression(child)) array = child;
    });
    return array;
}

function resolveFunctionBinding(bindingPath, depth = 0) {
    if (!bindingPath || depth > 8) return null;
    if (bindingPath.isFunctionDeclaration()) {
        return { node: bindingPath.node, name: bindingPath.node.id ? bindingPath.node.id.name : null };
    }
    if (!bindingPath.isVariableDeclarator()) return null;
    const id = bindingPath.node.id;
    const init = bindingPath.node.init;
    const name = t.isIdentifier(id) ? id.name : null;
    if (!init) return null;
    if (t.isFunctionExpression(init) || t.isArrowFunctionExpression(init)) return { node: init, name };
    if (t.isIdentifier(init)) {
        const binding = bindingPath.scope.getBinding(init.name);
        return binding ? resolveFunctionBinding(binding.path, depth + 1) : null;
    }
    if (t.isMemberExpression(init) && init.computed && t.isNumericLiteral(init.property) && t.isIdentifier(init.object)) {
        const array_binding = bindingPath.scope.getBinding(init.object.name);
        if (!array_binding || !array_binding.path.isVariableDeclarator()) return null;
        const array_init = array_binding.path.node.init;
        if (!t.isArrayExpression(array_init)) return null;
        const element = array_init.elements[init.property.value];
        if (t.isFunctionExpression(element) || t.isArrowFunctionExpression(element)) return { node: element, name };
    }
    return null;
}

function resolveArrayAccessor(ast, source, fnNode, baseName) {
    const param = fnNode.params && fnNode.params[0];
    if (!t.isIdentifier(param)) return null;
    const paramName = param.name;
    let offset = null;
    let providerName = null;
    t.traverseFast(fnNode, node => {
        if (!offset && t.isAssignmentExpression(node) && (node.operator === '-=' || node.operator === '+=') && t.isIdentifier(node.left, { name: paramName }) && t.isNumericLiteral(node.right)) {
            offset = { sign: node.operator === '+=' ? '+' : '-', value: node.right.value };
        }
        if (!providerName && t.isMemberExpression(node) && node.computed && t.isIdentifier(node.property, { name: paramName }) && t.isCallExpression(node.object) && t.isIdentifier(node.object.callee) && node.object.arguments.length === 0) {
            providerName = node.object.callee.name;
        }
    });
    if (!offset || !providerName) return null;
    const providerNode = findFunctionNodeByName(ast, providerName);
    const arrayNode = providerNode && findFirstArrayNode(providerNode);
    if (!arrayNode) return null;
    let array;
    try {
        array = vm.runInNewContext('(' + source.slice(arrayNode.start, arrayNode.end) + ')', {}, { timeout: 3000 });
    } catch (e) {
        return null;
    }
    if (!Array.isArray(array)) return null;
    const helper = index => array[offset.sign === '+' ? index + offset.value : index - offset.value];
    const rotation = findArrayRotationCall(ast, providerName, baseName);
    if (rotation) {
        const context = vm.createContext({});
        context[providerName] = () => array;
        if (baseName) context[baseName] = helper;
        try {
            vm.runInContext('(' + source.slice(rotation.start, rotation.end) + ')', context, { timeout: 3000 });
        } catch (e) {
            return null;
        }
    }
    return { helper, array, providerName, baseName, offset };
}

function collectOuterNames(fnNode, parentPath) {
    const names = new Set();
    traverseAtPath(fnNode, {
        Identifier(path) {
            if (!path.isReferencedIdentifier()) return;
            const name = path.node.name;
            if (names.has(name)) return;
            const binding = path.scope.getBinding(name);
            if (!binding) return;
            let current = binding.path;
            while (current && current.node !== fnNode) current = current.parentPath;
            if (current && current.node === fnNode) return;
            names.add(name);
        }
    }, parentPath);
    return names;
}

function detectStringDecoders(ast) {
    const decoders = [];
    const seen = new Set();
    const record = (name, fnNode, parentPath) => {
        if (!name || seen.has(name)) return;
        if (!fnNode.params || !t.isIdentifier(fnNode.params[0])) return;
        const paramName = fnNode.params[0].name;
        let has_atob = false;
        let has_mix = false;
        const pools = [];
        traverseAtPath(fnNode, {
            CallExpression(path) {
                if (t.isIdentifier(path.node.callee, { name: 'atob' })) has_atob = true;
            },
            NumericLiteral(path) {
                if (path.node.value === 1831565813) has_mix = true;
            },
            MemberExpression(path) {
                if (!path.node.computed || !t.isIdentifier(path.node.object)) return;
                if (!t.isIdentifier(path.node.property, { name: paramName })) return;
                const binding = path.scope.getBinding(path.node.object.name);
                if (!binding || !binding.path.isVariableDeclarator()) return;
                const init = binding.path.node.init;
                if (!t.isArrayExpression(init)) return;
                if (pools.some(pool => pool.init === init)) return;
                pools.push({ name: path.node.object.name, init });
            }
        }, parentPath);
        if (!has_atob || !has_mix || !pools.length) return;
        pools.sort((left, right) => right.init.elements.length - left.init.elements.length);
        const pool = pools[0];
        seen.add(name);
        decoders.push({ name, node: fnNode, parentPath, poolName: pool.name, poolInit: pool.init });
    };
    traverse(ast, {
        VariableDeclarator(path) {
            const id = path.node.id;
            const init = path.node.init;
            if (!t.isIdentifier(id) || !init) return;
            if (t.isFunctionExpression(init) || t.isArrowFunctionExpression(init)) {
                record(id.name, init, path);
            } else if (t.isConditionalExpression(init)) {
                if (t.isFunctionExpression(init.consequent) || t.isArrowFunctionExpression(init.consequent)) record(id.name, init.consequent, path);
                if (t.isFunctionExpression(init.alternate) || t.isArrowFunctionExpression(init.alternate)) record(id.name, init.alternate, path);
            }
        },
        FunctionDeclaration(path) {
            if (path.node.id) record(path.node.id.name, path.node, path);
        },
        AssignmentExpression(path) {
            if (t.isIdentifier(path.node.left) && (t.isFunctionExpression(path.node.right) || t.isArrowFunctionExpression(path.node.right))) {
                record(path.node.left.name, path.node.right, path);
            }
        }
    });
    return decoders;
}

function resolveStringDecoder(ast, source, decoder) {
    const names = collectOuterNames(decoder.node, decoder.parentPath);
    let helper = null;
    for (const name of names) {
        const binding = decoder.parentPath.scope.getBinding(name);
        const resolved = resolveFunctionBinding(binding && binding.path);
        if (!resolved) continue;
        const accessor = resolveArrayAccessor(ast, source, resolved.node, resolved.name);
        if (!accessor) continue;
        helper = { aliasName: name, baseName: resolved.name, fn: accessor.helper };
        break;
    }
    if (!helper) return null;
    const context = vm.createContext({ atob: defaultAtob });
    context[helper.aliasName] = helper.fn;
    if (helper.baseName) context[helper.baseName] = helper.fn;
    for (const name of names) {
        if (name === decoder.poolName || name === helper.aliasName || name === helper.baseName) continue;
        const binding = decoder.parentPath.scope.getBinding(name);
        if (!binding || !binding.path.isVariableDeclarator()) continue;
        const init = binding.path.node.init;
        if (!t.isArrayExpression(init) && !t.isObjectExpression(init)) continue;
        if (init.start == null || init.end == null) continue;
        try {
            context[name] = vm.runInContext('(' + source.slice(init.start, init.end) + ')', context, { timeout: 1000 });
        } catch (_) {}
    }
    let pool;
    try {
        pool = vm.runInContext('(' + source.slice(decoder.poolInit.start, decoder.poolInit.end) + ')', context, { timeout: 3000 });
        context[decoder.poolName] = pool;
        const fn = vm.runInContext('(' + source.slice(decoder.node.start, decoder.node.end) + ')', context, { timeout: 3000 });
        return { decoder: fn, helper: helper.fn, helperAlias: helper.aliasName, helperBase: helper.baseName };
    } catch (e) {
        return null;
    }
}

function processStringDecoders(ast, source) {
    for (const decoder of detectStringDecoders(ast)) {
        try {
            const resolved = resolveStringDecoder(ast, source, decoder);
            if (!resolved) {
                console.warn(` -> ${decoder.name} string decoder not resolved.`);
                continue;
            }
            replaceDecoderCalls(ast, resolved.helperAlias, resolved.helper);
            if (resolved.helperBase && resolved.helperBase !== resolved.helperAlias) {
                replaceDecoderCalls(ast, resolved.helperBase, resolved.helper);
            }
            replaceDecoderCalls(ast, decoder.name, resolved.decoder);
            console.log(` -> ${decoder.name} string decoder resolved.`);
        } catch (e) {
            console.warn(` -> ${decoder.name} string decoding skipped: ${e.message}`);
        }
    }
}

function deobfuscate() {
    const obfuscatedCode = fs.readFileSync('hsw.js', 'utf-8');
    const ast = parser.parse(obfuscatedCode, { sourceType: 'unambiguous' });
    processStringDecoders(ast, obfuscatedCode);
    const pairs = detectDecoderArrayPairs(ast);
    const direct_pairs = detectDirectDecoderArrayPairs(ast);
    if (!pairs.length && !direct_pairs.length) {
        console.warn('no');
    } else {
        for (const p of pairs) {
            processDecoderPair(ast, p.arrayName, p.decoderName);
        }
        for (const p of direct_pairs) {
            processDirectDecoderPair(ast, obfuscatedCode, p);
        }
    }

    const folded_constants = foldConstantExpressions(ast);
    if (folded_constants) console.log(`folded ${folded_constants} constant expressions.`);
    const removed_helpers = removeUnusedDecoderBindings(ast);
    if (removed_helpers) console.log(`removed ${removed_helpers} unused decoder bindings.`);
    console.log();
    try {
        const exposed = extractWorkersAndRewrite(ast);
        if (exposed && exposed.length) {
            console.log(`extracted workers: ${exposed.join(', ')}`);
        }
    } catch (e) {
        console.warn('worker extraction warning:', e.message);
    }

    const { code: deobfuscatedCode } = generator(ast, { jsescOption: { minimal: true } });
    fs.writeFileSync('hsw-deobfuscated.js', deobfuscatedCode, 'utf-8');
    console.log('deobfuscated code written to hsw-deobfuscated.js');
}

function processDecoderPair(ast, arrayName, decoderName) {
    console.log(`processing: array=${arrayName}, decoder=${decoderName}`);

    let finalArray = getShuffledArrayEnhanced(ast, arrayName, decoderName);
    if (!finalArray) {
        console.error(` -> ${arrayName} array not resolved.`);
        return;
    }
    const realDecoder = createDecoderEmulator(ast, decoderName, finalArray);
    if (!realDecoder) {
        console.error(` -> ${decoderName} emulator not constructed.`);
        return;
    }
    if (decoderName === 'Sr') {
        try {
            const s273 = realDecoder(273);
            const s264 = realDecoder(264);
        } catch (_) {}
    }
    console.log(` -> ${arrayName} array resolved. (elements: ${finalArray.length})`);

    replaceDecoderCalls(ast, decoderName, realDecoder);
}

function processDirectDecoderPair(ast, source, pair) {
    const array_name = pair.arrayName;
    const decoder_name = pair.decoderName;
    let remaining = 0;
    traverse(ast, {
        CallExpression(path) {
            if (t.isIdentifier(path.node.callee, { name: decoder_name })) remaining++;
        }
    });
    if (!remaining) return;
    console.log(`processing: array=${array_name}, decoder=${decoder_name}`);
    const array_declarator = findVariableDeclarator(ast, array_name);
    if (!array_declarator || !t.isArrayExpression(array_declarator.init)) {
        console.error(` -> ${array_name} direct array not found.`);
        return;
    }
    const decoder_declarator = findVariableDeclarator(ast, decoder_name);
    if (array_name === 'In' && decoder_name === 'aZA') {
        if (!decoder_declarator || !t.isFunctionExpression(decoder_declarator.init)) {
            console.error(` -> ${array_name} decoder support data not found.`);
            return;
        }
        processAzaDecoderPair(ast, source, array_declarator, decoder_declarator);
        return;
    }
    if (array_name !== 'fW' || decoder_name !== 'acn') {
        console.log(` -> ${array_name} direct array found (elements: ${array_declarator.init.elements.length}); ${decoder_name} requires an unresolved runtime helper, calls left intact.`);
        return;
    }
    const accessor_array = findObjectFunctionArray(ast, 'azD', 'R');
    if (!accessor_array || !decoder_declarator || !t.isFunctionExpression(decoder_declarator.init)) {
        console.error(` -> ${array_name} decoder support data not found.`);
        return;
    }
    const accessor_offset = extractDecoderOffset(ast, 'aKd');
    if (!accessor_offset) {
        console.error(' -> aKd accessor offset not resolved.');
        return;
    }
    try {
        const context = vm.createContext({
            atob(value) {
                return Buffer.from(value, 'base64').toString('binary');
            }
        });
        const raw_accessor_array = vm.runInContext(source.slice(accessor_array.start, accessor_array.end), context, { timeout: 1000 });
        const accessor = index => raw_accessor_array[accessor_offset.sign === '+' ? index + accessor_offset.value : index - accessor_offset.value];
        context.aKd = accessor;
        context.fW = vm.runInContext(source.slice(array_declarator.init.start, array_declarator.init.end), context, { timeout: 1000 });
        context.bbJ = [];
        const decoder = vm.runInContext(`(${source.slice(decoder_declarator.init.start, decoder_declarator.init.end)})`, context, { timeout: 1000 });
        let replaced_count = 0;
        traverse(ast, {
            CallExpression(path) {
                if (!t.isIdentifier(path.node.callee, { name: decoder_name })) return;
                const argument = path.node.arguments[0];
                if (!t.isNumericLiteral(argument)) return;
                const value = decoder(argument.value);
                if (typeof value !== 'string') return;
                path.replaceWith(t.stringLiteral(value));
                replaced_count++;
            }
        });
        replaceDecoderCalls(ast, 'aKd', accessor);
        console.log(` -> ${array_name} array resolved. (elements: ${context.fW.length})`);
        console.log(` -> replaced ${replaced_count} ${decoder_name} calls.`);
    } catch (e) {
        console.warn(` -> ${decoder_name} static decoding skipped: ${e.message}`);
    }
}

function processAzaDecoderPair(ast, source, array_declarator, decoder_declarator) {
    const helper_array = findVariableFunctionArray(ast, 'aVH');
    const helper_offset = extractDecoderOffset(ast, 'aia');
    const rotation_call = findArrayRotationCall(ast, 'aVH', 'aia');
    const expected_helpers = {
        284: 'length',
        312: 'join',
        461: 'push',
        515: 'string',
        516: 'fromCharCode',
        862: 'charCodeAt'
    };
    if (!helper_array || !helper_offset || !rotation_call) {
        console.error(' -> Xn helper array, offset, or rotation not resolved.');
        return;
    }
    try {
        const context = vm.createContext({
            atob(value) {
                return Buffer.from(value, 'base64').toString('binary');
            }
        });
        const raw_helper_array = vm.runInContext(source.slice(helper_array.start, helper_array.end), context, { timeout: 1000 });
        context.aVH = () => raw_helper_array;
        const helper = index => {
            const offset = helper_offset.sign === '+' ? index + helper_offset.value : index - helper_offset.value;
            return raw_helper_array[offset];
        };
        context.aia = helper;
        vm.runInContext(`(${source.slice(rotation_call.start, rotation_call.end)})`, context, { timeout: 1000 });
        for (const [index, expected] of Object.entries(expected_helpers)) {
            if (helper(Number(index)) !== expected) throw new Error('Xn rotation validation failed');
        }
        context.Xn = helper;
        context.In = vm.runInContext(source.slice(array_declarator.init.start, array_declarator.init.end), context, { timeout: 1000 });
        context.fM = [];
        const decoder = vm.runInContext(`(${source.slice(decoder_declarator.init.start, decoder_declarator.init.end)})`, context, { timeout: 1000 });
        replaceDecoderCalls(ast, 'aZA', decoder);
        replaceDecoderCalls(ast, 'Xn', helper);
        removeArrayRotation(ast, 'aVH', 'aia');
        console.log(` -> ${array_declarator.init.elements.length} In array entries resolved.`);
    } catch (e) {
        console.warn(` -> aZA static decoding skipped: ${e.message}`);
    }
}

function findArrayRotationCall(ast, array_name, accessor_name) {
    let rotation_call = null;
    traverse(ast, {
        CallExpression(path) {
            if (!t.isFunctionExpression(path.node.callee) || !path.node.arguments.some(argument => t.isIdentifier(argument, { name: array_name }))) return;
            let has_accessor = false;
            let has_push = false;
            let has_shift = false;
            const accessor_aliases = new Set([accessor_name]);
            traverseAtPath(path.node.callee, {
                VariableDeclarator(inner) {
                    if (t.isIdentifier(inner.node.init, { name: accessor_name }) && t.isIdentifier(inner.node.id)) accessor_aliases.add(inner.node.id.name);
                },
                AssignmentExpression(inner) {
                    if (t.isIdentifier(inner.node.right, { name: accessor_name }) && t.isIdentifier(inner.node.left)) accessor_aliases.add(inner.node.left.name);
                },
                CallExpression(inner) {
                    if (t.isIdentifier(inner.node.callee) && accessor_aliases.has(inner.node.callee.name)) has_accessor = true;
                    if (t.isMemberExpression(inner.node.callee) && t.isIdentifier(inner.node.callee.property, { name: 'push' })) has_push = true;
                    if (t.isMemberExpression(inner.node.callee) && t.isIdentifier(inner.node.callee.property, { name: 'shift' })) has_shift = true;
                }
            }, path);
            if (has_accessor && has_push && has_shift) {
                rotation_call = path.node;
                path.stop();
            }
        }
    });
    return rotation_call;
}

function removeArrayRotation(ast, array_name, accessor_name) {
    const rotation_call = findArrayRotationCall(ast, array_name, accessor_name);
    if (!rotation_call) return false;
    traverse(ast, {
        CallExpression(path) {
            if (path.node !== rotation_call) return;
            const expression = path.findParent(parent => parent.isExpressionStatement());
            if (expression) expression.remove();
            path.stop();
        }
    });
    return true;
}

function findVariableDeclarator(ast, name) {
    let declarator = null;
    traverse(ast, {
        VariableDeclarator(path) {
            if (t.isIdentifier(path.node.id, { name })) {
                declarator = path.node;
                path.stop();
            }
        }
    });
    return declarator;
}

function findObjectFunctionArray(ast, objectName, property_name) {
    let array_node = null;
    traverse(ast, {
        VariableDeclarator(path) {
            if (!t.isIdentifier(path.node.id, { name: objectName }) || !t.isObjectExpression(path.node.init)) return;
            const property = path.node.init.properties.find(item => t.isObjectProperty(item) && !item.computed && t.isIdentifier(item.key, { name: property_name }));
            if (!property || !t.isFunctionExpression(property.value)) return;
            traverseAtPath(property.value, {
                ArrayExpression(inner) {
                    array_node = inner.node;
                    inner.stop();
                }
            }, path);
            if (array_node) path.stop();
        }
    });
    return array_node;
}

function findVariableFunctionArray(ast, name) {
    let array_node = null;
    traverse(ast, {
        VariableDeclarator(path) {
            if (!t.isIdentifier(path.node.id, { name }) || !t.isFunctionExpression(path.node.init)) return;
            traverseAtPath(path.node.init, {
                ArrayExpression(inner) {
                    array_node = inner.node;
                    inner.stop();
                }
            }, path);
            if (array_node) path.stop();
        }
    });
    return array_node;
}

function detectDirectDecoderArrayPairs(ast) {
    const pairs = [];
    const seen = new Set();
    const record = (decoderName, fnNode, parentPath) => {
        let has_atob = false;
        const pool_names = new Set();
        traverseAtPath(fnNode, {
            CallExpression(path) {
                if (t.isIdentifier(path.node.callee, { name: 'atob' })) has_atob = true;
            },
            MemberExpression(path) {
                if (!path.node.computed || !t.isIdentifier(path.node.object)) return;
                const binding = path.scope.getBinding(path.node.object.name);
                if (!binding || !binding.path.isVariableDeclarator()) return;
                const init = binding.path.node.init;
                if (!t.isArrayExpression(init) || init.elements.length < 16) return;
                const supported_elements = init.elements.filter(element => t.isStringLiteral(element) || t.isCallExpression(element) || t.isArrayExpression(element)).length;
                if (supported_elements / init.elements.length < 0.8) return;
                pool_names.add(path.node.object.name);
            }
        }, parentPath);
        if (!has_atob) return;
        for (const array_name of pool_names) {
            const key = `${decoderName}:${array_name}`;
            if (seen.has(key)) continue;
            pairs.push({ decoderName, arrayName: array_name });
            seen.add(key);
        }
    };
    traverse(ast, {
        VariableDeclarator(path) {
            const id = path.node.id;
            const init = path.node.init;
            if (!t.isIdentifier(id) || !init) return;
            if (t.isFunctionExpression(init) || t.isArrowFunctionExpression(init)) record(id.name, init, path);
        },
        FunctionDeclaration(path) {
            if (path.node.id) record(path.node.id.name, path.node, path);
        }
    });
    return pairs;
}

function extractArrayLiteral(ast, arrayName) {
    let literal = null;
    traverse(ast, {
        VariableDeclarator(path) {
            if (literal) return;
            if (t.isIdentifier(path.node.id, { name: arrayName })) {
                const initNode = path.node.init;
                const checkFunc = (fnNode, currentPath) => {
                    if (!fnNode || !t.isFunctionExpression(fnNode)) return;
                    traverseAtPath(fnNode, {
                        ArrayExpression(inner) {
                            literal = inner.node;
                            inner.stop();
                        }
                    }, currentPath);
                };
                if (t.isFunctionExpression(initNode)) {
                    checkFunc(initNode, path);
                } else if (t.isConditionalExpression(initNode)) {
                    checkFunc(initNode.consequent, path);
                    if (!literal) checkFunc(initNode.alternate, path);
                }
            }
        },
        FunctionDeclaration(path) {
            if (literal) return;
            if (path.node.id && path.node.id.name === arrayName) {
                traverseAtPath(path.node, {
                    ArrayExpression(inner) {
                        literal = inner.node;
                        inner.stop();
                    }
                }, path);
                
            }
        }
    });
    if (!literal) return null;
    return literal.elements.map(el => el.value);
}

function parseShuffleCount(ast, arrayName) {
    let count = 0;
    traverse(ast, {
        CallExpression(path) {
            if (path.node.arguments.length >= 2) {
                const first = path.node.arguments[0];
                const second = path.node.arguments[1];
                const isFirstMatch = (
                    t.isIdentifier(first, { name: arrayName }) ||
                    (t.isCallExpression(first) && t.isIdentifier(first.callee, { name: arrayName }) && first.arguments.length === 0)
                );
                if (isFirstMatch && t.isNumericLiteral(second)) {
                    count = second.value;
                path.stop();
                }
            }
        }
    });
    return count;
}

function simulateShuffle(arr, count) {
    const n = count % arr.length;
    return arr.slice(n).concat(arr.slice(0, n));
}

function maybeDecode(str){
    try {
        if (typeof str !== 'string') return str;
        const baseChars = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789+/=";
        let output = '';
        let acc = 0;
        let count = 0;
        for (let gX = 0; gX < str.length; gX++) {
            let mP = str.charAt(gX);
            mP = baseChars.indexOf(mP);
            if (!~mP) continue;
            acc = count % 4 ? 64 * acc + mP : mP;
            if (count++ % 4) {
                const shift = (-2 * count) & 6;
                output += String.fromCharCode(255 & (acc >> shift));
            }
        }
        if(output){
            let percent='';
            for(const c of output){
                percent += '%' + c.charCodeAt(0).toString(16).padStart(2,'0');
            }
            try{ output = decodeURIComponent(percent);}catch(e){}
            output = output.replace(/\u0000/g, '');
            return output;
        }
        return str;
    }catch(e){
        return str;
    }
}

function getBuiltinTypeName(obj) {
    if (!obj) return null;
    if (t.isIdentifier(obj)) return obj.name;
    if (t.isStringLiteral(obj)) return 'String';
    if (t.isNumericLiteral(obj)) return 'Number';
    if (t.isBooleanLiteral(obj)) return 'Boolean';
    if (t.isArrayExpression(obj)) return 'Array';
    if (t.isNewExpression(obj) && t.isIdentifier(obj.callee)) return obj.callee.name;
    return null;
}

function propertyExistsForContext(objectName, key) {
    try {
        if (typeof key !== 'string' || !key) return false;
        switch (objectName) {
            case 'Math': return key in Math;
            case 'Object': return key in Object || key in Object.prototype;
            case 'Array': return key in Array || key in Array.prototype;
            case 'String': return key in String || key in String.prototype;
            case 'Date': return key in Date || key in Date.prototype;
            case 'JSON': return key in JSON;
            case 'Promise': return key in Promise || key in Promise.prototype;
            case 'Number': return key in Number || key in Number.prototype;
            case 'RegExp': return key in RegExp || key in RegExp.prototype;
            default: return false;
        }
    } catch (_) { return false; }
}

function computeRotationJL(baseArray){
    const base64Chars = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789+/=";
    const decodeBase = (str) => {
        let bits=0,tmp=0,out='';
        for(const ch of str){
            const idx = base64Chars.indexOf(ch);
            if(idx===-1) continue;
            if(bits%4){ tmp = tmp*64 + idx; } else { tmp = idx; }
            bits++;
            if(bits%4){
                const shift = (-2*bits) & 6;
                out += String.fromCharCode(255 & (tmp >> shift));
            }
        }
        if(!out) return str;
        let pct='';
        for(const c of out){ pct += '%' + c.charCodeAt(0).toString(16).padStart(2,'0'); }
        try{ return decodeURIComponent(pct); }catch(e){ return out; }
    };
    const kcDecode = (arr,idx) => decodeBase(arr[idx-332]);
    const target=613260;
    let arr=[...baseArray];
    for(let shift=0; shift<baseArray.length; shift++){
        const n = -parseInt(kcDecode(arr,712))/1 + -parseInt(kcDecode(arr,699))/2 + parseInt(kcDecode(arr,366))/3*parseInt(kcDecode(arr,735))/4 + parseInt(kcDecode(arr,385))/5*parseInt(kcDecode(arr,689))/6 + parseInt(kcDecode(arr,692))/7*(-parseInt(kcDecode(arr,594))/8) + parseInt(kcDecode(arr,826))/9*(-parseInt(kcDecode(arr,439))/10) + parseInt(kcDecode(arr,860))/11;
        if(n===target) return shift;
        arr.push(arr.shift());
    }
    return 0;
}

function getShuffledArray(ast, arrayName) {
    const baseArray = extractArrayLiteral(ast, arrayName);
    if (!baseArray) {
        console.error(`[search error] ${arrayName} array literal not found.`);
        return null;
    }
            let count = parseShuffleCount(ast, arrayName);
    if((count == null || Number.isNaN(count)) && arrayName==='jl'){
        count = computeRotationJL(baseArray);
        console.log(` -> ${arrayName} computed rotation = ${count}`);
    }
    if(count == null || Number.isNaN(count)){
        const testIndex = 253;
        const target = 'getParameter';
        const isProp = (s)=> s===target;
        for(let n=0;n<baseArray.length;n++){
            const candidate = maybeDecode(baseArray[(testIndex+n)%baseArray.length]);
            if(isProp(candidate)) { count = n; break; }
        }
        if(count==null){ count=0; }
        console.log(` -> ${arrayName} heuristic rotation = ${count}`);
    }
        let finalArr = simulateShuffle(baseArray, count);
    const testVal = maybeDecode(finalArr[253]);
    if(testVal !== 'getParameter'){
        for(let n=1;n<baseArray.length;n++){
            finalArr = simulateShuffle(baseArray, n);
            if(maybeDecode(finalArr[253])==='getParameter') { count=n; break; }
        }
        finalArr = simulateShuffle(baseArray, count);
        console.log(` -> ${arrayName} brute rotation = ${count}`);
    }
    return finalArr;
}

function getShuffledArrayEnhanced(ast, arrayName, decoderName) {
    const baseArray = extractArrayLiteral(ast, arrayName);
    if (!baseArray) return null;
    let count = null;
    const iifeCtx = extractIIFEShuffleContext(ast, arrayName, decoderName);
    if (iifeCtx) {
        const vmCount = computeRotationByVM(ast, arrayName, decoderName, baseArray, extractDecoderOffset(ast, decoderName));
        if (typeof vmCount === 'number' && Number.isFinite(vmCount)) {
            count = vmCount;
            console.log(` -> ${arrayName} VM rotation = ${count}`);
        }
    }
    if (count == null) {
        const loopCount = computeShuffleFromIIFE(ast, arrayName, decoderName, baseArray);
        if (typeof loopCount === 'number' && Number.isFinite(loopCount)) {
            count = loopCount;
            console.log(` -> ${arrayName} loop analysis rotation = ${count}`);
        }
    }
    if (count == null) {
        count = parseShuffleCount(ast, arrayName);
    }
    const offsetInfo = extractDecoderOffset(ast, decoderName);
    if (count == null || Number.isNaN(count)) {
        count = chooseRotationByScoring(ast, baseArray, decoderName, offsetInfo) ?? 0;
        console.log(` -> ${arrayName} heuristic rotation = ${count}`);
    }
    let arr = simulateShuffle(baseArray, count);
    const refined = refineRotationByContext(ast, baseArray, decoderName, offsetInfo, count);
    if (typeof refined === 'number' && refined !== count) {
        count = refined;
        arr = simulateShuffle(baseArray, count);
        console.log(` -> ${arrayName} context optimal rotation = ${count}`);
    }
    if (!validateArrayWithDecoder(ast, arr, decoderName, offsetInfo)) {
        const vmCount = computeRotationByVM(ast, arrayName, decoderName, baseArray, offsetInfo);
        if (typeof vmCount === 'number' && Number.isFinite(vmCount)) {
            count = vmCount;
            arr = simulateShuffle(baseArray, count);
            console.log(` -> ${arrayName} VM rotation = ${count}`);
        } else {
            const better = chooseRotationByScoring(ast, baseArray, decoderName, offsetInfo, true);
            if (typeof better === 'number') {
                arr = simulateShuffle(baseArray, better);
                console.log(` -> ${arrayName} brute rotation = ${better}`);
            }
        }
    }
    return arr;
}

function refineRotationByContext(ast, baseArray, decoderName, offsetInfo, initial) {
    try {
        const ctx = collectDecoderArgContexts(ast, decoderName, 256).filter(c => !!c.objectName);
        if (!ctx.length) return initial;
        const len = baseArray.length;
        let bestC = initial ?? 0;
        let bestScore = -Infinity;
        const start = 0;
        const end = len;
        for (let c = start; c < end; c++) {
            const arr = simulateShuffle(baseArray, c);
            let score = 0;
            for (let i = 0; i < ctx.length; i++) {
                const { index: idx, objectName } = ctx[i];
                const pos = (offsetInfo?.sign === '+') ? idx + (offsetInfo?.value || 0) : idx - (offsetInfo?.value || 0);
                const s = maybeDecode(arr[((pos % len) + len) % len]);
                if (propertyExistsForContext(objectName, s)) score += 2; else score -= 3;
            }
            if (score > bestScore) { bestScore = score; bestC = c; }
        }
        return bestC;
    } catch (_) { return initial; }
}

function computeShuffleFromIIFE(ast, arrayName, decoderName, baseArray) {
    let rotation = null;

    const tryFunction = (fnPath) => {
        const fnNode = fnPath.node;
        if (!t.isFunctionExpression(fnNode)) return;
        if (!fnNode.params.length) return;
        const providerParam = fnNode.params[0];
        if (!t.isIdentifier(providerParam)) return;
        const providerParamName = providerParam.name;

        const callExpr = fnPath.parentPath && fnPath.parentPath.node;
        if (!callExpr || !t.isCallExpression(callExpr)) return;
        const firstArg = callExpr.arguments[0];
        if (!t.isIdentifier(firstArg, { name: arrayName })) return;

        let arrVarName = null;
        traverseAtPath(fnNode, {
            VariableDeclarator(p) {
                if (arrVarName) return;
                const id = p.node.id;
                const init = p.node.init;
                if (t.isIdentifier(id) && t.isCallExpression(init) && t.isIdentifier(init.callee, { name: providerParamName }) && init.arguments.length === 0) {
                    arrVarName = id.name;
                    p.stop();
                }
            }
        }, fnPath);
        if (!arrVarName) return;

        let aliasName = null;
        traverseAtPath(fnNode, {
            AssignmentExpression(p) {
                if (aliasName) return;
                const n = p.node;
                if (t.isIdentifier(n.left) && t.isIdentifier(n.right, { name: decoderName })) {
                    aliasName = n.left.name;
                    p.stop();
                }
            },
            VariableDeclarator(p) {
                if (aliasName) return;
                const id = p.node.id;
                const init = p.node.init;
                if (t.isIdentifier(id) && t.isIdentifier(init, { name: decoderName })) {
                    aliasName = id.name;
                    p.stop();
                }
            }
        }, fnPath);
        if (!aliasName) aliasName = decoderName;
        let testExpr = null;
        let forInitAssignments = [];
        traverseAtPath(fnNode, {
            ForStatement(p) {
                if (testExpr) return;
                const init = p.node.init;
                if (t.isSequenceExpression(init)) {
                    for (const ex of init.expressions) {
                        if (t.isAssignmentExpression(ex) && t.isIdentifier(ex.left) && t.isNumericLiteral(ex.right)) {
                            forInitAssignments.push({ name: ex.left.name, value: ex.right.value });
                        }
                    }
                } else if (t.isAssignmentExpression(init) && t.isIdentifier(init.left) && t.isNumericLiteral(init.right)) {
                    forInitAssignments.push({ name: init.left.name, value: init.right.value });
                }
                p.traverse({
                    IfStatement(ip) {
                        if (testExpr) return;
                        const consequent = ip.node.consequent;
                        let hasBreak = false;
                        traverseAtPath(consequent, {
                            BreakStatement(bp) { hasBreak = true; bp.stop(); }
                        }, ip);
                        if (hasBreak) {
                            testExpr = ip.node.test;
                            ip.stop();
                        }
                    }
                });
                p.stop();
            },
            WhileStatement(p) {
                if (testExpr) return;
                p.traverse({
                    IfStatement(ip) {
                        if (testExpr) return;
                        const consequent = ip.node.consequent;
                        let hasBreak = false;
                        traverseAtPath(consequent, {
                            BreakStatement(bp) { hasBreak = true; bp.stop(); }
                        }, ip);
                        if (hasBreak) {
                            testExpr = ip.node.test;
                            ip.stop();
                        }
                    }
                });
                p.stop();
            }
        }, fnPath);
        if (!testExpr) return;
        const envNums = Object.create(null);
        for (const kv of forInitAssignments) envNums[kv.name] = kv.value;
        const { sign, value } = extractDecoderOffset(ast, decoderName) || { sign: '-', value: 0 };
        const applyIndex = (idx, rot) => {
            const pos = (sign === '+') ? idx + value : idx - value;
            const arr = simulateShuffle(baseArray, rot);
            const raw = arr[pos];
            const s = maybeDecode(raw);
            return s;
        };

        const evalNode = (node, rot) => {
            if (!node) return NaN;
            if (t.isNumericLiteral(node)) return node.value;
            if (t.isIdentifier(node)) {
                if (Object.prototype.hasOwnProperty.call(envNums, node.name)) return envNums[node.name];
                return NaN;
            }
            if (t.isUnaryExpression(node) && node.operator === '-') {
                const v = evalNode(node.argument, rot);
                return -Number(v);
            }
            if (t.isBinaryExpression(node) && ['+','-','*','/'].includes(node.operator)) {
                const l = evalNode(node.left, rot);
                const r = evalNode(node.right, rot);
                switch (node.operator) {
                    case '+': return Number(l) + Number(r);
                    case '-': return Number(l) - Number(r);
                    case '*': return Number(l) * Number(r);
                    case '/': return Number(r) === 0 ? NaN : Number(l) / Number(r);
                }
            }
            if (t.isCallExpression(node)) {
                const cal = node.callee;
                if (t.isIdentifier(cal, { name: 'parseInt' })) {
                    const arg = node.arguments[0];
                    if (t.isCallExpression(arg) && t.isIdentifier(arg.callee, { name: aliasName })) {
                        const a0 = arg.arguments[0];
                        const idx = t.isNumericLiteral(a0) ? a0.value : (t.isIdentifier(a0) && Object.prototype.hasOwnProperty.call(envNums, a0.name) ? envNums[a0.name] : NaN);
                        const str = applyIndex(idx, rot);
                        const num = parseInt(str, 10);
                        return num;
                    }
                    const v = evalNode(arg, rot);
                    return parseInt(String(v), 10);
                }
                if (t.isIdentifier(cal, { name: aliasName })) {
                    const a0 = node.arguments[0];
                    const idx = t.isNumericLiteral(a0) ? a0.value : (t.isIdentifier(a0) && Object.prototype.hasOwnProperty.call(envNums, a0.name) ? envNums[a0.name] : NaN);
                    const str = applyIndex(idx, rot);
                    const num = parseInt(str, 10);
                    return Number.isNaN(num) ? str : num;
                }
            }
            if (t.isParenthesizedExpression && t.isParenthesizedExpression(node)) {
                return evalNode(node.expression, rot);
            }
            return NaN;
        };

        const evalTest = (rot) => {
            if (!t.isBinaryExpression(testExpr)) return null;
            const left0 = evalNode(testExpr.left, 0);
            const right0 = evalNode(testExpr.right, 0);
            const left1 = evalNode(testExpr.left, 1);
            const right1 = evalNode(testExpr.right, 1);
            let target, formulaSide;
            if (left0 === left1 && left0 === left0) { target = left0; formulaSide = 'R'; }
            else if (right0 === right1 && right0 === right0) { target = right0; formulaSide = 'L'; }
            else {
                const containsAlias = (n) => {
                    let found = false;
                    t.traverseFast(n, (node) => {
                        if (t.isCallExpression(node) && t.isIdentifier(node.callee, { name: aliasName })) found = true;
                    });
                    return found;
                };
                if (containsAlias(testExpr.right)) { target = left0; formulaSide = 'R'; }
                else { target = right0; formulaSide = 'L'; }
            }
            const value = (rotVal) => formulaSide === 'R' ? evalNode(testExpr.right, rotVal) : evalNode(testExpr.left, rotVal);
            return { target, value };
        };

        const ctx = evalTest(0);
        if (!ctx) return;
        const arrLen = baseArray.length;
        for (let rot = 0; rot < arrLen; rot++) {
            const v = ctx.value(rot);
            if (Number(v) === Number(ctx.target)) {
                rotation = rot;
                break;
            }
        }
    };

    traverse(ast, {
        CallExpression(path) {
            if (rotation != null) { path.stop(); return; }
            const callee = path.node.callee;
            if (!t.isFunctionExpression(callee)) return;
            const firstArg = path.node.arguments[0];
            if (!t.isIdentifier(firstArg, { name: arrayName })) return;
            tryFunction(path.get('callee'));
        }
    });

    return rotation;
}
function extractIIFEShuffleContext(ast, arrayName, decoderName) {
    let context = null;
    traverse(ast, {
        CallExpression(path) {
            if (context) { path.stop(); return; }
            let callee = path.node.callee;
            const unwrap = (n) => {
                while (n && (n.type === 'ParenthesizedExpression' || t.isTSAsExpression && t.isTSAsExpression(n))) {
                    n = n.expression || n;
                }
                if (t.isUnaryExpression(n) && (n.operator === '!' || n.operator === '+' || n.operator === '-' || n.operator === '~')) {
                    return unwrap(n.argument);
                }
                return n;
            };
            callee = unwrap(callee);
            if (!t.isFunctionExpression(callee)) return;
            const arg0 = path.node.arguments[0];
            if (!t.isIdentifier(arg0, { name: arrayName })) return;
            const fnPath = path.get('callee');
            const fnNode = fnPath.node;
            let aliasName = decoderName;
            traverseAtPath(fnNode, {
                AssignmentExpression(p) {
                    const n = p.node;
                    if (t.isIdentifier(n.left) && t.isIdentifier(n.right, { name: decoderName })) {
                        aliasName = n.left.name;
                        p.stop();
                    }
                },
                VariableDeclarator(p) {
                    const id = p.node.id;
                    const init = p.node.init;
                    if (t.isIdentifier(id) && t.isIdentifier(init, { name: decoderName })) {
                        aliasName = id.name;
                        p.stop();
                    }
                }
            }, fnPath);
            let testExpr = null;
            const initAssignments = [];
            traverseAtPath(fnNode, {
                ForStatement(p) {
                    const init = p.node.init;
                    if (t.isSequenceExpression(init)) {
                        for (const ex of init.expressions) {
                            if (t.isAssignmentExpression(ex) && t.isIdentifier(ex.left) && t.isNumericLiteral(ex.right)) {
                                initAssignments.push({ name: ex.left.name, value: ex.right.value });
                            }
                        }
                    } else if (t.isAssignmentExpression(init) && t.isIdentifier(init.left) && t.isNumericLiteral(init.right)) {
                        initAssignments.push({ name: init.left.name, value: init.right.value });
                    }
                    p.traverse({
                        IfStatement(ip) {
                            if (testExpr) return;
                            let hasBreak = false;
                            traverseAtPath(ip.node.consequent, { BreakStatement(bp){ hasBreak = true; bp.stop(); } }, ip);
                            if (hasBreak) { testExpr = ip.node.test; ip.stop(); }
                        }
                    });
                },
                WhileStatement(p) {
                    p.traverse({
                        IfStatement(ip) {
                            if (testExpr) return;
                            let hasBreak = false;
                            traverseAtPath(ip.node.consequent, { BreakStatement(bp){ hasBreak = true; bp.stop(); } }, ip);
                            if (hasBreak) { testExpr = ip.node.test; ip.stop(); }
                        }
                    });
                }
            }, fnPath);

            if (testExpr) {
                context = { aliasName, initAssignments, testExprNode: testExpr };
                path.stop();
            }
        }
    });
    return context;
}

function maybeDecodeSourceCode() {
    return `function maybeDecode(str){try{if(typeof str!=="string")return str;var base="abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789+/=";var out="",acc=0,cnt=0;for(var i=0;i<str.length;i++){var ch=str.charAt(i);var idx=base.indexOf(ch);if(!~idx)continue;acc=cnt%4?64*acc+idx:idx;if(cnt++%4){var shift=(-2*cnt)&6;out+=String.fromCharCode(255&(acc>>shift));}}if(out){var pct="";for(var j=0;j<out.length;j++){var cc=out.charCodeAt(j).toString(16);pct+='%'+(cc.length===1?'0'+cc:cc);}try{return decodeURIComponent(pct);}catch(e){return out;}}return str;}catch(e){return str;}}`;
}

function generateTestCodeFromNode(node, aliasName) {
    const cloned = JSON.parse(JSON.stringify(node));
    const replaceAlias = (n) => {
        if (!n || typeof n !== 'object') return;
        if (n.type === 'CallExpression' && n.callee && n.callee.type === 'Identifier' && n.callee.name === aliasName) {
            n.callee.name = 'ALIAS';
        }
        for (const k in n) replaceAlias(n[k]);
    };
    replaceAlias(cloned);
    const { code } = generator(cloned, { jsescOption: { minimal: true } });
    return code;
}

function computeRotationByVM(ast, arrayName, decoderName, baseArray, offsetInfo) {
    try {
        const ctx = extractIIFEShuffleContext(ast, arrayName, decoderName);
        if (!ctx) return null;
        const { aliasName, initAssignments, testExprNode } = ctx;
        const testCode = generateTestCodeFromNode(testExprNode, aliasName);
        const initDecl = initAssignments.map(kv => `var ${kv.name}=${kv.value};`).join('');
        const sign = (offsetInfo && offsetInfo.sign) || '-';
        const delta = (offsetInfo && offsetInfo.value) || 0;
        const script = `
            (function(){
                const BASE = __BASE__;
                const LEN = BASE.length|0;
                const SIGN = ${JSON.stringify(sign)};
                const OFFSET = ${JSON.stringify(delta)}|0;
                var ROT=0; ${initDecl}
                ${maybeDecodeSourceCode()}
                function ALIAS(i){ i=i|0; var pos = SIGN==='+' ? (i+OFFSET) : (i-OFFSET); pos=((pos%LEN)+LEN)%LEN; var idx=(pos+ROT)%LEN; return maybeDecode(BASE[idx]); }
                for(ROT=0; ROT<LEN; ROT++){
                    if(${testCode}){ return ROT; }
                }
                return 0;
            })()
        `;
        const context = { __BASE__: baseArray.slice() };
        return vm.runInNewContext(script, context, { timeout: 1000 });
    } catch (e) {
        return null;
    }
}

function extractDecoderOffset(ast, decoderName) {
    let info = null;
    const preferFromIndexing = (fn, parent) => {
        traverseAtPath(fn, {
            MemberExpression(p) {
                if (!p.node.computed) return;
                const prop = p.node.property;
                if (t.isAssignmentExpression(prop) && (prop.operator === '-=' || prop.operator === '+=')) {
                    if (t.isIdentifier(prop.left) && t.isNumericLiteral(prop.right)) {
                        info = { sign: prop.operator === '+=' ? '+' : '-', value: prop.right.value };
                        p.stop(); if (parent) parent.stop();
                    }
                } else if (t.isBinaryExpression(prop) && (prop.operator === '-' || prop.operator === '+')) {
                    if (t.isIdentifier(prop.left) && t.isNumericLiteral(prop.right)) {
                        info = { sign: prop.operator === '+' ? '+' : '-', value: prop.right.value };
                        p.stop(); if (parent) parent.stop();
                    }
                }
            },
            FunctionExpression(p) { if (!info) preferFromIndexing(p.node, p); },
            ArrowFunctionExpression(p) { if (!info) preferFromIndexing(p.node, p); },
            FunctionDeclaration(p) { if (!info) preferFromIndexing(p.node, p); }
        }, parent);
    };
    const fallbackFromArithmetic = (fn, parent) => {
        traverseAtPath(fn, {
            AssignmentExpression(p) {
                const n = p.node;
                if (t.isIdentifier(n.left) && t.isNumericLiteral(n.right) && (n.operator === '-=' || n.operator === '+=')) {
                    info = { sign: n.operator === '+=' ? '+' : '-', value: n.right.value };
                    p.stop(); if (parent) parent.stop();
                }
            },
            BinaryExpression(p) {
                const n = p.node;
                if (t.isIdentifier(n.left) && t.isNumericLiteral(n.right) && (n.operator === '-' || n.operator === '+')) {
                    info = { sign: n.operator === '+' ? '+' : '-', value: n.right.value };
                    p.stop(); if (parent) parent.stop();
                }
            }
        }, parent);
    };
    traverse(ast, {
        VariableDeclarator(path) {
            if (info) { path.stop(); return; }
            if (t.isIdentifier(path.node.id, { name: decoderName })) {
                const init = path.node.init;
                if (t.isFunctionExpression(init) || t.isArrowFunctionExpression(init)) preferFromIndexing(init, path);
                else if (t.isConditionalExpression(init)) {
                    if (t.isFunction(init.consequent)) preferFromIndexing(init.consequent, path);
                    if (!info && t.isFunction(init.alternate)) preferFromIndexing(init.alternate, path);
                }
                if (!info) {
                    if (t.isFunctionExpression(init) || t.isArrowFunctionExpression(init)) fallbackFromArithmetic(init, path);
                    else if (t.isConditionalExpression(init)) {
                        if (t.isFunction(init.consequent)) fallbackFromArithmetic(init.consequent, path);
                        if (!info && t.isFunction(init.alternate)) fallbackFromArithmetic(init.alternate, path);
                    }
                }
            }
        },
        FunctionDeclaration(path) {
            if (info) { path.stop(); return; }
            if (path.node.id && path.node.id.name === decoderName) {
                preferFromIndexing(path.node, path);
                if (!info) fallbackFromArithmetic(path.node, path);
            }
        }
    });
    return info || { sign: '-', value: 0 };
}

function collectDecoderArgContexts(ast, decoderName, maxCount = 256) {
    const ctx = [];
    const addCtx = (index, objectName) => {
        if (!Number.isFinite(index)) return;
        ctx.push({ index, objectName: objectName || null });
    };
    const isAlias = (name, path) => {
        const scope = path.scope;
        const binding = scope.getBinding(name);
        if (!binding) return name === decoderName;
        const init = binding.path.isVariableDeclarator() ? binding.path.node.init : null;
        if (t.isIdentifier(init, { name: decoderName })) return true;
        for (const vio of binding.constantViolations) {
            if (!vio.isAssignmentExpression()) continue;
            const r = vio.node.right;
            if (t.isIdentifier(r, { name: decoderName })) return true;
        }
        return name === decoderName;
    };
    traverse(ast, {
        CallExpression(path) {
            if (ctx.length >= maxCount) { path.stop(); return; }
            const callee = path.node.callee;
            if (!t.isIdentifier(callee)) return;
            if (!isAlias(callee.name, path)) return;
            const argPath = path.get('arguments.0');
            const ev = argPath && argPath.evaluate && argPath.evaluate();
            if (ev && ev.confident && typeof ev.value === 'number') addCtx(ev.value);
            else if (t.isNumericLiteral(argPath?.node)) addCtx(argPath.node.value);
        },
        MemberExpression(path) {
            if (ctx.length >= maxCount) { path.stop(); return; }
            const member = path.node;
            if (!member.computed || !t.isCallExpression(member.property)) return;
            const callee = member.property.callee;
            if (!t.isIdentifier(callee)) return;
            if (!isAlias(callee.name, path)) return;
            const obj = member.object;
            const objectName = getBuiltinTypeName(obj) || (t.isIdentifier(obj) ? obj.name : null);
            const argPath = path.get('property').get('arguments.0');
            const ev = argPath && argPath.evaluate && argPath.evaluate();
            if (ev && ev.confident && typeof ev.value === 'number') addCtx(ev.value, objectName);
            else if (t.isNumericLiteral(argPath?.node)) addCtx(argPath.node.value, objectName);
        },
        ObjectProperty(path) {
            if (ctx.length >= maxCount) { path.stop(); return; }
            const node = path.node;
            if (!node.computed || !t.isCallExpression(node.key)) return;
            const callee = node.key.callee;
            if (!t.isIdentifier(callee)) return;
            if (!isAlias(callee.name, path)) return;
            const argPath = path.get('key').get('arguments.0');
            const ev = argPath && argPath.evaluate && argPath.evaluate();
            if (ev && ev.confident && typeof ev.value === 'number') addCtx(ev.value);
            else if (t.isNumericLiteral(argPath?.node)) addCtx(argPath.node.value);
        }
    });
    return ctx;
}

function chooseRotationByScoring(ast, baseArray, decoderName, offsetInfo, exhaustive = false) {
    const ctx = collectDecoderArgContexts(ast, decoderName, 256);
    if (!ctx.length) return 0;
    const arrLen = baseArray.length;
    const scoreForString = (s, objectName) => {
        if (typeof s !== 'string' || !s) return -6;
        if (s.length > 64) return -6;
        let score = 0;
        if (objectName) {
            if (propertyExistsForContext(objectName, s)) score += 18; else score -= 10;
        } else {
            if (/^[A-Za-z_$][A-Za-z0-9_$]*$/.test(s)) score += 2; else score -= 4;
        }
        if (/^[\x20-\x7E]+$/.test(s)) score += 1; else score -= 1;
        if (/#|\s|\u0000/.test(s)) score -= 6;
        return score;
    };
    let best = { c: 0, score: -Infinity };
    const start = 0, end = exhaustive ? arrLen : Math.min(arrLen, 64);
    for (let c = start; c < end; c++) {
        let total = 0;
        const arr = simulateShuffle(baseArray, c);
        for (let i = 0; i < ctx.length; i++) {
            const { index: idx, objectName } = ctx[i];
            const pos = (offsetInfo?.sign === '+') ? idx + (offsetInfo?.value || 0) : idx - (offsetInfo?.value || 0);
            const v = arr[pos];
            const s = maybeDecode(v);
            total += scoreForString(s, objectName);
        }
        if (total > best.score) best = { c, score: total };
    }
    return best.c;
}

function validateArrayWithDecoder(ast, finalArray, decoderName, offsetInfo) {
    const ctx = collectDecoderArgContexts(ast, decoderName, 24);
    if (!ctx.length) return true;
    let good = 0;
    for (const { index: idx, objectName } of ctx) {
        const pos = (offsetInfo?.sign === '+') ? idx + (offsetInfo?.value || 0) : idx - (offsetInfo?.value || 0);
        const s = maybeDecode(finalArray[pos]);
        if (!s) continue;
        if (objectName) {
            if (propertyExistsForContext(objectName, s)) good++;
        } else if (/^[A-Za-z_$][A-Za-z0-9_$]*$/.test(s)) {
            good++;
        }
    }
    return good >= Math.ceil(ctx.length / 2);
}


function createDecoderEmulator(ast, decoderName, finalArray) {
    let emulator = null;

    const makeEmulator = (offset, sign) => {
        const delta = Number(offset) || 0;
        const dir = sign === '+' ? 1 : -1;
                    const decodeStr = (s) => maybeDecode(s);
        return (index) => {
            const pos = dir === -1 ? index - delta : index + delta;
            const raw = finalArray[pos];
                        return decodeStr(raw);
                    };
    };

    const tryExtractFromFunction = (funcNode, parentPath) => {
        if (!funcNode || !(t.isFunctionExpression(funcNode) || t.isFunctionDeclaration(funcNode) || t.isArrowFunctionExpression(funcNode))) return false;
        const param = funcNode.params && funcNode.params[0];
        const paramName = param && t.isIdentifier(param) ? param.name : null;
        let found = false;

        const attemptSet = (offset, sign, stopPath) => {
            if (found || emulator) return;
            emulator = makeEmulator(offset, sign);
            found = true;
                    if (stopPath) stopPath.stop();
            if (parentPath) parentPath.stop && parentPath.stop();
        };

        traverseAtPath(funcNode, {
            MemberExpression(p) {
                if (!p.node.computed) return;
                const idx = p.node.property;
                if (!paramName) return;
                if (t.isAssignmentExpression(idx) && (idx.operator === '-=' || idx.operator === '+=')) {
                    if (t.isIdentifier(idx.left, { name: paramName }) && t.isNumericLiteral(idx.right)) {
                        attemptSet(idx.right.value, idx.operator === '+=' ? '+' : '-', p);
                    }
                } else if (t.isBinaryExpression(idx) && (idx.operator === '-' || idx.operator === '+')) {
                    if (t.isIdentifier(idx.left, { name: paramName }) && t.isNumericLiteral(idx.right)) {
                        attemptSet(idx.right.value, idx.operator === '+' ? '+' : '-', p);
                    }
                }
            },
            FunctionExpression(p) {
                if (!found && !emulator) tryExtractFromFunction(p.node, p);
            },
            ArrowFunctionExpression(p) {
                if (!found && !emulator) tryExtractFromFunction(p.node, p);
            },
            FunctionDeclaration(p) {
                if (!found && !emulator) tryExtractFromFunction(p.node, p);
            }
        }, parentPath);

        return found;
    };

    traverse(ast, {
        VariableDeclarator(path) {
            if (emulator) { path.stop(); return; }
            if (t.isIdentifier(path.node.id, { name: decoderName })) {
                const initNode = path.node.init;
                if (t.isFunctionExpression(initNode) || t.isArrowFunctionExpression(initNode)) {
                    tryExtractFromFunction(initNode, path);
                } else if (t.isConditionalExpression(initNode)) {
                    if (t.isFunction(initNode.consequent)) tryExtractFromFunction(initNode.consequent, path);
                    if (!emulator && t.isFunction(initNode.alternate)) tryExtractFromFunction(initNode.alternate, path);
                }
            }
        },
        AssignmentExpression(path) {
            if (emulator) { path.stop(); return; }
            if (t.isIdentifier(path.node.left, { name: decoderName }) && (t.isFunctionExpression(path.node.right) || t.isArrowFunctionExpression(path.node.right))) {
                tryExtractFromFunction(path.node.right, path);
            }
        },
        FunctionDeclaration(path) {
            if (emulator) { path.stop(); return; }
            if (path.node.id && path.node.id.name === decoderName) {
                tryExtractFromFunction(path.node, path);
            }
        }
    });
    return emulator;
}

function replaceDecoderCalls(ast, decoderName, decoderEmulator) {
    const isAliasOfDecoder = (identifierName, path, depth = 0, visited = new Set()) => {
        if (identifierName === decoderName) return true;
        if (depth > 10 || visited.has(identifierName)) return false;
        visited.add(identifierName);

        const scope = path.scope;
        const binding = scope.getBinding(identifierName);
        if (!binding) return false;
        const init = binding.path.isVariableDeclarator() ? binding.path.node.init : null;
        if (t.isIdentifier(init)) {
            if (isAliasOfDecoder(init.name, binding.path, depth + 1, visited)) return true;
        }
        let latestAssign = null;
        for (const vio of binding.constantViolations) {
            if (!vio.isAssignmentExpression()) continue;
            const n = vio.node;
            if (!t.isIdentifier(n.left, { name: identifierName })) continue;
            if (!t.isIdentifier(n.right)) continue;
            const assignStart = vio.node.start ?? -1;
            const here = path.node.start ?? Infinity;
            if (assignStart < here) {
                if (!latestAssign || (latestAssign.node.start ?? -1) < assignStart) {
                    latestAssign = vio;
                }
            }
        }
        if (latestAssign) {
            const right = latestAssign.node.right;
            if (t.isIdentifier(right)) {
                if (isAliasOfDecoder(right.name, latestAssign, depth + 1, visited)) return true;
            }
        }
        if (!binding.constant && t.isIdentifier(init)) {
            if (isAliasOfDecoder(init.name, binding.path, depth + 1, visited)) return true;
        }
        return false;
    };

    const evaluateNumeric = (nodePath) => {
        try {
            if (!nodePath) return null;
            const ev = nodePath.evaluate && nodePath.evaluate();
            if (ev && ev.confident && typeof ev.value === 'number' && Number.isFinite(ev.value)) return ev.value;
            const node = nodePath.node;
            if (t.isNumericLiteral(node)) return node.value;
        } catch (_) {}
        return null;
    };

    const decodeArgument = (nodePath) => {
        const num = evaluateNumeric(nodePath);
        if (num == null) return null;
        try {
            const value = decoderEmulator(num);
            return typeof value === 'string' ? value : null;
        } catch (_) {
            return null;
        }
    };

    const isValidIdentifier = (s) => typeof s === 'string' && /^[A-Za-z_$][A-Za-z0-9_$]*$/.test(s);
    const isSuspicious = (s) => false;

    function getBuiltinTypeName(obj) {
        if (!obj) return null;
        if (t.isIdentifier(obj)) return obj.name;
        if (t.isStringLiteral(obj)) return 'String';
        if (t.isNumericLiteral(obj)) return 'Number';
        if (t.isBooleanLiteral(obj)) return 'Boolean';
        if (t.isRegExpLiteral && t.isRegExpLiteral(obj)) return 'RegExp';
        if (t.isArrayExpression(obj)) return 'Array';
        if (t.isNewExpression(obj) && t.isIdentifier(obj.callee)) return obj.callee.name;
        return null;
    }

    const isSafePropForObject = (obj, key) => true;

    let replacedCount = 0;
    traverse(ast, {
        CallExpression(path) {
            const callee = path.node.callee;
            if(!t.isIdentifier(callee)) return;
            if(!isAliasOfDecoder(callee.name, path)) return;
            const parent = path.parentPath;
            if (parent && (parent.isMemberExpression() || parent.isObjectProperty())) {
                const pnode = parent.node;
                if (parent.isMemberExpression() && pnode.computed && pnode.property === path.node) return;
                if (parent.isObjectProperty() && pnode.computed && pnode.key === path.node) return;
            }
            const argPath = path.get('arguments.0');
            if(!argPath || !argPath.node) return;
            const value = decodeArgument(argPath);
            if (value !== null) {
                path.replaceWith(t.stringLiteral(value));
                replacedCount++;
            }
        },
        MemberExpression(path) {
            const member = path.node;
            if (!member.computed) return;
            const prop = member.property;
            if (!t.isCallExpression(prop)) return;
            const callee = prop.callee;
            if (!t.isIdentifier(callee)) return;
            if (!isAliasOfDecoder(callee.name, path)) return;
            const argPath = path.get('property').get('arguments.0');
            const value = decodeArgument(argPath);
            if (value !== null) {
                const strVal = value;
                    member.property = t.stringLiteral(strVal);
                    replacedCount++;
            }
        },
        ObjectProperty(path) {
            const node = path.node;
            if (!node.computed) return;
            const key = node.key;
            if (!t.isCallExpression(key)) return;
            const callee = key.callee;
            if (!t.isIdentifier(callee)) return;
            if (!isAliasOfDecoder(callee.name, path)) return;
            const argPath = path.get('key').get('arguments.0');
            const value = decodeArgument(argPath);
            if (value !== null) {
                node.key = t.stringLiteral(value);
                replacedCount++;
            }
        }
    });
    console.log(` -> replaced ${replacedCount} calls.`);
}
function detectDecoderArrayPairs(ast) {
    const pairs = [];
    const seen = new Set();

    const analyzeDecoderFunction = (decoderName, fnNode, parentPath) => {
        let arrayProviderName = null;
        const localArrayVars = new Set();
        traverseAtPath(fnNode, {
            AssignmentExpression(p) {
                const left = p.node.left;
                const right = p.node.right;
                if (t.isIdentifier(left) && t.isCallExpression(right) && t.isIdentifier(right.callee) && right.arguments.length === 0) {
                    localArrayVars.add(JSON.stringify({ local: left.name, provider: right.callee.name }));
                }
            },
            VariableDeclarator(p) {
                const id = p.node.id;
                const init = p.node.init;
                if (t.isIdentifier(id) && t.isCallExpression(init) && t.isIdentifier(init.callee) && init.arguments.length === 0) {
                    localArrayVars.add(JSON.stringify({ local: id.name, provider: init.callee.name }));
                }
            }
        }, parentPath);

        if (!localArrayVars.size) return null;

        const candidates = Array.from(localArrayVars).map(s => JSON.parse(s));
        let matched = null;
        traverseAtPath(fnNode, {
            MemberExpression(p) {
                if (!p.node.computed) return;
                const obj = p.node.object;
                if (!t.isIdentifier(obj)) return;
                const found = candidates.find(c => c.local === obj.name);
                if (!found) return;
                matched = found;
                p.stop();
            }
        }, parentPath);

        if (matched) {
            arrayProviderName = matched.provider;
        }

        if (!arrayProviderName || !extractArrayLiteral(ast, arrayProviderName)) return null;

        return { decoderName, arrayName: arrayProviderName };
    };

    traverse(ast, {
        VariableDeclarator(path) {
            const id = path.node.id;
            const init = path.node.init;
            if (!t.isIdentifier(id) || !init) return;

            const record = (fn, parent) => {
                const res = analyzeDecoderFunction(id.name, fn, parent);
                if (res) {
                    const key = `${res.decoderName}:${res.arrayName}`;
                    if (!seen.has(key)) {
                        pairs.push(res);
                        seen.add(key);
                    }
                }
            };

            if (t.isFunctionExpression(init)) {
                record(init, path);
            } else if (t.isConditionalExpression(init)) {
                if (t.isFunctionExpression(init.consequent)) record(init.consequent, path);
                if (t.isFunctionExpression(init.alternate)) record(init.alternate, path);
            }
        },
        FunctionDeclaration(path) {
            const id = path.node.id;
            if (!id) return;
            const res = analyzeDecoderFunction(id.name, path.node, path);
            if (res) {
                const key = `${res.decoderName}:${res.arrayName}`;
                if (!seen.has(key)) {
                    pairs.push(res);
                    seen.add(key);
                    console.log(`decoder=${res.decoderName}, array=${res.arrayName}`);
                }
            }
        }
    });

    return pairs;
}
function extractWorkersAndRewrite(ast) {
    const candidates = [];
    traverse(ast, {
        StringLiteral(path) {
            const s = path.node.value;
            if (!s || s.length < 120) return;
            if (!/^[A-Za-z0-9+/=]+$/.test(s)) return;
            try {
                const decoded = Buffer.from(s, 'base64').toString('utf8');
                if (/postMessage|onmessage|function\s|var\s|let\s|const\s/.test(decoded)) {
                    candidates.push({ base64: s, decoded });
                }
            } catch (e) {
            }
        }
    });
    if (!candidates.length) return [];
    const outDir = 'extracted_workers';
    try { fs.mkdirSync(outDir, { recursive: true }); } catch (e) {}
    const seen = new Set();
    const files = [];
    let idx = 1;
    for (const c of candidates) {
        if (seen.has(c.base64)) continue;
        const filePath = `${outDir}/worker_${idx++}.js`;
        fs.writeFileSync(filePath, c.decoded, 'utf8');
        files.push(filePath);
        seen.add(c.base64);
    }
    let i = 0;
    traverse(ast, {
        NewExpression(path) {
            const callee = path.node.callee;
            if (t.isIdentifier(callee, { name: 'Worker' })) {
                const fp = files[Math.min(i, files.length - 1)];
                if (fp) {
                    path.node.arguments[0] = t.stringLiteral(fp);
                    i++;
                }
            }
        }
    });
    return files;
}


try {
    deobfuscate();
} catch (e) {
    console.error("致命的なエラーが発生しました:", e);
}
