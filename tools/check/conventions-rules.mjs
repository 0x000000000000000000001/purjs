// Structural rules, layer boundaries, and PureScript source parsers for
// `tools/check/check-conventions.mjs`.

export const moduleLimit = 400;
export const functionLimit = 60;

export const budgetExempt = new Set([
  'src/Purjs/Budget.purs',
  'src/Purjs/SourceMap.purs',
  'src/Purjs/Printer.purs',
  'src/Purjs/Build/CacheWire/Primitives.purs',
  'src/Purjs/Build/CacheWire/SyntaxOps.purs',
  'src/Purjs/Build/CacheWire/ExprType.purs',
  'src/Purjs/Build/CacheWire/Syntax.purs',
  'src/Purjs/Build/CacheWire/Analysis.purs',
  'src/Purjs/Build/CacheWire.purs',
  'src/Purjs/Build/StubCache.purs',
  'src/Main/Options.purs',
]);

const skipKeywords = new Set([
  'module',
  'import',
  'type',
  'data',
  'newtype',
  'class',
  'instance',
  'derive',
  'foreign',
  'infix',
  'infixl',
  'infixr',
]);

// Layer boundaries: lower layers never depend on orchestration or printing.
export const layerRules = [
  {
    layer: /^Purjs\.(Budget|RuntimeNames)$/,
    allows: () => false,
    message: 'core leaf modules must not depend on internal compiler modules',
  },
  {
    layer: /^Purjs\.JsAst(\.|$)/,
    allows: (name) => /^Purjs\.JsAst(\.|$)/.test(name),
    message: 'JsAst is a base layer and may only depend on JsAst modules',
  },
  {
    layer: /^Purjs\.Frontend(\.|$)/,
    allows: (name) => /^Purjs\.(Frontend|Foreign)(\.|$)/.test(name),
    message: 'Frontend may only depend on Frontend and Foreign modules',
  },
  {
    layer: /^Purjs\.JsPass(\.|$)/,
    allows: (name) =>
      /^(Purjs\.JsPass|Purjs\.JsAst)(\.|$)/.test(name) || name === 'Purjs.RuntimeNames',
    message: 'JsPass may only depend on JsPass, JsAst and RuntimeNames',
  },
  {
    layer: /^Purjs\.Printer(\.|$)/,
    allows: (name) =>
      /^(Purjs\.Printer|Purjs\.JsAst|Purjs\.SourceMap)(\.|$)/.test(name) ||
      name === 'Purjs.RuntimeNames',
    message: 'Printer may only depend on Printer, JsAst, SourceMap and RuntimeNames',
  },
];

export const forbiddenImports = [
  {
    from: /^Purjs\./,
    to: /^Main(\.|$)/,
    message: 'compiler modules must not depend on the Main orchestration layer',
  },
  {
    from: /^Purjs\.CodeGen(\.|$)/,
    to: /^Purjs\.(Printer|Frontend)(\.|$)|^Purjs\.Build\.(?!CacheBin$)/,
    message: 'CodeGen must not depend on Printer, Frontend or Build orchestration',
  },
  {
    from: /^Purjs\.TastPass(\.|$)/,
    to: /^Purjs\.(CodeGen|JsPass|Printer|Frontend|Build)(\.|$)/,
    message: 'TAST passes must not depend on CodeGen, JsPass, Printer, Frontend or Build',
  },
];

export function lineCount(source) {
  const lines = source.split('\n');
  return source.endsWith('\n') ? lines.length - 1 : lines.length;
}

export function declarations(source) {
  const lines = source.split('\n');
  const found = [];
  let current = null;
  let blockComment = false;

  const close = () => {
    if (current === null) return;
    found.push({
      name: current.name,
      line: current.line,
      length: current.lastContent - current.line + 1,
    });
    current = null;
  };

  for (let index = 0; index < lines.length; index++) {
    const line = lines[index];
    const trimmed = line.trim();

    if (blockComment) {
      if (line.includes('-}')) blockComment = false;
      continue;
    }
    if (trimmed === '') continue;
    if (line.trimStart().startsWith('{-') && !line.includes('-}')) {
      blockComment = true;
      if (!/^\s/.test(line)) close();
      continue;
    }
    if (/^\s/.test(line)) {
      if (current !== null) current.lastContent = index + 1;
      continue;
    }
    if (line.startsWith('--') || line.startsWith('|')) {
      close();
      continue;
    }

    const keyword = line.match(/^([a-z]+)/)?.[1];
    if (keyword && skipKeywords.has(keyword)) {
      close();
      continue;
    }

    const nameMatch = line.match(/^([A-Za-z_][\w']*|\([^)]*\))/);
    if (!nameMatch) {
      close();
      continue;
    }
    const name = nameMatch[1];
    if (current !== null && current.name === name) {
      current.lastContent = index + 1;
      continue;
    }
    close();
    current = { name, line: index + 1, lastContent: index + 1 };
  }
  close();
  return found;
}

export function importsOf(source) {
  return [...source.matchAll(/^import\s+([\w.]+)/gm)].map((match) => ({
    name: match[1],
    line: source.slice(0, match.index).split('\n').length,
  }));
}

export function moduleNameOf(source) {
  return source.match(/^module\s+([\w.]+)/m)?.[1] ?? '<unknown>';
}

export function rawSentinelsOf(lines) {
  return lines
    .map((line, index) => ({ line, index }))
    .filter(({ line }) => /JsRaw\s+""/.test(line) && !/\bJsRaw\s+""\s*->/.test(line));
}

export function emDashLinesOf(source) {
  const lines = [];
  source.split('\n').forEach((line, index) => {
    if (line.includes('\u2014')) lines.push(index + 1);
  });
  return lines;
}

export function hasForeignImport(source) {
  return /^foreign import\s+(?!data\b)/m.test(source);
}
