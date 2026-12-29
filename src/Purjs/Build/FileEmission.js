import fs from 'node:fs';

export const isMissingFile = (error) => error.code === 'ENOENT';

export const mkdirAndWriteIfChanged = (dir) => (filePath) => (contents) => () => {
  fs.mkdirSync(dir, { recursive: true });
  const next = Buffer.from(contents, 'utf8');
  try {
    const prev = fs.readFileSync(filePath);
    if (prev.equals(next)) return;
  } catch (err) {
    if (err && err.code !== 'ENOENT') throw err;
  }
  fs.writeFileSync(filePath, next);
};

export const writeFileDirect = (dir) => (filePath) => (contents) => () => {
  fs.mkdirSync(dir, { recursive: true });
  fs.writeFileSync(filePath, contents, 'utf8');
};

export const writeModuleFilesDirect =
  (dir) => (indexCode) => (hasForeign) => (foreignCode) => (hasMap) => (mapCode) => () => {
    fs.mkdirSync(dir, { recursive: true });
    if (hasForeign) fs.writeFileSync(`${dir}/foreign.js`, foreignCode, 'utf8');
    fs.writeFileSync(`${dir}/index.js`, indexCode, 'utf8');
    if (hasMap) fs.writeFileSync(`${dir}/index.js.map`, mapCode, 'utf8');
  };

export const removeFileIfExists = (filePath) => () => {
  try {
    fs.unlinkSync(filePath);
  } catch (err) {
    if (err && err.code !== 'ENOENT') throw err;
  }
};

export const pruneStaleModuleDir = (dir) => () => {
  if (!fs.existsSync(dir)) return;
  for (const f of ['index.js', 'index.js.map', 'foreign.js', 'main.mjs', 'main.bundle.mjs']) {
    try {
      fs.unlinkSync(`${dir}/${f}`);
    } catch (err) {
      if (err && err.code !== 'ENOENT' && err.code !== 'ENOTDIR') throw err;
    }
  }
  try {
    fs.rmdirSync(dir);
  } catch (err) {
    if (
      err &&
      err.code !== 'ENOENT' &&
      err.code !== 'ENOTEMPTY' &&
      err.code !== 'EEXIST' &&
      err.code !== 'ENOTDIR'
    ) {
      throw err;
    }
  }
};
