export const eqStr = (a) => (b) => a === b;

export const parseTaskDoneId = (p) => {
  const m = /^\/tasks\/(\d+)\/done$/.exec(p);
  return m ? Number.parseInt(m[1], 10) | 0 : -1;
};

export const parseTaskDeleteId = (p) => {
  const m = /^\/tasks\/(\d+)$/.exec(p);
  return m ? Number.parseInt(m[1], 10) | 0 : -1;
};

export const isPositive = (n) => n > 0;
