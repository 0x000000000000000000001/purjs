export const defaultConfig = { name: 'purjs', version: 1 };

export const addInts = (a) => (b) => (a + b) | 0;

export const formatConfig = (label) => (cfg) => `${label}: ${cfg.name} (v${cfg.version})`;

export const formatSum = (n) => `sum: ${n}`;

export const log = (s) => () => {
  console.log(s);
};

export const bindEff = (eff) => (k) => () => k(eff())();
