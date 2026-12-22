export const log = (s) => () => {
  console.log(s);
};
export const add = (a) => (b) => (a + b) | 0;
export const sub = (a) => (b) => (a - b) | 0;
export const eqInt = (a) => (b) => a === b;
export const showInt = (n) => String(n);
export const appendStr = (a) => (b) => a + b;
export const bindEff = (eff) => (k) => () => k(eff())();
