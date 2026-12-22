export const add = (a) => (b) => (a + b) | 0;

export const showInt = (n) => String(n);

export const mountCounter = (initial) => (step) => (fmt) => (incAction) => (decAction) => () => {
  let state = initial;
  const label = typeof document !== 'undefined' ? document.getElementById('count') : null;
  const render = () => {
    if (label) label.textContent = fmt(state);
  };
  render();
  if (typeof document !== 'undefined') {
    document.getElementById('inc')?.addEventListener('click', () => {
      state = step(state)(incAction);
      render();
    });
    document.getElementById('dec')?.addEventListener('click', () => {
      state = step(state)(decAction);
      render();
    });
  }
};
