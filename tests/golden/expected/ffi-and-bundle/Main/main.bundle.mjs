const $m$Main = (() => {
  const $foreign = (() => {
    const greet = (name) => "Hello, " + name;
    const log = (s) => () => { console.log(s); };

    return { greet: greet, log: log };
  })();
  const main = /*#__PURE__*/ $foreign.log($foreign.greet("purjs"));
  return { main: main, greet: $foreign.greet, log: $foreign.log };
})();

$m$Main.main();
