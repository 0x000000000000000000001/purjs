import * as $runtime from "../runtime.js";
import * as $foreign from "./foreign.js";

const Red = 0 /* Red */;
const Green = 1 /* Green */;
const Blue = 2 /* Blue */;
const Leaf = (value0) => ({ tag: 0 /* Leaf */, _1: value0 });
const Node = (value0) => (value1) => ({ tag: 1 /* Node */, _1: value0, _2: value1 });
const Pair = (value0) => (value1) => ({ _1: value0, _2: value1 });
const colorName = (c) => {
  if (c === 0 /* Red */) {
    return "red";
  }
  if (c === 1 /* Green */) {
    return "green";
  }
  if (c === 2 /* Blue */) {
    return "blue";
  }
  $runtime.fail();
};
const firstLeaf = (firstLeaf$a0$copy) => {
  let firstLeaf$a0 = firstLeaf$a0$copy;
  while (true) {
    const t = firstLeaf$a0;
    if (t.tag === 0 /* Leaf */) {
      return t._1;
    }
    if (t.tag === 1 /* Node */) {
      firstLeaf$a0 = t._1;
      continue;
    }
    $runtime.fail();
  }
};
const fstPair = (_arg0) => _arg0._1;
const main = /*#__PURE__*/ $foreign.log((() => {
  const $0 = firstLeaf({ tag: 0 /* Leaf */, _1: Green });
  if ($0 === 0 /* Red */) {
    return "red";
  }
  if ($0 === 1 /* Green */) {
    return "green";
  }
  if ($0 === 2 /* Blue */) {
    return "blue";
  }
  $runtime.fail();
})());

export { Red, Green, Blue, Leaf, Node, Pair, colorName, firstLeaf, fstPair, main };
export { log } from "./foreign.js";
