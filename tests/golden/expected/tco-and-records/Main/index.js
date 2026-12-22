import * as $foreign from "./foreign.js";

const sumRec$u = (sumRec$a0$copy, sumRec$a1$copy) => {
  let sumRec$a0 = sumRec$a0$copy, sumRec$a1$f0 = sumRec$a1$copy.steps, sumRec$a1$f1 = sumRec$a1$copy.sum;
  while (true) {
    const n = sumRec$a0;
    if ($foreign.eq(n)(0)) {
      return { steps: sumRec$a1$f0, sum: sumRec$a1$f1 };
    }
    sumRec$a0 = $foreign.sub(n)(1);
    sumRec$a1$f0 = $foreign.add(sumRec$a1$f0)(1);
    sumRec$a1$f1 = $foreign.add(sumRec$a1$f1)(n);
  }
};
const sumRec = ($a0) => ($a1) => sumRec$u($a0, $a1);
const main = /*#__PURE__*/ $foreign.log($foreign.showInt(sumRec$u(10, { sum: 0, steps: 0 }).sum));

export { sumRec, main, sumRec$u };
export { add, eq, log, showInt, sub } from "./foreign.js";
