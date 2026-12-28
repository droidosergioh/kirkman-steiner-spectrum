/* This test concatenates the current source with the test before executing it. */
const data = require('./bank.json');
let triples = 0, pairs = 0, reps = 0, count = 0;
for (const [k,r] of Object.entries(data.lib)) {
  const decoded = decodeRecord(r);
  const c = inspect(decoded.P, r[1], r[2], r[0]);
  triples += c.triples;
  pairs += c.pairs;
  if (r[0]==='d') reps += decoded.reps;
  ++count;
}
console.log({count,triples,pairs,reps});
Demand(count === 705 && triples === 4229327 && pairs === 12687981 && reps === 1030694,'totals');

