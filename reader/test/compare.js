/* Run 'cat tool/engine.js test/compare.js | node' in this project's root. */
const fs = require('node:fs');
const {createHash} = require('node:crypto');
const test = require('node:assert/strict');
const lib = require('./bank.json');
const obj = createKirkman(lib);
const examples = fs.readFileSync('test/extended.csv','utf8').trim().split(/\r?\n/).slice(1);
let count = 0, pairs = 0;
const rules = new Set();
const output = ['v,u,sha256'];
for (const line of examples) {
  const [v,u,nr,triples,np,ni,rule,nsub] = line.split(',').map((x,i) => i===6 ? x : Number(x));
  try {
    const {P,trace} = obj.construct(v,u);
    const info = inspect(P,[v],[u]);
    test.equal(info.rounds,nr);
    test.equal(info.pairs,np);
    test.equal(info.triples,triples);
    test.equal(info.inner,ni);
    test.equal(trace[0].rule.join(' '),rule);
    test.equal(trace.length,nsub);
    rules.add(trace[0].rule[0]);
    const h = createHash('sha256');
    for (const row of P) h.update(row);
    output.push([v,u,h.digest('hex')].join(','));
    ++count; pairs += info.pairs;
    if (count%100===0 || v>5000) console.log(count,v,u);
  } catch(e) { console.error('At '+line); throw e; }
}
test.equal(count,993);
test.equal(pairs,80785842);
console.log('PASS  schedules',count,'pairs',pairs,'rules',rules.size);
console.log(Array.from(rules).sort().join(' '));
const generated = output.join('\n')+'\n';
if (process.env.WRITE_ACTUAL) fs.writeFileSync('test/actual.csv',generated);
else {
  const expected = fs.readFileSync('test/expected.csv','ascii').trim().split(/\r?\n/);
  test.equal(expected.length,output.length);
  for (let i=0;i<output.length;++i) test.equal(output[i],expected[i]);
  console.log('PASS  all labels agree with the Python output');
}
