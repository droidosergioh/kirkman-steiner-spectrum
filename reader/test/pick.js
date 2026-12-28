/* Rebuild selected resolutions and compare every incidence with the recorded totals.
 * Run node test/pick.js for the 563 direct cases, one per other rule, and both
 * ends of the largest marked orders. Or give a single v u pair, e.g. 681 93.
 * Argument --windows takes one sample from each of the 308 checked windows. */
'use strict';
const fs = require('node:fs');
const path = require('node:path');
const os = require('node:os');
const {createHash} = require('node:crypto');
const check = require('node:assert/strict');
const {inspect, createKirkman} = require('../tool/engine.js');
const obj = createKirkman(require('../bank.json'));
const file = process.env.LEDGER || path.join(__dirname,'..','results','orders.csv');
const [title,...rows] = fs.readFileSync(file,'ascii').trim().split(/\r?\n/);
check.equal(title,'v,u,rule,rounds,triples,pairs,inner_pairs,subproblems,sha256');
check.equal(rows.length,114730);
check.equal(os.endianness(),'LE');
const args = process.argv.slice(2);
const sample = args.length===1 && args[0]==='--windows';
const one = args.length===2 && args.every(x=>/^[1-9]\d*$/.test(x));
if (args.length && !sample && !one) throw Error('Use node test/pick.js [v u | --windows]');
const rules = new Set();
let count=0,pairs=0,triples=0,direct=0;
for (const row of rows) {
  const [v,u,rule,nr,nt,np,ni,ns,digest] = row.split(',').map(
    (x,i)=>i===2 || i===8 ? x : Number(x));
  const tag=rule.split(' ')[0], k=Math.floor(u/6), d=Number(u%6===3);
  const mid=6*(4*k+31+d)+3;
  if (one) {
    if (v!==Number(args[0]) || u!==Number(args[1])) continue;
  } else if (sample) {
    if (v!==mid) continue;
  } else {
    if (tag!=='direct' && rules.has(tag) &&
        !(k===154 && (v===5919 || v===6*(2*k+d)+3))) continue;
  }
  const {P,trace}=obj.construct(v,u);
  const info=inspect(P,[v],[u]);
  check.equal(info.rounds,nr);
  check.equal(info.triples,nt);
  check.equal(info.pairs,np);
  check.equal(info.inner,ni);
  check.equal(info.pairs,v*(v-1)/2);
  check.equal(info.inner,u*(u-1)/2);
  check.equal(trace[0].rule.join(' '),rule);
  check.equal(trace.length,ns);
  const h=createHash('sha256');
  for (const data of P) h.update(data);
  check.equal(h.digest('hex'),digest,'Schedule differs for v='+v+' u='+u);
  ++count; pairs+=np; triples+=nt; rules.add(tag);
  if (one) console.log({v,u,rule,rounds:nr,triples:nt,pairs:np,innerPairs:ni,digest});
  if (tag==='direct') ++direct;
}
if (one) check.equal(count,1,'This order pair has no row in the finite region.');
else if (sample) check.equal(count,308);
else {
  check.equal(rules.size,18);
  check.equal(direct,563);
  check.equal(count,584);
}
console.log('PASS',count,'schedules,',pairs,'pairs,',triples,'triples,',rules.size,'rules.');

