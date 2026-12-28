/* Build and inspect every order pair in the finite region. Node 18 or later.
   Single process: node test/full.js
   Three independent processes: node test/full.js 0 3, 1 3, and 2 3.
   Files under test/full contain restartable results, one per window.
   To start a new run use a new OUT directory. */
'use strict';
const fs = require('node:fs'), path = require('node:path');
const crypto = require('node:crypto'), os = require('node:os');
const {inspect, createKirkman} = require('../tool/engine.js');
const data = require('../bank.json');
const obj = createKirkman(data);
const part = Number(process.argv[2] || 0);
const parts = Number(process.argv[3] || 1);
const outDir = process.env.OUT || path.join(__dirname,'full');
if (!Number.isInteger(parts) || !Number.isInteger(part) || part<0 || part>=parts || parts<=0)
  throw Error('Invalid shard specification');
if (os.endianness() !== 'LE') throw Error('The benchmark writes little-endian uint16 labels.');
fs.mkdirSync(outDir,{recursive:true});
const hash = xs => crypto.createHash('sha256').update(xs).digest('hex');
const digest = hash(fs.readFileSync(require.resolve('../tool/engine.js')))+' '+
               hash(fs.readFileSync(require.resolve('../bank.json')));
const header = 'v,u,rule,rounds,triples,pairs,inner_pairs,subproblems,sha256\n';
const start = Date.now();
let count=0, total=0, reused=0;
function log(k,d,m) {
  const secs=(Date.now()-start)/1000, rate=Math.round(total/Math.max(1,secs));
  console.log(new Date().toISOString(),part+'/'+parts,k,d,m,count,total,Math.round(secs),rate,'pairs/s');
}
console.log('Engine, data',digest);
for (let k=154;k>=1;--k) for (let d=1;d>=0;--d) {
  const id = 2*(k-1)+d;
  if (id%parts !== part) continue;
  const file=path.join(outDir,String(id).padStart(3,'0')+'.csv');
  const fingerprint=path.join(outDir,'inputs.sha256');
  if (fs.existsSync(fingerprint)) {
    if (fs.readFileSync(fingerprint,'ascii').trim() !== digest)
      throw Error('Input digest changed. Use a new OUT directory.');
  } else fs.writeFileSync(fingerprint,digest+'\n','ascii');
  if (fs.existsSync(file)) {
    if (fs.readFileSync(file,'ascii').trim().split('\n').length !== 1+4*k+63-d)
      throw Error('Incomplete file '+file);
    ++reused;
    continue;
  }
  const lines=[header];
  for (let m=6*k+62;m>=2*k+d;--m) {
    const v=6*m+3, u=6*k+1+2*d;
    try {
      const {P,trace}=obj.construct(v,u);
      const rc=inspect(P,[v],[u]);
      if (rc.pairs!==v*(v-1)/2 || rc.inner!==u*(u-1)/2 || rc.rounds!==(v-1)/2)
        throw Error('Counts are incorrect.');
      const h=crypto.createHash('sha256');
      for (const row of P) h.update(row);
      lines.push([v,u,trace[0].rule.join(' '),rc.rounds,rc.triples,rc.pairs,rc.inner,
                  trace.length,h.digest('hex')].join(',')+'\n');
      ++count; total+=rc.pairs;
      if (count===10 || count%100===0) log(k,d,m);
    } catch (e) { console.error('Failure at v='+v+' u='+u); throw e; }
  }
  const temp=file+'.'+process.pid+'.tmp';
  fs.writeFileSync(temp,lines.join(''),'ascii');
  fs.renameSync(temp,file);
  log(k,d,2*k+d);
}
console.log('PASS shard',part,parts,'cases',count,'pairs',total,'reused windows',reused);
