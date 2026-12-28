/* Construct the schedules in increasing u,v order. Send the unsorted
   raw uint16 labels and nothing else to the checker on stdout. */
'use strict';
const check=require('node:assert/strict');
const {once}=require('node:events');
const {endianness}=require('node:os');
const {createKirkman}=require('../tool/engine.js');
const obj=createKirkman(require('../bank.json'));
const lo=Number(process.argv[2]||1), hi=Number(process.argv[3]||154);
check(endianness()==='LE' && Number.isInteger(lo) && Number.isInteger(hi)
      && lo>=1 && lo<=hi && hi<=154 && process.argv.length<=4);
async function run(){
  for (let k=lo; k<=hi; ++k) {
    for (let d=0; d<2; ++d) {
      const u=6*k+1+2*d;
      for (let m=2*k+d; m<=6*k+62; ++m) {
        const v=6*m+3, R=(v-1)/2;
        const {P}=obj.construct(v,u);
        check.equal(P.length,R);
        const t=new Uint16Array(v*R);
        for(let r=0; r<R; ++r){
          check(P[r] instanceof Uint16Array && P[r].length===v);
          t.set(P[r],v*r);
        }
        if(!process.stdout.write(Buffer.from(t.buffer))) await once(process.stdout,'drain');
      }
    }
  }
}
run().catch(e=>{console.error(e);process.exitCode=1;});
