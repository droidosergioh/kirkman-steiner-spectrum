/* This test executes the service functions against real and corrupted CSVs. */
const test=require('node:assert/strict');
const lib=require('./bank.json');
const obj=createKirkman(lib);
(async()=>{
  const results=[], handle=createService(r=>{if(r.type!=='progress')results.push(r);});
  await handle({kind:'init',source:JSON.stringify(lib)});
  test.equal(results.pop().type,'ready');
  let np=0,bad=0;
  for (const [v,u] of [[3,1],[9,3],[15,7],[27,7],[39,7],[501,249],[681,93],[1077,537]]) {
    await handle({kind:'create',v,u});
    const message=results.pop();
    test.equal(message.type,'schedule');
    np+=message.info.pairs;
    const P=obj.construct(v,u).P;
    for (let i=0;i<Math.min(18,v);++i) {
      const b=(i+1)%v;
      await handle({kind:'pair',a:i,b});
      const {r,index}=results.pop().view;
      const T=P[r].slice(3*index,3*index+3);
      test(T.includes(i) && T.includes(b));
    }
    await handle({kind:'csv'});
    const {blob}=results.pop();
    await handle({kind:'import',v,u,file:blob});
    const result=results.pop();
    test.equal(result.type,'schedule');
    test.equal(result.external,true);
    test.deepEqual(result.info,message.info);
    const lines=(await blob.text()).trim().split('\n');
    if(v===27){
      const rows=lines.slice(1).reverse();
      await handle({kind:'import',v,u,file:new Blob(['\uFEFF',lines[0],'\r\n',rows.join('\r\n')])});
      test.deepEqual(results.pop().info,message.info);
      const swap=lines.map((s,i)=>i?s.split(',').map((x,j)=>j?(x==='0'?'7':x==='7'?'0':x):x).join(','):s);
      const wrongheader=lines.slice(); wrongheader[0]='q,x,y,z';
      const repeated=lines.slice(); repeated[1]=repeated[2];
      const permute=lines.slice(); permute[1]=permute[1].split(',').map((v,j)=>j===1?String((+v+5)%27):v).join(',');
      for (const file of [[],['foo'],lines.slice(1),lines.slice(0,-1),lines.concat(lines[1]),swap,
                         wrongheader,repeated,permute,
                         ...['0,-1,1,2','0,0,1.1,2','2e1,1,2,3','0,0,65536,1','0,12,22,12',
                             '13,1,2,3','0,0,1,27','0,1,2,3,4','0,=x,2,3','9'.repeat(101)]
                            .map(x=>[lines[0],x,...lines.slice(2)])]){
        await handle({kind:'import',v,u,file:new Blob([file.join('\n')])});
        const error=results.pop();
        test.equal(error.type,'error');
        if(file===swap) test.match(error.label,/two marks/);
        ++bad;
      }
    }
  }
  console.log('PASS 8 external round trips,',np,'pairs, reversed rows with BOM,',bad,'corrupted files rejected.');
})().catch(err=>{console.error(err);process.exitCode=1;});
