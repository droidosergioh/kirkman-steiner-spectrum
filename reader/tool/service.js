/* Minimal numeric CSV dialect. The importer can process rows out of order.
   The importer checks bounds before storing numbers in compact arrays. */
'use strict';
async function readSchedule(file,v,progress) {
  const maxRows = v*(v-1)/6;
  if (!file || file.size === 0) throw Error('Choose a nonempty CSV file.');
  if (file.size > 4096+50*maxRows) throw Error('File exceeds the size limit for these orders.');
  const P = blank(halves(v),v), cursors = new Uint16Array(P.length);
  let num = 0, header = false, carry = '', blocks = 0;
  const row = /^[ \t]*(\d{1,8})[ \t]*,[ \t]*(\d{1,8})[ \t]*,[ \t]*(\d{1,8})[ \t]*,[ \t]*(\d{1,8})[ \t]*\r?$/;
  function consume(s) {
    ++num;
    if (s.length > 100) throw Error('Line '+num+' exceeds the maximum length.');
    if (!s.trim()) return;
    if (!header) {
      if (s.trim() !== 'round,x,y,z') throw Error('The first line must be round,x,y,z.');
      header=true; return;
    }
    const match = row.exec(s);
    if (!match) throw Error('Expected four nonnegative integers on line '+num+'.');
    const r=+match[1], a=+match[2], b=+match[3], c=+match[4];
    if (r >= P.length) throw Error('Round '+r+' is out of range on line '+num+'.');
    if (Math.max(a,b,c) >= v) throw Error('A point is out of range on line '+num+'.');
    const at = cursors[r];
    if (at >= v) throw Error('Too many triples in round '+r+'.');
    P[r][at]=a; P[r][at+1]=b; P[r][at+2]=c;
    cursors[r]+=3;
    ++blocks;
  }
  function handle(text) {
    const s = carry+text;
    let pos = 0, stop;
    while ((stop=s.indexOf('\n',pos)) >= 0) {
      consume(s.slice(pos,stop)); pos=stop+1;
    }
    carry=s.slice(pos);
    if (carry.length>100) throw Error('Line '+(num+1)+' exceeds the maximum length.');
  }
  const dec = new TextDecoder('utf-8',{fatal:true}), chunk=1<<20;
  for (let k=0; k<file.size; k+=chunk) {
    const bytes=await file.slice(k,k+chunk).arrayBuffer();
    handle(dec.decode(bytes,{stream:true}));
    progress('Reading CSV',Math.min(k+chunk,file.size),file.size);
  }
  handle(dec.decode());
  if (carry) consume(carry);
  if (!header) throw Error('Missing header.');
  if (blocks!==maxRows) throw Error('Expected '+maxRows+' triples. Read '+blocks+'.');
  if (cursors.some(x=>x!==v)) throw Error('A round has the wrong number of triples.');
  return P;
}
function makeCsv(P,progress) {
  const parts=['round,x,y,z\n'];
  let text='';
  for (let i=0;i<P.length;++i) {
    const row = P[i], pre = i+',';
    for (let j=0;j<row.length;j+=3)
      text+=pre+row[j]+','+row[j+1]+','+row[j+2]+'\n';
    if (text.length>262144) {
      parts.push(new Blob([text])); text='';
      if (i%2===0) progress('Writing CSV',i+1,P.length);
    }
  }
  if (text) parts.push(text);
  return new Blob(parts,{type:'text/csv;charset=utf-8'});
}
function findPair(P,a,b) {
  for (let j=0; j<P.length; ++j) {
    const row=P[j], pos=row.indexOf(a);
    const i=pos-pos%3;
    if (pos>=0 && (b===row[i] || b===row[i+1] || b===row[i+2])) return [j,i/3];
  }
  throw Error('Pair absent from the schedule.');
}

/* Worker protocol. The construction and the direct check are separate calls. */
function createService(send) {
  let data, engine, active;
  function progress(label,current=0,total=0) {send({type:'progress',label,current,total});}
  function showRound(r,index=-1,pair=null) {
    const P=active.P;
    Demand(Number.isInteger(r) && r>=0 && r<P.length, 'Incorrect round index.');
    return {r,index,pair,labels:Array.from(P[r])};
  }
  function focus(a,b) {
    const {info,P} = active;
    Demand(Number.isInteger(a) && Number.isInteger(b) && a>=0 && b>=0 && a<info.v &&
         b<info.v && a!==b,'Choose two different point labels in range.');
    const [r,index]=findPair(P,a,b);
    return showRound(r,index,[a,b]);
  }
  return async function handle(msg) {
    try {
      const {kind,v,u} = msg;
      if (kind==='init') {
        data=JSON.parse(msg.source);
        engine=createKirkman(data);
        send({type:'ready'}); return;
      }
      if (!engine) throw Error('The data have not loaded.');
      if (kind==='create' || kind==='import') {
        active=null;
        Demand(Number.isInteger(v) && 3<=v && v<=6003 && v%6===3
          && Number.isInteger(u) && u>=1 && u<v, 'Orders are out of range.');
        let P,trace;
        if (kind==='import') {
          progress('Reading your CSV');
          P=await readSchedule(msg.file,v,progress);
          trace=[];
        } else {
          progress('Constructing a resolution');
          ({P,trace}=engine.construct(v,u));
        }
        progress('Checking partitions, pairs and marks');
        const info=inspect(P,[v],[u]);
        active={P,info};
        send({type:'schedule',info,trace,view:focus(0,1),external:kind==='import'}); return;
      }
      if (kind==='audit') {
        progress('Checking finite inputs');
        const report=auditInputs(data,engine,progress);
        send({type:'report',report});return;
      }
      Demand(active,'Build or import a schedule first.');
      if (kind==='pair' || kind==='round') {
        send({type:'view',view:kind==='pair' ? focus(msg.a,msg.b) : showRound(msg.round)});
      } else if (kind==='csv') {
        progress('Preparing a CSV');
        const blob=makeCsv(active.P,progress);
        send({type:'file',blob});
      } else throw Error('Unknown command.');
    } catch (e) {
      send({type:'error',label:e.message || String(e),cmd:msg.kind});
    }
  };
}
