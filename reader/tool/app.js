/* User interface. Imported numbers are parsed before use and displayed via textContent. */
'use strict';
(() => {
  const $ = id => document.getElementById(id);
  const number = n => n.toLocaleString('en-US');
  const el = (tag,text,klass) => {
    const node = document.createElement(tag);
    if (text !== undefined) node.textContent=text;
    if (klass) node.className=klass;
    return node;
  };
  const max=6003n;
  const bank=$('data').textContent;
  let ready=false, current=null, view=null, page=0, busy='', nextAction='create', send;
  let worker=null, workerURL=null, revision=0, answer;
  let csvURL=null;

  function message(id,text='') {
    $(id).textContent=text; $(id).hidden=!text;
  }
  function test(id,ok) {
    $(id).className=ok===null?'':ok?'yes':'no';
    $(id).setAttribute('aria-label',(ok===null?'Unchecked. ':ok?'Pass. ':'Fail. ')+$(id).textContent);
  }
  function natural(id) {
    const s=$(id).value.trim();
    const ok=/^\d{1,256}$/.test(s) && BigInt(s)>0n;
    $(id).setAttribute('aria-invalid',String(!ok && !!s));
    return ok ? BigInt(s) : null;
  }
  function decide() {
    const v=natural('v'),u=natural('u');
    const order=v===null ? null : v%6n===3n;
    const marks=u===null ? null : u%6n===1n || u%6n===3n;
    const bound=u===null || v===null ? null : v>=2n*u+1n;
    test('testV',order);test('testU',marks);test('testSize',bound);
    const ok=order && marks && bound;
    let text='';
    if (v===null || u===null) text='Enter two positive whole numbers, each with at most 256 digits.';
    else if (!ok) {
      const reasons=[];
      if (!order) reasons.push('The total must leave remainder 3 when divided by 6.');
      if (!marks) reasons.push('The marked count must leave remainder 1 or 3 when divided by 6.');
      if (!bound) reasons.push('This many marks requires at least '+number(2n*u+1n)+' points.');
      text='No such schedule exists. '+reasons.join(' ');
    } else {
      const high=v%12n===3n ? (v-1n)/2n : (v-3n)/2n;
      text='Possible. The maximum at this order is '+number(high)+' marked '+(high===1n?'point.':'points.');
      if (v>max) text+=' The browser limit is 6,003 points. The arithmetic result still applies.';
      else if (v>3000n) text+=' This schedule and its CSV can use substantial memory.';
    }
    $('decision').textContent=text;
    $('decision').classList.toggle('bad',!!v && !!u && !ok);
    answer=ok && v<=max ? {v:Number(v),u:Number(u)} : null;
  }
  function controls() {
    const active=!!busy || !ready;
    for (const id of ['v','u','example','download','audit']) $(id).disabled=active;
    for (const e of document.querySelectorAll('.workspace button,.workspace input')) e.disabled=active;
    $('generate').disabled=active || !answer;
    $('import').disabled=active || !answer;
    if (current && view) {
      $('previous').disabled=active || view.r===0;
      $('next').disabled=active || view.r+1===current.rounds;
      $('back').disabled=active || page===0;
      $('more').disabled=active || (page+1)*12>=current.v/3;
    }
  }
  function reset() {
    current=null; view=null; page=0;
    $('result').hidden=true; $('proof').open=false;
    message('problem');message('roundError');message('pairError');
    if(csvURL) {URL.revokeObjectURL(csvURL);csvURL=null;}
  }
  function change() {
    reset(); decide(); controls();
    const key=$('v').value.trim()+','+$('u').value.trim();
    $('example').value=Array.from($('example').options).some(o=>o.value===key)?key:'';
  }
  function start(kind,params={}) {
    if (busy || !ready) return;
    if ((kind==='create'||kind==='import') && !answer) return;
    if (kind==='create' || kind==='import') reset();
    if (kind==='audit') $('report').hidden=true;
    message('problem');
    busy=kind;
    controls();
    if (kind==='audit') {
      $('auditState').hidden=false;
      $('auditNote').textContent='Checking finite inputs…';
      $('auditProgress').removeAttribute('value');
    } else if (kind!=='pair' && kind!=='round') {
      $('busy').hidden=false;
      $('work').textContent='Starting calculation…'; $('progress').removeAttribute('value');
    }
    send({kind,...(answer||{}),...params});
  }
  function stop() {
    busy=''; $('busy').hidden=true; $('auditState').hidden=true;controls();
  }

  function point(x) {
    const marked=x<current.u;
    const node=el('span',String(x),'point'+(marked?' mark':''));
    node.setAttribute('aria-label',x+(marked?' marked':' unmarked'));
    return node;
  }
  function showPage() {
    const n=current.v/3, a=12*page, b=Math.min(n,a+12);
    const area=$('triples');
    area.replaceChildren();
    area.classList.toggle('long',current.v>1000);
    for(let i=a;i<b;++i) {
      const triple=el('div',undefined,'triple'+(i===view.index?' chosen':''));
      for(let j=0;j<3;++j) triple.append(point(view.labels[3*i+j]));
      area.append(triple);
    }
    $('pages').hidden=n<=12;
    $('pageCount').textContent=number(a+1)+'–'+number(b)+' of '+number(n);
    controls();
  }
  function paint(next) {
    view=next;
    const {index,r,labels,pair}=view;
    $('r').value=String(r);
    $('roundLabel').textContent='Round '+r;
    $('roundNote').textContent=number(current.v/3)+' triples in this round. Round numbers run from 0 to '+(current.rounds-1)+'.';
    page=index<0?0:Math.floor(index/12);
    showPage();
    if (index!==-1) {
      const T=labels.slice(3*index,3*index+3);
      $('a').value=String(pair[0]); $('b').value=String(pair[1]);
      $('meet').textContent='Together once, in round '+r;
      $('three').replaceChildren(...T.map(point));
      const other=T.find(x=>!pair.includes(x));
      const count=T.filter(x=>x<current.u).length;
      $('meaning').textContent=count===3 ?
        'Both selected points are marked. The third point, '+other+', is marked too.' :
        'The third point is '+other+'. '+(count===1?'Exactly one point in this triple is marked.':'This triple has no marked points.');
      $('match').hidden=false;
    } else $('match').hidden=true;
    message('pairError');message('roundError');
  }
  function reviewTrace(trace) {
    const box=$('route');
    box.replaceChildren();
    $('proof').hidden=!trace.length;
    if (!trace.length) return;
    const list=el('ol');
    for (const step of trace) {
      const li=el('li'), [tag,a]=step.rule;
      let description;
      if (tag==='max') description='Maximum subsystem construction.';
      else if (tag==='fano') description='Seven-point construction using a Fano plane.';
      else if (tag==='direct') description='Direct schedule from the finite certificates.';
      else if (tag==='tiny') description=step.u===1?'Choose one point.':'Choose an existing triple.';
      else if (tag==='trip') description='Combine three resolutions of order '+(6*a+3)+'.';
      else {
        const label=tag==='end'?'Large ambient order':tag==='mark'?'Marked cells':
          tag==='tail'?'Tail construction':tag==='inter'?'Two variable columns':
          tag==='six'?'Six-column rule':tag.startsWith('tri')?'Three active columns':'Four active columns';
        description=label+' on a grid of order '+step.q+'. The private groups contain '+
          step.W.map(w=>6*w).join(', ')+' points and the shared set has '+step.c+'.';
        if (step.scale===3) description+=' The row designs are tripled.';
      }
      li.append(el('strong',step.v+' points, '+step.u+' marked. '),document.createTextNode(description));
      list.append(li);
    }
    box.append(el('p','The list shows each distinct recursive request once. Local frame and partial fillings are recorded in the proof archive.'),list);
  }
  function showSchedule(m) {
    current=m.info;
    const {v,u,rounds,triples,pairs,inside}=current;
    $('scope').textContent=(m.external?'Imported CSV':'Constructed here')+' · '+v+' points · '+u+' marked';
    $('roundCount').textContent=number(rounds);
    $('blockCount').textContent=number(triples);
    $('pairCount').textContent=number(pairs);
    $('insideCount').textContent=number(inside);
    $('markNote').textContent='Use labels 0 to '+(v-1)+'. '+(u===1?'Only 0 is marked.':'Labels 0 to '+(u-1)+' are marked.');
    reviewTrace(m.trace); paint(m.view);
    $('result').hidden=false;
  }
  function summary(r) {
    const box=$('report');
    box.replaceChildren(
      el('strong','Passed all '+number(r.lists)+' input checks and '+number(r.choices)+' allocation checks.'),
      el('p',number(r.direct)+' direct schedules, '+r.bases+' further schedules, '+r.frames+' frames and '+r.holes+
         ' partial fillings contain '+number(r.tri)+' triples covering '+number(r.pairs)+' required pairs.'),
      el('p','All '+r.projections+' projections of the '+r.grids+' small grids passed. The '+r.windows+
         ' finite ranges are covered. All '+r.profiles+' distinct row shapes requested in these tests have matching input designs.')
    );
    box.hidden=false;
  }

  function receive(m) {
    if (m.type==='progress') {
      const audit=busy==='audit', bar=$(audit?'auditProgress':'progress');
      const count=m.total ? ' · '+Math.floor(m.current*100/m.total)+'%' : '…';
      $(audit?'auditNote':'work').textContent=m.label+count;
      if (m.total) {bar.max=m.total;bar.value=m.current;} else bar.removeAttribute('value');
      return;
    }
    if (m.type==='ready') {
      ready=true; stop();
      if (nextAction) {const action=nextAction;nextAction='';start(action);}
      return;
    }
    if (m.type==='error') {
      if (m.cmd==='pair') message('pairError',m.label);
      else if(m.cmd==='round') message('roundError',m.label);
      else if(m.cmd==='audit') {
        $('report').replaceChildren(el('strong','Verification failed. '+m.label));
        $('report').hidden=false;
      } else message('problem',m.label);
    } else if (m.type==='schedule') showSchedule(m);
    else if (m.type==='view') paint(m.view);
    else if (m.type==='report') summary(m.report);
    else if (m.type==='file') {
      if(csvURL) URL.revokeObjectURL(csvURL);
      csvURL=URL.createObjectURL(m.blob);
      const link=el('a');
      link.href=csvURL;link.download='KTS-'+current.v+'-'+current.u+'.csv';
      document.body.append(link);link.click();link.remove();
    }
    stop();
  }

  /* All code and data live in this file. A local worker keeps large checks
     responsive. Fall back to the same functions on the page when necessary. */
  function boot(local=false) {
    const id=++revision;
    if(worker) worker.terminate();
    if(workerURL) URL.revokeObjectURL(workerURL);
    worker=null;workerURL=null; ready=false;
    const dispatch=m=>{if(id===revision)receive(m);};
    if (!local && typeof Worker==='function') {
      try {
        const code = [$('engine').textContent, '\n', $('service').textContent,
          '\nconst handle=createService(m=>self.postMessage(m));self.onmessage=e=>handle(e.data);'];
        workerURL=URL.createObjectURL(new Blob(code,{type:'text/javascript'}));
        worker=new Worker(workerURL);
        worker.onmessage=e=>dispatch(e.data);
        worker.onerror=e=>{
          e.preventDefault();
          if (id!==revision) return;
          if (!ready) {boot(true);return;}
          stop();reset();message('problem','The calculation stopped. Try smaller orders.');boot(true);
        };
        send=m=>worker.postMessage(m);
      } catch(e) {boot(true);return;}
    } else {
      const handle=createService(dispatch);
      send=m=>setTimeout(()=>handle(m),0);
    }
    controls();send({kind:'init',source:bank});
  }
  function cancel() {
    stop();reset();message('problem','Calculation cancelled. You can start a new check.');
    nextAction='';boot();
  }
  $('orders').addEventListener('submit',e=>{e.preventDefault();decide();start('create');});
  for (const id of ['v','u']) $(id).addEventListener('input',change);
  $('example').addEventListener('change',()=>{
    const choice=$('example').value;
    if (!choice) {$('v').focus();return;}
    const [v,u]=choice.split(',');
    $('v').value=v; $('u').value=u; change();
    if(answer) start('create');
  });
  $('import').addEventListener('click',()=>{$('upload').value='';$('upload').click();});
  $('upload').addEventListener('change',()=>{
    const file=$('upload').files[0];
    if (file) start('import',{file});
  });
  const pointNo = id => /^\d{1,8}$/.test($(id).value.trim()) ? Number($(id).value) : NaN;
  $('find').addEventListener('submit',e=>{
    e.preventDefault();
    const a=pointNo('a'),b=pointNo('b');
    if (!current) return;
    if (!(a>=0 && a<current.v && b>=0 && b<current.v && a!==b)) {
      message('pairError','Choose two different labels from 0 to '+(current.v-1)+'.');
      return;
    }
    start('pair',{a,b});
  });
  for (const id of ['a','b']) $(id).addEventListener('input',()=>{
    if(view) {
      $('match').hidden=true;
      for (const n of document.querySelectorAll('.triple.chosen')) n.classList.remove('chosen');
      view.index=-1;
    }
    message('pairError');
  });
  function go(r) {
    if(!current) return;
    if (!(r>=0 && r<current.rounds)) {
      message('roundError','Enter a round from 0 to '+(current.rounds-1)+'.');return;
    }
    start('round',{round:r});
  }
  $('roundForm').addEventListener('submit',e=>{e.preventDefault();go(pointNo('r'));});
  $('previous').onclick=()=>go(view.r-1);
  $('next').onclick=()=>go(view.r+1);
  $('back').onclick=()=>{--page;showPage();};
  $('more').onclick=()=>{++page;showPage();};
  $('download').onclick=()=>start('csv');
  $('audit').onclick=()=>start('audit');
  $('cancel').onclick=cancel;
  $('stopAudit').onclick=cancel;
  change();boot();
})();
