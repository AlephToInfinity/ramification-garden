const L=require('../letters.js'),T=require('./points.json');let n=0,bad=0;const B=o=>({x:BigInt(o.x),y:BigInt(o.y),den:BigInt(o.den)});
const eq=(p,o)=>p.x*BigInt(o.den)===BigInt(o.x)*p.den&&p.y*BigInt(o.den)===BigInt(o.y)*p.den;
for(const t of T.words){n+=2;if(!eq(L.place(t.word,t.mode),t))bad++;const w=L.wayBack(B(t),t.mode);if(w.kind!=='word'||w.word!==t.word)bad++}
for(const t of T.refusals){n++;const w=L.wayBack(B(t),t.mode);if(w.kind!==t.expect||(t.word&&w.word!==t.word)){bad++;console.log(t,w)}}
console.log('test points',n,'wrong',bad);
let all=0,wrong=0;const go=(w,d)=>{for(const m of['fold','open']){all++;const r=L.wayBack(L.place(w,m),m);if(r.word!==w||(w&&(r.kind==='word')!==L.allowed(w)))wrong++}if(d)for(const c of'אבגד')go(w+c,d-1)};go('',8);console.log('every word to depth 8, both modes:',all,'wrong',wrong);
// ordinary decimal numbers: how deep do they last?
const toFrac=v=>{let den=1n;let k=0;while(!Number.isInteger(v)&&k<1100){v*=2;den*=2n;k++}return[BigInt(v),den]};
for(const m of['fold','open']){let first=null,seen=0;for(let d=1;d<=70;d++){let ok=0;for(let i=0;i<200;i++){let w='',l='ד';while(w.length<d){const c='אבגד'[Math.floor(Math.random()*4)];if(c!==l){w+=c;l=c}}
 let x=0,y=0,r=1,s=[1,1];const DD={'א':[0,1],'ב':[-1,0],'ג':[0,-1],'ד':[1,0]};for(const c of w){const[u,v]=DD[c],k=m==='open'?1.5:.5;x+=k*r*s[0]*u;y+=k*r*s[1]*v;r/=2;s=m==='open'?[-s[0],-s[1]]:u?[s[0],-s[1]]:[-s[0],s[1]]}
 const[a,da]=toFrac(x),[b,db]=toFrac(y),q=da>db?da:db;const z=L.wayBack({x:a*(q/da),y:b*(q/db),den:q},m);if(z.word===w)ok++}
 if(ok<200&&first===null){first=d;seen=ok}}console.log('ordinary numbers,',m,': first failure at depth',first,'('+seen+' of 200 right)')}
// Grow a tree: a tree's code must always give the same tree back.
const G=require('../tree.js'),same=(a,b)=>a.size===b.size&&[...a].every(x=>b.has(x));let trees=0,off=0;const codes=new Map();
for(let i=0;i<3000;i++){const o=new Set(['']);let q=G.doors('');while(q.length){const w=q.shift();if(w.length<G.DEPTH&&Math.random()<(i%10)/9){o.add(w);q.push(...G.doors(w))}}const c=G.encodeTree(o),b=G.decodeTree(c);trees++;if(!b||!same(o,b))off++;const id=[...o].sort().join();if(codes.has(c)&&codes.get(c)!==id)off++;codes.set(c,id)}
const full=new Set();(function f(w){if(w.length>=G.DEPTH)return;full.add(w);G.doors(w).forEach(f)})('');const tips=[...full].flatMap(G.doors).filter(w=>!full.has(w));
console.log('random trees',trees,'different',codes.size,'wrong',off,'| full tree: leaves',tips.length,'code length',G.encodeTree(full).length,'| junk refused',G.decodeTree('!!')===null&&G.decodeTree(G.encodeTree(full)+'B')===null);
const K=G.decodeTree('6Q2CfiI2hkHHw'),mir=w=>[...w].map(c=>({'א':'ג','ג':'א'})[c]||c).join(''),leaves=[...K].flatMap(G.doors).filter(w=>!K.has(w));
console.log("the Keeper's Tree: leaves",leaves.length,'flowers',leaves.filter(w=>w.length===6).length,'mirror',same(K,new Set([...K].map(mir))));
// Where endless roads meet: walk 60 letters of each road and see that they close in on one place. Then read every road to depth 8 from the front.
const far=(w,rep,m,x,y,q)=>{while(w.length<60)w+=rep;const p=L.place(w,m),a=n=>n<0n?-n:n;return L.allowed(w)&&a(p.x*q-x*p.den)+a(p.y*q-y*p.den)<=q*L.kappa(m)};
console.log('roads that meet:',[['א','דאבג','fold',-1n,1n,3n],['ב','גבאד','fold',-1n,1n,3n],['אדג','דב','open',-9n,9n,8n],['אדב','אג','open',-9n,9n,8n],['בגד','גא','open',-9n,9n,8n],['בגא','בד','open',-9n,9n,8n]].map(r=>far(...r)).join(' '));
let fn=0,fb=0;const front=(p,m)=>{let x=p.x,y=p.y,d=p.den*L.kappa(m),w='';const a=n=>n<0n?-n:n;while(x||y){const c=a(y)>a(x)?(y>0n?'א':'ג'):(x>0n?'ד':'ב'),[u,v]=L.D[c],s=L.turn(m,u,[1n,1n]);x=(2n*x-u*d)*s[0];y=(2n*y-v*d)*s[1];w+=c;if(w.length>99)break}return w};
(function f(w){for(const m of['fold','open']){fn++;if(front(L.place(w,m),m)!==w)fb++}if(w.length<8)G.doors(w).forEach(f)})('');console.log('read from the first door:',fn,'wrong',fb);
