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
