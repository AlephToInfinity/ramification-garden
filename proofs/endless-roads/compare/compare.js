// Compare the tables printed by Lean and Rocq with the garden's own letters.js.
const fs=require('fs'),L=require('./letters.js'),he=w=>[...w].map(c=>'אבגד'['ABCD'.indexOf(c)]).join('');
const check=(name,rows)=>{let bad=0;for(const[m,w,x,y]of rows){const p=L.place(he(w),m),k=L.kappa(m);if(p.x/k!==BigInt(x)||p.y/k!==BigInt(y))bad++}console.log(name,'places compared',rows.length,'different',bad);if(bad||!rows.length)process.exit(1)};
check('Lean',fs.readFileSync('lean_table.txt','utf8').trim().split('\n').map(r=>r.split(' ')));
const t=fs.readFileSync('rocq_table.txt','utf8');
check('Rocq',[...t.matchAll(/\((Fold|Open), \[([ABCD; ]+)\], \(?(-?\d+)\)?(?:%Z)?, \(?(-?\d+)\)?(?:%Z)?\)/g)].map(r=>[r[1].toLowerCase(),r[2].replace(/[; ]/g,''),r[3],r[4]]));
