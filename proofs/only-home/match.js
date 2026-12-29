const L=require('../../letters.js'),v={'א':[0n,1n],'ב':[-1n,0n],'ג':[0n,-1n],'ד':[1n,0n]};let n=0,bad=0;
(function go(w){if(w)for(const m of['open','fold']){let x=0n,y=0n,a=1n,b=1n;for(const c of w){const[u,t]=v[c];x=2n*x+a*u;y=2n*y+b*t;if(m==='open'){a=-a;b=-b}else if(u){b=-b}else a=-a}
const p=L.place(w,m),k=m==='open'?3n:1n,d=1n<<BigInt(w.length);n++;if(p.x*d!==k*x*p.den||p.y*d!==k*y*p.den)bad++}if(w.length<8)for(const c of'אבגד')if(c!==w.at(-1))go(w+c)})('');console.log('places compared',n,'different',bad);
