import os,numpy as np,math,itertools,subprocess,json
def rot(t,a): # rotation by a about unit t
    x,y,z=t;c,s=math.cos(a),math.sin(a);C=np.array([[0,-z,y],[z,0,-x],[-y,x,0]]);return np.eye(3)*c+s*C+(1-c)*np.outer(t,t)
Rz=np.diag([-1.,-1.,1.]);Z=np.array([0,0,1.])
def model(vs,K,th):
    out=[]
    for v in vs:
        t=np.cross(v,Z);Q=rot(t,th);out.append((v+K*Q@v,Q@Rz))
    return out
V4=[np.array(v,float) for v in((0,1,0),(-1,0,0),(0,-1,0),(1,0,0))]
def place(w,M,K):
    p=np.zeros(3);F=np.eye(3);r=1.
    for a in w: s,G=M[a];p=p+r*F@s;F=F@G;r*=K
    return p
def words(n,L,first=None):
    f=[(a,) for a in (range(n) if first is None else first)]
    while f:
        yield from f
        if len(f[0])==L:return
        f=[w+(b,) for w in f for b in range(n) if b!=w[-1]]
if __name__=='__main__':
    # 1 the ends are the garden's own open and folded places
    W=[w for w in words(4,6)]
    js="const L=require('%s');const W=%s;console.log(JSON.stringify(W.map(w=>{const s=w.map(i=>'אבגד'[i]).join('');return ['open','fold'].map(m=>{const p=L.place(s,m);return [Number(p.x)/Number(p.den),Number(p.y)/Number(p.den)]})})))"%(os.path.abspath(os.environ.get('LETTERS',os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../../letters.js'))),json.dumps(W))
    open('/tmp/j.js','w').write(js);R=json.loads(subprocess.run(['node','/tmp/j.js'],capture_output=True,text=True).stdout)
    for i,th in((0,0.),(1,math.pi)):
        M=model(V4,.5,th);print(['open','folded'][i],'largest difference',max(np.abs(place(w,M,.5)-np.array(r[i]+[0])).max() for w,r in zip(W,R)),len(W))
    # 2 nearest end of an endless road to HOME, by branch and bound
    def nearest(vs,K,th,L=40,width=4000,rep=True):
        M=model(vs,K,th);n=len(vs);B=(1+K)/(1-K)
        P=np.zeros((1,3));F=np.eye(3)[None];last=np.array([-1]);r=1.;best=9
        S=np.array([m[0] for m in M]);G=np.array([m[1] for m in M]);fin=9
        for d in range(L):
            Pn=(P[:,None]+r*np.einsum('kij,aj->kai',F,S)).reshape(-1,3);Fn=np.einsum('kij,ajl->kail',F,G).reshape(-1,3,3);ln=np.tile(np.arange(n),len(P));ok=ln!=np.repeat(last,n)
            P,F,last=Pn[ok],Fn[ok],ln[ok];r*=K;D=np.linalg.norm(P,axis=1);fin=min(fin,D.min());ub=D.min()+r*B;keep=D-r*B<=min(ub,9)+1e-12
            if keep.sum()>width: o=np.argsort(D)[:width];k=np.zeros(len(D),bool);k[o]=1;keep=k;cut=True
            P,F,last=P[keep],F[keep],last[keep]
        return D.min(),fin
    print('four letters, K=1/2: angle, nearest road-end, nearest finite centre (search, keeps the best 4000 at each depth)')
    for g in range(0,181,15): print(g,*[round(x,5) for x in nearest(V4,.5,math.radians(g))])
