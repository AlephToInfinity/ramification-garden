"""Reference recurrence (NMA52 definitions), copied from nma52_checks.py so it can be imported."""
import itertools, random
D={'A':(0,1),'B':(-1,0),'G':(0,-1),'D':(1,0)}; L='ABGD'; INV={v:k for k,v in D.items()}
def run(w,mode,s=(1,1)):
    X=Y=0; es=[]
    for c in w:
        u,v=D[c]; e=(s[0]*u,s[1]*v); es.append(e); X=2*X+e[0]; Y=2*Y+e[1]
        if mode=='open': s=(-s[0],-s[1])
        elif u: s=(s[0],-s[1])
        else: s=(-s[0],s[1])
    return X,Y,es,s
def legal(w): return not w or (w[0]!='D' and all(a!=b for a,b in zip(w,w[1:])))
def words(d,leg=False):
    if not leg: yield from map(''.join,itertools.product(L,repeat=d)); return
    def rec(p,last):
        if len(p)==d: yield p; return
        for c in L:
            if c!=last: yield from rec(p+c,c)
    yield from rec('','D')
def decode(X,Y,d,mode):          # Theorem 3 peel, Theorem 4 frames
    es=[]
    for k in range(d,0,-1):
        if (X+Y)%2==0: return None
        if X%2: o,z=X,Y
        else: o,z=Y,X
        if k==1:
            if abs(o)!=1 or z: return None
            s=o
        else: s=next(s for s in(1,-1) if ((o-s)//2+z//2)%2)
        es.append((s,0) if X%2 else (0,s)); X=(X-es[-1][0])//2; Y=(Y-es[-1][1])//2
    s=(1,1); w=''
    for e in es[::-1]:
        c=INV[(s[0]*e[0],s[1]*e[1])]; w+=c
        s=(-s[0],-s[1]) if mode=='open' else ((s[0],-s[1]) if e[0] else (-s[0],s[1]))
    return w
