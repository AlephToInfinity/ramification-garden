"""The corner cube breathes: coordinate k of a road's end is (1-c) * sum c^(i-1) l_i, c = -K e^(i theta)."""
import numpy as np, itertools, cmath, math
from fractions import Fraction as Fr
def legal_words(D,L):
    doors=list(itertools.product((1,-1),repeat=D)); f=[(d,) for d in doors]
    for _ in range(L-1): f=[w+(d,) for w in f for d in doors if d!=w[-1]]
    return f
# 1. rooms at the two ends, exact, from below by search with tail bound, D = 1,2,3
def room(D,c,L,cut):
    # smallest max|x_k| over all legal endless roads, between two bounds. Branches surely above `cut` are dropped.
    a=abs(1-c);doors=list(itertools.product((1,-1),repeat=D));f={((Fr(0),)*D,None)};p=Fr(1)
    for i in range(L):
        f={(tuple(x[k]+p*d[k] for k in range(D)),d) for x,last in f for d in doors if d!=last};p*=c;t=abs(p)/(1-abs(c))
        f={(x,d) for x,d in f if max(map(abs,x))-t<=cut}
    m=min(max(map(abs,x)) for x,_ in f);return float(a*max(m-t,0)),float(a*(m+t))
for D,L in((2,11),(3,7)): print('D',D,'smallest end: outward',room(D,Fr(-1,2),L,Fr(11,10)),'inward',room(D,Fr(1,2),L,Fr(7,10)))
# 2. a legal road touching the inward wall 1/4 in D=2: (+,+),(-,-),(+,-),(-,+),(-,-),(-,+),(-,-)...
r=[(1,1),(-1,-1),(1,-1),(-1,1)]+[(-1,-1),(-1,1)]*40
assert all(a!=b for a,b in zip(r,r[1:])); print('road on the wall:',[round(sum(.5**i*v[k] for i,v in enumerate(r))/2,9) for k in(0,1)])
# 3. smallest |sum a_i c^i|, a_0=1, a_i in {-1,0,1}: can two roads meet at angle theta?
def gap(c,L=60):
    P=np.array([1+0j]);p=1
    for i in range(L):
        p*=c;P=np.concatenate([P+a*p for a in(-1,0,1)]);t=abs(p)*abs(c)/(1-abs(c));P=P[np.abs(P)<=t+1e-12]
        if not len(P): return 'never, settled after %d steps'%(i+1)
        P=np.unique(np.round(P,13))
        if len(P)>400000: return 'open'
    return 'meets (%d ways left)'%len(P)
for g in(0,.5,1,5,30,45,60,90,120,150,175,179,179.5,180): print('angle',g,gap(-.5*cmath.exp(1j*math.radians(g))))
