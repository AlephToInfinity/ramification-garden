"""Independent checks of the leap and of the inward multiplicities. Claude, 29 December 2026 (UTC)."""
from hinge import *
from scipy.optimize import brentq
# 1. explicit safe size, the same for every angle strictly between 0 and pi
def safe(n):
    s,t=math.sin(math.pi/n),math.tan(math.pi/n) if n>4 else 1e9
    f=lambda K:min(t*(1-3*K)-K*(1+K), s*(1-K)**2-K*(1+K)); return brentq(f,1e-12,.33)
def out(n): # older outward limit, even n>=6
    s2=math.sin(math.pi/n)**2; return brentq(lambda K:K-s2*(1-K)*(1+K)**2,0,.5)
for n in(6,8,10,12,14,22,60,231,1000,10**5): print(n,'outward limit',round(out(n),6) if n%2==0 else '-','safe for every angle between',round(safe(n),6),'times n',round(n*safe(n),4))
print('first even n from which the finite wheel itself must jump:',next(n for n in range(6,100,2) if all(safe(m)>out(m) for m in range(n,400,2))))
# 2. attack: random circles deep in the tree; height above HOME must be positive, branches apart
rng=np.random.default_rng(11);low=9;gap=9;bad=0
def frame(w,M,K):
    p=np.zeros(3);F=np.eye(3);r=1.
    for a in w: s,G=M[a];p=p+r*F@s;F=F@G;r*=K
    return p,F,r
def rw(n,a,L):
    w=[a]
    while len(w)<L: w.append(int((w[-1]+(rng.choice([1,n-1,n//2]) if rng.random()<.7 else rng.integers(1,n)))%n))
    return w
for _ in range(20000):
    n=int(rng.choice([5,6,8,13,22,60,200]));K=safe(n)*.999;th=float(rng.choice([1e-3,.02,.3,1.5,2.6,3.1,3.14]));vs=[np.array([math.sin(2*math.pi*i/n),math.cos(2*math.pi*i/n),0]) for i in range(n)];M=model(vs,K,th)
    p,F,r=frame(rw(n,0,int(rng.integers(2,8))),M,K);h=(p[2]-r*math.hypot(F[2,0],F[2,1]))/(K*math.sin(th)*math.tan(math.pi/n)**2);low=min(low,h);bad+=h<=0
print('20000 circles, smallest height (scaled)',low,'below the plane',bad)
# 3. at angle 0, a slightly larger circle than the outward limit really runs into HOME
n=22;vs=[np.array([math.sin(2*math.pi*i/n),math.cos(2*math.pi*i/n),0]) for i in range(n)]
for K in(.0200,.0207,.03):
    p,F,r=frame([0,(0+n//2+1)%n],model(vs,K,0.),K);q,_,_=frame([0,1],model(vs,K,0.),K);print('n=22 angle 0 K',K,'gap to HOME of the two kinds of neighbour',round(np.linalg.norm(p)-r-1,6),round(np.linalg.norm(q)-r-1,6))
# 4. inward cube c=1/2: how many legal roads end at one point? brute force
def spectrum(D,L):
    # every coordinate: a repeating changing road, or a finite word with its two endings
    found=set()
    moving=[tuple((x>>i)&1 for i in range(4)) for x in range(1,15)]
    import random;random.seed(D)
    for _ in range(60000):
        P=random.randint(0,3);co=[]
        for k in range(D):
            pre=tuple(random.randint(0,1) for _ in range(random.randint(0,5)))
            if random.random()<(.35 if D>1 else .5): co.append([(pre+random.choice(moving)*9)[:L]])
            else:
                if random.random()<.6: pre=(pre+(pre[-1:] or (0,))*5)[:random.choice([1,2,3,4])]
                co.append([(pre+(1,)+(0,)*L)[:L],(pre+(0,)+(1,)*L)[:L]])
        c=0
        for ch in itertools.product(*co): c+=all(any(s[i]!=s[i+1] for s in ch) for i in range(L-1))
        found.add(c)
    return sorted(found)
for D in(1,2,3,4): print('inward, D',D,spectrum(D,20))
