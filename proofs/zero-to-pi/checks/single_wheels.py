"""The leap in single wheels: a direct collision at angle 0 against a size that is safe at every angle after it. Any n, odd or even."""
import math,sys
from scipy.optimize import brentq
from hinge import model,place,np
def safe(n):   # conditions (a) and (b) of the written proof
    s,t=math.sin(math.pi/n),math.tan(math.pi/n); return brentq(lambda K:min(t*(1-3*K)-K*(1+K), s*(1-K)**2-K*(1+K)),1e-12,.33)
def flat(n):   # above this size the petal beside a hinge overlaps the big circle at angle 0:  K = s^2 (1+K)^2
    a=math.sin(math.pi/n)**2;b=2*a-1;return 2*a/(-b+math.sqrt(b*b-4*a*a))
print('n, collides above (angle 0), safe below (every angle after)')
for n in(7,8,9,10,11,12,13,22,60,231): print(n,round(flat(n),5),round(safe(n),5),'leaps' if flat(n)<safe(n) else 'not decided here')
print('leaps for every n from 9 to 20000:',all(flat(n)<safe(n) for n in range(9,20001)),'| n*size at angle 0 for n = 10^6:',1e6*flat(10**6))
ok=True
for n in range(9,40):
    vs=[np.array([math.sin(2*math.pi*i/n),math.cos(2*math.pi*i/n),0]) for i in range(n)]
    for q in(.99,1.01,1.3):
        K=flat(n)*q;d=np.linalg.norm(place([0,1],model(vs,K,0.),K));ok&=(d<1+K*K)==(q>1)
print('drawn circles agree with the formula:',ok)
