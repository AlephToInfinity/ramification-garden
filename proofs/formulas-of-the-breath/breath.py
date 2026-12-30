# independent check of Experiments 001 and 002, written without reading their programs
from itertools import product,permutations
from collections import Counter,defaultdict
D=list(product((1,0),repeat=3));CL=(1,1,1)
def legal(h):return [d for d in D if (d!=CL if not h else d!=h[-1])]
def shape(h):              # numerators over 2^(n+1) of the positive arms; the opposite arm is 2^(n+1)-r
    r=[1]*len(h[0]) if h else [1,1,1]
    for k,d in enumerate(h):r=[x+(2**(k+1))*b for x,b in zip(r,d)]
    return tuple(r)
def back(r,n):             # read the history out of the shape alone
    h=[]
    while n:
        b=tuple(int(x>2**n) for x in r);r=tuple(x-(2**n)*c for x,c in zip(r,b));h.append(b);n-=1
    return tuple(h[::-1])
def canon(r,n):
    T=2**(n+1);return tuple(sorted(max(x,T-x) for x in r))
L=[()];tot=0;H={0:L}
for n in range(7):
    if n:L=[h+(d,) for h in L for d in legal(h)];H[n]=L
    S=[shape(h) for h in L];ok=sum(back(s,n)==h for s,h in zip(S,L));tot+=ok
    print(n,len(L),'fixed',len(set(S)),'free',len({canon(s,n) for s in S}),'counts',len({tuple(map(sum,zip(*h))) if h else 0 for h in L}),'read back',ok)
print('total read back',tot)
arm=lambda s,n,d:[x if b else 2**(n+1)-x for x,b in zip(s,d)]
print('threshold: no way on at depth 6:',sum(not any(8*min(arm(shape(h),6,d))>=3*2**7 for d in legal(h)) for h in H[6]))
def roads(t,N=4):
    P={'A':['+-+','+--','-++','+--'],'B':['-++','-+-','+-+','-+-'],'C':['--+','---','+++','---']}[t];return tuple(tuple(int(c=='+') for c in p) for p in P)
for t in'ABC':
    h=roads(t);print(t,'codes',tuple(sum(d[i]<<k for k,d in enumerate(h)) for i in range(3)),'arms',shape(h),'/32')
def rank(h,pick):
    n=len(h);s=shape(h);v={d:sum(arm(s,n,d)) for d in legal(h)};m=pick(v.values());return [d for d in v if v[d]==m]
def letgo(h):              # keep every habit but the strongest one: turn that axis over
    n=len(h);s=shape(h);g=[abs(2*x-2**(n+1)) for x in s];m=max(g);return [tuple(b^(i==j) for i,b in enumerate(h[-1])) for j in range(3) if g[j]==m]
def forgot(h):             # the door visited longest ago, or never
    last={d:-1 for d in D};last.update({d:i for i,d in enumerate(h)});m=min(last[d] for d in legal(h));return [d for d in legal(h) if last[d]==m]
def tail(rule,h,N=60):
    for _ in range(N):h=h+(rule(h)[0],)
    t=h[-24:]
    for p in range(1,13):
        if all(t[i]==t[i-p] for i in range(p,24)):return p,len(set(t)),back(shape(h),len(h))==h
    return None,len(set(t)),True
for name,rule in(('follow the strongest',lambda h:rank(h,max)),('do the opposite',lambda h:rank(h,min)),('let go of the strongest habit',letgo),('go where you were longest ago',forgot)):
    print(name,Counter(tail(rule,h) for n in range(1,5) for h in H[n]))
a=b=0
for n in range(1,6):
    for h in H[n]:
        for d in rank(h,max):
            b+=1;a+=rank(h+(d,),max)==[h[-1]]
print('returns to the door before',a,'of',b)
h=((1,0,1),)
for _ in range(14):h=h+(letgo(h)[0],)
print('let go road',[''.join('-+'[b] for b in d) for d in h[-8:]])
