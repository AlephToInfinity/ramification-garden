# When travellers meet. Exact whole-number arithmetic. Every rule was written before any result was seen.
# A shape: numerators r_i over 2^(n+1); signed habit on an axis: s_i = 2 r_i - 2^(n+1); its size |s_i| is how strong the habit is.
from itertools import product
from collections import Counter
import random
D=list(product((1,0),repeat=3))
def hist(n):
    L=[()]
    for k in range(n):L=[h+(d,) for h in L for d in D if (d!=(1,1,1) if not h else d!=h[-1])]
    return L
def shape(h):
    r=[1,1,1]
    for k,d in enumerate(h):r=[x+(2**(k+1))*b for x,b in zip(r,d)]
    return tuple(r)
def back(r,n):
    h=[]
    while n:
        b=tuple(int(x>2**n) for x in r);r=tuple(x-(2**n)*c for x,c in zip(r,b));h.append(b);n-=1
    return tuple(h[::-1])
habit=lambda r,n:[2*x-2**(n+1) for x in r]
order=lambda v:sorted(range(3),key=lambda i:-abs(v[i]))      # strongest first; ties: x, then y, then z
turn=lambda d,i:tuple(b^(i==j) for j,b in enumerate(d))
def alone(me,fr,n):return turn(me[1],order(habit(me[0],n))[0])
def listening(me,fr,n):return turn(me[1],order(habit(fr[0],n))[0])
def together(me,fr,n):return turn(me[1],order([a+b for a,b in zip(habit(me[0],n),habit(fr[0],n))])[0])
def room(me,fr,n):
    for i in order(habit(me[0],n)):
        if turn(me[1],i)!=fr[1]:return turn(me[1],i)
RULES=[alone,listening,together,room]
def walk(hs,rule,T):       # every traveller looks at the next one in the ring; all step at the same moment
    n=len(hs[0]);S=[(shape(h),h[-1]) for h in hs];P=[[] for _ in hs]
    for _ in range(T):
        N=[rule(S[k],S[(k+1)%len(S)],n) for k in range(len(S))]
        S=[(tuple(x+2**(n+1)*b for x,b in zip(s[0],d)),d) for s,d in zip(S,N)];n+=1
        for p,d in zip(P,N):p.append(d)
    return P,S,n
def period(seq,m=60):
    t=seq[-3*m:]
    for p in range(1,m+1):
        if all(t[i]==t[i-p] for i in range(p,len(t))):return p
def look(hs,rule,T=300):
    P,S,n=walk(hs,rule,T);t=[p[-180:] for p in P];j=list(zip(*t))
    good=all(back(s[0],n)==h+tuple(p) for s,h,p in zip(S,hs,P))
    return dict(p=period(j),own=tuple(sorted(len(set(x)) for x in t)),all=len(set().union(*t)),same=sum(len(set(x))<len(x) for x in j)/len(j),good=good,apart=len({s[0] for s in S})==len(set(hs)))
pairs=[(a,b) for n in(1,2) for a in hist(n) for b in hist(n) if a!=b]
if __name__=='__main__':
    print(len(pairs),'meetings of two')
    for R in RULES:
        X=[look(q,R) for q in pairs]
        print('\n'+R.__name__,'| all histories read back:',all(x['good'] for x in X),'| shapes stay different:',all(x['apart'] for x in X))
        print('  length of the shared loop',sorted(Counter(x['p'] for x in X).items(),key=str));print('  doors each visits',Counter(x['own'] for x in X).most_common(6));print('  doors the two visit together',sorted(Counter(x['all'] for x in X).items()));print('  always/never/sometimes in one door',Counter('always' if x['same']==1 else 'never' if x['same']==0 else 'sometimes' for x in X))
    V=lambda s:tuple(tuple(int(c=='+') for c in w) for w in s.split())
    A,B,C=V('+-+ +-- -++ +--'),V('-++ -+- +-+ -+-'),V('--+ --- +++ ---')
    print('\nthe three roads of Experiment 001, in a ring')
    for R in RULES:print(' ',R.__name__,look((A,B,C),R),[look(q,R)['p'] for q in((A,B),(B,C),(A,C))])
    # outside world: a coin decides whether the strongest or the second strongest habit is let go
    rnd=random.Random(1);ok=0;tot=0;per=Counter();doors=Counter()
    for h in hist(3):
        E=[rnd.randrange(2) for _ in range(300)];s=(shape(h),h[-1]);n=3;q=[]
        for e in E:
            d=turn(s[1],order(habit(s[0],n))[e]);s=(tuple(x+2**(n+1)*b for x,b in zip(s[0],d)),d);n+=1;q.append(d)
        g=back(s[0],n);F=[];r=shape(h);m=3
        for k in range(3,n):
            o=order(habit(r,m));i=next(i for i in range(3) if g[k][i]!=g[k-1][i]);F.append(o.index(i));r=tuple(x+2**(m+1)*b for x,b in zip(r,g[k]));m+=1
        ok+=F==E;tot+=1;per[period(q)]+=1;doors[len(set(q[-180:]))]+=1
    print('\ncoin: every toss read back out of the final shape:',ok,'of',tot,'| loop up to 60:',dict(per),'| doors',dict(doors))
