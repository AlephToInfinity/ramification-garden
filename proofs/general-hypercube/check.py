"""Exact arithmetic checks, not a proof assistant. Python 3 standard library."""
from fractions import Fraction as F
from itertools import product
from random import Random

def spectrum(d):
    assert d >= 1
    out = {0, 1}
    out.update(2**p for p in range(1,d+1) if d>=max(p,2))
    out.update(2**p*(2**r-1) for r in range(2,d+1)
               for p in range(d-r+1) if r+max(p,1)<=d)
    out.update(2**p*(2**r-1)*(2**s-1) for r in range(2,d+1)
               for s in range(r,d+1) for p in range(max(0,d-r-s+1)))
    return out

def original(d):
    out={0,1}
    for k in range(1,d+1):
        for r in range(1,k+1):
            if k==d==r: continue
            for s in range(k-r+1):
                c=k-r-s
                for e,f in product((0,1),repeat=2):
                    if not s and f: continue
                    if k==d and not c and s and not f: continue
                    out.add(2**c*(2**r-e)*(2**s-f))
    return out

def min_dim(m):
    if m<=0: return 1 if m==0 else None
    p=(m & -m).bit_length()-1
    u=m>>p
    if u==1: return 1 if p==0 else max(p,2)
    if u%4==3:
        r=(u+1).bit_length()-1
        return r+max(p,1) if u+1==2**r else None
    n=u.bit_length()
    v=2**n+1-u
    bits=[i for i in range(v.bit_length()) if (v>>i)&1]
    if len(bits)==2 and min(bits)>=2 and sum(bits)==n: return p+n
    if len(bits)==1 and bits[0]>=3 and 2*(bits[0]-1)==n: return p+n
    return None

def spelling(x,first=None):
    # Return periodic word as (prefix, period). The only ambiguity is x=0
    # at an intermediate residual. At that point choose a branch, then ±1.
    x=F(x); seen={}; seq=[]
    while x not in seen:
        seen[x]=len(seq)
        if x==0 and first is None:
            return [spelling_from(seq,1), spelling_from(seq,-1)]
        z=1 if x>0 else -1
        if x==0: z=first
        seq.append(z); x=2*x-z
    i=seen[x]; return [(tuple(seq[:i]),tuple(seq[i:]))]

def spelling_from(seq,z):
    return (tuple(seq+[z]),(-z,))

def count(x,closed=None):
    if any(abs(v)>1 for v in x): return 0
    total=0
    for words in product(*(spelling(v) for v in x)):
        state=tuple(0 for w in words); seen=set(); prev=None; frame=1
        while (state,prev,frame) not in seen:
            seen.add((state,prev,frame))
            raw=tuple(frame*(a+b)[i] for (a,b),i in zip(words,state))
            if raw==prev or (prev is None and raw==closed): break
            prev=raw; frame=-frame
            state=tuple(i+1 if i+1<len(a)+len(b) else len(a)
                        for (a,b),i in zip(words,state))
        else: total+=1
    return total

def val(prefix,tail):
    return sum((F(z,2**i) for i,z in enumerate(prefix,1)),F(0)) + \
           sum((F(z,2**(len(prefix)+i)) for i,z in enumerate(tail,1)),F(0))/(1-F(1,2**len(tail)))

def witness(d,m,closed=None):
    assert min_dim(m) is not None and min_dim(m)<=d
    if m==0: return (F(0),)*d
    if m==1:
        x=(F(1),)*d
    else:
        p=(m&-m).bit_length()-1; u=m>>p
        if u==1: r,s,c,e,f=1,0,p-1,0,0
        elif u%4==3: r,s,c,e,f=(u+1).bit_length()-1,0,p,1,0
        else:
            n=u.bit_length(); v=2**n+1-u
            bits=[i for i in range(v.bit_length()) if (v>>i)&1]
            r,s=bits if len(bits)==2 else (bits[0]-1,)*2
            c,e,f=p,1,1
        t=d-r-s-c
        # First two fixed signs +,+; choose T2 / T3 outside pivot groups.
        b3=-1 if e else 1
        b4=-b3 if f else b3
        x=tuple([val([1,1,1],[-1])]*r+
                [val([1,1,b3,1],[-1])]*s+
                [val([1,1,b3,b4,1],[-1])]*c+
                [val([1,1,b3,b4],[1,-1])]*t)
    if closed==(1,)*d: x=(-x[0],)+x[1:]
    return x

if __name__=='__main__':
    for d in range(1,31):
        assert spectrum(d)==original(d)
        assert all(min_dim(m)<=d for m in spectrum(d))
        if d>1: assert {m for m in spectrum(d) if min_dim(m)<d}==spectrum(d-1)
    print('Original product formula and simplified theorem agree, D=1..30.')
    ms=set().union(*(spectrum(d) for d in range(1,31)))
    for m in range(100001):
        md=min_dim(m)
        assert (md is not None and md<=30)==(m in ms)
    print('Binary recognition agrees on 0..100000 with spectra through D=30.')
    tests=0
    for d in range(1,9):
        for m in sorted(spectrum(d)):
            for h in (None,(1,)*d,(-1,)*d,tuple((-1)**i for i in range(d))):
                x=witness(d,m,h)
                assert count(x,h)==m,(d,m,x,h,count(x,h))
                tests+=1
        print(d,sorted(spectrum(d)))
    print('Verified',tests,'constructive point/first-door settings, D=1..8.')
    rng=Random(20261228)
    points=[F(a,b) for b in range(1,13) for a in range(-b,b+1)]
    for _ in range(3000):
        d=rng.randrange(1,9); x=tuple(rng.choice(points) for i in range(d))
        h=rng.choice([None,tuple(rng.choice([-1,1]) for i in range(d))])
        assert count(x,h) in spectrum(d)
    print('3000 seeded exact rational point/first-door tests passed.')
