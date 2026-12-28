"""Fresh finite checks for the NMA52 review, written only from the definitions in Section 2.
No code from decode51.py or t1_checks.py was available or used. Integer arithmetic throughout."""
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
# C1/C2 Theorem 1, all words
for mode in('fold','open'):
    for d in range(1,10):
        S={run(w,mode)[:2] for w in words(d)}
        assert S=={(x,y) for x in range(-2**d,2**d+1) for y in range(-2**d,2**d+1) if (x+y)%2 and abs(x)+abs(y)<2**d} and len(S)==4**d
print('C1 Theorem 1 image = S_d, |S_d|=4^d: d<=9, both modes')
n=0
for mode in('fold','open'):
    for d in range(1,10):
        for w in words(d):
            X,Y,es,s=run(w,mode); assert decode(X,Y,d,mode)==w; n+=1
            if mode=='fold': # rule in displacement form
                assert legal(w)==(es[0]!=(1,0) and all(a!=b for a,b in zip(es,es[1:])))
            else: assert legal(w)==(es[0]!=(1,0) and all((a[0],a[1])!=(-b[0],-b[1]) for a,b in zip(es,es[1:])))
print('C2 round trip and displacement form of legality:',n,'words')
# C3 closed form frame
rng=random.Random(52)
def closed(w):
    d=len(w); X,Y,es,s=run(w[:],'fold'); prev=run(w[:-1],'fold')[3]
    Bp=(X+Y+2**d-1)//2; Bq=(X-Y+2**d-1)//2; V=bin((Bp^Bq)>>1).count('1'); H=d-1-V
    return prev==((-1)**V,(-1)**H)
m=sum(4**d for d in range(1,9)); assert all(closed(w) for d in range(1,9) for w in words(d))
assert all(closed(''.join(rng.choices(L,k=rng.randint(1,400)))) for _ in range(20000))
print('C3 closed-form frame:',m,'exhaustive d<=8 + 20000 random, length<=400')
# C4 partition experiment on 1/256 grid
cent=[]
for d in range(0,9):
    for w in words(d,True):
        X,Y,_,_=run(w,'fold'); cent.append((w,X*2**(8-d),Y*2**(8-d)))
doors=[]
for m in range(1,7):
    for p in words(m-1,True):
        w=p+(p[-1] if p else 'D'); X,Y,_,_=run(w,'fold'); doors.append((w,X*2**(8-m),Y*2**(8-m),2**(8-m)))
inn=bd=nonanc=0; per={}
for w,a,b,h in doors:
    t=0
    for v,x,y in cent:
        q=abs(x-a)+abs(y-b)
        if q<h: inn+=1
        elif q==h:
            bd+=1; t+=1; nonanc+=not w.startswith(v)
    per[t]=per.get(t,0)+1
print('C4',len(cent),'centres x',len(doors),'door tiles =',len(cent)*len(doors),'pairs; interior',inn,'boundary',bd,'non-ancestor',nonanc,'contacts per tile',per)
# C5 subtree = translate
k=0
for w,_,_,_ in doors:
    if len(w)>4: continue
    X,Y,_,_=run(w,'fold')
    for j in range(0,5):
        got={run(w+t,'fold')[:2] for t in words(j)}
        ref={(X*2**j+x,Y*2**j+y) for x,y in (run(t,'fold')[:2] for t in words(j))}
        assert got==ref; k+=1
print('C5 subtree translate:',k,'(door,relative depth) cases')
# C6 cross-mode: legal open vs ALL fold
for d in range(1,11):
    for w in words(d,True):
        X,Y,_,_=run(w,'open'); assert 6*(abs(X)+abs(Y))>=3*2**d
mn=[min(3*(abs(X)+abs(Y))/2**d for X,Y,_,_ in (run(w,'open') for w in words(d,True))) for d in range(1,11)]
print('C6 legal open centres have |x|+|y| >= 3/2: d<=10; min norm by depth',mn)
print('   DD:',run('DD','fold')[:2],run('DD','open')[:2],'-> 3/4 and 3*1/4')
X,Y,_,_=run('GDG','fold'); print('C7 GDG ->',X,Y,'/8')
# C8 flip twin
t=0
sg={'A':'G','G':'A','B':'D','D':'B'}
for w in words(6):
    for s in((1,1),(-1,-1)):
        assert run(w,'fold',s)[2]==run(''.join(sg[c] for c in w),'fold',(-s[0],-s[1]))[2]; t+=1
print('C8 flip twin:',t,'cases')
import math
print('area',[round(100*.75**d,4) for d in(1,3,5,8,12,20)], 2/math.log2(3)-1)
