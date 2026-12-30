# After the coin falls silent: how long does a traveller stay free? And how wide is the room between two?
from meeting import *
from fractions import Fraction as F
rnd=random.Random(3);n0=Counter();pair=Counter();back_ok=0
for h in hist(3):
    s=(shape(h),h[-1]);n=3;q=list(h)
    for _ in range(rnd.randrange(20,60)):
        d=turn(s[1],order(habit(s[0],n))[rnd.randrange(2)]);s=(tuple(x+2**(n+1)*b for x,b in zip(s[0],d)),d);n+=1;q.append(d)
    k=len(q)
    for _ in range(60):
        d=alone(s,None,n);s=(tuple(x+2**(n+1)*b for x,b in zip(s[0],d)),d);n+=1;q.append(d)
    t=q[k-1:];start=next(i for i in range(len(t)) if all(t[j]==t[j+6] for j in range(i,len(t)-6)));n0[start]+=1
    out=set(D)-set(t[start:]);pair['the two doors never visited face each other' if len(out)==2 and all(a!=b for a,b in zip(*out)) else 'other']+=1
    back_ok+=back(s[0],n)==tuple(q)
print('steps after the last toss until the loop of six begins:',dict(n0));print(dict(pair),'| whole history still read back:',back_ok,'of 343')
for n in(4,7,10,13,16,19,22,25):
    K=F(n-1,3*n);g=1-2*K;print(n,'letters: room',K,' space between',g,' room | parts of',n,':',K*n,g*n,K*n)
print('finished road minus growing road, 22 letters:',F(1,3)-F(7,22),'which is this share of a finished room:',(F(1,3)-F(7,22))/F(1,3))
