# The world meets movement. Every door has an arrow. When the traveller comes, the arrow turns to the next way, and the traveller goes there.
from itertools import product
from collections import Counter
D=list(product((1,0),repeat=3));ix={d:i for i,d in enumerate(D)}
nb=[[ix[tuple(b^(i==j) for j,b in enumerate(d))] for i in range(3)] for d in D]
C=Counter();late=Counter();worst=0
for arrows in product(range(3),repeat=8):
    for start in range(8):
        a=list(arrows);p=start;seen={};path=[];t=0
        while (p,tuple(a)) not in seen:
            seen[p,tuple(a)]=t;a[p]=(a[p]+1)%3;q=nb[p][a[p]];path.append((p,q));p=q;t+=1
        s=seen[p,tuple(a)];loop=path[s:];C[len(loop),len({x for x,_ in loop}),len(set(loop))]+=1;worst=max(worst,s)
print('all',sum(C.values()),'beginnings on the cube. (length of the loop, doors in it, different one-way paths in it):',dict(C),'| longest time to settle:',worst)
# a world without end: the endless square grid. Every arrow begins at random, so that the traveller cannot simply walk straight on.
import random
W=[(1,0),(0,1),(-1,0),(0,-1)]
for seed in range(3):
    rnd=random.Random(seed);a={};p=(0,0);out=[]
    for t in range(1,1000001):
        a[p]=((a[p] if p in a else rnd.randrange(4))+1)%4;p=(p[0]+W[a[p]][0],p[1]+W[a[p]][1])
        if t in(100,1000,10000,100000,1000000):out.append((t,len(a)))
    print('endless grid, mixed arrows',seed,': (steps, different places so far)',out)
