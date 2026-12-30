# Two follow-ups, chosen AFTER seeing the results of meeting.py
from meeting import *
rnd=random.Random(7);H=hist(2)+[];T=[tuple(rnd.sample(H,3)) for _ in range(2000)];Q=[tuple(rnd.sample(H,2)) for _ in range(2000)]
print('three in a ring against two (2,000 random groups of each)')
for R in RULES[1:]:
    for name,G in(('two',Q),('three',T)):
        X=[look(q,R) for q in G];d=Counter(o for x in X for o in x['own']);t=sum(d.values())
        print(' ',R.__name__,name,'doors one traveller visits',{k:round(v/t,3) for k,v in sorted(d.items())},'| no loop up to 60:',sum(x['p'] is None for x in X))
# B is touched by a coin. A never meets the coin: A only listens to B.
ok=tot=0;loops=Counter();doors=Counter()
for h in hist(2):
    for k in hist(2):
        if h==k:continue
        E=[rnd.randrange(2) for _ in range(250)];a=(shape(h),h[-1]);b=(shape(k),k[-1]);n=2;q=[]
        for e in E:
            da=listening(a,b,n);db=turn(b[1],order(habit(b[0],n))[e])
            a=(tuple(x+2**(n+1)*c for x,c in zip(a[0],da)),da);b=(tuple(x+2**(n+1)*c for x,c in zip(b[0],db)),db);n+=1;q.append(da)
        g=back(a[0],n);ax=[next(i for i in range(3) if g[j][i]!=g[j-1][i]) for j in range(2,n)]   # from A's shape alone
        read=[int(ax[j]==ax[j+1]) for j in range(len(ax)-1)]                                    # same axis twice: B kept its strongest habit
        tot+=1;ok+=read==E[:-1];loops[period(q)]+=1;doors[len(set(q[-180:]))]+=1
print("\nB's tosses read out of A's shape alone (all but the last):",ok,'of',tot,'| loop of A up to 60:',dict(loops),'| doors of A',dict(doors))
