"""Small-game checks for BARGAINING_PARTS.md. Run: python3 bargaining_parts.py"""
from fractions import Fraction as F
from itertools import product, permutations
from functools import lru_cache
# game: (list of action counts, U(tuple)->tuple of payoffs)
def init(acts,U,s):
    n=len(acts)
    def upd(x,i,v): y=list(x); y[i]=v; return tuple(y)
    @lru_cache(None)
    def V(a,b,x):               # value of ranks a..b at context x (ranks<b matter)
        i=s[b]
        if b==n-1: return max(sum(U(upd(x,i,v))[s[k]] for k in range(a,n)) for v in range(acts[i]))
        return max(V(a,b+1,upd(x,i,v))-V(b+1,b+1,upd(x,i,v)) for v in range(acts[i]))
    P=[0]+[max(V(0,k,x) for x in product(*map(range,acts))) for k in range(n)]
    r=[0]*n
    for k in range(n): r[s[k]]=F(P[k+1]-P[k])
    return r
def wrose(acts,U,w):
    n=len(acts); out=[F(0)]*n
    for s in permutations(range(n)):
        p=w(s)
        if p:
            for i,v in enumerate(init(acts,U,s)): out[i]+=p*v
    return out
def uniform(n):
    from math import factorial
    return lambda s: F(1,factorial(n))
def race(w):  # exponential clocks: P(order) proportional to remaining weight
    def f(s):
        rem=sum(w); p=F(1)
        for i in s: p*=F(w[i])/rem; rem-=w[i]
        return p
    return f
def racelast(w): # reversed race: last is drawn first (Kalai-Samet)
    g=race(w); return lambda s:g(tuple(reversed(s)))
def alpha(acts,U,S):
    n=len(acts); R=[i for i in range(n) if i not in S]; best=None
    for xs in product(*[range(acts[i]) for i in S]):
        m=None
        for xr in product(*[range(acts[i]) for i in R]):
            x=[0]*n
            for i,v in zip(S,xs):x[i]=v
            for i,v in zip(R,xr):x[i]=v
            t=sum(U(tuple(x))[i] for i in S); m=t if m is None else min(m,t)
        best=m if best is None else max(best,m)
    return best
def merge(acts,U,blocks):
    A=[list(product(*[range(acts[i]) for i in B])) for B in blocks]
    def W(x):
        y=[0]*len(acts)
        for B,al,c in zip(blocks,A,x):
            for i,v in zip(B,al[c]): y[i]=v
        u=U(tuple(y)); return tuple(sum(u[i] for i in B) for B in blocks)
    return [len(a) for a in A],W

# --- t1
f=lambda L:"("+", ".join(str(x) for x in L)+")"
# games
bosA=[2,2]; bos=lambda x:(10,0) if x==(1,1) else ((0,10) if x==(0,0) else (0,0))
bos2=lambda x: (F(10),F(0)) if x==(0,0) else ((F(0),F(10)) if x==(1,1) else (F(0),F(0)))
pas=lambda x: (lambda u:(F(u[0])/2,F(u[0])/2,u[1]))(bos2((x[0],x[2])))
chain=lambda x: (4,0,0) if x[1]==1 else ((0,10,0) if x[2]==0 else (0,-100,10))
def maj(x): # each names a partner; mutual pair splits 1 (as 6)
    # player i action 0/1 -> the two others in order
    o=[(1,2),(0,2),(0,1)]; c=[o[i][x[i]] for i in range(3)]
    for i in range(3):
        for j in range(i+1,3):
            if c[i]==j and c[j]==i:
                u=[0,0,0]; u[i]=u[j]=3; return tuple(u)
    return (0,0,0)
print("BoS",f(wrose([2,2],bos2,uniform(2))))
print("BoS passive split uniform",f(wrose([2,1,2],pas,uniform(3))))
for nm,W in [("race",race),("raceRev",racelast)]:
    print("BoS passive split",nm,"w=1/2,1/2,1",f(wrose([2,1,2],pas,W([1,1,2]))))
    print("  active holds all weight-ish 98:2:100",f(wrose([2,1,2],pas,W([98,2,100]))))
print("chain per order",{s:f(init([1,2,2],chain,s)) for s in permutations(range(3))})
print("chain uniform",f(wrose([1,2,2],chain,uniform(3))))
lin=lambda s: F(1,4) if s in[(0,1,2),(0,2,1),(1,2,0),(2,1,0)] else 0
print("chain lineage {1,2} contiguous",f(wrose([1,2,2],chain,lin)))
A,W=merge([1,2,2],chain,[[0],[1,2]]); print("chain merged {1,2}",f(wrose(A,W,uniform(2))))
print("majority alpha",{S:alpha([2]*3,maj,S) for S in[(0,),(0,1),(0,2),(1,2),(0,1,2)]}, "rose",f(wrose([2]*3,maj,uniform(3))))
for B in [[[0,1],[2]]]:
    A,W=merge([2]*3,maj,B); print("maj merged",B,f(wrose(A,W,uniform(2))), {s:f(init(A,W,s)) for s in permutations(range(2))})

# --- t2
import random
f=lambda L:"("+", ".join(str(x) for x in L)+")"
# cake: player 0 must hand one cake to 1 or 2 and does not care
cake=lambda x:(0,1,0) if x[0]==0 else (0,0,1)
acts=[2,1,1]
print("cake ROSE",f(wrose(acts,cake,uniform(3))),"alpha",{S:alpha(acts,cake,S) for S in[(0,1),(0,2),(1,2),(0,1,2)]})
for w in([1,1,1],[5,1,1],[1,5,1]):
    print("race",w,f(wrose(acts,cake,race(w))),"rev",f(wrose(acts,cake,racelast(w))))
for B in ([[0,1],[2]],[[0,2],[1]],[[1,2],[0]]):
    A,W=merge(acts,cake,B); print("merged",B,f(wrose(A,W,uniform(2))))
# how often does lineage-contiguous ROSE disagree with truly merged ROSE on random 3-player games?
random.seed(1); bad=0;N=400;worst=0
lin=lambda s: F(1,4) if s in[(0,1,2),(0,2,1),(1,2,0),(2,1,0)] else 0
core=0
for t in range(N):
    acts=[random.choice([1,2]),2,2]
    T={x:tuple(random.randint(-4,4) for _ in range(3)) for x in product(*map(range,acts))}
    U=lambda x:T[x]
    a=wrose(acts,U,lin); A,W=merge(acts,U,[[0],[1,2]]); b=wrose(A,W,uniform(2))
    if a[0]!=b[0]: bad+=1; worst=max(worst,abs(a[0]-b[0]))
    v={S:alpha(acts,U,S) for S in[(0,),(1,),(2,),(0,1),(0,2),(1,2),(0,1,2)]}
    # 3-player core nonempty iff balanced
    M=max(sum(T[x]) for x in T)
    ok= v[(0,)]+v[(1,)]+v[(2,)]<=M and all(v[p]+v[q]<=M for p,q in[((0,),(1,2)),((1,),(0,2)),((2,),(0,1))]) and v[(0,1)]+v[(0,2)]+v[(1,2)]<=2*M
    core+= not ok
print("lineage-contiguous != merged:",bad,"/",N,"worst",worst,"; empty alpha-core:",core,"/",N)

# --- geo
# 1) local preferences: does regrouping the *same* side change the answer? grid check
from itertools import product
g=[i/20 for i in range(21)]
def best(f): return max(product(g,repeat=5),key=f)
import math
S=lambda p:sum((i+1)*x for i,x in enumerate(p))
one=lambda p:S(p)**2*(5-sum(p))
five=lambda p:S(p)**10*math.prod(1-x for x in p)
g=[i/12 for i in range(13)]; print("one block",best(one)); print("five blocks",[round(x,3) for x in best(five)],"claimed",[round((i-1)/i,3) for i in range(1,6)])
exact=[(i-1)/i for i in range(1,6)]; print("claimed beats grid",five(exact)>=five(best(five)))
# 2) Alice/Bob example is a genuine geometric preference
A=dict(A=3,B=1,C=1);B=dict(A=1,B=4,C=20)
G=lambda q:sum(q[k]*A[k] for k in q)*sum(q[k]*B[k] for k in q)
print("A",G(dict(A=1)),"B",G(dict(B=1)),"CA",G(dict(C=.8,A=.2)),"CB",G(dict(C=.8,B=.2)))
# 3) Kelly: merged bettor (wealth-weighted belief) = sum of bets, for log; not for sqrt utility
def bet(w,p,rho): # fraction to heads at even odds, CRRA; rho=1 is log
    a=p**(1/rho);b=(1-p)**(1/rho); return w*(a-b)/(a+b)
for rho in(1,.5,2): print("rho",rho,"sum",round(bet(100,.6,rho)+bet(100,.1,rho),3),"merged",round(bet(200,.35,rho),3))

# --- split
import random,sys
def table(acts,lo,hi,zero=()):
    T={x:tuple(0 if i in zero else random.randint(lo,hi) for i in range(len(acts))) for x in product(*map(range,acts))}
    return T
def alpharule(acts,U,w):
    n=len(acts); v=[alpha(acts,U,(i,)) for i in range(n)]
    T=max(sum(U(x)) for x in product(*map(range,acts))); W=sum(w)
    return [v[i]+F(w[i],W)*(T-sum(v)) for i in range(n)]
rules={"alpha":alpharule,"race":lambda a,U,w:wrose(a,U,race(w)),"rev":lambda a,U,w:wrose(a,U,racelast(w)),"uniform":lambda a,U,w:wrose(a,U,uniform(len(a)))}
for shape in ([1,2,2],[2,1,2],[2,2,1],[2,2,2],[3,1,2],[2,1,3]):
  res={k:[0,0,0,None] for k in rules}
  random.seed(7)
  for t in range(300):
    lo,hi=random.choice([(0,2),(-3,3),(0,6)])
    T=table(shape,lo,hi); U=T.__getitem__; w=[random.choice([1,1,2,5]) for _ in range(3)]
    A,M=merge(shape,U,[[0,1],[2]])       # players 0,1 are the halves
    for k,R in rules.items():
        s=R(shape,U,w); m=R(A,M,[w[0]+w[1],w[2]])
        d=s[0]+s[1]-m[0]
        res[k][0]+= d>0; res[k][1]+= d<0
        if d>0 and (res[k][3] is None or sum(map(lambda u:sum(map(abs,u)),T.values()))<res[k][2]):
            res[k][2]=sum(sum(map(abs,u)) for u in T.values()); res[k][3]=(T,w,[str(z) for z in s],[str(z) for z in m])
  print(shape,{k:(v[0],v[1]) for k,v in res.items()})
  if res["race"][3]: print("   race example:",res["race"][3])
U={0:(5,5),1:(-1,-20)}; print("threat",alpharule([2,1],lambda x:U[x[0]],[1,1]))

# --- factory
f=lambda L:"("+", ".join(str(x) for x in L)+")"
U=lambda x:(1,-2,-2) if x[0] else (0,0,0); a=[2,1,1]
def alpharule(acts,U,w):
    n=len(acts); v=[alpha(acts,U,(i,)) for i in range(n)]
    T=max(sum(U(x)) for x in product(*map(range,acts))); W=sum(w)
    return [v[i]+F(w[i],W)*(T-sum(v)) for i in range(n)]
print("ROSE split",f(wrose(a,U,uniform(3)))," race",f(wrose(a,U,race([1,1,1])))," security+weights",f(alpharule(a,U,[1,1,1])))
for B in([[0,1],[2]],[[0],[1,2]]):
    A,M=merge(a,U,B); print("merged",B,"ROSE",f(wrose(A,M,uniform(2))),"security+weights",f(alpharule(A,M,[len(b) for b in B])))
