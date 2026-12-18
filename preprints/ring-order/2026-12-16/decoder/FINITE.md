# Decoder coverage experiment

This is an external computation. The theorems that justify the sufficient conditions are in Lean. The enumeration, reduction of rank computations to modular blocks and two specific input calculations are outside the kernel.

## Results

| p | Affine and color classes | At most four minority marks | Strict rank inequality | Positive score needed after those tests |
|---:|---:|---:|---:|---:|
| 17 | 261 | 17 | 243 | 1 |
| 19 | 805 | 21 | 783 | 1 |
| 23 | 8,385 | 27 | 8,358 | 0 |
| 29 | 331,185 | 41 | 331,144 | 0 |
| 31 | 1,155,735 | 47 | 1,155,688 | 0 |
| Total | 1,496,371 | 153 | 1,496,216 | 2 |

The columns partition the classes in that order. Earlier experiments in this project used a pair selector first, so the rank test covered only a subset. Here the rank bound was checked on every class with at least five minority marks. No selector or separate large-symmetry theorem is needed for this finite cover. The enumeration does not run the full Lean decoder on every input. The [success equivalence](../lean/TetraStereo/Combinatorics/FourLawUExecute.lean) allows us to use any proof of the same positive-score condition.

Write k for the size of the minority, N for the number of distinct rooted presentations, and r for the rank of the quadratic test space on them. The strict [rank inequality](../lean/TetraStereo/Combinatorics/FourLawVImproved.lean) at t = (k−1)/(p−1) is

    (p−1)r > (k−1)(p−k)(N−r).

It suffices to check this with a lower bound on r. A modular failure can give a false alarm, so both exceptional ranks were checked exactly.

| p | Centered mask | N | Exact r | Score | U/r |
|---:|---:|---:|---:|---:|---:|
| 17 | 3772 | 128 | 99 | 144 | 0.759185 |
| 19 | 19367 | 162 | 131 | 108 | 0.803978 |

The [integer fits](fits.json) list marked positions, a target and coefficients [i,j,c] for the polynomial Σ c zᵢ zⱼ. The first two records are used here. A third record is retained from the prior 29-site example. The [rational results](exceptions.log) retain the exact values for the first two exceptions. They check both the explicit positive score and the independent trace criterion. For the latter choose independent columns of the rooted pair matrix B and form the exact orthogonal projection B(BᵀB)⁻¹Bᵀ. Sum the squared entries weighted by missing marks, then divide by r. All linear and constant tests are in the pair span at these weights because every rooted row has k−1 ≥ 2 nonroot marks.

## Why the finite rank check works

Translate the minority set so its positions sum to zero modulo p. For a nonempty minority this is unique because k is a unit. Keep the least mask under multiplication. As a separate count check, the number of classes agrees with Burnside counting of the fixed words of the affine maps, divided by two for color exchange.

For every marked root a let Zₐ(d) indicate membership at a+d, for d nonzero. Rooted pairs at j and jt give entries Zₐ(dj)Zₐ(djt). A Fourier change of coordinates in the two multiplicative variables d and j splits this matrix into independent blocks. The row a and column t in a block have entry Σᵤ χ(u)Zₐ(u)Zₐ(ut). Repeated presentations have no effect on rank. There are N = k(p−1)/s distinct rows, where s is the multiplier stabilizer of the centered minority.

A prime field containing a primitive root of order p−1 gives modular lower bounds for the ranks. A minor that survives reduction could not have been zero in the cyclotomic field. Characters with the same order are conjugate, so one lower bound can be used for every character of that order. The Fourier sums in the small enumerator use exactly represented nonnegative integer inputs and binary64 accumulation below 2⁵³. Modular elimination is performed with signed 32-bit integers after the explicit overflow check. The test is specific to these small lengths.

## Replay

From the archive root with Python 3, NumPy 2.3.5 and SymPy 1.14.0, leave assertions enabled. The short test checks the two exceptional cases. The longer test enumerates all five primes and may take several minutes on a single CPU core.

```bash
awk '/^```python$/{n++;p=1;next} /^```$/{p=0} p && n==1' FINITE.md | OPENBLAS_NUM_THREADS=1 python3 -B -
```

## Two exceptions

```python
import json
from itertools import combinations
from fractions import Fraction
from sympy.polys.matrices import DomainMatrix as DM
from sympy import ZZ
expected={17:3772,19:19367}
for f in json.load(open("fits.json"))[:2]:
    n=f["prime"]
    X=set(f["marked"])
    b=frozenset(f["target"])
    assert any(sum(1<<((a+d*i)%n) for i in X)==expected[n] for a in range(n) for d in range(1,n))
    U={frozenset((a+d*i)%n for i in X) for a in range(n) for d in range(1,n)}
    V=sorted([u for u in U if 0 in u],key=sorted)
    assert b in V
    score=sum((1-len(b-z))*sum(c for i,j,c in f["terms"] if {i,j}<=z)**2 for z in V)
    assert score>0 and score==f["score"]
    pairs=list(combinations(range(1,n),2))
    W=DM.from_list([[int({i,j}<=z) for i,j in pairs] for z in V],ZZ)
    _,_,ind=W.rref_den()
    N=len(V)
    r=len(ind)
    B=W.extract(range(N),ind)
    A,d=(B.transpose()*B).inv_den()
    M=(B*A*B.transpose()).to_list()
    assert sum(int(M[i][i]) for i in range(N))==int(d)*r
    loss=Fraction(sum(len(V[i]-V[j])*int(M[i][j])**2 for i in range(N) for j in range(N)),r*int(d)**2)
    assert loss < 1
    print(n,expected[n],N,r,score,loss,float(loss),flush=True)
```

## Full scan

```bash
awk '/^```python$/{n++;p=1;next} /^```$/{p=0} p && n==2' FINITE.md | OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -B -
```

```python
import numpy as np,itertools,collections,time,sys
from math import comb, gcd
def centered(p):
 # only p <= 31
 m=p//2;mask=(1<<m)-1
 def lut(start,stop,d):
  z=np.zeros(1<<(stop-start),np.uint32)
  for i in range(stop-start):
   b=1<<i;z[b:2*b]=z[:b]+np.uint32(1<<(((i+start)*d)%p))
  return z
 maps=[(lut(0,m,d),lut(m,p,d)) for d in range(2,p)]
 def sums(start,stop):
  z=np.zeros(1<<(stop-start),np.int32)
  for i in range(stop-start):
   b=1<<i;z[b:2*b]=z[:b]+(i+start)
  return z%p
 x=sums(0,m);y=sums(m,p)
 out=[];size=0
 for t in range(p):
  a=np.flatnonzero(x==t).astype(np.uint32)
  b=np.flatnonzero(y==(-t)%p).astype(np.uint32)
  S=(a[:,None] | (b<<m)[None,:]).ravel()
  S=S[np.bitwise_count(S)<=m]
  size+=len(S)
  for L,R in maps:
   S=S[S<=(L[S&mask]|R[S>>m])]
  out.append(S)
 assert size==1+(2**m*2**(p-m-1)-1)//p
 V=np.concatenate(out)
 # independent class count
 cycles=0
 for d in range(1,p):
  for a in range(p):
   seen=set();n=0
   for i in range(p):
    if i not in seen:n+=1
    while i not in seen:
     seen.add(i)
     i=(a+i*d)%p
   cycles+=1<<n
 assert len(V)*2*p*(p-1)==cycles
 return V

def classify(p):
    S=centered(p)
    print(p,'total',len(S),'direct',np.sum(np.bitwise_count(S)<5),flush=True)
    n=p-1; m=n//2
    l=next(b*n+1 for b in range(200,400) if all((b*n+1)%q for q in range(2,1+int((b*n+1)**.5))))
    g=next(a for a in range(2,p) if len({pow(a,i,p) for i in range(n)})==n)
    t=next(j for j in range(2,l) if pow(j,n,l)==1 and len({pow(j,i,l) for i in range(n)})==n)
    inv=np.array([0]+[pow(i,-1,l) for i in range(1,l)],np.int32)
    D=np.array([pow(g,i,p)for i in range(n)])
    inds=(np.arange(n)[:,None]+np.arange(n))%n
    J=[j for j in range(1,n+1) if n%j==0]
    W=np.array([[pow(t,j*i,l) for i in range(n)] for j in J],float).T
    assert n*l<2**53 and l**2<2**31
    counts=np.array([sum(gcd(i,n)==j for i in range(n))for j in J])
    assert sum(counts)==n
    N=np.arange(p)
    def rank(A):
        rows=np.arange(len(A))
        count=np.zeros(len(A),np.int32)
        for a in range(A.shape[1]):
            idx=(A[:,a,:]!=0).argmax(1)
            w=A[rows,a,idx]
            count+=w!=0
            B=A[:,a+1:,:]
            c=inv[w,None]*A[:,a,:]%l
            B-=B[rows,:,idx,None]*c[:,None,:]
            B%=l
        return count
    stats=collections.Counter()
    bad=[]
    for k in range(5,m+1):
        subset=S[np.bitwise_count(S)==k]
        for i in range(0,len(subset),128):
            v=subset[i:i+128]
            M=(v[:,None]>>N)&1
            roots=np.nonzero(M)[1].reshape(len(v),k)
            Z=M[np.arange(len(v))[:,None,None],(roots[:,:,None]+D)%p].astype(float)
            A=Z[:,:,inds]*Z[:,:,None,:]
            A=(A@W).astype(np.int32)%l
            r=rank(A.transpose(0,3,1,2).reshape(-1,k,n).copy()).reshape(len(v),len(J))@counts
            stab=(M[:,(D[:,None]*N)%p]==M[:,None,:]).all(2).sum(1)
            b=k*n//stab
            assert np.all(r<=b)
            for item,s,rank0,N0 in zip(v,stab,r,b):
                if n*rank0>(k-1)*(p-k)*(N0-rank0):stats['tight']+=1
                else:
                    bad.append((int(item),int(s),int(rank0),int(N0)))
                    stats['left']+=1
    print(p,stats,flush=True)
    return bad

for p in [17,19,23,29,31]:
    bad=classify(p)
    print('Remaining',len(bad),bad[:16],flush=True)
    assert bad == {17:[(3772,1,99,128)],19:[(19367,1,131,162)]}.get(p,[])
```
