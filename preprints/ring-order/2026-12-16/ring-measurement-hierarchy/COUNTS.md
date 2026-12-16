# A reproducible measurement that separates the explicit pair

The example is defined in [FourRiseExample.lean](../lean/TetraStereo/Combinatorics/FourRiseExample.lean). Use the site indices below modulo 6,126,120, with index zero allowed. All sites outside a list have value zero.

| Word | Marked positions in increasing order |
| --- | --- |
| Straight | 123760, 144144, 350064, 803880, 1422135, 2441880, 2977975, 3148145, 3684240, 4703985, 5322240, 5776056, 5981976, 6002360 |
| Twisted | 123760, 350064, 803880, 1422135, 2306304, 2441880, 2977975, 3148145, 3684240, 3819816, 4703985, 5322240, 5776056, 6002360 |

Take the following eight offsets.

    0, 5776056, 1422135, 3148145, 123760, 2441880, 5322240, 144144

These consist of zero and the seven consecutive coordinate differences. For each start a and step d, form the sample at the positions a + d times each offset modulo n. Count odd parity. The straight count is **666,994,848**, the twisted count **666,994,720**. Their difference is **128**.

## Why the gap is 128

Let Hⱼ be the sum over all j-element subsets of the eight offset slots of the number of start-step pairs where every selected slot lands on a mark. The indicator for odd parity is (1 − ∏(1−2xᵢ))/2, so its total is the sum of (−2)^(j−1) Hⱼ over j = 1 to 8.

| j | Straight Hⱼ | Twisted Hⱼ |
| --- | ---: | ---: |
| 1 | 686125440 | 686125440 |
| 2 | 11686244 | 11686244 |
| 3 | 1307294 | 1307294 |
| 4 | 148262 | 148262 |
| 5 | 14686 | 14686 |
| 6 | 1302 | 1302 |
| 7 | 114 | 112 |
| 8 | 14 | 14 |

Only the seven-element subset omitting offset zero changes the arithmetic. Its two extra occurrences are weighted by 64 each. There is no conflict with the order-seven lower bound. A count that requires seven **specified positive** colors is sensitive to global color exchange. The public measurement is the eight-site parity count.

## Exact reproducible calculation

The following Python uses integers and the standard library. For a subset of offsets, fix the marked position x reached by its first slot i. This determines the start a once d is known. Each later hit y at slot j requires (j−i)d = y−x modulo n. A state records x and a residue class d modulo M. A further hit restricts that class by a scalar linear congruence. The terminal classes are disjoint for a fixed x because the positions hit by any particular d are uniquely determined. A class contributes n/M possible steps. Zero and nonunits are included.

```python
from itertools import combinations
from math import gcd,prod
def word(P):
 n=prod(P)
 u=[(n//p)*pow(n//p,-1,p)%n for p in P]
 v=[(a-b)%n for a,b in zip(u,u[1:]+u[:1])]
 t=v[:-1]+[(u[-1]+u[0])%n]
 return n,v+[(-x)%n for x in v],t+[(-x)%n for x in t], [0]+v
def solve(a,b,m):
 g=gcd(a,m)
 if b%g: return None
 return b//g*pow(a//g,-1,m//g)%(m//g),m//g
def count(X,terms,n):
 i=terms[0]
 # Fix the first hit at x. A state encodes the progression of allowed steps d mod M.
 states={(x,0,1) for x in X}
 for j in terms[1:]:
  nexts=set()
  for x,d,M in states:
   for y in X:
    c=solve((j-i)*M,y-x-(j-i)*d,n)
    if c is not None:
     h,m=c
     nexts.add((x,d+M*h,M*m))
  states=nexts
 return sum(n//M for x,d,M in states)
def parity(X,T,n):
 c=[sum(count(X,t,n) for t in combinations(T,k)) for k in range(1,len(T)+1)]
 return c,sum(v*(-2)**i for i,v in enumerate(c))
P=[5,7,8,9,11,13,17]
n,X,Y,T=word(P)
print(n,sorted(X), sorted(Y),T)
print(parity(X,T,n))
print(parity(Y,T,n))
print([count(X,t,n)-count(Y,t,n) for t in combinations(T,7)])
```

An independent direct check used a different method. For each step d, each offset i and each mark x, toggle the one start a = x−id modulo n. The number of odd starts after all toggles is the count for that step. Summing over all steps gave the same two integers. Neither check relies on approximate floating-point arithmetic.

The Lean statements prove the first separating order and the existence of an eight-site witness. These calculations identify a particular witness and its two counts outside the Lean proof.
