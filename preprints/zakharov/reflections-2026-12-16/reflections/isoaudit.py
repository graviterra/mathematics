"""Alternate clique search on ternary reflection complements."""
import itertools
from collections import Counter

V=tuple(itertools.product(range(3),repeat=4))
B=V[0],V[1],V[3],V[9],V[27]
def r(x,y):
 return tuple((6-i-j)%3 for i,j in zip(x,y))
def enum(Q,nmin):
 ban={r(x,y) for x in Q for y in Q}
 P=[x for x in V if x not in ban]
 P.sort(key=lambda x: sum(r(x,q) in ban for q in Q))
 adj=[sum(1<<j for j,rhs in enumerate(P) if r(lhs,rhs) not in Q and lhs!=rhs) for lhs in P]
 # greedily colour complement graph to bound additional clique size
 def visit(mask,L):
  if len(L)>=nmin:yield L
  classes=[]
  a=mask
  while a:
   b=a
   z=0
   while b:
    l=b&-b
    z|=l
    b^=l
    b&=~adj[l.bit_length()-1]
   a^=z
   classes.append(z)
  while classes and len(classes)+len(L)>=nmin:
   part=classes.pop()
   while part:
    k=part&-part
    j=k.bit_length()-1
    part^=k
    mask^=k
    yield from visit(mask&adj[j],L+(j,))
 fs=[sum(1<<V.index(r(x,z)) for z in Q) for x in P]
 c=Counter()
 for I in visit((1<<len(P))-1,()):
  m=0
  for i in I:m|=fs[i]
  c[len(I),81-m.bit_count()]+=1
 print(len(P),c,flush=True)
if __name__=='__main__':
 enum(B,23)
 for x,m in [((2,0,0,0),23),((1,2,0,0),22),((2,2,2,0),22),((1,1,1,0),22),((2,2,2,2),20),((1,1,2,2),20)]:
  enum(B+(x,),m)
