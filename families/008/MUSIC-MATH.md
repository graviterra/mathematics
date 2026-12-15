# Two questions for a 24-step octave

[Listen to the patterns](../../experiments/) · [The original chords](README.md) · [Reconstruction with missing harmonics](ANCHORED.md) · [The 17-shift experiment](ARITHMETIC.md)

**The first 24-step pattern in the recording, the second, and their two mirror images give four different answers to the same two questions.** How many times does each stencil fit when moved clockwise around the octave?

| Pattern | $J=(0,1,4,8)$ | $P=(0,1,2,4)$ |
|---|---:|---:|
| First, 8–14 seconds | 1 | 1 |
| Mirror of first | 2 | 0 |
| Second, 14–20 seconds | 1 | 0 |
| Mirror of second | 2 | 1 |

All four agree on every directed count through triples. The first test in this table tells us which way the example faces. The second then tells us which pattern we have. These are counts on the pitch clock. Recovering notes from an audio signal or testing listeners would be separate experiments.

## Why triples add nothing for these patterns

Each recorded pattern chooses exactly one note from every opposite pair. On a clock of $2m$ steps, write $s(x)=+1$ for a chosen position and $-1$ otherwise. Then $s(x+m)=-s(x)$. Each term of an odd product of shifted signs cancels with the term half a turn later.

Write $C(D)$ for the number of starts where every offset in $D$ lands on a note. Count clockwise only. Let $P_s(d)=\sum_x s(x)s(x+d)=4C(0,d)-2m$. Expanding the membership indicators $(1+s)/2$ gives

$$
8C(0,v,w)=2m+P_s(v)+P_s(w)+P_s(w-v).
$$

In particular the recordings and their reflections share the five pair counts $(7,4,5,6,7)$ at offsets 1 through 5. They determine the rest because $P_s$ is even, $P_s(d+m)=-P_s(d)$ and $P_s(0)=2m$. At $m=12$ these force $P_s(6)=0$.

## Four fixed questions or two chosen in sequence

**Finite result.** For all 24-step patterns satisfying the opposite-pair condition, suppose we know the pair counts and want the pattern up to rotation. A question returns one directed four-note count. Four questions chosen before seeing any data are necessary and sufficient. Two suffice in the worst case if the next question can depend on earlier data. One cannot suffice.

1. Use the pair table to list the remaining candidates. There are at most four.
2. If needed, ask $J=(0,1,4,8)$. Keep the candidates that gave that count.
3. If a tie remains, choose the first of $P=(0,1,2,4)$, $Q=(0,1,2,7)$ and $R=(0,1,3,9)$ that gives different counts on all survivors. Such a test always exists. Only that test is queried.

The same four stencils also work as a fixed list. This differs from the [original census](README.md#turn-each-chord-into-a-measuring-tool), which identifies mirror images, allows general patterns and adds the two orientations of a stencil.

**Proof by finite enumeration.** The $2^{12}$ choices give 172 rotation classes. Their 96 pair tables have 32 singletons, 58 pairs and six groups of four. Identifying reflections leaves those same six groups as the only two-way ambiguities in this family.

There is a small exhaustive list of tests. For $D=(d_1,d_2,d_3,d_4)$ set $Q_s(D)=\sum_x\prod_i s(x+d_i)$. The pair table supplies everything in the expansion except the last term,

$$
16 C(D)=2m+\sum_{i<j}P_s(d_j-d_i)+Q_s(D).
$$

Holes coincident modulo 12 either repeat a note or ask for both opposites. Neither adds information here. Otherwise, replacing a hole by its opposite changes the sign of $Q_s(D)$. Translating all holes leaves it unchanged. Thus **within each pair table** the partition of candidates depends only on the four residues modulo 12 up to rotation. Every such test can be physically placed on the 24-step clock. This reduction keeps reflections distinct.

The 43 reduced tests include 33 with an adjacent pair after reduction. The replay below checks each of the 94 pairs of candidates that still need separating. No three tests cover all 94 pairs. Exactly 40 sets of four do so, including four sets entirely from the 33. None of the 43 tests individually resolves any of the groups of four.

**When does the first answer matter?** Each of the 40 successful menus admits some fixed first question followed by at most one more chosen from that menu using the pair table and first answer. If both questions must be picked from the menu using the pair table alone, only eight menus suffice. None of those eight consists entirely of adjacent-pair tests. Thus the four adjacent tests above need the first answer to attain the two-question guarantee. With unrestricted tests the pair table alone suffices to plan both questions.

## A reconstruction formula for longer clocks

Why might keeping the first two holes together work beyond this example? An adjacent pair tells whether membership changes at that step. Successive changes recover the entire pattern once we decide where to start.

**Theorem.** On any $2m$-step clock with opposite choices, let $A_{v,t}=s(v+t)$ for $0\le v,t<m$. If $A$ is invertible, the pair table and all counts $C(0,1,v,w)$ determine the pattern up to rotation by the following explicit procedure. Both recorded patterns have $\det A=870400$ with their displayed numbering. For a different proof that also covers certain singular matrices, see [the harmonic argument](ANCHORED.md).

Put $h(t)=s(t)s(t+1)$ and $D=\operatorname{diag}(h(0),\ldots,h(m-1))$. Construct two matrices from the measured counts,

$$
G_{v,w}=\tfrac12 P_s(w-v),\qquad
B_{v,w}=\tfrac12 Q_s(0,1,v,w).
$$

Repeated holes need only the pair table by the triple formula. Half a turn repeats each even product, giving $G=AA^\mathsf{T}$ and $B=ADA^\mathsf{T}$. Invertibility can be tested on the measured $G$. Consequently $T=BG^{-1}=ADA^{-1}$.

Let $S$ move a column one place to the left and negate the entry wrapping to the end. It sends column $t$ of $A$ to column $t+1$, with a minus sign on wrapping. Therefore $T_j=S^{-j}TS^j$ has the same eigenvectors as $T$ in this basis and diagonal entries $h(t+j)$, with indices modulo $m$.

Here is a way to read the result without finding any eigenvectors. For a proposed string $\epsilon_0,\ldots,\epsilon_{r-1}$ of signs, its number of starts in the cyclic change pattern is exactly

$$
\boxed{\displaystyle
\operatorname{tr}\left(\prod_{j=0}^{r-1}\frac{I+\epsilon_j T_j}{2}\right).}
$$

Indeed in the common basis each factor keeps precisely the starts with the required sign at that position. Multiplication keeps a **single common start** through all the conditions, as in [Family 011](../011/ARITHMETIC.md). The trace counts the survivors.

Extend the string one sign at a time. Try $+1$ and retain it if the trace is positive, otherwise take $-1$. Each surviving string has at least one extension. After $m$ steps choose $s(0)=1$ and use $s(j+1)=s(j)h(j)$. The other initial choice gives a half-turn of the same pattern. This uses polynomially many rational operations. The entries of $G,B$ are bounded by $m$, so the determinant and cofactors have $O(m\log(m+1))$ bits. Using a common denominator $2|\det G|$ at each step keeps bit lengths polynomial over $m$ steps.

**Check on all 172 rotation classes.** Form $G,B$ from the integer pair and quartet counts of each representative. With exact rational arithmetic the greedy trace procedure recovered every one of the 170 classes with rank 12. For each reconstructed sign string we appended its negation and compared the least cyclic rotation against the input. The two remaining classes have rank four and period eight. The [harmonic proof](ANCHORED.md) explains how to handle the shorter period.

The same matrices also give every higher sign correlation. Pair the offsets of an even product arbitrarily. For each pair use $s(t+a)s(t+b)=\prod_{a\le j<b}h(t+j)$ with integer representatives $a\le b$. Replace each $h(t+j)$ by $T_j$, take the trace and double it for the full clock. Odd correlations vanish. Thus even the longest counts are encoded in the measurements with one adjacent interval.

## The same choice on a grid of 17 shifts

The [arithmetic experiment](ARITHMETIC.md#choose-the-measurements) needs three fixed tests to recover an introduced shift $b$ modulo 17. **Two adaptive tests suffice using a single shape at different scales.** Put $D=(0,e,7e,4f)$ where $e,f$ are the first two coordinate directions. Projection by $x+5y$ gives the second musical stencil $\{0,1,3,7\}$ modulo 17.

In the unweighted experiment subtract 689 from each four-point sum. The resulting row for $D$, in order from $b=0$ to 16, is

```text
2 3 1 3 2 0 2 4 0 0 1 1 1 0 3 0 1
```

Scaling the stencil by $k$ reads the same row at $b/k$ because scaling the start by $k$ permutes the grid. Here is the complete decoder.

| First result | Possible shifts in order | Next stencil | Second results in the same order |
|---:|---|---|---|
| 0 | 5, 8, 9, 13, 15 | $8D$ | 4, 3, 1, 0, 2 |
| 1 | 2, 10, 11, 12, 16 | $4D$ | 0, 1, 4, 3, 2 |
| 2 | 0, 4, 6 | $4D$ | 2, 3, 1 |
| 3 | 1, 3, 14 | $8D$ | 0, 1, 2 |
| 4 | 7 | Done | — |

The second answers are distinct within each row. One test cannot suffice because its 17 nonnegative permutation counts sum to 24, whereas 17 distinct counts cost at least $0+\cdots+16=136$. A two-query strategy needs a menu of at least three stencils, since a menu of two would also work as a fixed pair. This example attains both bounds. The shift is an experimental variable introduced on the grid. The arithmetic of acquiring measurements from a hidden factorization is a separate question.

## Replay

Run this Python 3.11 standard-library check. It enumerates the 24-step cases and independently sums all 51 grid measurements. The matrix argument above is a written proof. No historical priority or Lean verification is claimed here.

```python
from math import prod
from collections import Counter, defaultdict
from itertools import combinations, permutations, product

def rotate(s):
    return min(s[i:] + s[:i] for i in range(24))

def count(s, offsets):
    return sum(all(s[(t+j)%24] for j in offsets) for t in range(24))

patterns = {rotate(a + tuple(1-x for x in a))
            for a in product(range(2), repeat=12)}
groups = defaultdict(list)
for s in patterns:
    groups[tuple(count(s,(0,d)) for d in range(1,6))].append(s)
assert len(patterns) == 172
assert Counter(map(len,groups.values())) == {1:32, 2:58, 4:6}

assert Counter(len({min(s,rotate(s[::-1])) for s in G})
               for G in groups.values()) == {1:90, 2:6}

def shape(D):
    return min(tuple(sorted((j-i)%12 for j in D)) for i in D)

tests = sorted({shape(D) for D in combinations(range(12),4)})
near = {shape((0,1,i,j)) for i,j in combinations(range(2,12),2)}
assert (len(tests),len(near)) == (43,33)
values = {D:{s:count(s,D) for s in patterns} for D in tests}
pairs = [(s,t) for G in groups.values() for s,t in combinations(G,2)]
assert len(pairs) == 94
mask = {D:sum(1<<i for i,(s,t) in enumerate(pairs) if v[s]!=v[t])
        for D,v in values.items()}
full = (1<<len(pairs))-1
assert not any(mask[a]|mask[b]|mask[c]==full for a,b,c in combinations(tests,3))
menus = [M for M in combinations(tests,4) for a,b,c,d in [M]
         if mask[a]|mask[b]|mask[c]|mask[d]==full]
assert len(menus)==40 and sum(set(M)<=near for M in menus)==4

def separates(G, tests):
    return len({tuple(values[D][s] for D in tests) for s in G}) == len(G)

big = [G for G in groups.values() if len(G)==4]
assert not any(separates(G,[D]) for G in big for D in tests)
two = [M for M in menus if all(any(separates(G,P) for P in combinations(M,2))
                              for G in big)]
assert len(two)==8 and not any(set(M)<=near for M in two)

def first(D, M):
    for G in groups.values():
        parts = defaultdict(list)
        for s in G:
            parts[values[D][s]].append(s)
        if any(not any(separates(B,[z]) for z in M if z!=D)
               for B in parts.values()):
            return False
    return True

J,P,Q,R = (0,1,4,8),(0,1,2,4),(0,1,2,7),(0,1,3,9)
assert first(J,[J,P,Q,R])
assert all(any(first(D,M) for D in M) for M in menus)
U = {0,1,5,8,9,10,11,14,15,16,18,19}
V = {0,3,8,9,10,13,14,16,17,18,19,23}
recording = [rotate(tuple(int((sign*i)%24 in W) for i in range(24)))
             for W in (U,V) for sign in (1,-1)]
assert set(recording)==set(groups[7,4,5,6,7])
assert [(values[J][s],values[P][s]) for s in recording]==[(1,1),(2,0),(1,0),(2,1)]

def determinant(A):
    old = 1
    for i in range(len(A)-1):
        pivot = A[i][i]
        assert pivot
        for j in range(i+1,len(A)):
            for k in range(i+1,len(A)):
                A[j][k] = (A[j][k]*pivot-A[j][i]*A[i][k])//old
        old = pivot
    return A[-1][-1]

for W in (U,V):
    A = [[2*int(t+j in W)-1 for j in range(12)] for t in range(12)]
    assert determinant(A)==870400

D = [(0,0),(1,0),(7,0),(0,4)]
row = [0]*17
for a,b,c,d in permutations(D):
    row[(sum(d)-a[0]-b[1])%17] += 1
answers = []
for shift in range(17):
    for k in (1,4,8):
        total = sum(prod(
            ((x+k*i)%17==0)+((y+k*j)%17==0)+(z==0)
            + ((x+y+z+k*(i+j))%17==shift) for i,j in D)
            for x,y,z in product(range(17),repeat=3))
        assert total==689+row[shift*pow(k,-1,17)%17]
    k = 4 if row[shift] in (1,2) else 8
    answers.append((row[shift],row[shift*pow(k,-1,17)%17]))
assert len(set(answers))==17
print("All checks passed")
```

[Family 008](README.md) · [The harmonic proof](ANCHORED.md) · [Evidence standards](../../METHODOLOGY.md)
