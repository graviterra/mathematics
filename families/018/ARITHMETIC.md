# When does a count still identify the ring?

**Five fixed references identify the ideal 72-carbon ring even if the counting rule has an unknown common margin between 0 and 4 Å².** Four suffice if the last reference can depend on the first three answers. The answers also identify which of three ranges contains the margin. A tie in the middle range shows exactly where the original arithmetic decoder breaks.

There are two connections with [arithmetic reconstruction](../020/).

* In the 72-carbon model a table of products of independent counts determines the multiplicities of hidden directions. The proof uses the same cancellation that extracts $17^4$ in the seven-prime example.
* In the separate [three-arm construction](#one-ring-for-a-boolean-count), **one exact count of optimal assignments suffices to factor a supplied integer**. The ring has polynomial size in the bit length. Its best error is known in advance. The cost of obtaining the count remains open.

The first result uses the [archived ideal geometry and numerical audit](../../verification/packages/universal-gauge.zip). The second uses a family of arbitrarily large rings with specified long-range observations. Both concern labelled mathematical models.

## Three ranges for the 72-carbon ring

Use the [original squared-distance comparison](README.md) through eight bonds. Given words $w,v$, let $D(w,v)$ be the minimum worst error over hydrogen exchanges. Count every exchange whose error is at most $D(w,v)+\tau$. Keep one margin $\tau$ in Å² for all comparisons. Words are 12-bit integers with site 0 least significant. Complementing every bit gives the same class.

For distinct classes write $D=D(w,v)$, independent of the pair. Let $s_a(i,j)$ be the squared distance in ideal word $a$ with the archive's atom numbers. The two breakpoints are

$$
\begin{aligned}
\alpha &= |s_0(82,91)-s_0(83,90)|-D,\\
\beta  &= |s_0(82,94)-s_1(82,94)|-D.
\end{aligned}
$$

Their floors in units of $10^{-12}$ Å² are $479116331129$ and $3462136402271$. These expressions specify which interval includes a tie.

| Fixed panel | $0\le\tau<\alpha$ | $\alpha\le\tau<\beta$ | $\beta\le\tau\le 4$ |
|---|---:|---:|---:|
| Original five references | 2,048 | 2,047 | 1,991 |
| New five references | 2,048 | 2,048 | 2,048 |
| Original seven flips | 2,048 | 2,048 | 2,047 |
| Replace flip 1 with 336 | 2,048 | 2,048 | 2,048 |
| Eleven rotated probes | 2,048 | 2,048 | 2,048 |

An entry counts distinct answer vectors on the 2,048 representatives $0,\ldots,2047$. References compare $w$ to a fixed $v$. Flips compare $w$ to $w\oplus v$. The original five references $458,238,2006,483,1976$ tie on 169 and 2033 in the middle range. The original seven flips $480,1,62,264,4,2032,1921$ tie on 597 and 1317 in the last.

**The range itself is recoverable.** Use the five references $1232,74,1016,1985,303$, or replace 1 with 336 among the seven flips. Pool the three columns for each of these panels and for the eleven probes. Each gives 6,144 different vectors for 6,144 pairs of a class and a range.

### Choosing the last comparisons after seeing the first answers

For each initial sequence below, group all 6,144 possibilities by their answer vectors. For a group of size greater than one, try the listed endings in order on the model. Use the first whose answers separate all members of the group. Only that ending is queried.

| Comparison | Initial sequence | Available endings | Groups needing an ending | Largest group |
|---|---|---|---:|---:|
| References | $1232,1016,303$ | Any one of $1664,1973,1979,1435,1667,541,154,162,190,530,512$ that separates the group | 1,289 | 13 |
| Flips | $480,62,1921,4$ | $(264,2032)$, $(96,248)$, $(255,960)$, $(256,2040)$, $(1020,2040)$ | 769 | 8 |

Every group has such an ending, as checked below. **All four worst-case bounds are sharp.** Any strategy for the enlarged problem works in particular for $\tau=0$. The [original finite lower bounds](README.md#how-many-comparisons-identify-the-pattern) therefore still require five fixed or four adaptive references, and seven fixed or six adaptive flips. The behavior beyond 4 Å² remains open here.

### How the transfer matrices change

Put $d=w\oplus v$. On an edge $j,j+1$ modulo 12, use the cut column when $d$ changes. Otherwise use the level column if $w$ stays constant and the slope column if it changes. Read $(a,b,c,d)$ in row-major order as a two-by-two matrix.

| Margin | Cut | Level | Slope |
|---|---|---|---|
| $[0,\alpha)$ | $(8,0,0,0)$ | $(8,4,4,2)$ | $(8,4,4,0)$ |
| $[\alpha,\beta)$ | $(8,0,0,0)$ | $(8,8,8,8)$ | $(8,8,8,0)$ |
| $[\beta,4]$ | $(8,8,8,0)$ | $(8,8,8,8)$ | $(8,8,8,0)$ |

For distinct classes the answer is the trace of the cyclic product. For equal classes it is one throughout.

**Finite proof.** The [archive](../../verification/packages/universal-gauge.zip) gives the ideal coordinates, the optimum $D$, and the coverage argument in `docs/papers/ring-motion-manuscript/universal-gauge-ideal.md`. Take sites 3 through 13 and their translates by multiples of six around the circle. Number the exchange bits of each patch 0 through 10. XOR the first five bits with the first lift's change bit and the last five with the second lift's change bit. The replay below checks all 16 ordered pairs of two-lift patterns and all $2^{11}$ masks per pair, using the archive's exact comparisons.

1. Bits 1 and 9 must be zero. The two neighboring patches therefore force bits 3 and 7 to zero as well.
2. After imposing these four zeros, toggling bits 0 and 10 independently preserves admissibility. The adjoining patches count those bits. With bits 2 and 8 fixed as the two states, count the settings of bits 4, 5 and 6. These are the four matrix entries.
3. All radius-eight readings affected by an excess swap at a lift occur inside some patch. Other readings satisfy the archived wider reflection bound $D$. Thus the conditions glue by sharing one bit at each lift. Summing over cyclic states gives the trace.
4. Check the two ends of each interval, using strict admissibility at an excluded upper end. Admissible sets are nested. Equal endpoint counts at each state force equality of the sets in between. For equal classes the separate test at absolute threshold 4 leaves a single local mask per patch, and the exact global exchange exists.

The neighboring patches matter. For the all-zero local pair, increasing the threshold from $D$ to just below $D+\alpha$ raises the number of local masks from 200 to 288. Exactly 72 survive step 1 at each end. The first change in a whole-ring answer occurs at $\alpha$.

### A margin that protects the counts after rounding

Suppose each atom in each frame moves at most $0.001$ Å in Euclidean distance. This includes rounding each ideal coordinate once to the nearest $0.001$ Å. Keep the same measured pairs. **Counting within $0.2$ Å² of the new optimum recovers exactly the original optimal masks** for every comparison.

Every ideal measured length is at most $8\cdot1.54=12.32$ Å by the bond path, also after a hydrogen exchange. A move of at most $\delta$ per atom changes a distance by at most $2\delta$, hence its square by at most $4\cdot12.32\delta+4\delta^2$. Allowing both frames, each mask cost and the optimum change by at most

$$
 \eta=8\cdot12.32\delta+8\delta^2=0.098568\text{ Å}^2
 \qquad (\delta=0.001\text{ Å}).
$$

The excess above the optimum changes by at most $2\eta$. Original optimizers therefore pass. Every other original mask has excess at least $\alpha$, and $0.2+2\eta<\alpha$. This argument requires a bound on the final coordinates. Rounding intermediate constructions may accumulate a larger displacement.

### Where a histogram loses information

For distinct classes in the first two ranges, delete every vertex touching a cut, and keep the slope edges between the surviving vertices. Retain isolated vertices. Distinctness gives at least two cuts touching at least three vertices, so only paths remain. Write $\lambda_1,\ldots,\lambda_s$ for their sizes in vertices and $f=\sum_i\lambda_i$. In the first range the count is

$$
  2^{36-2f}\prod_i q_{\lambda_i},\qquad
  q_0=1,\quad q_1=5,\quad q_t=4(q_{t-1}+q_{t-2})\quad(t\ge2).
$$

The [archived histogram theorem](../../formalizations/THEOREMS.md#family-018) uses fresh odd prime divisors of the corresponding Pell numbers to recover the entire partition for $f\le9$.

In the middle range every allowed transition has weight 8. A slope forbids consecutive ones. On $t$ vertices, splitting according to the last bit gives $F_{t+2}$ possibilities, with $F_0=0,F_1=1$ and $F_{i+2}=F_{i+1}+F_i$. Thus the count is $8^{12}\prod_i F_{\lambda_i+2}$. Now $F_6=F_3^3=8$. The loss occurs on the ring itself.

| $(w,v)$ | Paths | First range | Middle range |
|---|---|---:|---:|
| $(10,3402)$ | $4$ | 150,323,855,360 | 549,755,813,888 |
| $(0,2720)$ | $1,1,1$ | 134,217,728,000 | 549,755,813,888 |

In the last range even a cut permits either endpoint to be one. Only joint level edges allow two ones together. This explains why the old path decomposition stops applying.

## Which hidden directions survive multiplication?

Leave just the four edges $i-1,i,i+1,i+3$ uncut by choosing a relative flip. The rotations of 2718 do this. The first two transfer rules leave just two free neighboring vertices at edge $i$. Their contribution depends on whether the two signs agree.

| Count for one probe | Equal, $a$ | Different, $b$ | $a/b$ |
|---|---:|---:|---:|
| First range | $2^{32}\cdot25$ | $2^{32}\cdot24$ | $25/24$ |
| Middle range | $2^{36}\cdot4$ | $2^{36}\cdot3$ | $4/3$ |

For example, dividing a first-range answer by $2^{32}$ and taking parity reveals equality. Raw parity is always zero. In the middle range the informative bit has changed position and polarity. Eleven such probes read a spanning path and recover the signs up to a common reversal. In the last range the first two formulas cease to hold, and the eleven-probe claim in the table rests on enumeration.

**Product theorem.** Let $v_1,\ldots,v_m$ be a list in $\mathbb F_\ell^k$, with $\ell$ prime and $k\ge2$. For each $z$ suppose comparison $i$ returns $a$ if $v_i\cdot z=0$ and $b$ otherwise, with fixed $a>b>0$. Receive only the product $C_z$ of those $m$ counts. For $w\ne0$ write $m_w$ for the number of list entries on the line $\mathbb F_\ell w$ excluding zero, counting repetitions. Then

$$
\boxed{\displaystyle
\frac{\big(\prod_{w\cdot z=0} C_z\big)^\ell}{\prod_z C_z}
      =\left(\frac ab\right)^{\ell^{k-1}(\ell-1)m_w}.}
$$

For fixed $m$ two lists yield identical tables exactly when all these multiplicities agree.

**Proof.** Put $h_z=\#\{i:v_i\cdot z=0\}$. Then $C_z=b^m(a/b)^{h_z}$. The common factor cancels. Zero rows hit everywhere and cancel too. A nonzero row hits $\ell^{k-1}$ times overall. Inside the chosen plane it hits $\ell^{k-1}$ times if proportional to $w$ and $\ell^{k-2}$ otherwise, by the ranks of the two forms. This proves the formula and determines each $m_w$ by comparing integer powers for rational ratios. Conversely

$$
 m-h_z=\sum_{w\cdot z=1}m_w .
$$

Every missing line has one representative with dot product one. The identity includes $z=0$. It recovers the entire table. The number of zero rows is $m$ minus the sum over one representative of each line.

For any field order here a single test can be encoded by setting one sign bit to $[v_i\cdot z\ne0]$ next to a fixed zero. For binary rows there is a shared-word version. Take labels $x_j\in\mathbb F_2^k$ around the twelve sites, set $w_j(z)=x_j\cdot z$, and probe all twelve edges. The rows are $v_j=x_j+x_{j+1}$. A prescribed list occurs in this construction exactly when it sums to zero, by integrating the differences from $x_0=0$. Each factor in $C_z$ counts an independent comparison. Sharing a single optimizing exchange mask between comparisons would change the problem.

**Example and ambiguity.** Use the [seven labels of the prime example](../020/) followed by two more copies of 111 and three zeros.

```text
100 011 111 001 110 010 101 111 111 000 000 000
```

They sum to zero. In binary order from 000 to 111 the hit counts are $(12,6,6,8,6,8,8,6)$. For $w=111$ the exponent is $12+3\cdot8-4\cdot6=12$, so $m_{111}=3$. Interchanging positions 4 and 7, numbered from zero, preserves every product. It separates the adjacent copies of 111, so even rotations and reversal cannot identify the two lists.

This is the cancellation in [note 196](../../preprints/arithmetic/notes/196-interval-masses.md) with a common factor $a/b$ per hit. There the individual ratios are the prime powers $p^e$, giving their product on a line. Common ratios recover how many rows lie there. Supplying the labelled tests already requires information about those rows.

**Error bound.** Let $r=\log(a/b)$. An additive error of size at most $\epsilon$ in every $\log C_z$ changes the decoded real value of $m_w$ by at most $2\epsilon/r$. Indeed the weights in the log contrast are $\ell-1$ on the plane and $-1$ elsewhere. Their absolute sum is $2\ell^{k-1}(\ell-1)$. Rounding succeeds for $\epsilon<r/4$, even with an unknown common log gain. As in [note 194](../../preprints/arithmetic/notes/194-direction-contrast.md), arbitrary additive terms missing a coordinate also cancel when every entry of $w$ is nonzero.

Now allow only a common log gain and bounded errors. For independent comparisons the bound with unknown gain is sharp. Replace a single zero row by $w$ and add $r/2$ to the new gain. The two arrays differ by $r/2$ in absolute value everywhere. Their midpoint is compatible with either at error $r/4$. For the shared binary cycle, $h_z$ is even since changes around a circle occur in pairs. Subtract the reading at zero and round the inferred number of misses to the nearest even integer. The sharp bound improves to $\epsilon<r/2$. Replacing two zero rows by two copies of $w$ and shifting the gain by $r$ gives the matching ambiguity.

The restriction on the gain matters. In two binary coordinates replace three zero rows by $10,01,11$. Both lists can occur on a cycle because each sums to zero. If arbitrary functions of individual coordinates are allowed as additional errors, they can absorb the changes from $10$ and $01$. The remaining change comes from $11$ alone. The midpoint construction again gives ambiguity at $r/4$.

## One ring for a Boolean count

The construction now changes to the three-arm ring in the archive. Each of four methyl sites per graph vertex admits three cyclic shifts. We observe one designated arm per site in two fixed frames, using exactly the listed pairs, which may be far apart on the ring. Use squared distances and bond-length ratio $\rho=1/2$.

**Counting reduction.** For a Boolean circuit $P$ on $s$ input bits, write $W$ for the number of inputs it accepts. There is a polynomial-size ring with best error $2/3$ and exactly

$$
                       6(1+W)
$$

optimal cyclic assignments. This includes $W=0$ and $s=0$.

### Keeping one coloring per accepting input

Replace $P$ by the circuit on $(u,x)$ accepting precisely

$$
 (u=0\ \land\ x=0^s)\quad\lor\quad (u=1\ \land\ P(x)).
$$

The first branch supplies exactly one extra input, even for the empty string. Write the circuit with AND and NOT gates. Use a shared triangle whose vertices name colors $0,1,2$. First fix their colors in this order. Restrict any Boolean wire to $\{0,1\}$ by connecting it to 2. Pin a constant or the final output by also connecting the wire to the opposite Boolean color. Use a separate wire for each primary input, including unused inputs. NOT needs an edge between input and output.

For AND with inputs $x,y$ and fresh output $z$, introduce five fresh vertices $g,k,h,t,s'$.

* Join $y,g,k$ in a triangle with $g\in\{0,2\}$ and $k\in\{1,2\}$.
* Give $h\in\{0,2\}$ edges to $x,y$. Join unrestricted $t$ to $x,g,h$.
* Join $h,z,s'$ in a triangle with $s'\in\{1,2\}$.

Each two-color domain costs one edge to the excluded palette color. The four rows give all possibilities.

| $x$ | $y$ | $g$ | $k$ | $h$ | $t$ | $s'$ | $z$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 0 | 2 | 1 | 2 | 1 | 1 | 0 |
| 0 | 1 | 0 | 2 | 2 | 1 | 1 | 0 |
| 1 | 0 | 2 | 1 | 2 | 0 | 1 | 0 |
| 1 | 1 | 0 | 2 | 0 | 2 | 2 | 1 |

The first triangle forces $g,k$. A zero input forces $h=2$. On $11$, taking $h=2$ would leave no color for $t$, so $h=0$. The remaining choices are forced. This also covers a repeated input. [ArithmeticGate.lean](../../formalizations/lean/TetraStereo/Combinatorics/ArithmeticGate.lean) treats the truth table and uniqueness of this local extension with the palette fixed.

Following the circuit in order gives exactly one extension for every accepted input after pinning the output to 1. Releasing the palette colors multiplies by $3!=6$. Every gate shares the same palette.

### Why the colorings are precisely the optimizers

Number the graph vertices $0,\ldots,n-1$ and list each edge once in either orientation. The palette gives $n\ge3$. The archived `Tripod.ring_reduction` gives a simple $616n+4$-vertex scaffold, $4n$ methyl sites and $3n+|E|$ readings. The two outer copy edges of each four-site chain cost $2/3$ when the selected colors agree and $4/3$ otherwise. The middle edge costs 0 for equality and 2 otherwise. Edges between chains cost 0 for inequality and 2 otherwise.

Thus a coloring reaches the unavoidable $2/3$ and precisely the proper colorings do so. Existence follows from the extra branch. The archived `Tripod.ringEquiv` applies at the included lower endpoint of the squared-error window, and `Tripod.ring_exact` gives the optimum dichotomy. There is one cyclic shift per designated color. If all six permutations are counted at each site the result acquires the factor $2^{4n}$ from the unused labels.

The next possible error is attained at $4/3$ by setting each chain to $0,0,0,1$. Every margin in $[0,2/3)$ therefore preserves the count and the upper endpoint adds assignments. If each assignment cost changes by at most $\eta<1/6$, a margin of $1/3$ above the perturbed optimum recovers exactly the old optimizers. They lie within $2\eta$ and all other costs are at least $2/3-2\eta$ above the new optimum.

## Reading prime factors from one optimum count

Here is a direct use of the short runs in [note 201, section 3](../../preprints/arithmetic/notes/201-avoidance-slope.md). Let $N>1$ have $b$ bits. Remove and record all powers of primes at most $b$ by trial division. Write $M$ for the remainder. If $M=1$ the factorization is complete. Otherwise form the public predicates counting

$$
 A_j=\#\{0\le x<M:\ \gcd(M,\prod_{i=0}^{j-1}(x+i))=1\},
                 \qquad 0\le j\le b.
$$

Use a fixed-width binary index $j$, a $b$-bit integer $x$ and $b^2$ more input bits. Reject invalid indices and $x\ge M$. Require the predicate above and all but the first $bj$ extra bits to be zero. Thus exactly $bj$ bits are free in branch $j$. Comparison, modular multiplication and a bounded Euclidean algorithm have polynomial-size Boolean circuits. For example two nonterminal divisions at least halve the larger remainder, so a fixed linear number of rounds suffices with a halt flag.

The number accepted is $W=\sum_{j=0}^b A_j 2^{bj}$. Every $A_j\le M<2^b$. From the one optimal count divide by six, subtract one and read its base-$2^b$ digits. No carries mix the counts.

**Decoding.** For $p^e\parallel M$, the $j$ forbidden residues modulo $p$ are distinct since $p>b$. There are $p^{e-1}(p-j)$ good starts locally. The Chinese remainder theorem gives values at $0,\ldots,b$ of

$$
                 A(T)=M\prod_{p\mid M}(1-T/p).
$$

Its degree is at most $b$. Interpolate and divide by the leading coefficient to get $Q(T)=\prod_{p\mid M}(T-p)$. For an integer $t$ every coefficient of $Q(t+X)$ is nonnegative exactly when $t$ is at least the largest root. In one direction expand the factors. In the other direction a larger root would give a positive zero of a monic polynomial with nonnegative coefficients. Binary search $[1,M]$, divide out the recovered linear factor and repeat until the polynomial is constant. Repeated division of $M$ gives the prime exponents.

All postprocessing has polynomial bit cost. The count has $O(b^2)$ bits. Lagrange interpolation on consecutive integers can use common denominator $b!$, and the translated products of at most $b$ linear factors with constants of magnitude at most $M$ have polynomial bit length. The construction uses a polynomial number of gates and graph edges, with the fixed ring coordinates of the archive. The exponential step in direct enumeration is still present in supplying the multiplicity.

**Example.** For $143$ the nine digits in increasing order are $143,120,99,80,63,48,35,24,15$. The optimal count is $1\,670\,642\,688\,211\,369\,120\,608$. The interpolated polynomial $T^2-24T+143$ yields 13, then 11.

Two weaker observations use the same circuit construction.

* For odd $N>1$, take a nonzero character of odd prime order with squarefree conductor coprime to $N$, as in [note 202](../../preprints/arithmetic/notes/202-period-parity.md). For its monic integer period polynomial $F$, count $0\le x<N$ with $\gcd(F(x),N)>1$. If $\gcd(N,\operatorname{disc} F)=1$, the parity of $W$ gives the bit that some prime dividing $N$ lies in the character kernel. A larger gcd already certifies a hit. Dropping that check can change the answer.
* For [note 292](../../preprints/arithmetic/notes/292-first-endpoint.md), use $0<x<N/E$, $\gcd(x,N)>1$ and a designated residue modulo $qK$. The inputs $179129$ and $120377$ with $E=8,q=3,K=4$ have the same first-endpoint parity vector. At residue zero the exact counts are 159 and 101, giving 960 and 612 cyclic optimizers. Losing information on passing to parity is compatible with exact recovery of the binary projection proved in that note. The two inputs are different integers.

## Evidence and replay

The [original declarations](../../formalizations/THEOREMS.md#family-018) separate the conditional trace law from its ideal-coordinate replay. In [ArithmeticGauge.lean](../../formalizations/lean/TetraStereo/Combinatorics/ArithmeticGauge.lean), `edge_bit`, `pooled_identity` and `pooled_iff` treat the isolated bit, product and histogram equivalence under the first transfer law. The changed matrices and panel sizes are finite checks. The circuit construction and factor decoder above are written arguments using the archived spatial results. No efficient measurement or polynomial-time algorithm for the optimum count is assumed.

From the mathematics repository root, run this read-only check with Python 3.10 or later. It imports the archived arithmetic directly. The printed floors, panel sizes, joint totals and integer example should reproduce the numbers above. The gate check enumerates the possible local extensions. The integer example evaluates its predicates directly and applies the proven counting formula.

```bash
PYTHONPATH=verification/packages/universal-gauge.zip/tools python3 -B - <<'PY'
from itertools import product
from math import gcd, prod
import ring_ideal_exchange_audit as r

L = [r.local(i) for i in range(4)]
D = r.upper(r.envelope(r.ideal(0)), r.compare_squared)[8]
A = L[0][82,91], L[0][83,90]
B = L[0][82,94], L[1][82,94]
def plus4(d):
    return r.add(r.difference(d), r.constant(4*r.DEN**2)), r.ZERO
for g in A,B:
    delta = r.sub(r.difference(g),r.difference(D))
    print(r.floor_ticks((delta, r.ZERO), 'squared'))
cut, level, slope = r.CUT, r.LEVEL, r.SLOPE
u, v = (8,8,8,8), (8,8,8,0)
stages = [{cut:cut, level:level, slope:slope},
          {cut:cut, level:u, slope:v}, {cut:v, level:u, slope:v}]
for a,b in product(range(4),repeat=2):
    T = r.tests(L[a],L[b])
    def masks(g):
        return r.allowed(T,8,g,r.compare_squared)
    d = a^b
    if d in (0,3):
        assert masks(plus4(r.ZERO_GAP))[1].bit_count()==1
    block = 31*(d&1)+1984*(d>>1)
    for j,(lo,hi) in enumerate([(D,A),(A,B),(B,None)]):
        ends = masks(lo)[1], masks(hi)[0] if hi else masks(plus4(D))[1]
        if a==b==j==0:
            assert tuple(bits.bit_count() for bits in ends)==(200,288)
        for bits in ends:
            S = {m^block for m in r.WORDS if bits>>m&1}
            assert all(t&514==0 for t in S)
            S = {t for t in S if t&650==0}
            assert all(t^1 in S and t^1024 in S for t in S)
            mat = tuple(sum(t&1025==0 and 2*(t>>2&1)+(t>>8&1)==i
                            for t in S) for i in range(4))
            assert mat==stages[j][r.transfer(a,b)]
def count(w,x,M):
    if w^x in (0,4095):
        return 1
    a,b,c,d = 1,0,0,1
    for i in range(12):
        def pair(z):
            return (z>>i&1)+2*(z>>((i+1)%12)&1)
        p,q,s,t = M[r.transfer(pair(w),pair(x))]
        a,b,c,d = a*p+b*s,a*q+b*t,c*p+d*s,c*q+d*t
    return a+d
refs = [458,238,2006,483,1976]
flips = [480,1,62,264,4,2032,1921]
probes = [((2718<<i)|(2718>>(12-i)))&4095 for i in (10,11,*range(9))]
panels = [(refs,False),([1232,74,1016,1985,303],False),(flips,True),
          ([480,336]+flips[2:],True),(probes,True)]
joint = [set() for _ in panels]
for M in stages:
    sizes = []
    for i,(panel,rel) in enumerate(panels):
        rows = {tuple(count(w,w^v if rel else v,M) for v in panel)
                for w in range(2048)}
        sizes.append(len(rows))
        joint[i].update(rows)
    print(*sizes)
print(*(len(joint[i]) for i in (1,3,4)))
for w,x in [(10,3402),(0,2720)]:
    print(*(count(w,x,M) for M in stages[:2]))
for w,x,panel,rel,M in [(169,2033,refs,False,stages[1]),
                         (597,1317,flips,True,stages[2])]:
    assert all(count(w,w^v if rel else v,M)==count(x,x^v if rel else v,M)
               for v in panel)
def adaptive(prefix,menu,rel):
    groups = {}
    def query(w,M,seq):
        return tuple(count(w,w^v if rel else v,M) for v in seq)
    for M in stages:
        for w in range(2048):
            groups.setdefault(query(w,M,prefix),[]).append((w,M))
    tied = [g for g in groups.values() if len(g)>1]
    for g in tied:
        assert any(len({query(w,M,s) for w,M in g})==len(g) for s in menu)
    print(len(tied),max(map(len,tied)))
last = [1664,1973,1979,1435,1667,541,154,162,190,530,512]
adaptive([1232,1016,303],[(v,) for v in last],False)
adaptive([480,62,1921,4],[(264,2032),(96,248),(255,960),(256,2040),(1020,2040)],True)
for x,y in product(range(2), repeat=2):
    Z = [z for g,k,h,t,s,z in product((0,2),(1,2),(0,2),range(3),(1,2),(0,1))
         if len({y,g,k})==len({h,z,s})==3 and h not in (x,y) and t not in (x,g,h)]
    assert Z==[x*y]
for n in (179129,120377):
    print(sum(gcd(x,n)>1 for x in range(12,(n-1)//8+1,12)))
n = 143
a = [sum(gcd(n,prod(range(x,x+j)))==1 for x in range(n)) for j in range(9)]
print(a,6*(1+sum(c<<(8*j) for j,c in enumerate(a))))
PY
```

[Family 018](README.md) · [Family 020](../020/) · [How to read the evidence](../../METHODOLOGY.md)
