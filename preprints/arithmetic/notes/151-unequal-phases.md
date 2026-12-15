# Unequal prime widths and all powers of the smaller prime

Research derivation • 14 December 2026 • developed from the Ultra review

The two reciprocal digits in [note 146](146-odd-cells.md) suffice at each of two levels for equal widths. At unequal widths many powers of the smaller prime may contribute. The number of levels can grow with the input. We show how to retain them all with at most **two binary branching steps on any path** inside each of polynomially many intervals. The conclusion is a certificate with abstention for distinct odd semiprimes of arbitrary widths.

## 1. What the algorithm decides

Write $N=pq$ with unknown distinct odd primes $p<q$, $b=\operatorname{bitlength}(N)$, $1\le i\le j\le b$. Start with the real domain $2<p<\sqrt N$ and $q=N/p$. The algorithm checks polynomially many possible integer divisors directly and removes a collection of short intervals and cut points. If a check splits $N$, use the two primes. Otherwise every actual split remains in the retained domain. An optional size restriction is allowed if it is known to contain the true split.

On the retained domain the algorithm decides exactly whether any real split can give yes and whether any can give no. Exclude phase jumps throughout, since a true odd prime cannot divide a power of two. A single possible outcome gives the integer answer. With two possible outcomes the algorithm abstains. The model after deletions must be specified because a short interval containing no integers may contain a real witness.

At either prime $s$, by [note 01](01-signatures.md), a miss requires **every** floor of
$$
                      f_{k,h}(s)=2^k/s^h,\qquad
                k\in\{i,j\},\quad 1\le h\le b
$$
to be even. Repeated indices need only one copy. Higher powers have zero floor. We focus first on $p$.

## 2. Separating the rates of change

Check all possible divisors through 512 directly. For the rest, put
$$
                D_{k,h}(s)=|f'_{k,h}(s)|=h2^k/s^{h+1}.
$$
Cut into intervals $J=(P,U)$ with $U/P\le1+1/(10b)$, using a geometric mesh. There are $O(b^2)$ initial intervals. Every $D$ varies by a factor below two on one such interval. For each pair of phases with different $h$, remove a neighborhood of radius at least 256 about the positive point at which the rates agree. Round the removed ends outward to integers and test all integers there for divisibility. Each pair has just one such point. Further cut where a ratio of rates crosses 4 or $1/4$. Constant ratios require no cuts. Treat any potential integer divisor at an artificial cut directly. All these operations involve polynomially many cuts.

Now sort the phases by increasing rate on each surviving interval, keeping $P,U$ as its bounds. For any two, the larger rate divided by the smaller is at least $1+256/U$. For differing levels the ratio is a positive integral power of $s/s_0$ or $s_0/s$ on the appropriate side of the removed equality $s_0$. For equal levels the ratio is at least two. Within one index family successive rates are separated by at least $P/2$, since $D_{k,h}/D_{k,h+1}=s h/(h+1)$.

The endpoints can be represented as rational numbers or positive rational powers of rationals. For example phase jumps are roots of $s^h=2^k/m$. Compare endpoints by raising to the product of their exponents' denominators, and compute floors by integer roots or binary search. Mesh powers are rational with polynomial bit length. All later cuts come from the original phase or derivative equations. The representation does not build up a tower of iterated roots.

## 3. Why a single complete even cell suffices

Restrict to any open subinterval where the earlier phases have even floors. Suppose the slowest remaining phase covers a whole open even cell $(2m,2m+1)$. Restrict to the preimage of that cell.

If the next rate is at least four times as large, its phase image has length at least four. It contains a complete even cell. Continue with that cell.

Otherwise the second phase image has length at least $1+256/U$. If it contains a complete even cell continue as before. If it does not, it can contain pieces of at most two even cells and at most one unit of odd cells. One of the even pieces has length at least $128/U$ in the second phase. Choose it. If there is a third phase, among these three at least two share the same index. They cannot be the first two, since their rate ratio is below four. Hence the third rate is at least $P/2$ times the first, and at least $P/8$ times the second. Its image on the chosen piece has length at least
$$
                           (P/8)(128/U)> 4 .
$$
It contains a complete even cell. This restores the initial condition with fewer remaining phases. If only a second phase is left its nonempty even piece already suffices.

Induction gives an open set of simultaneous misses at $p$. Removing finitely many jump points of $q$ cannot destroy it. This uses the two available index families. With additional independent families the third-rate bound would need a replacement.

## 4. When the complete cell is absent

On the current open interval test for a complete even cell of the slowest remaining phase by floors and ceilings. If none exists, its image length is at most three. If no even piece occurs there is no miss along this path. If $D_{k,h}(U)\ge1/8$, the current interval has length at most 24. Test its at most 24 interior integers for divisibility and remove the interval. Otherwise recurse on the at most two even pieces with this phase dropped. Empty lists of phases give a witness. Subinterval boundaries introduced by these pieces are jumps or already checked boundaries.

A genuine branch into two pieces requires that a whole unit of odd cell fit between them. Since the interval is shorter than $P$, it requires $D_{k,h}(P)\ge1/P$. A phase that survives the short-interval cutoff has $D_{k,h}(P)<1/4$, by the factor-of-two variation. Thus every branching phase lies in
$$
                        1/P\ \le D_{k,h}(P)<1/4 .
$$
Each of the two index families has at most one rate there because its rates are spaced by at least $P/2$. This gives at most two branching steps per path and $O(b)$ nodes per initial refined interval. The earlier cutoff $D_{k,h}(U)>3$ permits at most two such rates per family, giving four branching steps. Testing up to 24 integers instead of one improves the bound.

Only the directly searched short leaves are removed during this recursion. Regions where a $p$ miss is impossible stay available for other tests. A full-cell witness occurs on a path disjoint from every later short leaf. The retained real domain is a polynomial list of intervals, and the miss conclusion for $p$ is exact on it.

## 5. The other prime and simultaneous coverage

Since $q>\sqrt N$ and $2^j<2N$, the square phase of $q$ is below two and all higher floors vanish. To find a $q$ miss, remove the part covered by a square **for this test only**. On each remaining interval use the consecutive integers attained by $\lfloor 2^j/q\rfloor$ and test whether one has bits 0 and $j-i$ clear by the mask in [note 146](146-odd-cells.md). A $p$ or $q$ miss makes a no possible.

To find a yes put $x=2^j/q<y=2^j/p$ on each retained interval. A complete odd cell of $x$ suffices because $|dy/dx|=y/x>1$ and therefore $y$ meets an odd cell. Otherwise the $x$ range has length at most three. Split it at the bounded number of first-level jumps of both $q$ phases and at their square thresholds. On a piece covered at $q$, check each of the $O(b)$ monotone $p$ phases separately for intersection with an odd cell. One such intersection suffices. Both tests use the same retained domain. Neither deletes a region needed by the other.

This finishes the polynomial bit bound. The result includes arbitrary width imbalance under the distinct-semiprime assumption. It does not decide which witness corresponds to the divisor when both outcomes survive.

## 6. Stress tests

[The one-integer cutoff](phase-control.csv) and [the 24-integer cutoff](phase-branches.csv) used the same 17,118 accepted short intervals from 18,000 generated trials with $24\le b\le80$. These are tests of the smaller-coordinate recursion. They use the phase index $b$ and a second selected index, without assigning an input product. The independent comparator enumerated integer arguments of the phases, excluding jumps. Of the accepted intervals, 4,307 had such an integer witness. Neither version excluded any of them.

The sharper cutoff excluded 9,883 intervals compared with 8,523 for the first version. Every one of its 6,942 complete-cell stops also gave a nonempty simultaneous open interval by direct intersection with later even cells. Of these, 2,297 had at least three phases remaining and the second rate was less than four times the first. The maximum observed branch depth was one for the sharper cutoff and two for the first version. The proofs allow two and four respectively. For the short leaves the experiment checked the integer phase condition, while an actual decision procedure tests divisibility by the input. No claim about the success frequency on semiprimes follows from this test.
