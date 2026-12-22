# Which restrictions on the weights give finite reconstruction?

**Graviterra** · Independent composition

[Overview](README.md) · [Tensor filtrations](FILTRATIONS.md) · [Normalized examples](NORMALIZATION.md)

For a class of flags allowing every orientation, three questions about
recovering the original members reduce to geometry in $\mathbb R^d$.
The first asks whether a finite list can hide an additional member forever.
The second asks whether a fixed reference list can hide outsiders for
arbitrarily long finite experiments. The third asks whether the length
needed is bounded uniformly over references of a given size.

The answers depend on convex hulls, integer supporting directions, and
finiteness of the allowed spectra, respectively. In particular, **even a
compact set of spectra, each strictly exposed, can admit a fixed pair of
flags with arbitrarily late disagreement.**

These are written arguments. All weights are finite real numbers. Missing
support, represented by $-\infty$, requires separate treatment, as in
[the support criterion](NORMALIZATION.md#5-the-same-support-criterion-for-arbitrary-flags).

## The criterion

Fix a space $V$ of dimension $d\ge1$ over any field and any nonempty set
$\Lambda$ of lists $\lambda_1\ge\cdots\ge\lambda_d$. For every such list
allow every filtration obtained by assigning these weights to a basis of
$V$. In degree $n$ observe, for **all** real thresholds $t$, the sum over
the family of the spaces spanned by adapted basis words of total weight at
least $t$. The same alternative is used across all $n$ slots.

A reference is a finite nonempty set of flags. A competitor is **any**
set of admissible flags, without a cardinality bound. Recovery means
equality of sets, ignoring repetitions. This is stronger than determining
an irredundant subfamily when some members may be hidden forever.

Take the cumulative sums of each spectrum,
$$
 L(\lambda)_k=\sum_{j=1}^k\lambda_j,\qquad X=L(\Lambda)\subseteq\mathbb R^d.
$$
For a nonempty finite $B\subseteq X$, put
$$
 P(B)=\operatorname{conv}(B)-\mathbb R_{\ge0}^d,\qquad
 h_B(a)=\max_{b\in B}a\cdot b.
$$
Its approximation at cost $N$ is
$$
 P_N(B)=
 \bigcap_{\substack{a\in\mathbb Z_{\ge0}^d\\1\le\sum_{k=1}^d k a_k\le N}}
 \{x:a\cdot x\le h_B(a)\}.
$$
The cost counts tensor slots. The sets decrease to $P(B)$. Indeed,
$P(B)$ is closed and convex, and a separating upper bound on it must
have a nonnegative normal because it contains every downward ray from
each member. A strict separator at an exterior point can be approximated
by a nonnegative rational normal, then scaled to integer coordinates.

**Theorem.**

1. Every reference is recovered by all positive degrees if and only if
   $X\cap P(B)=B$ for every nonempty finite $B\subseteq X$.
2. Every reference is recovered by some finite prefix if and only if
   for every nonempty finite $B\subseteq X$ there exists an $N(B)$ with
   $X\cap P_{N(B)}(B)=B$.
3. Assuming the first condition, there is a uniform prefix bound for
   references of size at most $m$, for each $m$, if and only if
   $\Lambda$ is finite. If $\Lambda$ is infinite the bound already
   fails for two reference flags.

The tests in part 2 concern a class of possible spectra. A single
oriented family can be easier to recover. The theorem characterizes what
holds for **every** reference in a class, allowing all orientations.

## Why the spectral conditions are necessary

Fix a common basis. For each $b\in B$ put in the reference every
coordinate permutation of the spectrum $L^{-1}(b)$. This gives at most
$d!\,|B|$ flags.

A basis word with counts $c_1,\ldots,c_d$ has maximal weight over these
permutations when the largest weight is assigned to the most frequent
letter, and so on. Swapping an inverted pair proves this assertion.
Write $c^\downarrow$ for the decreasing rearrangement, append
$c^\downarrow_{d+1}=0$, and put $a_k=c^\downarrow_k-c^\downarrow_{k+1}$.
Then
$$
 \sum_{j=1}^d c^\downarrow_j\lambda_j
 =a\cdot L(\lambda),\qquad
 \sum_{j=1}^d c_j=\sum_{k=1}^d k a_k.
$$
Conversely every nonnegative integer $a$ arises this way.

The reference therefore covers that word up to level $h_B(a)$. Given
$x\in X\cap P_N(B)$, a flag of spectrum $L^{-1}(x)$ in this basis assigns
each word of length at most $N$ a weight at most the covered level.
Since all the cuts are coordinate subspaces, adjoining this flag changes
nothing through degree $N$. For $x\in P(B)$ the same proof works in
every degree. If $x\notin B$ this adds a new member. The reference is
fixed by $B$ even if the hidden candidate varies with $N$. This proves
necessity in parts 1 and 2.

## Why they suffice for arbitrary orientations

Let $B$ be the distinct cumulative spectra in the reference. Call the
candidate $G$ hidden if its cuts are contained in the observed sums at
every tested degree. Write $x$ for its cumulative spectrum.

Score a nonzero multilinear form $T$ on a flag $F$ by the maximum weight
of an adapted basis word on which it is nonzero. A score on $G$ strictly
above every reference score separates the corresponding cut. Scores add
when forms are tensored.

For a nonnegative integer $a$, concatenate $a_k$ alternating $k$-forms
for each $k$, choosing each form nonzero on the first $k$ basis vectors
of $G$. The candidate score is $a\cdot x$. A flag of cumulative spectrum
$b$ scores at most $a\cdot b$, since repeated basis vectors give zero
in an alternating block. Thus hiding through degree $N$ forces
$x\in P_N(B)$, and hiding forever forces $x\in P(B)$.

Under the respective hypotheses, this leaves $x=b$ for some $b\in B$.
If $G$ differs from each of the $s$ reference flags of that type, the
[fixed-type separation proof](FILTRATIONS.md#3-fixed-weights-and-a-sharp-finite-bound)
provides a form $T$ in $q\le 1+(s-1)(d-1)$ slots beating them all when
$d\ge2$. In dimension one the spectrum already determines the flag.

Suppose there are other types. Part 2's condition implies part 1's, and
the latter applied to $B\setminus\{b\}$ gives a nonnegative integer
normal strictly exposing $b$ among $B$. Use the alternating construction
for that normal. It gives a form $U$ with no disadvantage against the same
type and an advantage of at least some $\delta>0$ against every other
type. Let $M$ bound the absolute values of all weights in the reference.
No other type can beat $G$ on $T$ by more than $2qM$. Hence
$T\otimes U^{\otimes r}$ beats every reference when $r\delta>2qM$.
If there are no other types, $T$ alone suffices.

The degree needed for this last step depends only on the spectra and
their multiplicities. It is independent of the orientations. Thus every
competing flag must belong to the reference. A proper nonempty subfamily
is excluded by applying the same argument to that subfamily and a missing
member. For part 2 take the maximum over the finitely many subfamilies.
The empty competitor is excluded at degree one by a sufficiently low
threshold. This proves both sufficiency statements.

## Why uniformity is equivalent to finiteness

If $\Lambda$ is finite and part 1 holds, then for every $B$ one integer
separator for each $x\in X\setminus B$ suffices in part 2. For a fixed
$m$ there are only finitely many possible multisets of reference spectra.
The orientation-independent bounds above give a common prefix.

Suppose instead that $\Lambda$ is infinite. Fix $N$ and take a sequence
of distinct admissible spectra. There are finitely many count vectors
$c\in\mathbb Z_{\ge0}^d$ with $1\le\sum c_j\le N$. For each in turn,
pass to an infinite subsequence on which $c\cdot\lambda$ is monotone,
using the monotone subsequence theorem. The direction can depend on $c$.
Choose three spectra in sequence order from the final subsequence.
On every test, the middle score is at most the larger of the two endpoint
scores. Assign the three spectra in the same basis, in sorted order.
The two endpoints hide the middle flag through degree $N$. Under part 1
it must eventually become visible. This proves part 3.

### Rational directions give a finite prefix

Assume part 1. If each finite $B$ is contained in a translate of
$\alpha\mathbb Q^d$ for some $\alpha>0$ depending on $B$, part 2 follows.
Indeed after translation and rescaling the downward hull is a rational
polyhedron. One can eliminate the convex combination coefficients from
$x\le\sum_b t_b b$, $t_b\ge0$, $\sum_b t_b=1$ to get a finite rational
half-space description. Every nontrivial upper normal is nonnegative.
Returning to the original coordinates preserves the normals up to scale,
and tightening each bound to $h_B(a)$ preserves $P(B)$. Clearing
denominators gives $P_N(B)=P(B)$ for some finite $N$.

In particular, rational spectra satisfying part 1 always give a finite
prefix for each fixed family. For example take cumulative spectra
$(t,-t^2)$ for rational $1\le t\le2$. The positive normal $(2t,1)$
strictly favors its own point, so part 1 holds. Each fixed reference
admits a finite prefix, while part 3 rules out a uniform bound.

## A compact class with a fixed pair and arbitrarily late disagreement

In dimension three work in cumulative-sum coordinates. Define
$$
 x=(10,10,0),\quad \delta=(1,\sqrt2,-\sqrt3),\quad
 u=(1,-1,0),\quad v=(0,0,-1),
$$
$$
 y=x+\delta,\qquad z_t=x+t\delta+t^2u+t^3v,\qquad
 X=\{x,y\}\cup\{z_t:0<t\le1/4\}.
$$
The set is compact since $z_0=x$. Every point is a valid cumulative
spectrum. Its first coordinate exceeds the difference of the second
and first, which exceeds the difference of the third and second.
For example these three weights lie respectively in $[10,11]$,
$[-1,1]$ and $(-\infty,-10]$.

**Every point is strictly exposed.** For $0<t\le1/4$ take a normal
$n_t$ satisfying
$$
 n_t\cdot\delta=-t^2/2,\qquad n_t\cdot u=7t/4,\qquad n_t\cdot v=-1.
$$
Its entries are positive. The third is one, the second is
$(\sqrt3-7t/4-t^2/2)/(1+\sqrt2)$, and the first exceeds the second
by $7t/4$. Its score on the curve relative to $x$ is
$$
 n_t\cdot(z_s-x)=-t^2s/2+7ts^2/4-s^3.
$$
The derivative has zeros $t/6$ and $t$. The unique maximum on
$[0,1/4]$ occurs at $s=t$, with value $t^3/4>0$, while $y$ scores
below $x$. For the endpoints choose normals with $n\cdot u=0$,
$n\cdot v=-1$ and $n\cdot\delta=\pm\varepsilon$ for small positive
$\varepsilon$. Both are positive. The negative choice exposes $x$,
and the positive one exposes $y$ since $\varepsilon s-s^3<\varepsilon$
on the interval. Thus part 1 holds for this whole class.

**A fixed pair defeats every finite prefix.** Use one basis and assign
the spectra of $x,y,z_t$ in sorted order. A nonempty word with counts
$c$ scores on cumulative coordinates by dot product with
$$
 a=(c_1-c_2,c_2-c_3,c_3).
$$
This is a nonzero integer vector. Rational independence of
$1,\sqrt2,\sqrt3$ implies $a\cdot\delta\ne0$. If the sign is positive,
$y$ beats $z_t$ for all sufficiently small positive $t$, by continuity
at zero. If it is negative, $x$ beats $z_t$ by the negative first
derivative. For each $N$ only finitely many counts are tested, so a
single $t>0$ works for all words through degree $N$.

The two fixed flags therefore hide distinct outsiders through arbitrarily
long prefixes. Every one of those outsiders eventually changes a cut.
The limiting point $x$ is already a reference member. This phenomenon
requires neither a permanently hidden additional member nor varying
orientations. It comes from a direction of approach on which no
nonzero integer count test ties the two reference scores.
