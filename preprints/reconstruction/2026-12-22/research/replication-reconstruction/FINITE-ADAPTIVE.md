# An adaptive construction within one binomial layer

**Graviterra** · Independent composition

[Empty polytopes](FINITE-HELLY.md) · [Gaussian threshold](FINITE-THRESHOLD.md) · [Random blocks](FINITE-UNIFORM.md)

Let $H(d,N)$ be the largest size of a minimal set of rivals hiding one
label under $d$ real additive probes on every nonempty word of length
at most $N$. Write
$$
 P(d,N)=\sum_{j=1}^{\min(d,N)}\binom dj,
 \qquad J_d\sim\operatorname{Bin}(d,1/2).
$$
Here $d,N$ are positive integers. The [empty-polytope equivalence and
parity bound](FINITE-HELLY.md#1-reduction-to-empty-polytopes) give
$H\le P$. The constructions also work when every rival must win
strictly somewhere within the budget.

**Theorem.** Below and up to the middle layer,
$$
 0\le P(d,N)-H(d,N)\le\binom dN
 \qquad (1\le N\le d/2). \tag{1}
$$
At arbitrary budgets the following two estimates hold.
$$
 \begin{aligned}
 0&\le\sup_{N\ge1}
 \left(\Pr(J_d\le N)-\frac{H(d,N)}{2^d}\right)
 \le\frac{\sqrt{2/\pi}+o(1)}{\sqrt d},\\[2mm]
 0&\le\sup_{N\ge1}
 \left(1-\frac{H(d,N)}{P(d,N)}\right)
 =O\!\left(\left(\frac{(\log d)^2}{d}\right)^{1/3}\right).
 \end{aligned} \tag{2}
$$
The first estimate compares the entire transition to the binomial
distribution function. The second controls relative error even when
that distribution function is exponentially small. Both are upper
bounds on the error. Sharpness of the errors is open here.

The idea is to choose a different number of positive coordinates for
each parity pattern. When two such choices interact in a convex
combination, the **shortest** positive prefix controls the budget and
the **longest** controls the remaining binary coordinates.

## 1. An explicit family

Assume $1\le N\le d$. Put $K=\lceil N/2\rceil$. We will prove
$$
 \boxed{\displaystyle
 P(d,N)-H(d,N)\ \le\
 D(d,N):=2^{K-1}-1+
 \sum_{j=1}^{\lfloor N/2\rfloor}\binom{d-j}{N-2j+1}.} \tag{3}
$$
For a binary vector $\pi$ use $|\pi_{>j}|$ for the number of ones
strictly after coordinate $j$. Start with every $\pi$ with
$1\le|\pi|\le N$. Choose the largest $k\in\{0,\ldots,d\}$ such that
$$
 2k-1+|\pi_{>k}|\le N. \tag{4}
$$
The choice $0$ is available and $k\le K$. The expression on the left
increases by one or two at each step. Use the count vector
$$
 c_i(\pi)=
 \begin{cases}
 2-\pi_i,&i\le k,\\
 \pi_i,&i>k.
 \end{cases} \tag{5}
$$
The prefix has entries one or two. The suffix is binary. Keep the
vector if its length $|c|=\sum_i c_i$ is at most $N$, subject to one
extra rule. When the suffix is zero, keep it only if $\pi_1=1$.
Call these zero-suffix vectors terminal. A zero suffix forces $k=K$
by maximality in (4). Every pattern supported on the first $K$
coordinates has $k=K$.

**Count.** Among the $2^K-1$ nonempty patterns supported on the first
$K$ coordinates, exactly $2^{K-1}$ are kept. Indeed $\pi_1=1$ ensures
$|c|\le2K-1\le N$. For a nonzero suffix, the length is
$2k+|\pi_{>k}|-|\pi_{\le k}|$. By (4), rejection occurs precisely when
the first $k$ bits vanish and the suffix has $N-2k+1$ ones. This
requires $1\le k\le\lfloor N/2\rfloor$. Conversely every pattern with
those properties has this exact $k$, since (4) holds with equality.
This accounts for the sum in (3).

## 2. Why no other frequency can enter the hull

The available frequencies are the vectors $y/|y|$ with nonzero
$y\in\mathbb Z_{\ge0}^d$ and $|y|\le N$. If such a frequency lies in
the hull of the selected frequencies, clearing their normalizations
gives
$$
 y=\sum_b t_b c(\pi^b),\qquad t_b>0,\qquad
 \lambda=\sum_b t_b .
$$
We prove that all contributing count vectors coincide. This proves
emptiness, extremality and distinctness of the selected frequencies
at once, since (5) remembers $\pi$ modulo two.

If every summand is terminal, each has first entry one, so $\lambda$
is a positive integer. The first $K$ entries are positive in every
summand, whence $K\lambda\le N\le2K$. If $\lambda=2$, every summand
must have all its first $K$ entries equal to one. If $\lambda=1$,
at each of the first $K$ coordinates the integral average of ones and
twos forces all entries to agree. Both cases give the claim.

Now let some summand be nonterminal. It has a one after coordinate
$K$, since a pattern supported on the first $K$ positions is terminal.
All counts there are binary, so integrality and positivity at that
coordinate give $\lambda\ge1$. Write $k$ and $h$ for the smallest and
largest prefix lengths in the combination.

Suppose $\lambda>1$. A nonterminal summand of prefix length $k$
exists, since all terminal summands have the maximum possible prefix
length $K$. Thus $k<d$.
Each $y_i$ for $i\le k$ is at least $\lambda$, hence at least two.
For **every** summand with prefix length $k$, failure of (4) at
$k+1$ gives
$$
 |\pi^b_{>k+1}|\ge N-2k .
$$
Each of those ones forces a positive integer entry of $y$.
Consequently $|y|\ge 2k+y_{k+1}+|\pi^b_{>k+1}|\ge N+y_{k+1}$.
The budget forces equality throughout. In particular $y_{k+1}=0$,
so $h=k$, since any longer prefix would put a positive entry there.
For each summand its support after $k+1$ must now equal that of $y$
there, with all these positive entries of $y$ equal to one. This
common support is nonempty by nonterminality and $y_{k+1}=0$. At any
of its positions we obtain $1=\lambda$, a contradiction.

Thus $\lambda=1$. Beyond $h$, integrality of an average of bits
forces the bits to agree in all summands. Since (4) at $h$ depends
only on those bits, all summands qualify for $h$ and $k=h$. On this
common prefix, integrality of an average of entries in $\{1,2\}$
again forces equality. This proves (3). ∎

## 3. One layer below the middle

For $d\ge2N$ we have $D(d,N)\le\binom dN$. The cases $N=1,2$ follow
from $D(d,1)=0$ and $D(d,2)=d-1$. For $N\ge3$, (3) gives
$$
 D(d,N)=\binom{d-1}{N-1}+D(d-1,N-2)+2^{K-2}.
$$
Apply induction to the middle term. To finish by Pascal's identity
it suffices that
$$
 \binom{d-1}{N}-\binom{d-1}{N-2}\ge 2^{K-2}.
$$
The ratio of the second coefficient to the first is
$N(N-1)/((d-N)(d-N+1))\le(N-1)/(N+1)$. The difference is therefore at least
$$
 \frac{2}{N+1}\binom{2N-1}{N}
 \ \ge\ \frac{2^N}{N+1}\ \ge\ 2^{K-2}.
$$
The middle bound follows by expanding
$\binom{2N-1}{N-1}=\prod_{i=1}^{N-1}(N+i)/i$. For the last one use
$N+1\le2^{\lfloor N/2\rfloor+2}$, immediate by induction in steps of
two. This proves (1).

## 4. Uniform additive error and the central window

For $N\le d$, the additive error is at most $(D(d,N)+1)/2^d$.
The first term including the added one is exponentially small.
Each summand in (3), after dividing by $2^d$, is
$$
 2^{-j}\Pr(J_{d-j}=N-2j+1).
$$
Here $d-j\ge d/2$. By Stirling's formula the largest mass of $J_m$
is $(\sqrt{2/\pi}+o(1))/\sqrt m$. After multiplication by $\sqrt d$,
the summands are therefore bounded by $C2^{-j}$ uniformly. For each
fixed $j$ the limiting upper bound is $2^{-j}\sqrt{2/\pi}$, even
after taking the supremum over $N$ with that term present. Sum first
over any fixed number of indices and then bound the remaining
geometric tail. This gives the first estimate in (2) for $N\le d$.
For $N>d$ the [large-budget estimate (3)](FINITE-THRESHOLD.md#1-a-family-of-empty-polytopes)
gives exponentially small error.

More precisely, along $N=d/2+s\sqrt d+o(\sqrt d)$ for fixed real $s$,
Stirling's formula at each fixed $j$ gives
$$
 \sqrt d\,\frac{D(d,N)}{2^d}
 \ \longrightarrow\ \sqrt{2/\pi}\,e^{-2s^2}.
$$
Indeed the corresponding mass of $J_{d-j}$ has displacement
$s\sqrt d+o(\sqrt d)$ from its mean, and the same geometric tail
bound applies. This limit describes the loss of the displayed
construction. The optimum may lose less.

## 5. Uniform relative error

Put $a=((\log d)^2/d)^{1/3}$ and take $d$ sufficiently large.

* For $N\ge d/2$ the additive error in (2) gives relative error
  $O(d^{-1/2})$, since $P(d,N)\ge2^{d-1}-1$.
* For $d/2-ad\le N<d/2$ use (1). In the largest $\lfloor1/a\rfloor$
  included layers, consecutive ratios going down are
  $j/(d-j+1)\ge1-Ca$, since $1/a\le ad$. Thus each of these layers
  has size at least a fixed positive fraction of $\binom dN$.
  Dividing (1) by $P(d,N)$ gives relative error $O(a)$.
* For $\sqrt d<N<d/2-ad$ set $\eta=1-N/(d-N+1)$ and take
  $L=\lceil\log(d+1)/\eta\rceil$. Then $L<N/2$. The
  [random-block estimate (2)](FINITE-UNIFORM.md#3-keeping-almost-every-support)
  gives relative error $O((\log d)^2/(N\eta^2))$. Indeed the missed
  tail is at most $(d+1)^{-1}$, and the rounding term in the number
  of blocks contributes at most $2e^{-N\eta/2}$. For $N\le d/4$
  this yields $O((\log d)^2/\sqrt d)=o(a)$. For $N>d/4$ we have
  $\eta\ge a$ and obtain $O((\log d)^2/(da^2))=O(a)$.
* For $N\le\sqrt d$ all $N$-set barycenters together form an empty
  polytope. The lower layers decrease at successive ratios of at
  most $N/(d-N+1)$, so relative error is $O(d^{-1/2})$.

This proves the second estimate in (2). These are written arguments.
They require no monotonicity of $H$ in the budget and make no claim
about a prescribed exit time for the resulting implication.
