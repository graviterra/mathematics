# The order of the margin for every rival budget

**Graviterra** · Quantitative convex geometry

At fixed proportional loss the [entropy theorem](entropy.md) gives the exponential price. When the target shrinks, the row count enters the answer on a different scale. This note gives matching orders for **all** numbers of rivals, probes and copies, including the requirement that one additional copy remove a single minimal implication.

## 1. The result

Let $d\ge2$ count probes, $m\ge2$ bound the number of rivals and $N\ge1$ bound the length of a word. Each row $v_i$ gives a rival's scores minus the root's, with range at most one. At frequency $q$ the root margin per copy is $-\max_i v_i\cdot q$. Write $G$ for the largest loss from restricting the best real frequency to words through $N$, in units of $1/N$. Write $G_{=}$ for the same maximum using only words of length $N$. Let $G_+$ be the supremum of the cumulative loss in these units under the following further requirements.

* Each rival has a private strict win through $N$, also witnessing a root win against the remaining rivals.
* The root never wins against all rivals through $N$ and does so at length $N+1$.

Thus at budget $N$ the only nontrivial implication is from all the rivals together to the root, and the closure at $N+1$ is the identity. Put
$$
 k=\min(N,\lfloor d/2\rfloor),\qquad
 R=\min\{k,\sqrt{k\log(1+m/k)}\}.
$$

**Theorem 1.** There are absolute positive constants $c,C$ such that
$$
                   cR\ \le\ G_+\ \le\ G\ \le\ G_{=}\ \le\ CR.
 \tag{1}
$$
All lower constructions use rational scores. In particular the loss in these units grows as $\sqrt m$ for $2\le m\le k$, as $\sqrt{k\log(1+m/k)}$ above that range until saturation, and as $k$ for $m\ge e^k$. The exact maximum without a row bound is $K=k(1-k/d)$, attained with the extra requirements using $\binom dk$ rivals.

**Corollary.** Fix $A>0$. For every $0<L\le\min(A\sqrt k,k/2)$, the least number of rivals to achieve loss at least $L/N$ is
$$
                         \Theta_A(1+L^2).
 \tag{2}
$$
This holds separately for each of the three problems. The constants are independent of $d$ and $N$.

We use classical matrix discrepancy for the universal upper bound, a direct construction with orthogonal signs for small row counts, and a second construction for the rest. The second construction also gives a sharper, uniform estimate for shrinking targets at balanced dimension.

## 2. Fixed-sum rounding by discrepancy

We use [Spencer's bound for real matrices, as in Nikolov's Lecture 2](https://www.cs.toronto.edu/~anikolov/Prague18/Lectures/lect2.pdf#page=1). For $m$ rows on $a\le m$ coordinates, entries in $[-1,1]$, one can assign signs giving maximum absolute row sum $O(\sqrt{a\log(2m/a)})$. One may pad with zero rows to avoid the case of a logarithm at one. If $a$ is even we can insist the signs sum to zero. Pair the coordinates arbitrarily, apply the bound to the half-differences on each pair and give its members opposite signs.

For any continuous optimizer write $Nw=f+r$ with $f$ integral, $0\le r_j<1$ and $t=\sum r_j$ integral. Subtract row minima to use rows $b_i$ in $[0,1]^d$. We seek a binary vector $Z$ of total $t$ with small $|b_i\cdot(Z-r)|$ for every $i$. Complement $r,Z$ together if needed so that $t\le k$. The case $t=0$ is immediate.

One may first reduce to at most $m+1$ fractional entries by taking a vertex of the cube cut by the equations fixing the total and all $m$ row products. Otherwise a nonzero direction supported on fractional entries would preserve the equations and permit motion in both directions. Already integral entries may be fixed in advance. The remaining fractional entries have integral total at most $k$. Approximate them by dyadic entries of the same total, using floors at the chosen precision and rounding up enough coordinates to recover that total. Passing to a limit is valid because only finitely many final binary vectors can result.

At precision $2^{-j}$ the number $a_j$ of odd numerators is even and at most $\min(m+1,2^jk)$. Round them in balanced directions given by the sign theorem and continue down to $j=1$. All entries remain in $[0,1]$. The error is bounded by
$$
 C\sum_{j\ge1}2^{-j}
       \sqrt{a_j\log(1+(m+1)/a_j)}
 \ \le\ C'\sqrt{k\log(1+m/k)}.
$$
For $a_j=0$ the term is zero. In the estimate use that $a\log(1+b/a)$ increases in $a>0$, substitute $2^jk$ and sum $\sum 2^{-j/2}$. We allow an extra zero row in the sign theorem. Returning to $f+Z$ after undoing any complement gives the claimed length-$N$ upper bound. Rounding up the largest remainders also gives the universal $K\le k$, proving that part of (1).

This is a fixed-total application of the dyadic principle behind [Lovász–Spencer–Vesztergombi linear discrepancy rounding, summarized in Theorem 1.1 here](https://www3.math.tu-berlin.de/combi/MDS/summerschool12-material/disc-ismp-final.pdf#page=2). The counting restriction $a_j\le 2^jk$ keeps the bound independent of an arbitrarily large probe alphabet.

## 3. A construction with orthogonal signs

Use $s$ ordinary probes and one anchor, with $s$ a power of four, $4\le s\le\min(N,d-1)$. A vector $a\in\{-1,1\}^s$ and a target $\ell>0$ define a rival by the following score difference, linear on frequencies $q$ since they sum to one.
$$
    v_a\cdot q=\frac{a\cdot z(q)-\ell}{4N}+\epsilon,\qquad
    z_j(q)=2Nq_j-1\quad(1\le j\le s).
 \tag{3}
$$
The row range is at most one because its coefficients before the constant are $a_j/2$ on the ordinary probes and zero on the anchor. At the real frequency $w_j=1/(2N)$ on ordinary probes with the remainder on the anchor, all scores are $-\ell/(4N)+\epsilon$. Through budget $N$, each $|z_j|\ge1$. Hence if
$$
             \max_a a\cdot z(q)\ge\ell
 \tag{4}
$$
on these words, the loss in units of $1/N$ is at least $\ell/4$.

Take a Walsh matrix $H$ of order $s=4^b$, with entries $(-1)^{p\cdot u+q\cdot v}$ indexed by pairs of binary $b$-vectors. Its rows are orthogonal by summing the characters. Use both signs of every row as rivals. Then $\|Hz\|_\infty\ge\|z\|_2\ge\sqrt s$, so take $\ell=\sqrt s$.

To arrange a strict future win, take $y_{u,v}=(-1)^{u\cdot v}$. Summing first over $v$ shows $(Hy)_{p,q}=\sqrt s\,(-1)^{p\cdot q}$. At length $N+1$ put one count on each ordinary probe with $y_j=1$ and the rest on the anchor. There are $(s+\sqrt s)/2\le N$ such probes. Then
$$
                         z_*=\frac{Ny-\mathbf1}{N+1}.
$$
Every nonconstant Walsh row has absolute product $N\sqrt s/(N+1)<\ell$. The constant row has absolute product $|N\sqrt s-s|/(N+1)<\ell$ as well. Thus every row scores strictly below zero at this word when $\epsilon=0$.

**Minimality step.** Discard rows until (4) holds minimally on the finite collection of words through $N$. Each retained rival has a word satisfying (4) only for that rival. At $\epsilon=0$ all other rows there are strictly negative. Choose a common rational $\epsilon>0$ small enough to preserve these strict inequalities and those at the future word. The retained rivals have the required private wins, and (4) still blocks the root through $N$. Extra probes duplicate any existing column, preserving all budgets.

This gives $G_+\ge\sqrt s/4$ with at most $2s$ rivals. Use the largest such $s\le\min(N,d-1,m/2)$. When it exists, it exceeds one fourth of that last minimum. Otherwise use the [two-rival example](small-margins.md#5-matching-constructions), of value $1/2$. Together these give $G_+\ge c\sqrt{\min(m,k)}$ with an absolute constant.

## 4. A uniform construction at and above the square-root scale

Write $I(u)=\log2-H((1+u)/2)$, using binary entropy with natural logs.

**Theorem 2.** Fix $0<u_0<1$. Let $s$ be a sufficiently large even integer with $s\le d-1$ and $s\le 2N$. For every positive even integer $\ell\le u_0s$ one can realize the requirements for $G_+$ with loss at least $\ell/(4N)$ per copy using at most
$$
       C_{u_0}\, s(1+\ell/\sqrt s)\exp\big(sI(\ell/s)\big)
 \tag{5}
$$
rivals. The constant is uniform down to $\ell=2$.

**Preserving the future word.** Use (3). Put $n=s/2$, choose an $n$-set $T$ of ordinary probes and let $y$ be $+1$ on $T$ and $-1$ elsewhere. At length $N+1$ put one count on each member of $T$ and the rest on the anchor. Work in transformed coordinates $z'=y\odot z$ and signs $c=y\odot a$, where $\odot$ is coordinatewise product. Products are unchanged. At the future word,
$$
             z'_*=\mathbf1-\frac2{N+1}\mathbf1_T.
$$
Any row with $|\sum c_j|\le\ell-2$ has $c\cdot z'_*<\ell$, since $2n/(N+1)<2$.

We will cover every $z'$ with all $|z'_j|\ge1$. Write $z'_j=X_j(1+t_j)$ with $X_j=\pm1$ and $t_j\ge0$. For $X=\mathbf1$ use two special rows each of total $\ell$, with positive sum on $T$ and nonnegative sum on its complement. Such group sums exist, since the two sums have parity $n$, lie between zero and $n$, and can total any positive even $\ell\le s$ with the first sum positive. Choose the negative positions of the two rows disjoint in each group, so their sum is coordinatewise nonnegative. At least one has product at least $\ell$ on $\mathbf1+t$. Both score strictly below $\ell$ at the future word. Use their negatives for $X=-\mathbf1$, also safe there since $\ell\ge2$ and $2n/(N+1)<2$.

For the other patterns write $H=\{j:X_j=-1\}$, $P=H^c$, and $h=|H|$. We include both signs of each remaining sampled row, so it suffices to consider $1\le h\le s/2$. A sample is **accepted for this pattern** on an event depending only on the two group sums, chosen below to ensure
$$
 \left|\sum c_j\right|\le\ell-2,\qquad
 b(H)\ge0,\quad b(P)\ge0,\quad b([s])\ge\ell,
 \qquad b=c\odot X .
 \tag{6}
$$
Given the two group sums the signs within the groups will be independently uniform. For any fixed $t\ge0$, each group has probability at least $1/2$ of contributing a nonnegative product with $t$. Indeed a uniform subset of at least half the positions stochastically dominates the positive positions in a sign vector with the reversed counts. Couple the two by initial segments of a uniform permutation. Thus the chance of $b\cdot t\ge0$ given acceptance is at least $1/4$. This will let a linear number of accepted samples handle every $t$ at once.

**Sampling for small $h$.** Put $u=\ell/s$ and fix a large absolute constant $B$, say $100$. For $hu^2\le B$ draw $c$ uniformly on the slice $\sum c_j=\ell-2$. Accept when $c(H)<0$. Then (6) follows since $b([s])=\ell-2-2c(H)$.

The acceptance probability is bounded below by a positive constant depending only on $u_0$. Here are details uniform in $h$. The positive fraction on the slice is $p=(1+u)/2-1/s$, bounded away from zero and one. For bounded $h$ there is a uniform positive probability all signs in $H$ are negative, for sufficiently large $s$. For large $h$, consider the integers $i$ in $[h/2-\sqrt h,h/2-\sqrt h/2]$. Each has probability
$$
 \frac{\binom hi\binom{s-h}{ps-i}}{\binom s{ps}}
             \ \ge\ c_{u_0}/\sqrt h
$$
of being the number of positive signs in $H$. Indeed $|i-ph|\le C_B\sqrt h$ and $s-h\ge h$. The two local fractions are in a compact interior interval, so Taylor expansion of binary entropy about $p$ gives cancellation of the linear terms and bounded quadratic error. Stirling's formula then proves the displayed estimate. There are order $\sqrt h$ such choices and each has negative sum in $H$.

**Sampling for larger $h$.** For $hu^2>B$ draw $c$ with independent fair signs and retain only samples meeting the first condition in (6). Equivalently test the following acceptance event on the original draw. Require
$$
 b([s])=\ell+2j,\quad 0\le j\le\lfloor 1/u\rfloor,\qquad
                 b(H),b(P)\ge j+1.
$$
The cap follows because $\sum c_i=b(P)-b(H)$. Conditional on this total, the expected sum on either group of size $g$ is at least $gu$, and the variance is at most $g$ by sampling without replacement. Since $gu^2>B$ and $j+1\le 2/u$, Chebyshev's inequality gives simultaneous success on both groups with probability at least $1/2$.

For each indicated $j$ the probability of the total is at least
$$
 c_{u_0}\,s^{-1/2}\exp(-sI(u)).
$$
Indeed $su^2>2B$, so $2j/s=O(s^{-1/2})$ and $u+2j/s$ stays in a fixed compact subset of $[0,1)$ for sufficiently large $s$. Use Stirling's formula and $I'(u)=O_{u_0}(u)$ together with $j=O(1/u)$ and $j^2/s=O(1)$. Summing over $j$ gives a common lower bound on acceptance for both sampling schemes,
$$
             p_*=\frac{c_{u_0}}{1+u\sqrt s}\,e^{-sI(u)} .
 \tag{7}
$$

**Covering the weights of every pattern.** We record the needed fixed-mass form of the [Haussler–Welzl sampling argument](https://doi.org/10.1007/BF02187876). For any finitely supported law on $\mathbb R^s$, $r=\lceil Cs\rceil$ independent samples hit every closed halfspace of probability at least $1/4$, except with probability at most $e^{-3s}$ for sufficiently large absolute $C$.

For a proof take another $r$ samples. If the first sample misses any such halfspace, fix one as a function of its trace on the finite support. With probability at least $1/2$ it contains at least $r/8$ points of the second sample by Chebyshev's inequality. Pool the $2r$ samples and randomly split them. There are at most $\sum_{i=0}^{s+1}\binom{2r}i$ possible halfspace traces on the pooled indices. Indeed $s+2$ points cannot realize all subsets by closed halfspaces, since an affine dependence gives two disjoint subcollections with intersecting convex hulls. The trace count now follows by induction. On deleting the last point, count the distinct remaining traces once and add those admitting both extensions. The latter cannot realize all subsets on any $(s+1)$-set. This gives Pascal's recursion with the claimed bound. A fixed trace of at least $r/8$ points is wholly in the second sample with probability at most $2^{-r/8}$. Multiplying by twice the trace bound gives the stated result.

Draw $\lceil C's/p_*\rceil$ samples from each scheme. For each pattern the designated scheme gives at least $r$ acceptances except with probability $e^{-3s}$ or less. This follows from the exponential Markov bound on $e^{-\#\mathrm{acceptances}}$ when $C'$ is large. The first $r$ accepted samples have the conditional law given acceptance, also given the pattern of acceptance indices. By the sampling argument, except with probability at most $e^{-3s}$ they hit each closed halfspace $b\cdot t\ge0$ with $t\ge0$. Each hit yields $c\cdot z'\ge\ell$ by (6). Union over at most $2^s$ patterns proves simultaneous success. Discard the samples failing the cap, include both signs of the rest and add the four special rows. Apply the minimality step of Section 3. This proves (5). ∎

## 5. Consequences

**Completing (1).** For sufficiently large $k$, take $s=2k-2$. Fix $u_0=1/2$. With $R$ from (1), take $\ell$ to be the smallest even integer at least $aR$, where $a>0$ is a sufficiently small absolute constant. When $m/k$ exceeds a sufficiently large absolute constant, $\ell/s\le u_0$ and $sI(\ell/s)\le C_1a^2\log(1+m/k)+C_2$, using $I(u)=O(u^2)$ there. Hence (5) is at most
$$
 C_3 k\big(1+\sqrt{\log(1+m/k)}\big)(1+m/k)^{1/2}
$$
after fixing $a$ small. This fits the budget $m$ for all sufficiently large $m/k$. The loss is at least $aR/4$ in the chosen units. For a bounded ratio $m/k$ the construction of Section 3 suffices, with a change of absolute constant. Bounded $k$ uses the two-rival example. This proves Theorem 1.

**Proof of (2).** Since $k\log(1+m/k)\le m$, the upper loss bound requires at least $c(1+L^2)$ rivals. For $k$ large enough in terms of $A$, choose the smallest even $s\ge\max(s_0, L^2/(1+A^2))$ with $s_0$ a sufficiently large constant depending on $A$. Then $s\le 2k-2$ and $\ell=2\lceil2L\rceil$ satisfies $\ell/s\le1/2$, $\ell/\sqrt{s}=O_A(1)$. Apply (5) to get $O_A(1+L^2)$ rivals.

For bounded $k$ use the full $k$-layer on $2k$ probes from [the entropy theorem](entropy.md#5-a-family-of-sets-giving-an-exact-one-step-transition) and duplicate probes as needed. Its value in the chosen units is $k/2$. This proves (2). The restriction $L\le k/2$ is automatic once $k\ge4A^2$. Some restriction at bounded $k$ is needed. For $k=N=1$ the endpoint $L=1-1/d$ costs exactly $d$ rivals.

**Balanced targets.** For $d\in\{2k,2k+1\}$, $N\ge k$, fix $x_0<1$. For every $0<x\le x_0$ the rival count sufficient for loss at least $xK/N$ under the additional requirements is at most
$$
             C_{x_0}\, k(1+x\sqrt k)\exp\!\big(dI(x)\big).
 \tag{8}
$$
Take $s=2k-2$ and $\ell=2\lceil 2xK\rceil$. Then $\ell/s=x+O(1/k)$, so the exponent in (5) differs by $O_{x_0}(1)$. Use the complete layer for the finitely many smaller $k$. At fixed interior $x$, (8) agrees in order with the [entropy construction](entropy.md). Here the polynomial factor also improves as $x$ shrinks.

## 6. Previous work and scope

[Reis and Rothvoss, Theorems 2 and 4](https://arxiv.org/pdf/2207.03614#page=4) already bound approximate Carathéodory error for averages of prescribed length by vector balancing, using the same dyadic principle. Apply this to the fractional remainder of total $t$ after complementation, with $p=q=\infty$ in their notation, to recognize the familiar upper scale here. Their [Section 6](https://arxiv.org/pdf/2207.03614#page=13) also gives random sign lower bounds for vector balancing. [Mirrokni, Paes Leme, Vladu and Wong](https://proceedings.mlr.press/v70/mirrokni17a.html) study sharp sparsity bounds for approximate convex combinations.

The upper scale and the tools behind it are classical. The additional problem in the constructions here is that every shorter word, with all its possible repetitions, must be blocked while leaving a strict win one copy later. A sign-only lower bound does not itself imply (4) for arbitrary magnitudes. The weight argument and the exceptional rows at the future word address these constraints. These are written proofs with no separate Lean verification. Equation (1) gives orders, without specifying the optimal absolute constants.
