# The price of a hidden margin at every budget

**Graviterra** · Quantitative convex geometry

[All rival budgets](discrepancy.md) · [Exact plateaus](plateaus.md) · [Small counts](small-margins.md) · [Six probes](six-probes.md) · [Projective threshold](projective.md) · [Affine threshold](affine.md)

The cost of concealing a fixed fraction of the largest possible margin loss has a single rate across the whole range of probe counts and copy budgets. The rate is the information needed to predict a bit with two different error costs. It is unchanged if the root must be hidden by one minimal implication at the budget and win against everybody at the next copy.

These are written proofs. The earlier Lean records for the entropy bounds apply to the earlier estimates. The finite effects, the converse for nonuniform residues, the constrained transition and the stability statement here require separate verification.

## 1. Statement

One label is called the root. For each of $m$ rivals let $v_i\in\mathbb R^d$ be its scores minus the root's scores on the $d$ probes. Each row has range at most one. A word of $n$ copies has a vector $p$ of nonnegative integer counts summing to $n$. Write $q=p/n$ and $g(q)=-\max_i v_i\cdot q$. For integer $N\ge1$ define

$$
 \gamma_\infty=\max_{w\in\Delta_{d-1}}g(w),\quad
 \gamma_N=\max_{1\le n\le N,\ \sum p_j=n}g(p/n),\quad
 \gamma_{=N}=\max_{\sum p_j=N}g(p/N).
$$

Fix $d\ge2$. Put
$$
 k=\min(N,\lfloor d/2\rfloor),\qquad
 \rho=k/d,\qquad K=k(1-\rho).
$$
The maximum possible loss $\gamma_\infty-\gamma_N$ is $K/N$. Let $M(d,N,x)$ be the least number of rivals permitting loss at least $xK/N$, for $0<x\le1$. Let $M_+$ impose these additional conditions.

* Through $N$ copies, every rival wins strictly against all other labels on some word. The root wins strictly against any proper subset of rivals, but never against the entire set.
* At $N+1$ the root wins strictly against every rival together.

In closure language the only nontrivial implication at $N$ has the full set of rivals as premise and the root as conclusion. At $N+1$ the closure is the identity. These constraints concern the cumulative budgets $N$ and $N+1$.

With natural logs, binary entropy $H(a)=-a\log a-(1-a)\log(1-a)$ and $0\log0=0$, put
$$
 J_\rho(x)=
 \min_{0\le u\le1-x}
 \Big\{H(u+\rho x)-(1-\rho)H(u)-\rho H(u+x)\Big\}.
 \tag{1}
$$

**Theorem A.** The following finite lower bound holds even with only the exact length $N$ used to measure loss.
$$
 M(d,N,x)\ \ge\ \binom dk \exp\!\big(d[J_\rho(x)-H(\rho)]\big).
 \tag{2}
$$
At $x=1$ the exact value of both minima is $\binom dk$. For every fixed $0<x<1$ there are constants $0<c_x<C_x<\infty$, independent of $d,N$, such that
$$
 \boxed{
 c_x\sqrt k\,e^{dJ_\rho(x)}
 \ \le\ M(d,N,x)\ \le\ M_+(d,N,x)\
 \le C_x\,k^{3/2}\log(2k)\,e^{dJ_\rho(x)} .}
 \tag{3}
$$
When $d\le A k$ the logarithm on the right can be omitted, with constant depending on $x,A$. The upper constructions use rational scores, with at most five distinct levels in each probe, and at most three if $N\le d/2$. Constants in (3) can be taken uniformly for $x$ in any compact subinterval of $(0,1)$. Section 4 gives an explicit finite strengthening of (2).

The exponential rate therefore applies both to arbitrary loss and to the experiment in which one further copy removes the unique implication. In particular
$$
 \log M_+(d,N,x)=dJ_\rho(x)+O_x(\log(2k)).
$$

**Interpretation.** Let $X$ be a bit with probability $\rho$ of one. A second bit $A$ has conditional probabilities $u$ and $u+x$ of one given $X=0$ and $X=1$ respectively. Equation (1) minimizes their mutual information. Equivalently, $\operatorname{Cov}(X,A)=x\rho(1-\rho)$. Give an error $X=1,A=0$ cost $1-\rho$, and the reverse error cost $\rho$. Then the expected distortion is $\rho(1-\rho)(1-x)$. This is a binary rate–distortion function. Allowing smaller distortion gives the same minimum because one can independently randomize the second bit to decrease the covariance without increasing information.

Two limits illustrate why the budget belongs in the rate.

* At $\rho=1/2$ one gets
  $J_{1/2}(x)=\log2-H((1-x)/2)$.
  This is the earlier balanced entropy term $I(x)$. Odd $d$ with $k=\lfloor d/2\rfloor$ changes $dJ_{1/2}(x)$ by $O_x(1/d)$ for fixed interior $x$.
* As $k/d\to0$, for fixed $0<x<1$ one has
  $dJ_{k/d}(x)=k\,V(x)+O_x(k^2/d)$, where
  $V(x)=\min_{0<u\le1-x} D(u+x\Vert u)$
  and $D$ denotes binary relative entropy. This is Vajda's curve in the convention where the probability difference is $x$, so the one-norm difference is $2x$.

For example, at half the maximum loss the balanced rate per probe is about $0.130812$. The rare-bit limit per copy is about $0.532298$. The derivation and the scope of this comparison appear below.

## 2. Binary duality and a strictly concave rounding cost

For $\lambda>0$ and $0<r<1$ set
$$
 p_0(r)=\frac{e^{\lambda r}-1}{e^\lambda-1},\qquad
 p_1(r)=\frac{1-e^{-\lambda r}}{1-e^{-\lambda}},\qquad
 F_\lambda(r)=D(r\Vert p_0(r)).
$$
Here $D(a\Vert b)=a\log(a/b)+(1-a)\log((1-a)/(1-b))$. Extend $p_0,p_1$ and $F_\lambda$ by continuity at the endpoints. The log odds of $p_1$ exceed those of $p_0$ by $\lambda$. Also
$$
 p_0<r<p_1,\qquad
 F_\lambda(r)=D(r\Vert p_1(r)).
$$

**Dual formula.** One has
$$
 J_\rho(x)=\sup_{\lambda>0}
   \big\{\lambda x\rho(1-\rho)-F_\lambda(\rho)\big\}.
 \tag{4}
$$

To see this let $z_a=\Pr(X=1\mid A=a)$ and abbreviate $p_a=p_a(\rho)$. For each $a$, subtracting the two relative entropies gives
$$
 D(z_a\Vert p_a)-D(z_a\Vert\rho)
 =F_\lambda(\rho)+(z_a-\rho)
 \left(\log\frac{\rho}{1-\rho}-\log\frac{p_0}{1-p_0}-\lambda a\right).
$$
Averaging yields the identity
$$
 I(X;A)=\lambda\operatorname{Cov}(X,A)-F_\lambda(\rho)
             +\mathbb E\, D(z_A\Vert p_A).
$$
Equality in the resulting lower bound is realized by $z_a=p_a$ and
$$
 \alpha=\Pr(A=1)=\frac{\rho-p_0}{p_1-p_0},\qquad
 x=\frac{(\rho-p_0)(p_1-\rho)}
          {\rho(1-\rho)(p_1-p_0)}.
 \tag{5}
$$
As $\lambda$ runs from zero to infinity, $p_0$ decreases strictly from $\rho$ to zero and $p_1$ increases strictly from $\rho$ to one. For example $p_0$ is the mass of $[0,\rho]$ under density proportional to $e^{\lambda t}$ on $[0,1]$, and $p_1$ uses $e^{-\lambda t}$. Thus (5) increases continuously from zero to one, by the formula for a harmonic sum. This proves (4) for $0<x<1$. Letting $\lambda\to\infty$ in (4) gives $H(\rho)$ at $x=1$, also immediate from (1).

For the optimizer $u=\alpha-\rho x$ the conditional proportions $u,u+x$ stay bounded away from both zero and one for fixed interior $x$, uniformly in $0<\rho\le1/2$. The same is true of $\alpha$. The optimizing $\lambda$ remains in a compact subinterval of $(0,\infty)$. Here are the details at $\rho=0$. Define
$$
 c_0=\lambda/(e^\lambda-1),\qquad
 c_1=\lambda/(1-e^{-\lambda}).
$$
Then $p_a(\rho)/\rho\to c_a$. The expression for $x$ in (5) extends to
$(1-c_0)(c_1-1)/(c_1-c_0)$, strictly increasing from zero to one. The limit of $\alpha$ is $(1-c_0)/(c_1-c_0)$. The high fraction on source ones tends to $\alpha c_1<1$ since $1-\alpha c_1=(1-\alpha)c_0>0$. The fraction on source zeros tends to $\alpha>0$. Compactness and continuity now give the assertions, including uniformity on compact $x$-intervals.

In particular the expression in (1) has the uniform Taylor expansion $\rho D(u+x\Vert u)+O_x(\rho^2)$ at minimizing $u$ as $\rho\to0$. A minimizer of $D(u+x\Vert u)$ is interior since the function diverges at zero and its derivative tends to positive infinity at $1-x$. Testing that minimizer gives the matching upper expansion. At $\rho=1/2$, (5) gives $\alpha=1/2$. For the odd-dimensional estimate one can use (4), since both $\rho(1-\rho)$ and $F_\lambda(\rho)$ are smooth and symmetric about $1/2$ with bounded second derivatives for $\lambda$ in the indicated compact interval.

**Concavity.** Write
$$
 G(z)=\log\!\big(\sinh(z)/z\big),\quad G(0)=0,\qquad
 F_\lambda(r)=G(\lambda/2)-rG(\lambda r/2)
                           -(1-r)G(\lambda(1-r)/2).
 \tag{6}
$$
The identity follows by substitution. The function $G$ is the log moment generating function of the uniform law on $[-1,1]$, hence strictly convex and increasing for positive arguments. More explicitly $G''$ is a positive tilted variance. Thus $tG(\lambda t/2)$ has positive second derivative for positive $t$. Consequently $F_\lambda$ is symmetric about $1/2$, strictly increasing up to $1/2$, and has $-F_\lambda''$ bounded below by a positive constant on $[0,1]$ for fixed $\lambda>0$. The constant is uniform on compact positive $\lambda$-intervals.

## 3. Exact conditioning replaces the square-root penalty

Choose any optimum $w$ for $\gamma_\infty$ and split $Nw_j=h_j+r_j$ into its floor and remainder. Put $t=\sum r_j\in\{0,\ldots,\min(N,d-1)\}$. For every vector $Z\in\{0,1\}^d$ of sum $t$, the vector $h+Z$ is an allowed word. If the loss at length $N$ alone is at least $L/N$, some row satisfies
$$
 b_i\cdot(Z-r)\ge L+\ell_i,\qquad
 b_{ij}=v_{ij}-\min_l v_{il}\in[0,1],\quad
 \ell_i=N(-\gamma_\infty-v_i\cdot w)\ge0 .
 \tag{7}
$$
The exact-length loss is at least the cumulative loss. If $t=0$ no positive loss is possible. Rounding up the largest $t$ remainders gives $b_i\cdot(Z-r)\le t(1-t/d)\le K$ for all $i$. This proves the universal loss upper bound. In particular $t\ge L$ for a feasible positive gap.

Fix $\lambda>0$. Draw the $Z_j$ independently with probabilities $p_0(r_j)$. The defining formula gives
$$
 \mathbb E e^{\lambda(Z_j-r_j)}=1,\qquad
 \mathbb E e^{\lambda b(Z_j-r_j)}\le1\quad(0\le b\le1).
 \tag{8}
$$
Thus a row satisfies (7) with probability at most $e^{-\lambda L}$, including words of wrong total. We need a lower bound on the mass of the right total.

For $0\le t\le d$ set $B_{d,t}=\binom dt e^{-dH(t/d)}$. We claim
$$
 \Pr\Big(\sum_j Z_j=t\Big)
 \ \ge\ B_{d,t}\exp\!\Big(-\sum_j F_\lambda(r_j)\Big).
 \tag{9}
$$

First, independent bits of integer mean sum $t$ have probability at least $B_{d,t}$ at $t$. Minimize that probability over success parameters of sum $t$, choosing a minimizer with as many endpoints as possible. For two parameters of fixed sum the objective is affine in their product. Two distinct interior coordinates could therefore be moved to the boundary or equalized with strict improvement, unless the objective were constant on the segment, when moving to the boundary increases the number of endpoints. Thus the remaining interior parameters are equal. Their sum, say $a$, and the sum of their failure probabilities, say $b$, are integers. The probability is $B_{a+b,a}$, with value one if no random bits remain. This expression decreases in either positive integer argument $a,b$ because the ratio for increasing $a$ by one is
$$
 \frac{(1+1/a)^a}{(1+1/(a+b))^{a+b}}<1 .
$$
As $a\le t$ and $b\le d-t$ the assertion follows.

Now tilt the original law by $\exp(s\sum Z_j)$, choosing $s$ to make the expected sum exactly $t$. The mean under the tilt is continuous and strictly increasing through $t$ since every nonzero remainder is below one. Zero remainders are deterministic. If $\psi(s)=\log\mathbb E\exp(s\sum Z_j)$, reversing this tilt on the event of sum $t$ costs the factor $\exp(\psi(s)-st)$. For each coordinate,
$$
 \log(1-p_0(r_j)+p_0(r_j)e^s)-sr_j
 \ \ge\ -D(r_j\Vert p_0(r_j)).
$$
This follows by taking the minimum over the real scalar $s$ in that one term. Multiplication and the integer-mean bound prove (9).

The minimum of $B_{d,t}$ over the allowed $t$ occurs at $k$, by symmetry and the same ratio calculation, since $(1+1/a)^a$ increases in $a$. Also
$$
 \sum_j F_\lambda(r_j)\le dF_\lambda(t/d)\le dF_\lambda(\rho),
$$
by (6), symmetry and integer $t$. Applying (7) to all outcomes of total $t$ and using (8) and (9) gives
$$
 m\ \ge\ B_{d,t}\exp\!\left(\lambda L-\sum_j F_\lambda(r_j)\right)
 \ \ge\ B_{d,k}\exp\!\big(\lambda L-dF_\lambda(\rho)\big).
 \tag{10}
$$
Taking $L=xK$ and using (4) proves (2). The same proof works with any specified $w$ if all rows score at most the comparison baseline there.

**A row-dependent certificate.** For arbitrary normalized rows and a specified $w$, simultaneous rounding with $b_i\cdot(Z-r)<L_i$ for every $i$ is possible whenever
$$
 \sum_i e^{-\lambda L_i}<
 B_{d,t}\exp\!\left(-\sum_j F_\lambda(r_j)\right).
$$
One may replace the right side by $B_{d,k}e^{-dF_\lambda(\rho)}$ uniformly. In particular the buffer $C$ in the earlier protected mixture argument can be taken as
$$
 C=\inf_{\lambda>0}\frac{\log(m/B_{d,k})+dF_\lambda(\rho)}{\lambda}.
$$
The rounding inequalities at $C$ are weak by finiteness of the available words and passage to the limit from larger buffers. Here $F_\lambda(1/2)=\log\cosh(\lambda/4)$. The uniform additive cost in the numerator for imposing exact totals is at most $\tfrac12\log k+O(1)$ by Stirling's formula. Section 4 further improves the bound for positive fractional losses.

## 4. A sharper finite converse from two local probabilities

For $\lambda L>1$ put $L'=L-1/\lambda$ and
$$
 U_\lambda(L)=\min\!\left\{1,\,
 (1+e/\lambda)\max\!\left(\frac{\pi(e^\lambda-1)}{4L'},\,
                              \frac{\pi^2}{(L')^2}\right)\right\}.
$$
Use $U_\lambda(L)=1$ at $\lambda L\le1$. Every right side in (10) can be **divided by $U_\lambda(L)$**. For fixed interior $x$, take $L=xK$ and the optimizer (5). Then $U_\lambda(L)\le C_x/k$ while $B_{d,k}\ge c/\sqrt{k}$. This proves the lower estimate of (3).

**Local estimates.** Let $W$ be a sum of independent bits, with mean $\mu$, variance $V$ and bit variances $v_j$. For any integer $a$,
$$
 \Pr(W=a)\le\sqrt{\pi/(8V)},\qquad
 |a-\mu|\Pr(W=a)\le\pi/2 ,
 \tag{11}
$$
where the first bound is vacuous at zero variance. Indeed the characteristic function has magnitude at most $\exp(-2V\sin^2(\theta/2))\le \exp(-2V\theta^2/\pi^2)$ for $|\theta|\le\pi$. Fourier inversion and the integral over the whole real line give the first estimate. For the second use
$$
 (a-\mu)\Pr(W=a)=\sum_j v_j
   \big[\Pr(W_{-j}=a-1)-\Pr(W_{-j}=a)\big],
$$
where $W_{-j}$ omits bit $j$. If $V\ge1/2$, the difference is bounded in magnitude by the integral of
$|\theta|e^{-2(V-v_j)\theta^2/\pi^2}/(2\pi)$ over the line. This is $\pi/[4(V-v_j)]\le\pi/(2V)$. For $V<1/2$ a trivial bound of one on each difference suffices.

**Reduction to binary rows.** A single row's probability of (7) together with the correct total is bounded by
$$
 \mathbb E\left[
  \mathbf1_{\{\sum Z_j=t\}}\big(1+\lambda[b_i\cdot(Z-r)-L]\big)_+
 \right].
$$
This is convex in $b_i$, hence bounded by its maximum over binary rows $\mathbf1_S$. Keep such a row fixed. Exponential tilting by $\exp(\lambda\sum_{j\in S}(Z_j-r_j))$ is normalized by (8), changes success probabilities on $S$ to $p_1(r_j)$ and leaves the complementary probabilities at $p_0(r_j)$. Under the tilted law let $W=\sum_{j\in S}Z_j$ and $W'=\sum_{j\notin S}Z_j$. These are independent.

For $a=W$ put $z=a-\sum_{j\in S}r_j$. Only $z>L'$ matters. A contribution at the right total has $W'=t-a$, at least $L'$ below its corresponding sum of remainders. For each bit with tilted parameter $p$ the displacement from $r_j$ is at most $(e^\lambda-1)p(1-p)$. This follows by comparing $p_0,p_1$, whose odds ratio is $e^\lambda$ and which bracket $r_j$. Consequently each of $W,W'$ either has variance at least $L'/(2(e^\lambda-1))$ or differs from its mean on this outcome by at least $L'/2$. By (11) the product of the two point probabilities is at most
$$
 \max\left(\frac{\pi(e^\lambda-1)}{4L'},\frac{\pi^2}{(L')^2}\right).
$$
Reversing the tilt contributes the factor
$e^{-\lambda L}\,e\,s e^{-s}$, where $s=1+\lambda(z-L)>0$ includes the positive-part weight. The sum of $e\,s e^{-s}$ over any positive arithmetic progression of step $\lambda$ is at most $1+e/\lambda$. This follows by comparing the increasing and decreasing portions to integrals and allowing one maximum term. Thus one row covers probability at most $e^{-\lambda L}U_\lambda(L)$, also using the original Chernoff estimate when stronger. Summing and applying (9) proves the claim.

## 5. A family of sets giving an exact one-step transition

We construct in $d$ probes first. Section 7 will reduce the dimension when $d$ is very large compared to $k$. Distinguish probe $1$ and choose **any fixed $k$-set** $T\subseteq\{2,\ldots,d\}$. Choose integer parameters $h,s$ with $1\le h\le k$, $1\le s<d$ and
$$
 L_* = h-\rho s\ge xK .
$$
Use a family of $s$-subsets $S$ of $[d]$ with the restriction
$$
 |S\cap T|\le h-\mathbf1_{\{1\in S\}} .
 \tag{12}
$$

For a word frequency $q$ write $z_j=Nq_j$ on the ordinary probes $j\ge2$. Any positive $z_j$ is at least one at budget $N$. The covering requirement on every such word is the existence of some $S$ satisfying one of
$$
 \begin{aligned}
 1\notin S,\quad &\sum_{j\in S}z_j\ \ge h,\\
 1\in S,\quad &\sum_{j\notin S}z_j\ \le k-h.
 \end{aligned}
 \tag{13}
$$

To use the family, take
$$
 Nw=(N-k)e_1+\rho\mathbf1,\qquad
 v_S=\mathbf1_S-\frac{h+(N-k)\mathbf1_{\{1\in S\}}}{N}\mathbf1
                  +\epsilon\mathbf1.
 \tag{14}
$$
At $w$ all rows give $-L_*/N+\epsilon$. Equation (13) supplies a row of score at least $\epsilon$ on each word up to $N$, hence the loss is at least $L_*/N$. Crucially, at the length-$N+1$ word
$$
 p_*=(N+1-k)e_1+\mathbf1_T
$$
every row has strictly negative score at $\epsilon=0$. Indeed, for $1\notin S$ the left sum in (13) is at most $Nh/(N+1)<h$. For $1\in S$ the sum outside $S$ is at least $N(k-h+1)/(N+1)>k-h$.

First discard sets until (13) holds minimally on the finitely many words through $N$. Each retained set has a private word satisfying only its own inequality. At $\epsilon=0$ all other scores there are negative. Choose a common rational $\epsilon>0$ small enough to keep these negative scores and the scores at $p_*$ strictly negative. Then every retained rival wins strictly on its private word and the root beats all other rivals there. The entire family still blocks the root through $N$. Thus (14) realizes the additional requirements in $M_+$, with at most five levels including the root, or three if $k=N$. A common shift on each column can make scores nonnegative without changing the row differences.

**Full loss.** Taking $s=h=k$ and every $k$-set gives (12). If the ordinary support has at least $k$ entries use $k$ of them. Otherwise choose a set containing the support and probe 1. Thus (13) holds. This proves equality at $x=1$ by (2).

**A sufficient condition for smaller losses.** For $1<h\le k-1$ consider every ordinary set $W$ and the following three specifications:

| Size $r=\lvert W\rvert$ | Include probe 1? | Number $l$ chosen from $W$ | Number chosen from the other ordinary probes |
|---|---|---:|---:|
| $k$ | no | $h$ | $s-h$ |
| $k-1$ | no | $h$ | $s-h$ |
| $k-1$ | yes | $h-1$ | $s-h$ |

In the table $|W|$ means cardinality. For each specification require that the indicator vectors restricted to $W$ of the sampled sets satisfying the specification and (12) have the constant vector $(l/r)\mathbf1_W$ in their convex hull. In particular a set exists in the first case.

If the ordinary support size is at least $k$, take a $k$-element subset for $W$ and use the first case. Otherwise enlarge the support to $W$ of size $k-1$. Write $U=\sum_{j\in W}z_j$. If $U\ge k-1$ the second case gives some set capturing mass at least $hU/(k-1)\ge h$. If $U<k-1$ the third case gives some set missing mass at most $(k-h)U/(k-1)\le k-h$. This proves (13) for every word. To cover individual prescribed words it suffices to meet the corresponding single mass inequality instead of the whole convex hull condition.

## 6. Sampling rows while retaining the final win

Throughout this section $0<x<1$ is fixed, $k$ is sufficiently large in terms of $x$, and constants may depend on $x$. Let $u$ be the optimizer in (1). Choose
$$
 s=\lfloor d(u+\rho x)\rfloor,\qquad h=\lceil\rho s+xK\rceil .
$$
Then $s=d\alpha+O(1)$ and $h=k(u+x)+O(1)$ with $\alpha=u+\rho x$. In every specification, write $b=0$ or $1$ according to inclusion of probe 1. The three proportions
$$
 \frac{s}{d}=\alpha+O(1/d),\qquad
 \frac{l}{r}=u+x+O(1/k),\qquad
 \frac{s-h}{d-1-r}=u+O(1/(d-k))
$$
are bounded uniformly away from zero and one by Section 2.

A uniform $s$-set hits a given specification before (12) with probability
$$
 P_{r,l,b}=
 \frac{\binom rl\binom{d-1-r}{s-h}}{\binom ds}
 \ \ge\ c_x k^{-1/2} e^{-dJ_\rho(x)}=:p .
 \tag{15}
$$
Indeed Stirling's formula gives exponent
$kH(u+x)+(d-k)H(u)-dH(\alpha)=-dJ_\rho(x)$ up to $O_x(1)$, by the displayed proportions and bounded derivatives of $H$ there. The ratio of the three square-root factors is of order $1/\sqrt{k}$ since $d-k\ge d/2$. Conditional on the specification, the choices in $W$ and outside it are independent uniform subsets of the prescribed sizes.

**Two sides of the mean.** For any nonconstant weights $a_j$ on $W$, a uniform $l$-subset captures strictly more than its mean weight with probability at least $\delta_x>0$ and strictly less with at least the same bound. To prove this subtract the weight average and normalize to $\sum a_j^2=1$. The selected weight $Z$ then has mean zero and variance $l(r-l)/(r(r-1))\ge c_x$. Its fourth moment is bounded by an absolute constant. For completeness, let $B=\sum a_j^4\le1$. Expanding the fourth power and grouping by the number of distinct indices gives
$$
 \mathbb E Z^4=
 \pi_1B+\pi_2(3-7B)+\pi_3(12B-6)+\pi_4(3-6B),
 \qquad
 \pi_j=\frac{\binom lj}{\binom rj}.
$$
Here $r\ge4$. For example the contributions from two indices sum to $4\sum_{i\ne j}a_i^3a_j+6\sum_{i<j}a_i^2a_j^2=3-7B$. Those from three sum to $6\sum_i a_i^2(2a_i^2-1)$. The total for all four multiplicities vanishes because $\sum a_j=0$. Hölder's inequality now gives $\mathbb E|Z|\ge(\mathbb E Z^2)^{3/2}/\sqrt{\mathbb E Z^4}$. Each one-sided part has half this mean, and Cauchy–Schwarz gives the claimed positive probabilities.

**Retaining the restriction (12).** These two strict signs each still occur together with (12) with probability at least $\delta'_x>0$ conditional on the specification, uniformly in $W,T$. Put $a=|W\setminus T|$. The number of ordinary elements of $T$ outside $W$ is $a+k-r\le a+1$. The required comparison is that the number selected from $W\setminus T$ be at least the number from $T\setminus W$, because $l=h-b$.

The difference of these counts has mean at least $(x/2)a-1$ for large $k$, by the displayed proportions, and variance at most $2a+1$. Indeed each count has variance at most the number of elements being tested, by the nonpositive covariance of two distinct inclusion indicators for sampling without replacement, and the two counts are independent. For $a$ larger than a fixed $A_x$, Chebyshev makes the failure probability less than $\delta_x/2$. For $a\le A_x$ require that none of $T\setminus W$ is selected. This has probability bounded below by a positive constant since at most $A_x+1$ positions are excluded, the outside selection fraction stays below one by a constant, and $d-1-r$ grows. It is independent of the selection inside $W$. This proves the claim. Constant weights need only (12), handled by the same argument.

**Sampling enough sets at positive density.** Conditional on hitting a specification and obeying (12), write $Z$ for the restriction of the sampled indicator to $W$, centered by $(l/r)\mathbf1_W$. It lies in the zero-sum space of dimension $q=r-1$. Every nonzero linear functional on that space is strictly positive with probability at least $\delta'_x$ and strictly negative with at least the same probability.

For $n$ independent such vectors, the probability that zero is outside their convex hull is at most
$$
 2\binom{n+q}{q-1}(1-\delta'_x)^{n-q+1}.
 \tag{16}
$$
Here is an elementary argument. A strict separator could be normalized to have one-norm one in a fixed basis. Restrict to its closed orthant and impose the weak inequalities on all samples. The resulting nonempty polytope has a vertex. Its direction is pinned, up to sign, by $q-1$ independent homogeneous equations chosen from the samples and the coordinate hyperplanes. The normalization supplies the remaining equation. For each such choice the other sample vectors must lie weakly on a specified side with conditional probability at most $1-\delta'_x$ each. A union bound over choices and signs gives (16). This argument also covers atoms on the hyperplanes.

Take $n=\lceil C d\rceil$ with $C$ large enough depending on $x$. Since $q\le d$, the binomial factor is at most $(e(C+2))^d$ for $C\ge2$, so (16) can be made smaller than $e^{-3d}$. Now draw $\lceil C'd/p\rceil$ independent uniform $s$-sets before any restrictions. For each specification the probability of acceptance is at least $\delta'_x p$. The probability of fewer than $n$ acceptances is smaller than $e^{-3d}$ for $C'$ sufficiently large, by the elementary exponential Markov bound on $e^{-\#\mathrm{acceptances}}$. The first $n$ accepted samples have the conditional law used in (16), also conditional on the pattern of acceptances. A union bound over at most $3\cdot2^{d-1}$ specifications gives a simultaneous success. Discard all sets violating (12). The sufficient condition in Section 5 gives an admissible family of size at most
$$
 C_x\,d\sqrt k\,e^{dJ_\rho(x)}.
 \tag{17}
$$
In particular this proves the upper bound without the logarithm when $d\le Ak$.

## 7. Uniformity even with arbitrarily many probes

When $N=k$, the number of count vectors of positive total through $N$ is $\binom{d+k}{k}-1$. For each vector use just its corresponding specification from Section 5. The sign estimate in Section 6 gives probability at least $\delta'_x p$ of a set satisfying (12) and the required mass inequality on that word. Indeed in the first case the overlap alone suffices, and in the other two the captured weight need only reach its mean or better. Thus a union bound over these words gives another possible size
$$
 C_x\,k^{3/2}\log(2d/k)\,e^{dJ_\rho(x)}.
 \tag{18}
$$

For $d$ large enough that (18) would cost too much, take
$$
 D=\min\!\left(d,\left\lceil k^2+\frac{2k}{1-x}\right\rceil\right).
$$
If $D<d$ then $N=k$. Use $D$ probes with the adjusted fraction
$x_D=x(1-k/d)/(1-k/D)$. This lies between $x$ and $2x/(1+x)$, bounded away from one for fixed $x<1$. The total loss required is the same. Duplicate existing probes to return from $D$ to $d$. Every word projects to an identical score comparison on the smaller alphabet, and all the original words remain possible. This preserves every budget and the continuous optimum.

To compare exponents when $D<d$, take the dual parameter $\lambda$ in (4) at dimension $D$ and target $x_D$. It is bounded in terms of $x$ alone. Using the same parameter at dimension $d$ gives
$$
 D J_{k/D}(x_D)-dJ_{k/d}(x)
 \ \le\ d F_\lambda(k/d)-D F_\lambda(k/D)
 \ =\ O_x(k^2/D)=O_x(1).
$$
Indeed $F_\lambda(0)=0$ and the two first-order terms at zero agree. The second derivatives are uniformly bounded by (6). Now (18) in dimension $D=O_x(k^2)$ has only the logarithmic factor in (3). When $N>k$ we have $d\le2k+1$ and can use (17) directly. For bounded $k$ the dimension $D$ is bounded in terms of $x$ and the chosen cutoff for $k$. Use the full-loss family of Section 5 in that dimension and duplicate probes as needed. This finishes Theorem A. ∎

## 8. Rigidity before full loss

The optimal rate constrains both the continuous optimum and many of the blocking rows. Keep $x$ in a compact subinterval of $(0,1)$, let $k\to\infty$ and suppose the exact-length loss is at least $xK/N$. Suppose
$$
 \log m\le dJ_\rho(x)+E,\qquad E\ge0,\qquad
 B=E+\log(2k)=o(k).
$$
Use $t,r,b_i,\ell_i$ as in (7) at **any** continuous optimum. Write $\alpha$ for the optimum second marginal in (5).

**Theorem B.** With constants uniform in these parameters,
$$
 \sum_j(r_j-\rho)^2=O(B),\qquad
 \big((1/2-\rho)(k-t)\big)_+=O(B).
 \tag{19}
$$
One can retain at least $c\,e^{dJ_\rho(x)}/\sqrt{k}$ distinct rows, each of which satisfies
$$
 \begin{aligned}
 \ell_i+\sum_j r_j(1-r_j)b_{ij}(1-b_{ij})&=O(B),\\
 \sum_j r_j\,\mathbf1_{\{b_{ij}\ge1/2\}}
              &=\alpha t+O(\sqrt{kB}).
 \end{aligned}
 \tag{20}
$$
Moreover the retained rows together cover all but a vanishing fraction of the conditional law of $Z$ given the correct total in Section 3. The fractional-residue weights in (20) matter when $d\gg k$. Appending unused probes can make unweighted conclusions false.

**Proof.** Remove repetitions of identical rows. This preserves the gap and can only improve the inequalities on $m$. Fix the dual optimizer $\lambda$ in (5). By (10),
$$
 0\le dF_\lambda(\rho)-\sum_j F_\lambda(r_j)
       \le E-\log B_{d,t}=O(B).
$$
Strong concavity bounds $\sum_j(r_j-t/d)^2$ by $O(B)$. If $t\le k$, Taylor's inequality at $\rho$ also bounds
$d(t/d-\rho)^2+ (1/2-\rho)(k-t)$
by $O(B)$ since $F_\lambda'(1/2)=0$ and $-F_\lambda''$ is bounded below. If $t>k$ then $\rho$ differs from $1/2$ by at most $1/(2d)$ and symmetry permits the same squared bound by replacing $t$ with $d-t$. This proves (19). We also have $xk/2\le t\le 2k$.

For each row define $a_j$ by tilting its original probability $p_0(r_j)$ by log odds $\lambda b_{ij}$. Thus $p_0(r_j)\le a_j\le p_1(r_j)$. When $r_j=0$ set $a_j=0$. Put
$$
 \mu_i=\sum_j a_j,\qquad
 D_i=-\sum_j\log \mathbb E e^{\lambda b_{ij}(Z_j-r_j)}.
$$
Each term in $D_i$ is nonnegative by (8). The second derivative of the log moment in $b$ is $\lambda^2 a_j(1-a_j)$ along the tilt. It is at least $c\,r_j(1-r_j)$ uniformly, since the odds along this tilt stay within a bounded factor of the odds of $r_j$. The function vanishes at both endpoints, so
$$
 D_i\ge c'\sum_j r_j(1-r_j)b_{ij}(1-b_{ij}).
$$

Reversing this row's tilt on (7), and additionally requiring the correct total, bounds its probability by
$$
 e^{-\lambda L-\lambda\ell_i-D_i}
 \Pr_{a}\!\left(\sum Z_j=t\right)
 \ \le\
 e^{-\lambda L-\lambda\ell_i-D_i-c''(\mu_i-t)^2/k}.
 \tag{21}
$$
For the last bound use $\mu_i\le C t\le 2Ck$ and the exponential Markov inequality. Indeed the centered log moment is at most $\mu_i(e^s-1-s)\le C_1ks^2$ for $|s|\le1$. Choosing $s$ proportional to $(t-\mu_i)/k$ with sufficiently small positive constant gives (21).

Discard rows for which $\lambda\ell_i+D_i+c''(\mu_i-t)^2/k$ exceeds $C_2 B$. The conditional probability covered by discarded rows is at most
$$
 m\,e^{-dJ_\rho(x)-C_2B}/B_{d,k}
       \le C\sqrt k\,e^{E-C_2B}=o(1)
$$
for $C_2$ sufficiently large. Each retained row has conditional probability at most $e^{-dJ_\rho(x)}/B_{d,k}$. Hence at least the claimed number remain. They satisfy the first part of (20) and $|\mu_i-t|=O(\sqrt{kB})$.

Round each $b_{ij}$ to the nearer endpoint $e_{ij}$, choosing one at ties. Since the derivative of $a_j$ is $\lambda a_j(1-a_j)\le C r_j(1-r_j)$, this changes $\mu_i$ by at most $O(B)$. Put $c_b(r)=p_b(r)/r$ for $b=0,1$, extended at zero by the constants of Section 2. These functions are uniformly Lipschitz in $r$. By (19),
$$
 \sum_j r_j|r_j-\rho|
 \le\sqrt{t\sum_j(r_j-\rho)^2}=O(\sqrt{kB}).
$$
Consequently
$$
 t=c_0(\rho)t+(c_1(\rho)-c_0(\rho))
          \sum_j r_j e_{ij}+O(\sqrt{kB}).
$$
The coefficient difference is bounded below by a positive constant, and
$(1-c_0(\rho))/(c_1(\rho)-c_0(\rho))=\alpha$ by (5). This proves (20). ∎

For $d=O(k)$ and polynomial overhead over the optimum exponential term, the squared displacement in (19) is $O(\log k)$. On the retained rows the unweighted sums $\sum b_{ij}(1-b_{ij})$ are also $O(\log k)$: all but $O(\log k)$ residues stay bounded away from the endpoints. The corresponding high-coordinate counts are $\alpha d+O(\sqrt{d\log k})$ by (19), (20) and Cauchy–Schwarz.

## 9. Comparison and remaining gaps

The earlier Graviterra notes on margin entropy proved a finite lower bound with a term proportional to $\sqrt d$ in the logarithm, and a polynomial-factor construction at positive density near one half. The earlier sharp margin note proved the exact full-loss count and its one-copy transition. These are the starting results here. Equation (2) also recovers their binomial endpoint.

* [Berger's type covering lemma as stated by Csiszár, Lemma VI.1](https://iest2.ie.cuhk.edu.hk/~whyeung/post/manuscript/06_SAEP/method%20of%20types.pdf#page=11) already gives the rate in (1) for just the uniform binary type class, using the distortion in Section 1. In the present problem this is the restricted case of a uniform fractional center, binary rows and the nearest $k$-set roundings only. The issue is proving a converse for **every** real center and row, then covering **all** shorter frequencies while leaving one prescribed future win.
* [Fedotov, Harremoës and Topsøe](https://web.math.ku.dk/~topsoe/af%2Bph%2Bft.pdf#page=1) parameterize Vajda's tight bound. Our sparse limit uses probability difference, half of their one-norm parameter. The binary function itself is classical.
* [Lipton and Young, Theorem 2](https://www.cs.ucr.edu/~neal/publication/Lipton94Simple.pdf#page=3) give a sampling upper bound on the loss of a uniform multiset strategy. [Klein and Young, Section 3](https://www.cs.ucr.edu/~neal/publication/Klein15Number.pdf#page=7) give lower bounds on the support of approximate mixed strategies. Integer budget and cardinality of support are separate constraints.
* [Bertail and Clémençon](https://arxiv.org/abs/1610.03776) use conditioning of independent indicators to study fixed-size sampling. [Greene and Wellner](https://arxiv.org/abs/1507.08298) study sharp exponential estimates for the hypergeometric distribution. Section 3 chooses a particular sampling law depending on the desired loss, and Section 4 treats general real rows using two simultaneous local probabilities.

No priority claim for these extensions follows from these comparisons. The remaining gap at fixed positive density and interior $x$ is a factor of order $k$ between the sufficient and necessary row counts. At very low density the displayed gap includes a further $\log(2k)$. The estimates do not give the exact finite minimum in general. In particular (3) does not assert uniform constants as $x$ approaches either endpoint.
