# A large common order is rare for rounded polynomial exponents

Research derivation with Astra Ultra • 14 December 2026

Astra supplied the divisor estimate for fixed exponent formulas and the idea of applying an inverse estimate twice. An audit found a quantifier issue in passing to variable orders. The common divisor may change with the cofactor. Section 2 controls a sufficient list of divisors **before** the two inverse estimates. This gives a statement about arbitrary large partial agreement, even when no particular generator was prescribed.

## 1. Statement

Fix $\eta,\theta>0$, fixed degree $k$ and fixed positive $C,K$ with $C\ge1$. Take dyadic boxes
$$
       X\le p<2X,\quad Y\le q<2Y,\qquad XY=Z,\quad X,Y\ge Z^\eta .
$$
Here $p$ is prime and $q$ may be any positive integer. Put $b=\lceil\log_2(4Z)\rceil$. For each box allow polynomially many real polynomials $P$ of degree at most $k$, with coefficients of magnitude at most $2^{O(b^C)}$. The coefficients can depend on the box. An algorithm can choose between the polynomials in any input-dependent way.

**Theorem.** For some $\rho,\delta>0$ depending only on the fixed parameters, at most $O(Z^{1-\delta})$ pairs admit any nonzero integer $E$ with
$$
    |E-P(pq)|\le Z^\rho,\qquad
    \gcd(E,p^h-1)\ge Z^\theta,\qquad 1\le h\le b^K .               \tag{1}
$$
This includes exact polynomials, arbitrary rounding of a single polynomial and a small input-dependent additive error. Even a polynomial-size list of offsets applied after a single affine truncation is allowed. The theorem is uniform over the coefficients. No efficiency assumption is needed on how a member is selected.

This matters for the earlier positive results. For balanced semiprimes even the order of 2 alone is usually too large for these formulas to annihilate. The exceptional sets can still contain entire special families such as the progression used in [note 113](113-order-profiles.md). Arbitrary efficient algorithms can use other operations.

## 2. Controlling which divisors matter

Fix $h$ first. Its polynomially many possible values and the polynomials in the list cost only $Z^{o(1)}$ at the end. Choose $0<\gamma<\min(\theta,\eta/3)$ and put $D=Z^\gamma$. Any gcd in (1) has a divisor $d$ of one of two forms.

1. A prime exceeding $D$.
2. An integer in $[D,D^2]$, obtained by multiplying prime factors with multiplicity until reaching $D$ if none exceeds it.

For each $p$, include all such divisors of $p^h-1$ on a mathematical list. There are at most $O(b^{K+1})$ candidates of the first kind. For the second kind put
$$
                 g_h(a)=\#\{x\bmod a:x^h=1\bmod a\}.
$$
It is multiplicative. At primes $l\nmid h$, every positive prime power has $g_h(l^j)=\gcd(h,l-1)$ by simple root lifting. At primes dividing $h$ the standard cyclic unit group at odd prime powers and the two cyclic factors at powers of two give $g_h(l^j)\le 2h$. For the latter bound one can also lift on the subgroup congruent to one modulo $l$ for odd $l$, or one modulo four for $l=2$, using the valuation increase by one on raising to $l$.

We need the uniform bound
$$
                  \sum_{a\le D^2}\frac{g_h(a)}a=Z^{o(1)}.          \tag{2}
$$
Use the product of local geometric sums. The primes dividing $h$ contribute $O(\log^2 b)$ to its log. For the others the log is bounded by a constant times
$$
 \sum_{e\mid h}\varphi(e)\sum_{\substack{l\le D^2\ \mathrm{prime}\\l\equiv1\bmod e}}\frac1l ,
$$
by $\sum_{e\mid t}\varphi(e)=t$. The inner sum is $O((1+\log\log(3D^2))/\varphi(e))$. Count the at most one prime up to $2e$ in this class directly, then sum over the dyadic intervals starting at $2e$ with [the Brun–Titchmarsh inequality](https://math.dartmouth.edu/~carlp/aks240817.pdf#page=36), which gives $\pi(x;e,1)\ll x/(\varphi(e)\log(x/e))$ for $x>e$. Thus the log is $O(\log^2 b+\tau(h)\log b)=o(b)$. We use the elementary fixed-fold divisor bound $\tau_j(v)=v^{o(1)}$. Indeed $\binom{a+j-1}{j-1}$ at each prime power is bounded by $j^a$, absorbed by $l^{\epsilon a}$ at large primes, and by a constant times $l^{\epsilon a}$ at the finitely many smaller ones for any fixed $\epsilon>0$.

As $D^2<X$, the total number of incidences in the second list, even counting all integers in the $p$ interval, is at most $2X\sum_{a\le D^2}g_h(a)/a$. Thus for any fixed small $\epsilon>0$ we can discard $O(XZ^{-\epsilon+o(1)})$ exceptional $p$ and have at most $Z^\epsilon$ choices per remaining $p$. This is an average over $p$, independent of $q$. No list has to be computed.

## 3. Agreement with a fixed integer

For a nonzero integer $M$ with bit length $O(b^C)$, the number of $p$ having a listed $d\mid M$ is $O(XZ^{-c})$ for some fixed $c>0$. Indeed for the large prime case, there are $O(b^C)$ primes to consider and each gives at most $h(X/D+1)$ possibilities. For the short divisors choose a fixed $0<\sigma<1$ so close to one that $(C+K)(1-\sigma)<1$. Their count is bounded by
$$
             2X D^{-(1-\sigma)}\sum_{a\mid |M|}g_h(a)a^{-\sigma}.
$$
The sum is $Z^{o(1)}$. In its Euler product the primes dividing $h$ contribute $O_\sigma(\log^2 b)$ to the log. For the others bound the log by a constant times $\sum_{l\mid M}\gcd(h,l-1)l^{-\sigma}$. Group by $e=\gcd(h,l-1)\mid h$. Within a group $l=1+ej$ with distinct positive $j$, at most $O(b^C)$ of them. Their contribution is $O_\sigma(e^{1-\sigma}b^{C(1-\sigma)})$. Summing over the divisors of $h$ gives $b^{(C+K)(1-\sigma)+o(1)}=o(b)$. This proves the claim, uniformly in $M$. Its power saving will absorb a sufficiently small power of $Z$ possible choices of $M$.

## 4. An inverse estimate with the scale of the tolerance retained

Let $L\ge Z^\eta$ and $L\le Z$, let $f$ be a real polynomial of fixed degree $j\ge1$ with leading coefficient $a$, and write $\|x\|$ for distance to the nearest integer. Suppose
$$
           \|f(n)\|\le w
$$
on at least $L Z^{-\xi}$ integers of an interval of length $L$, with $w\le Z^{-\lambda}$ for a fixed $\lambda>0$. For sufficiently small fixed $\xi$ relative to $\eta,\lambda,j$, there is a positive integer $u\le Z^{O_j(\xi)}$ with
$$
                 \|u a\|\le w L^{-j} Z^{O_j(\xi)}.                \tag{3}
$$

First, if $\|\alpha n\|\le w'$ on at least $T/B$ of $1,\ldots,T$, two hits differ by $1\le s\le 2B$ when $T/B$ is large. Then $\Delta=\|s\alpha\|\le2w'$. If $\Delta=0$ we are done. In each progression modulo $s$ the lifted values advance by $\pm\Delta$ per step. In $J$ steps they can visit at most $J\Delta+2$ integer neighborhoods, spending at most $1+2w'/\Delta$ steps in each. Summing gives $O(w'T+s w'/\Delta)$ hits. If $w'B=o(1)$, this forces $\Delta\ll B^2w'/T$.

For the polynomial case, let $S$ be the hit set and embed its interval in a cyclic group of length $4L$, using integral interval lengths. A set of density $\alpha$ in this group has at least $\alpha^{2^j}(4L)^{j+1}$ additive $j$-cubes with ordered base and steps. This follows inductively by averaging the preceding dimension over intersections of $S$ and its translates, applying convexity and using average intersection density $\alpha^2$. Each edge lifts uniquely to an integer of absolute value less than $L$, and parallel edges have the same lift. Thus these are actual integer cubes. Those with a zero step cost $O_j(L^j)$, negligible for small $\xi$.

For a remaining cube the alternating sum over its vertices gives
$$
            \|j!\,a\, |s_1\cdots s_j|\|\le 2^j w .
$$
Each positive step product has at most $2^j L\,\tau_j(|s_1\cdots s_j|)=L Z^{o(1)}$ representations including the base. We get at least $L^j Z^{-2^j\xi-o(1)}$ distinct integers up to $L^j$. The linear estimate with $T=L^j$ now proves (3), absorbing $j!$ into $u$. The $o(1)$ is absorbed by a fixed multiple of $\xi$ for sufficiently large $Z$.

## 5. Two inverse estimates and descent

Take the remaining $p$ of section 2. We show that a degree-$j$ polynomial with leading coefficient $a$ can be replaced by one of degree $j-1$ if many pairs work. Allow current additive error $Z^{s\epsilon}$, initially $s=1$, where $s$ is bounded solely in terms of the fixed degree after each step. Choose $\epsilon$ sufficiently small for all the finitely many applications below.

Primes with fewer than $YZ^{-2\epsilon}$ successful $q$ cost at most $Z^{1-2\epsilon}$ pairs. For any other $p$ choose one listed $d=d(p)$ that works for at least $YZ^{-3\epsilon}$ choices of $q$. This is where (2) is needed. Since $d\mid E$, apply (3) to $P(pq)/d$ as a polynomial in $q$, with tolerance $Z^{s\epsilon}/d$. We get
$$
      1\le u\le Z^{O_j(\epsilon)},\qquad
      |u a p^j-k_p d|\le Y^{-j} Z^{O_{j,s}(\epsilon)}
$$
for an integer $k_p$. The bound on $u$ depends on the density and degree, independently of $d$. Group by $u$. Groups smaller than $XZ^{-c_j\epsilon}$ together cost at most $XZ^{-\epsilon}$ primes by choosing a fixed $c_j$ larger than the exponent constant for $u$ plus one.

In each remaining group apply (3) to $u a p^j$ as a polynomial in $p$, using the last displayed error. This yields
$$
       1\le v\le Z^{O_{j,s}(\epsilon)},\qquad
       |v u a-M|\le Z^{-j+O_{j,s}(\epsilon)}
$$
with one integer $M$ per group. Consequently $|v k_p d-Mp^j|\le Y^{-j}Z^{O_{j,s}(\epsilon)}<1$. Both terms are integers. Since $d\mid p^h-1$, it follows that **$d\mid M$**.

If $M\ne0$, section 3 bounds the group by $O(XZ^{-c})$. Its bit length meets that lemma by the coefficient bound and polynomial degree. The number of groups is absorbed by the saving. If any large group has $M=0$, then $|a|\le Z^{-j+O_{j,s}(\epsilon)}$. The leading monomial is $O(Z^{O_{j,s}(\epsilon)})$ on the entire box and can be absorbed in the error. Repeat at degree one lower. At degree zero there are at most $Z^{O_k(\epsilon)}$ possible nonzero integer outputs, and section 3 applies to each.

For clarity, the constants at each stage can be chosen in order before fixing $\epsilon$. Start at $s=1$, enlarge $s$ by the bounded constants of the two estimates whenever descending, and stop after at most $k$ steps. Choose $\epsilon>0$ small enough that all density losses satisfy (3), all tolerance exponents remain below half of $\min(\gamma,\eta)$ after allowing the losses, and all list costs in section 3 are below half its saving. This proves (1) with $\rho=\epsilon$ and a positive final $\delta$.

## 6. Consequences and exclusions

For balanced $p,q\in[X,2X)$ the order of 2 at $p$ is at least $X^{1/3}$ except for $O(X^{2/3})$ primes. Every exceptional prime divides $\prod_{j\le X^{1/3}}(2^j-1)$, of bit length $O(X^{2/3})$. Thus (1) excludes a hit even at base 2 on all but a power-saving fraction of these pairs. The same holds with the primes interchanged. The prime number theorem supplies the denominator for a relative comparison within balanced semiprimes.

For an integral polynomial matrix $B(N)$ of dimension at most $b^K$, reduction at $p$ gives $B(0)$. Suppose $B(0)$ has polynomial-bit entries and no root-of-unity eigenvalue in characteristic zero. For $T=X^{1/3}$ the product $\prod_{j\le T}\det(B(0)^j-I)$ is a nonzero integer of bit length $O(T^2\operatorname{poly}(b))$ by the matrix product and determinant bounds. Outside that many exceptional primes any nonzero eigenvalue in characteristic $p$ has order above $T$. If a positive $E$ makes $B(N)^E-I$ singular modulo $p$, some such eigenvalue has order dividing $E$ and $p^h-1$ with $h$ at most the dimension. The theorem applies. The root-of-unity restriction is necessary. A two-dimensional upper unitriangular matrix with off-diagonal one raised to $N$ is the identity at every prime of $N$.

The restriction concerns the formula for the exponent and the **large-order condition**. It does not cover arbitrary polynomial-time programs, iterated truncations with unrestricted branching, general modular circuits or arbitrary individual entries of matrix powers. A degree growing with $b$ is outside the inverse estimate as used here. A highly structured family can lie entirely in the exceptional set. These are mathematical bounds, without a numerical exponent fit or a claim of formal verification.
