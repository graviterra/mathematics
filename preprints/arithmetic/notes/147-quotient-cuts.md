# A small multivariate divisibility witness is enough to split

Research derivation • 14 December 2026 • with an adversarial check by the Ultra reviewer

A lattice can yield many equations that still leave a curve of solutions. Here the curve can be used again. Each round either adds an independent equation in a fixed finite-dimensional vector space or finds a factor. The argument needs just one representation of a multiple of a hidden divisor. [Note 136](136-small-coordinates.md) required small representations on both sides of a product.

## 1. Statement

Fix positive integers $r,f$ and a rational $0<\beta<1$. There is an $\epsilon>0$ depending only on these constants with the following property. Given $N>1$ and an integer polynomial $F$ of degree at most $f$ in $r$ variables, suppose there exists $x\in\mathbb Z^r$ such that
$$
 \max_i |x_i|\le N^\epsilon,\qquad
                     N^\beta\le \gcd(N,F(x))<N.                 \tag{1}
$$
A deterministic algorithm returns a proper factor of $N$ in time polynomial in the input bit length. Neither the point, the gcd, nor any prime is supplied. There is no squarefreeness assumption. A polynomial list of $F$ works if any one qualifies. The algorithm may find a factor other than the promised gcd. For distinct semiprimes it then decides all the original coefficient queries by [note 01](01-signatures.md).

This proves a small positive exponent in fixed dimension. It is important to distinguish this from the substantially larger heuristic ranges in the literature. [Herrmann and May, Assumption 1](https://www.iacr.org/archive/asiacrypt2008/53500412/53500412.pdf#page=5) discuss algebraic independence and extraction in the linear problem. Here there is no assumption of independent output polynomials. The argument below gives no comparable large numerical threshold. [Note 148](148-two-coordinates.md) gives a separate explicit bound and examples for two unknowns. No historical priority claim is made.

## 2. A bounded space in which to accumulate equations

Let $P_d$ denote the rational polynomials of total degree at most $d$. Choose a constant multiple $D$ of $f$ so large that
$$
         (1-\beta/2)^{-D/f}>\binom{D+r}{r}=n .
$$
Maintain a rational vector subspace $U\subseteq P_D$, initially zero, on which evaluation at the desired point is zero. Where we branch it suffices that at least one branch retains that property. Discard branches containing the constant one.

Here and below use a trial integer bound $H\ge2$ on the coordinates. We can try powers of two through $2N$, testing returned factors by division. All constants in height bounds can depend on the fixed parameters but not on the trial. For the proof take $H$ within a factor two of the larger of two and the true coordinate size.

**Compression.** After any insertion write a rational basis of $U$ as rows of coefficients in the monomials of $P_D$. Find an integer basis of its exact integral kernel and reduce it by LLL with parameter $3/4$. Retain rows of Euclidean length at most $2^n\sqrt n H^D$, and replace $U$ by the rational annihilator of the retained rows. With no retained rows the branch is inconsistent.

This only enlarges $U$. The column of monomial evaluations at the point is in the integral kernel, of length at most $\sqrt n H^D$. As in [note 141](141-critical-sum.md), if its last nonzero basis coefficient is at index $i$, the $i$th Gram–Schmidt length is at most this norm. All reduced rows through that index have length at most $2^{n/2}$ times the same norm by the successive length and size-reduction inequalities. Thus the retained span still contains the evaluation column. Every new defining equation can be taken to have coefficient sizes at most $H^{O(1)}$ by solving with minors of the retained vectors. In particular this bound resets after every insertion, irrespective of the size of the inserted coefficients.

The integral kernel is saturated, for instance by integer normal forms. Using an arbitrary list of independently denominator-cleared rational kernel vectors here could lose the small evaluation vector. We use [the classical LLL bounds and polynomial arithmetic](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1982f/art.pdf).

## 3. Selecting a multiplication map

Let $V_d$ be spanned by a subset of the degree-at-most-$d$ monomials complementary to $U\cap P_d$ in $P_d$. Write $\pi_d$ for projection to these representatives and $m_d=\dim V_d$. Choose the representatives by rational linear algebra. All projection denominators and numerators are bounded by $H^{O(1)}$. Test denominators against $N$ by gcd, accepting any proper factor. A denominator divisible by $N$ aborts this branch. We show below why this cannot happen on the necessary small trial for sufficiently large inputs.

We have $m_0=1$ on a consistent branch. Some $d\in\{f,2f,\ldots,D\}$ satisfies
$$
                  m_{d-f}>(1-\beta/2)m_d                         \tag{2}
$$
by multiplying the reverse inequalities and comparing with $m_D\le n$. Form the bilinear map
$$
               B:V_f\times V_{d-f}\longrightarrow V_d,\qquad
                             (a,c)\longmapsto \pi_d(ac).
$$
These are representative subspaces. We need no assertion that an arbitrary quotient by linear equations is a ring. Multiplication uses the chosen representatives, and projection preserves evaluation on a consistent point. In particular $\pi_f F$ evaluates there to $F(x)$.

## 4. If a product vanishes, branch

Check over $\mathbb C$ whether $B(a,c)=0$ with both arguments nonzero. Normalize one coefficient of each argument to one and try the possible indices. This is a fixed-size system of polynomial equations. A solution, when one exists, can be sampled with algebraic coordinates in polynomial bit time. One implementation writes real and imaginary parts and uses [real algebraic sampling in fixed format](https://www.math.purdue.edu/~sbasu/raag_survey2011_final-sep4-2014.pdf). Equivalently choose a closed algebraic point by elimination. Degrees are bounded in fixed format and exact arithmetic in the resulting number field takes polynomial bit time.

Take one such pair. Since $ac$ lies in the scalar extension of $U$, at the hidden integer point either $a(x)=0$ or $c(x)=0$. Expand each polynomial in a rational basis of the common coefficient field. On each of the two branches insert the rational component equations from its factor, clearing denominators. At least one branch is consistent. Each branch adds at least one genuinely new rational equation since its nonzero factor was in a complementary monomial space. Compress and restart.

This step handles a relation common to many other equations even when it factors only over an extension. The rationality of the desired point is essential.

## 5. If no product vanishes, certify the rank modulo the input

Here is a finite integer certificate for passing from characteristic zero to the unknown prime divisors. Clear the small denominators of the bilinear tensor, recording their gcds as before. Denote its integer coordinate forms by $B_l(a,c)$. With no nonzero pair of complex zeros, every $a_i c_j$ vanishes on their common zero set. By the Nullstellensatz a power of each $a_i c_j$ lies in their ideal. Thus for some $t$, every monomial of bidegree $(t,t)$ lies in the ideal, by pairing the $t$ factors from each block and using the pigeonhole principle.

In matrix terms the $B_l$ times monomials of bidegree $(t-1,t-1)$ span all forms of bidegree $(t,t)$. Indeed take that bihomogeneous component of the ideal representation. Look for a full-size nonzero integer minor $J$ of this coefficient matrix. There is a bound on the first successful $t$ depending only on the dimensions. The full-rank conditions are Zariski open in the space of all tensors of the given dimensions, and the open sets are increasing with $t$ by multiplication. They stabilize by the Noetherian property of this space. Searching successive $t$ after the complex test is therefore a fixed-format operation. In particular $0<|J|\le H^{O(1)}$.

Compute $\gcd(J,N)$, taking any proper split and dropping the branch on gcd $N$. Otherwise, at every prime dividing $N$, the same matrix spans all forms. No pair of nonzero vectors can have zero product there, since a monomial $a_i^t c_j^t$ would be nonzero. This integer-minor check was suggested in the adversarial review. It avoids assuming that reduction preserves irreducibility of any particular equation.

## 6. The new equation

Project $F$ to $V_f$ and reduce its coordinates modulo $N$ using the denominator inverses. A coordinate with proper gcd gives a factor. If all are zero, $F(x)$ would be zero modulo $N$, so drop the branch. Otherwise one coordinate is a unit. By section 5 the matrix of $c\mapsto B(\pi_f F,c)$ has full column rank modulo every prime dividing $N$. Its map over $\mathbb Z/N$ is therefore injective. At each prime power some maximal minor is a unit, and the Chinese remainder theorem combines the injections.

Take the lattice of all integer coefficient vectors in the monomial basis of $V_d$ whose reduction modulo $N$ lies in this image. It is generated by lifts of the columns and $N$ times the coordinate vectors. Its determinant is exactly
$$
                            N^{m_d-m_{d-f}} .
$$
Every vector represents a polynomial $P$ whose evaluation at the hidden point is divisible by $g=\gcd(N,F(x))$. Indeed it agrees modulo $N$ there with $F(x)$ times the evaluation of a polynomial representative. The evaluation entries are integers because the basis consists of monomials.

By (2), LLL gives a nonzero vector of norm at most $2^{(m_d-1)/4}N^{\beta/2}$. It follows that
$$
                   |P(x)|\le\sqrt n\,2^{n/4}H^D N^{\beta/2}<g     \tag{3}
$$
on the small trial. Therefore $P(x)=0$ as an integer. Since $P\in V_d$ and is nonzero this adds a new equation to $U$. Compress and restart.

## 7. Termination and scope

Every continuing branch strictly increases $\dim U$. Depth is at most $n$ and the branching factor is at most two. All the exceptional denominator and minor magnitudes have a bound $H^C$ for some fixed constant $C$. Choose $\epsilon$ small enough that $\epsilon C<1/2$ and $\epsilon D<\beta/4$. For sufficiently large $N$, even the harmless factor in the dyadic trial bound leaves all the exceptional integers strictly below $N$ in absolute value and ensures (3). Consequently a consistent branch cannot terminate without a proper split.

For a finite control independent of the unspecified constants, begin by testing the constant box $\{-1,0,1\}^r$ directly by gcd. Discard branches failing the stated size or denominator tests. Choose a preliminary sufficient exponent and a threshold $N_0$ beyond which the proof works, then decrease the exponent further if necessary so $N_0^\epsilon<2$. Every qualifying integer point below that threshold lies in the initial box. Neither $N_0$ nor $\epsilon$ has to be computed by the algorithm.

The result is constructive given the polynomial $F$. It does not produce a suitable $F$ on every $N$. The obstacle has moved from independent elimination to the size of a representation. One application to the input alone is the [integer cofactor search](150-cofactor-boxes.md).
