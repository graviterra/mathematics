# Removing the public sum and every effect that omits a coordinate

Research derivation • 14 December 2026

[Note 193](193-external-reference.md) gave a warning. A public statistic can predict hits better than chance even when it only sees the sum of the hidden rows. Here is an exact cancellation and a **sufficient** condition for the remaining signal to factor arbitrary composites. The condition is on averages over sets of queries. Individual answers may be useless as predictions. The search over averages has dimension at most three.

The arithmetic input is the same prime supply as [note 192](192-period-gap.md). This note supplies a decoder and a test for a proposed signal. It does not supply a signal satisfying that test from $N$.

## 1. A finite contrast

Let $\ell$ be prime. Fix $k=2$ or 3 distinct probe coordinates, called a frame $J$. Take uniform $z\in\mathbb F_\ell^k$ including zero. The public vector $V_J$ lists the quotient logarithms of $N$. For each nonzero vector $w$ up to scaling, define
$$
 C_J(w)=\mathbb E[F_J(z)\mid w\cdot z=0]-\mathbb E[F_J(z)] .
$$
Here $F_J$ is a proposed rational measurement of polynomial bit length on the public instance, frame and coefficient vector. Use only $w$ with **every entry nonzero** and exclude the line of $V_J$. Normalize the first entry to one. All candidate directions, samples and contrasts can be enumerated in polynomial time in $\ell$. At $k=3$ it suffices to compute $\ell^3$ values and do $O(\ell^4)$ additions by solving for the first coordinate on each plane.

Two cancellations hold identically.

* Every function of $V_J\cdot z$ has zero contrast. Two independent linear forms on a uniform vector are jointly uniform.
* Every function missing even one coordinate has zero contrast. On the indicated plane the omitted coordinate is determined by all the others, which stay uniform and independent.

Both conclusions extend to arbitrary sums of such functions, of any amplitude within the bit budget. For three coordinates this includes every additive combination of arbitrary two-coordinate tables. In general it does not include nonlinear combinations of those tables. The method is a finite hyperplane average, equivalently the sum of the nonconstant Fourier coefficients along one line. No claim of novelty for this transform is intended.

## 2. Sufficient signal conditions

For the proof write $N=\prod_{i=1}^t P_i$ with $P_i=p_i^{e_i}$ the maximal prime powers. Handle primes, perfect powers and small factors first. Let $v_i$ be the row of quotient logarithms of $P_i$, so $V=\sum_i v_i$. Since $\ell>b$, the row kernels are unchanged on replacing $P_i$ by $p_i$. Let $t\ge2$ and $\ell>8t$. Use frames where the restricted rows are nonzero, pairwise nonproportional, and nonproportional to the nonzero public vector. At least one row must have all entries nonzero. Section 3 ensures enough such frames without knowing the factors.

Write $A_J$ for any sum of the canceled functions in section 1. Either of these models suffices, with unknown scale $a_J>0$ which may vary with the frame.

1. **A weak response to a hit.** Take
$$
       F_J(z)= A_J(z)+a_J [\,\exists i:\ v_{i,J}\cdot z=0\,]+E_J(z).
$$
2. **Individual responses with unknown shapes.** Take
$$
       F_J(z)= A_J(z)+\sum_i g_{i,J}(v_{i,J}\cdot z)+E_J(z),
       \qquad a_J\le g_{i,J}(0)-\mathbb E_{x}g_{i,J}(x)\le 2a_J .
$$
Only the displayed scalar contrast of each univariate function matters. No values of $g_{i,J}$ are supplied.

For either model assume that the contrast of the error in every tested direction is at most $a_J/8$ in absolute value. A sufficient condition is $\mathbb E|E_J|\le a_J/(8(\ell+1))$ since conditioning costs at most $\ell$. Another is the pointwise bound $|E_J|\le a_J/16$. Exact rational evaluation is assumed. For sampled estimates the resulting error in the contrasts must fit the same budget. A tiny signal buried under sampling noise need not be cheap to measure.

**Decision rule.** Take all candidate directions with contrast exceeding one third of the maximum. These are exactly the restricted hidden rows with all entries nonzero, up to scale.

In model 1 the unrestricted hit probability is at most $t/\ell$. It rises to one on a true plane. On any other candidate plane every individual hit still has probability $1/\ell$, so their union has probability at most $t/\ell$. With the error included, true scores are greater than $3a_J/4$ and at most $9a_J/8$. False scores are less than $a_J/4$. In model 2 independence cancels every individual response except the one with the proposed direction. True scores are between $7a_J/8$ and $17a_J/8$, false scores at most $a_J/8$. In each case the claimed threshold separates them without knowing the scale. This also explains the need for at least one true candidate per frame.

## 3. Handling zeros, unknown anchors and arbitrary composites

A missing coordinate has just been made invisible. One cannot assume it away. Also the algorithm must avoid combining ambiguous guesses across many fields. Here is how both difficulties are handled.

Use the setup of note 192 with $\ell>64(b+1)^2$. At each order use only primes $r$ with $V_r\ne0$, a public filter. On the original anchor pool the log weight of the excluded set is at most $2/\ell$ of the total. The rows still have full rank since the zero set of any nonzero combination has weight at most $2/\ell$ before filtering. Use integer weights $\lfloor\log_2 r\rfloor$ on the retained pool. For any nonzero linear combination of the formal rows, its zero set now has weight fraction at most $4/(\ell-2)$, by rounding and conditioning.

Choose two anchors $u,v$ independently using those weights. With probability at least
$$
        1-\frac{4}{\ell-2}\left(2t+\binom{t+1}{2}\right)>\frac12
$$
every row is nonzero at both anchors and the $t$ ratios $v_{iv}/v_{iu}$ are distinct from each other and from the public ratio $V_v/V_u$. Indeed exclude zeros at $u$, then for fixed remaining $u$ exclude zeros at $v$ and the coincidences of two ratios among the $t$ rows and their sum. Each coincidence is the zero of a nontrivial linear combination, since $t\ge2$ and the rows are independent. Successful anchors are necessarily distinct.

* On $(u,v)$ the threshold gives exactly the distinct ratios $\alpha$ and hence the number of rows.
* For each other retained coordinate $r$ use $(u,v,r)$. Each hidden row is still separated from all the others and from the public vector by the first two entries. At least one has nonzero last entry since $V_r\ne0$. For every detected $(1,\alpha,\lambda)$ insert $\lambda$ in row $\alpha$. Fill **zero** for each missing $\alpha$. This is correct because a missing last coordinate is the only way a hidden row now evades the contrast.
* Use the full-rank linear solve of note 192 to restore the scales from $V$. Sort the resulting actual rows lexicographically in a fixed order of coordinates.

Enumerate all anchor pairs and take a weighted majority of the resulting sorted matrices at this $\ell$, counting invalid attempts and equal anchors as failures in the full denominator. Every good pair returns exactly the same matrix. The count above gives a deterministic unique majority. Thus even arbitrary behavior on unsuitable frames creates no exponential product of possibilities across orders.

For the data coordinates needed in note 192 section 4, filter $V_r=0$ **before** assigning repeated primes to orders. At each order the same splitting estimate holds through that section's $X$ for the single nonzero sum row, using $\mathbb Q(\zeta_\ell,N^{1/\ell})$ of degree $\ell(\ell-1)$. Its log discriminant is $O(\ell^2(b+\log\ell))$ by the same power basis estimate. The error at $X=(100L)^{20}$ is $o(X/\ell^2)$, so at most $2/\ell$ of the weight is lost per order for sufficiently large $b$. The bound on repeated occurrences and the resulting CRT degree and height margins are unchanged up to constants. The reconstruction of all prime powers therefore goes through. The small-prime cutoff can always ensure $p>\ell$ and $\ell>b$ as in note 192.

This proves a deterministic polynomial reduction for either model if the measurements can be evaluated on public data in polynomial time. No test of whether an anchor is good requires access to the actual factors. All discarded directions and the filters use public data. The argument needs the signal conditions on the good frames. Correlation on average over all frames by itself is weaker.

## 4. Finite checks

[The simulation](direction-contrast.csv) uses five systems with two to six maximal prime powers. It evaluates the entire array in each of 65 frames, amounting to 3,730,649 input positions and 82,575 candidate directions. We injected a known hit signal of size 32 through 48, an error between $-2$ and $2$, and nuisance terms scaled by ten million. The canceled part by itself gave exactly zero on every tested direction. In the combined experiment 64,314 false directions had a positive contrast. The largest false score divided by the injected scale was below $0.009$, while the smallest true one exceeded $0.877$. The threshold recovered every direction, all five omitted zero entries, and all five full matrices after rescaling.

The small experiments use one known good anchor pair per example, with $8t<\ell$ and exponents below $\ell$. They test the contrast, zero rule and linear solve. They do not implement the asymptotic anchor majority or reconstruction over many orders. The known factors were used to **inject** the signal. The public baseline did not produce it. See the [replay protocol](REPLAY.md).

For experimental searches this gives a direct rejection test. If a proposed reading always has zero contrast on the allowed directions, it cannot realize either model here. A nonzero contrast is insufficient. The further tests are whether the **same** row labels recur when the third coordinate changes and whether the scales restore consistent actual arithmetic labels.

## 5. An arithmetic target with an exact amplitude

There is a concrete statistic whose contrast is supported **exactly** on the desired directions. For a frame $J$ write $L_J(d)$ for the tuple of quotient logarithms of $d$. Use base-two logs and put $\Lambda_2(p^j)=\log_2 p$ for prime powers $j\ge1$, zero otherwise. Define
$$
 W_J(z)=\sum_{d\mid N}\Lambda_2(d)[\,L_J(d)\cdot z=0\,] .
$$
This measures the number of bits of prime-power mass in a specified kernel. On the good frames it satisfies the exact identities
$$
 W_J(0)=\log_2 N,\qquad \mathbb E_z W_J(z)=\frac{\log_2 N}{\ell},
$$
$$
 \boxed{\displaystyle
 C^W_J(w)=(1-1/\ell)
     \sum_{i:\ v_{i,J}\ \mathrm{proportional\ to}\ w}\log_2 P_i .}
$$
Indeed the divisors $p_i^j$ for $1\le j\le e_i<\ell$ have the same zero test since multiplication by a nonzero scalar preserves the kernel. Their weights sum to $\log_2 P_i$. Conditional on the candidate plane, each such test either always succeeds or still succeeds with probability $1/\ell$ by independence. This proves all three identities, including the zero contrast on every false direction. The unconditioned mean and total are already known from $N$.

The weights may be extremely unequal, so use a fixed absolute threshold in this version. For example, first trial divide through $b^8$. Every remaining prime then contributes more than $8\log_2 b$ bits. With $\ell\ge 3$, a contrast error of at most $\log_2 b$ leaves every true direction above $3\log_2 b$ and every false one below it. One can use the integer threshold $3\lfloor\log_2 b\rfloor$ for $b\ge2$. The same anchors, missing-zero rule, majority and rescaling now recover every prime power. Estimates of the contrasts suffice directly. Even access to the full table is optional. In particular a reading of $W_J$ perturbed by arbitrary canceled terms may be extremely inaccurate pointwise.

Here is a second expression using only a *formal* divisor sum. Let $\chi_z(n)=\exp(2\pi i\,L_J(n)\cdot z/\ell)$ on integers coprime to the frame conductors, extended by zero otherwise. For real $s>1$ the series $L_z(s)=\sum_{n\ge1}\chi_z(n)n^{-s}$ is absolutely convergent. Then
$$
 W_J(z)=[N]\frac{\zeta(s)}{\ell\log 2}
                \sum_{j=0}^{\ell-1}\frac{-L_{jz}'(s)}{L_{jz}(s)} ,
$$
where $[N]$ extracts the coefficient of $N^{-s}$ in a Dirichlet series and $\log 2$ denotes the natural logarithm. This follows by expanding the Euler factors using the geometric series, then using the root-of-unity filter and the divisor convolution with $\zeta$. Only divisors of $N$ enter this coefficient, so the treatment of excluded primes has no effect. The identity is coefficientwise. A numerical value of a series or a zero-location theorem by itself does not give efficient access to this individual coefficient.

**A small example.** Take $91=7\cdot13$, reduce discrete logs modulo 5 at conductors 11 and 31 with primitive roots 2 and 3 respectively. The labels are $(2,3)$ for 7, $(1,1)$ for 13, and $(3,4)$ for 91. For the directions $(1,j)$ the contrasts at $j=1,2,3,4$ are respectively
$$
             \tfrac45\log_2 13,\qquad 0,\qquad 0,\qquad \tfrac45\log_2 7 .
$$
The public direction $j=3$ is discarded in the perturbed experiment. Each average fixes one linear relation among two coefficients and has five terms. This illustrates the identity alone, outside the large-order bounds for the general reconstruction.

The new target is thus the difference of two means of the same arithmetic quantity, at coarse additive precision. Evaluating the defining sum by factoring $N$ is circular. No polynomial procedure to obtain these means on arbitrary inputs from public information is established here.
