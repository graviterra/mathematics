# Choosing a frequency by rounding a square-root expansion backwards

Research derivation with Astra Ultra review • 14 December 2026

The near-square method in [notes 122](122-paired-cubic.md) and [123](123-carry-curve.md) required a square root close to a power of two. Here the grid is chosen from **any product**, using its actual integer square root. No near-dyadic restriction remains on that square root. The unknown half-gap must still be close to the chosen grid.

The method works for gaps as large as any fixed power below one of the square-root scale, by choosing a fixed expansion order. In a representative case the half-gap can reach $P^{5/6}$ with a grid of spacing about $P^{59/72}$, and a distance to the grid of order $P^{1/6}$. Both the number of admissible grid points and the number of integer offsets per point can be exponential in the input length. One six-dimensional lattice per bounded rounding error suffices in that case.

## 1. Statement

Let $M=pq$ for distinct odd primes $p<q$, $P=\lfloor\sqrt M\rfloor$, $B=(q-p)/2$, $A=(p+q)/2$. Only $M$ is supplied. For fixed integers $k\ge1$ and $r\ge2k+6$, set
$$
 d=2r(k+1),\qquad L=2^{\lfloor(\log_2 P)/d\rfloor},\qquad
 V=L^r,\qquad H=\lfloor P^{1-1/(2k+2)}\rfloor .
$$
There is an explicit polynomial-time construction of an integer $U\sim P/L^{r+1}$ and a deterministic polynomial-time algorithm that splits $M$ if
$$
             B\le H,\qquad \operatorname{dist}(B,U\mathbb Z)\le V. \tag{1}
$$
For any product with the first inequality promised, a failed search certifies the second inequality is false. Thus it decides a narrow intensity test of [note 127](127-prime-diffraction.md) on that size range. A split gives every binomial decision by [note 01](01-signatures.md). The splitting argument also works for any odd factor pair obeying the two bounds in a nonsquare integer, in the sense that at least one proper factorization is recovered. In that more general setting a split need not give prime factors or a unique half-gap.

All asymptotic constants below may depend on $k,r$. All functions of powers with fixed rational exponents can be rounded using integer powers and root comparisons. The upper endpoint for the dyadic choice gives $L^d\le P<(2L)^d$. We first give the large-input proof. Section 4 explains effective verification of the success conditions.

## 2. Tuning the integer spacing

Write
$$
        c_j(u)=\binom{1/2}{j}\frac{u^{2j}}{P^{2j-1}},
                  \qquad 1\le j\le k.
$$
Start at $U_0=\lfloor P/L^{r+1}\rfloor$. Working in order $k,k-1,\ldots,1$, round $c_j$ of the current integer to the nearest integer $C_j$. Replace the current integer by the nearest integer to the positive real solution of $c_j(u)=C_j$. A zero coefficient at bounded input size can trigger trial division. The final integer is $U$.

Here is why tuning a lower coefficient does very little damage to earlier ones. Throughout a constant-factor neighborhood of $U_0$,
$$
 |c_j'(u)|\asymp_{k,r} L^{-(r+1)(2j-1)} .
$$
The smallest coefficient magnitude there has order at least $L^{2r-2k}$, by $P\ge L^d$. Rounding and returning to an integer at step $j$ moves the spacing by $O_{k,r}(L^{(r+1)(2j-1)})$. This follows from the derivative bound on the neighborhood, since the total variation available on either side exceeds one for large inputs. The largest movement relative to $U_0$ is $O_{k,r}(L^{2k-2r})$. With fixed $k$, induction keeps every step in the stated neighborhood and proves $U/U_0\to1$.

The immediate coefficient error is $O_{k,r}(L^{-(r+1)(2j-1)})$ from rounding the resulting real root. For $j\ge2$ all later steps together contribute $O_{k,r}(L^{-2(r+1)})$ to this coefficient by the same derivative estimate. For $j=1$ there are no later steps. Thus
$$
          \sum_{j=1}^k |c_j(U)-C_j|(2L)^{2j}=o(1).                \tag{2}
$$
Only a constant number of roots of fixed degrees have been taken. The descending order is essential to this argument.

## 3. Reducing the unknowns to one polynomial and a short congruence

For a pair satisfying (1) write $B=mU+v$, $|v|\le V$, $m\ge0$. Since $H\le P/V$, for large inputs $m\le2L$. Put $x=m^2$, $z=v^2$, $X=4L^2$ and $Z=V^2$.

First, $A=\sqrt{M+B^2}$ differs from $\sqrt{P^2+B^2}$ by less than one. Replacing $B$ by $mU$ costs at most $V(2H+V)/(2P)\le3/2$. The degree-$k$ Taylor remainder of $P\sqrt{1+(mU/P)^2}$ is at most
$$
                  P\big((H+V)/P\big)^{2k+2}=O_k(1)
$$
by the alternating series for large $P$. In fact this bound tends to at most one. By (2), for an integer $e$ of bounded magnitude,
$$
                A=A_e(x)=P+e+\sum_{j=1}^k C_j x^j .
$$
Try all $|e|\le10$ with the effective checks below. For each, set
$$
             g(x)=A_e(x)^2-M-U^2x,\qquad Q=2U .
$$
The identities $A^2-M=B^2$ and $B=mU+v$ give both
$$
           g(x)-z\equiv0\bmod Q,\qquad
           f(x,z)=(g(x)-z)^2-4U^2xz=0 .                          \tag{3}
$$
These two statements have different roles. The congruence will yield a low-degree **integer equality**. The exact equation will then isolate finitely many roots.

As a monic quadratic in $z$, $f$ has discriminant
$$
                  16U^2 x(A_e(x)^2-M).
$$
It has a simple zero at $x=0$, since $M$ is nonsquare. Therefore $f$ is irreducible over $\mathbb Q[x,z]$. This argument works at every trial $e$.

## 4. A lattice of fixed dimension

Use monomials $1,x,\ldots,x^{2k},z$ with weights $1,X,\ldots,X^{2k},Z$. Take the coefficient row of $g(x)-z$ and the $2k+1$ rows equal to $Q$ times each coordinate vector except the last. Scale columns by the weights. Because the final entry of the unscaled relation is $-1$, the dimension and determinant are
$$
 n=2k+2,\qquad \det\Lambda=Q^{n-1}X^{k(2k+1)}Z .
$$
The [LLL bound](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1982f/art.pdf) supplies a nonzero vector of one-norm at most $\sqrt n\,2^{(n-1)/4}(\det\Lambda)^{1/n}$. It suffices that
$$
                n^{n/2}2^{n(n-1)/4}X^{k(2k+1)}Z<Q.              \tag{4}
$$
The left side has order $L^{2k(2k+1)+2r}$, and the right side has order $L^{(2k+1)r-1}$. The difference of exponents is $r(2k-1)-2k(2k+1)-1\ge8k-7>0$. Thus (4) holds for all sufficiently large inputs. At smaller sizes one valid short vector is enough regardless of (4).

After undoing the scaling the vector is an integer polynomial $a(x)+c z$. By (3) it is divisible by $Q$ at every candidate solution and its absolute value is below $Q$. Therefore it vanishes. If $c=0$, find the integer roots of $a$. Otherwise substitute $z=-a/c$ and find the integer roots of
$$
              (c g(x)+a(x))^2+4 U^2 x a(x)c .
$$
This polynomial is nonzero by irreducibility. All its degrees are bounded in terms of $k$. Compute $A_e(x)$ for each candidate in $[0,X]$ and test whether $A_e(x)^2-M$ is a square producing two proper integral factors. The search contains the true sum. No values of $m$ or $v$ are enumerated. The computation uses only polynomial bit lengths.

For an effective uniform procedure with fixed $k,r$, allow a direct small-input fallback if any of the following checks fail. Require $P>0$, nonzero chosen coefficients, $2LU\ge H+V$, $H+V<P$, $V(2H+V)\le3P$, $(H+V)^{2k+2}\le 2P^{2k+1}$, and the sum in (2) at most one. These suffice for $|e|\le10$. At every $e$ check the produced norm and lattice congruence, using trial division if the bound is insufficient. All fallbacks concern only finitely many sizes by the estimates above. In particular no failed norm test is counted as evidence of a missed peak.

## 5. Why small multipliers do not solve the remaining alignment problem

Even if one knows both primes, a polynomial-size multiplier is not guaranteed to move the half-gap into this particular narrow region. Here is a counting argument based on the reviewer's objection.

Write $h=1-1/(2k+2)$ and $u=h-1/d$. Let $p<q$ run through primes in $[T,2T]$ with $q-p\le T^h$, for growing $T$. There are $\gg T^{1+h}/\log^2 T$ such pairs. Divide the interval into $O(T^{1-h})$ boxes of length at most $T^h$ and apply Cauchy–Schwarz to the prime counts, using the [prime number theorem](https://ocw.mit.edu/courses/18-785-number-theory-i-fall-2021/mit18_785f21_pset9.pdf#page=7). The subtracted diagonal has smaller order. All these pairs satisfy $B\le H$ for large $T$.

Fix $p$. Only a bounded number of $L$ values occur on this range. For one such $L$, set $U_p=p/L^{r+1}$ and $\lambda=(2k-1)(r+1)/d$. Uniformly in $q$ the rounding argument and $P-p=O(T^h)$ give
$$
             |U-U_p|=O_{k,r}(T^\lambda+T^{h+u-1}).
$$
This estimate even permits **any** spacing in the indicated rounding neighborhood. For an integer multiplier $1\le a\le(\log T)^C$ with fixed $C$, a hit $|aB-mU|\le V$ requires $m=O(a T^{h-u})$ and
$$
      |aB-mU_p|\ll T^{1-h}+aT^{h-u}(T^\lambda+T^{h+u-1}).
$$
At fixed $p,a,L,m$ this confines $q$ to an interval of length $O(T^{1-h}/a+T^{h-u+\lambda}+T^{2h-1})$. Divide the sum of these bounds, including the endpoint integer per interval, by the pair count above. Up to powers of $\log T$ the resulting fraction is bounded by
$$
           T^{-u}+T^{1-h-u}+T^{h-2u+\lambda}+T^{2h-1-u}.
$$
All four exponents are negative. For the third, $d(h-2u+\lambda)=-2r+2k+1<0$. Thus the eligible fraction tends to zero by a power of $T$. This bound does not rule out a different family of spacings or an algorithm succeeding outside its guaranteed range.

## 6. Evidence

The explicit finite checks of section 4 also work with a different public $H$ whenever all the displayed inequalities remain valid. The generator used $H'=\lfloor P/V\rfloor$. The record with $t=1$ and kind 1 in the constructed table lies above the simpler asymptotic theorem's $H$, and below $H'$. All finite checks including the Taylor bound pass with $H'$ on every record. The remaining twenty records also meet the theorem's original $H$. Both bounds were checked independently.

[Sixteen constructed products](tuned-pairs.csv) and [five pairs of certified primes](tuned-primes.csv) use $k=2$, $r=12$. All recovered the intended factorization from $M$, using the six-dimensional lattice and the resultant. The largest constructed product has 2,306 bits. Its two factors are general odd integers. The prime-pair products have 146 or 290 bits. All were deliberately aligned, and the prime examples have small grid indices. They do not estimate success on ordinary semiprimes. The table contains short-vector certificates for the successful $e$ in each run. Only order two was run. The proof covers each fixed order separately.
