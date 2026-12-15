# A classification of uniform divisibility on even squares

Research derivation • 14 December 2026

## 1. The precise question and answer

Let $d\ge3$ be odd, let $R$ be the least power of two greater than $d$, and prescribe the sign by $-\sigma d\equiv1\bmod4$, $\sigma\in\{-1,1\}$. Allow $a=0$ or any integral power of two $1\le a<R$. Write $F(U)=\binom U{U/2}$ for even $U\ge0$. Which parameters give

$$
 dL^2+\sigma\mid F(aL^2)F(RL^2)
 \quad\text{for every positive even } L\,?
$$

**Classification.** Exactly the following parameters work.

* $a=1$ with $d=R-1$, or $a=2$ with $d=R/2+1$.
* $a=0$ with $d=3$.
* The seven additional pairs $(d,a)=(5,1),(5,4),(11,4),(13,1),(13,4),(21,1),(35,4)$.

The proof includes a finite integer computation detailed in [note 55](55-residue-proof.md). The sign convention lets the quadratic character be read modulo $d$. The additional half multiplier at $3L^2-1$ in [note 53](53-square-identities.md) is outside the question. The necessity direction allows all even $L$. It does **not** establish that every omitted parameter fails on powers of two.

The sufficiency proof for the second and third bullets is in note 53. In the first bullet the two ideal bits are complementary on every odd unit $y$. For $R=d+1$ the larger quotient has the extra odd summand $y$. For $R=2d-2$ the quotient is $2y-\lceil2y/d\rceil$ and $2y/d$ is nonintegral. The exact-floor proof of note 53 applies. In the positive-sign case $R-d=1$ except possibly for the second form, where positive sign requires $d=3$, again with $R-d=1$.

## 2. How to manufacture failures when $d$ is nonsquare

Call an odd unit $y\bmod 2d$ bad when

$$
 [ay]_{2d}<d,\qquad [Ry]_{2d}<d,
$$

where brackets mean least nonnegative residue. By [note 55](55-residue-proof.md), for every excluded pair there is such a $y$ with Jacobi symbol $(y/d)=1$.

Fix $p\equiv \sigma y^{-1}\bmod 2d$. There are infinitely many primes in this class by [Dirichlet's theorem](https://ocw.mit.edu/courses/18-785-number-theory-i-fall-2021/mit18_785f21_lec18.pdf). Each satisfies $(-\sigma d/p)=(p/d)=1$, using $(\sigma/d)=1$ for the prescribed sign. Thus $f(x)=4dx^2+\sigma$ has roots modulo these primes. It is irreducible over the rationals since $d$ is nonsquare.

Here we use the arithmetic progression form of the quadratic root equidistribution theorem, stated explicitly as [Theorem 2 of Cilleruelo, *The least common multiple of a quadratic sequence*](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/2C82DE37F05B83FC6CD05541F3C2C553/S0010437X10005191a.pdf/least_common_multiple_of_a_quadratic_sequence.pdf#page=3), citing [Tóth](https://academic.oup.com/imrn/article-abstract/2000/14/719/667937) following [Duke, Friedlander and Iwaniec](https://annals.math.princeton.edu/1995/141-2/p08). Applied to this fixed polynomial and fixed progression, it supplies arbitrarily large such $p$ with roots $0<x<p/(2\sqrt R)$. No uniform rate in $d$ is needed.

Set $L=2x$ and $Y=(dL^2+\sigma)/p$. Then $Y\equiv y\bmod2d$. For $r=a,R$ with $r>0$,

$$
 \frac{rL^2}{p}=\frac{rY}{d}-\frac{\sigma r}{dp}.
$$

The first term has distance at least $1/d$ from every integer. Taking $p>R$ makes the floor unchanged. Its parity is zero. Also $RL^2<p^2$, so all higher contributions vanish. The prime $p$ divides the proposed modulus and neither coefficient. This produces infinitely many even-square counterexamples, since any fixed $L$ has only finitely many such prime divisors.

## 3. A different construction when $d=n^2$

Now $n\ge3$ is odd, $\sigma=-1$ and $n^2L^2-1$ factors. A prime dividing one linear factor may still contribute at the second level. We need two bad units $y,z\bmod 2n^2$ with

$$
 z\equiv y^2\pmod n.
$$

Choose odd $k$ with $k\equiv y\bmod n$ and $k^2\equiv z\bmod 2n^2$. Indeed, writing $k=y+nt$, solve $2yt\equiv(z-y^2)/n\bmod n$, then choose the parity of $t$. Fix a positive representative. For arbitrarily large primes $p\equiv-y^{-1}\bmod 2n^2$ put $L=(kp+1)/n$. This is a positive even integer and $p\mid n^2L^2-1$.

The first level is zero for the same cofactor reason as above. At the second level

$$
 \frac{rL^2}{p^2}=\frac{r k^2}{n^2}+\frac{2rk}{n^2p}+\frac{r}{n^2p^2}.
$$

The leading term has even floor since $z$ is bad, and for $r>0$ has distance at least $1/n^2$ from an integer. The error tends to zero. For large $p$, $RL^2<p^3$. Thus both coefficients have valuation zero at $p$.

## 4. Existence of the two bad units

Assume $n\ge7$ and $a>0$. Take $T=R/a$. Fix any odd unit class $c\bmod 2n$ and let $y$ run through its $n$ lifts modulo $2n^2$. The residues $u=[ay]_{2n^2}$ are an equally spaced grid with spacing $2n$. The corresponding $[Ry]_{2n^2}$ have the same spacing and their indices run by step $T$ as the first grid runs by step one.

Write $h=(n-1)/2$. The lower halves each contain $h$ or $h+1$ grid points. If there is no bad lift, a block of $h$ consecutive first-grid indices maps into a block of at most $h+1$ consecutive second-grid indices. The image and its translate by $T$ have $h-1$ points in common. A cyclic interval of length $h+1$ in $2h+1$ positions has overlap $h+1-j$ with its translate at circular distance $1\le j\le h$. Hence $T$ is within two of zero modulo $n$. Step $\pm2$ is impossible. For $h$ points spaced by two the largest cyclic gap is three, so any containing block has length at least $n-3+1=2h-1>h+1$. Thus if $T\not\equiv\pm1\bmod n$, **every** class has a bad lift. Use class 1 for both $y$ and $z$.

Otherwise write $T\equiv\eta\bmod n$ with $\eta=\pm1$. Define

$$
 H=\begin{cases}R-a-d&\eta=1,\\ R+a-2d&\eta=-1.\end{cases}
$$

Then $n\mid H$, and $0<|H|<d$ for excluded parameters. Indeed $R-a=d$ forces $a=1$, and $R+a=2d$ forces $a=2$. For the fixed odd class $c$, the second residue is $\eta u+(R-\eta a)c\bmod 2d$. The portion of $0\le u<d$ also landing in the lower half is one interval of length

$$
                  \operatorname{dist}(Hc,2d\mathbb Z).
$$

For the positive sign this is the overlap of two half circles under translation by $d+Hc$. For the negative sign it is the overlap under reflection around the shift $Hc$. None of the grid points hits an endpoint of either half, since both multipliers are units modulo $d$. Length at least $2n$ therefore gives a bad lift.

If $|H|\ge2n$, use class 1 twice. Otherwise $|H|=n$, and take $c=n+2$ for $y$ and $c^2\bmod2n$ for $z$. These have distance $n-2$ and $n-4$ from zero modulo $2n$, both at least two. Their interval lengths qualify and $z\equiv y^2\bmod n$ as required.

For $n=3,5$ direct representatives are as follows.

| $n$ | $a$ | $(y,z)$ |
|---:|---|---|
| 3 | 1, 8 | (5,7) |
| 5 | 1, 8, 16 | (7,19) |
| 5 | 2 | (11,11) |
| 5 | 4 | (41,41) |

At $n=3,a=2$ the identity is already in the first bullet. For $n=3,a=4$ the only bad unit is 5 modulo 18 and it cannot pair with itself. Take $L=346$ and $p=61$ directly. The modulus is $1\,077\,443$, divisible by 61. At $61,61^2,61^3$ the two quotient lists are $(7850,128,2)$ and $(31400,514,8)$, followed by zeros. This suffices to disprove the uniform identity. Finally for $a=0$ and square $d$ the failure for $a=1$ suffices, since $n^2+1\equiv2\bmod8$ cannot be $R$.

## 5. Consequence

The quadratic character test has an exact scope in this family. When it leaves an obstruction for nonsquare $d$, there really are even inputs at which an entire prime is absent. For square $d$ an additional compatibility issue between levels appears and the separate construction resolves it. A new argument would be needed to turn these failures into failures on the sparse subsequence $L=2^m$.
