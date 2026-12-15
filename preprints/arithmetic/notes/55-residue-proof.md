# Why no further residue patterns survive

Research derivation • 14 December 2026

This is the arithmetic lemma for [note 54](54-square-classification.md). It uses a bounded integer check followed by a uniform estimate. The check is part of the proof and has reproducible pseudocode below.

**Lemma.** Let $d\ge3$ be odd, $d<R<2d$ a power of two, and $a=0$ or a power of two from 1 through $R/2$. Among odd $y$ coprime to $d$ with Jacobi symbol $\chi(y)=(y/d)=1$, there exists a simultaneous miss

$$
             [ay]_{2d}<d,\qquad [Ry]_{2d}<d
$$

unless $(d,a)$ is on the list in section 1 of note 54. Each listed parameter has no miss by the explicit checks in [note 53](53-square-identities.md) and the complementary floors in note 54.

## 1. Reduction and the finite part

For $a\ge8$ take the odd lift of $4^{-1}\bmod d$. This is a square modulo $d$. Since $a/4$ and $R/4$ are even, the residues are $a/4,R/4$, both below $d$. For $a=0$ it suffices to have a miss at either 1 or 2. For $d>3$ other than 5 at least one of these is outside the list. Indeed the only simultaneous solution of $d=R-1$ and $d=R/2+1$ is 3, and the extra cases with $a=1$ at $5,13,21$ require attention at $d=5$. There $y=9$ has $\chi(y)=1$ and $[8y]_{10}=2$. Thus the zero case follows, with $d=5$ checked separately.

For odd $3\le d<2^{22}$ the following finite procedure checks $a=1,2,4$ when $a<R$. All operations are exact. The chosen sequence of trial squares affects only speed.

~~~text
R = 2^bitlength(d)
S = {a in {1,2,4} with a<R and R-d != a and 2d-R != a}
for k = 1,...,128 while S is nonempty
    v = 1 + isqrt(floor(k*d*d/131))
    y = the odd lift of v*v mod d into [1,2d)
    if gcd(y,d)=1 and (R*y mod 2d)<d
        remove each a in S with (a*y mod 2d)<d
for each remaining a in S
    test all odd 1 <= y < 2d with Jacobi(y,d)=+1
    remove a if a simultaneous miss occurs
~~~

The first pass leaves only the following pairs, grouped by $d$.

| $d$ | remaining $a$ | extra witnesses $(a,y)$ in the second pass |
|---:|---|---|
| 5 | 1,4 | |
| 9 | 4 | (4,5) |
| 11 | 4 | |
| 13 | 1,4 | |
| 15 | 4 | (4,17) |
| 21 | 1 | |
| 33 | 4 | (4,17) |
| 35 | 4 | |
| 39 | 1 | (1,5) |
| 51 | 4 | (4,5) |

[The computation record](square-classification.csv) has 2,097,151 values of $d$, 42 complementary pairs, 6,291,398 direct square witnesses, five additional Jacobi witnesses and seven surviving pairs. One pass used quotient parity and bit masks, the other used residues and sets. The 21 digests summarize the latter. The elementary check for the remaining seven is in note 53.

## 2. The geometry of the two signs

Now $d\ge2^{22}$ and $a=1,2,4$. Work in the units modulo $d$, write $E$ for uniform average, and put

$$
 T=R/a,\quad z=(a/2)y\bmod d,\quad
 \delta=\chi(a/2),\quad
 \alpha=\begin{cases}-1&a=1,\\1&a=2,4.\end{cases}
$$

Here $1/2$ means the modular inverse of 2. Let $u(z)=\sin(2\pi z/d)$, $s(z)=\operatorname{sign}u(z)$, $v(z)=u(Tz)$ and $t(z)=s(Tz)$. No sign is zero. A miss means exactly

$$
               \chi(z)=\delta,\quad s(z)=\alpha,\quad t(z)=1.
$$

For even $a$ this follows by dividing both even residues by two. For $a=1$, the odd lift of $2z\bmod d$ lies below $d$ exactly for $z>d/2$.

If $T\equiv\pm1\bmod d$, the ranges $d<R<2d$ and $a\le4$ leave only $a=1,R=d+1$ and $a=2,R=2d-2$. For instance $a=4$ gives $d/4<T<d/2$. We therefore assume both

$$
       m_\pm=d/\gcd(T\pm1,d)
$$

are at least three. They have product at least $d$, since the two gcds are coprime for odd $d$.

## 3. Explicit average bounds

Write $f$ for the product of primes occurring to odd exponent in $d$. The character on units comes from the squarefree modulus $f$, possibly $f=1$. Use $E_\delta$ for the conditional average on $\chi(z)=\delta$. For any frequency $k$ of additive order $m=d/\gcd(k,d)$,

$$
 |E e^{2\pi i kz/d}|\le 1/\varphi(m),\qquad
 |E_\delta e^{2\pi i kz/d}|\le H(m)=\frac{1+\sqrt m}{\varphi(m)}.
$$

If $f\nmid m$ the second average equals the first. To verify this, project onto units modulo $m$. The ordinary primitive additive sum is $\mu(m)$ by inclusion-exclusion. When $f>1$ the conditional weight is $1+\delta\chi(z)$, and a missing prime of $f$ cancels the twisted sum by the Chinese remainder theorem. Otherwise factor that sum over prime powers of $m$. At any exponent greater than one, summing over the last digit gives zero because the character uses at most the first digit. At a single prime the unnormalized magnitude is one at an untwisted prime and $\sqrt p$ at a twisted one. The latter follows by squaring the absolute value and writing one nonzero variable as a multiple of the other, giving $(p-1)-\sum_{r\ne0,1}(r/p)=p$. For $f=1$ the conditional set is the whole group.

For odd $m$,

$$
 \varphi(m)\ge \tfrac23 m^{9/10},\qquad 2^{\omega(m)}\le 3 m^{1/4}.
$$

For the first bound only 3 and 5 can decrease the product of the prime factors $(1-1/p)p^{1/10}$ below one, and their product exceeds $2/3$. For the second only $3,5,7,11,13$ can increase the product of $2p^{-1/4}$ above one and their product is below three. In particular $H(m)\le2.5m^{-2/5}$ for $m\ge3$, also true at 1 directly.

For either average $E_*$ the following estimates hold.

$$
 E_*|u|>0.629,\qquad E_*u^2<0.503.
$$

Indeed the absolutely convergent cosine series of $|\sin x|$ has mean $2/\pi$ and coefficients $-4/(\pi(4h^2-1))$ at $2h$, by direct integration. The order at frequency $2h$ is at least $d/h$. Thus the error in the mean is at most

$$
 \frac{4}{\pi}\,2.5 d^{-2/5}
 \sum_{h\ge1}\frac{h^{2/5}}{4h^2-1}
 \ \le\ \frac{4}{\pi}\,2.5 d^{-2/5}\frac89.
$$

Use $4h^2-1\ge3h^2$, the integral bound on $\sum h^{-8/5}$ and $d^{2/5}>440$. For the square use $u^2=(1-\cos(4\pi z/d))/2$. The same bounds hold for $v$ since $T$ is a unit and the estimates work for either nonempty character class.

One further elementary count will be useful. In an interval of normalized length $\ell$ in the $z/d$ coordinate, a fixed unit class modulo $m\mid d$ contains

$$
           \ell\,\varphi(d)/\varphi(m)+O_1(2^{\omega(d)})
$$

units, with absolute error at most $2^{\omega(d)}$ for one nonwrapping interval. This follows by excluding primes of $d$ absent from $m$ by inclusion-exclusion. In these ranges $2^{\omega(d)}/\varphi(d)\le4.5d^{-13/20}<1/4000$.

## 4. Even character

Suppose $\chi(-1)=1$ and there is no miss. The conditional set is closed under negation. The missing pair $(s,t)=(\alpha,1)$ therefore excludes $(-\alpha,-1)$ too, giving $t=-\alpha s$ everywhere in the class. Consequently

$$
 1.258<E_\delta(|u|+|v|)=E_\delta |u-\alpha v|
 \le\sqrt{1.006+2|E_\delta uv|}.
$$

The product-to-sum identity bounds $2|E_\delta uv|$ by the sum of the two additive bounds at orders $m_\pm$.

If both orders are at least 25, one is at least $2048$. The bounds are then at most $0.4$ and $0.119$. For $m\ge100$ use $2.5m^{-2/5}$, and for the odd integers from 25 to 99 the largest $H$ occurs at 27 and is below $0.345$. These estimates contradict the display.

If the smaller order $m$ is at most 23, the larger is at least $d/23$ and its bound is below $0.021$. When $f\nmid m$, or $f=1$, the smaller-order average is at most $1/\varphi(m)\le1/2$. This also contradicts the display.

In the remaining case $f\mid m$, take a unit class $r\bmod m$ giving the prescribed character, for instance the image of $a/2$. There is a sign $\eta=\pm1$ such that $T=\eta+h d/m$ with $\gcd(h,m)=1$. On this class the second angle in turns is $\eta z/d+hr/m$. The intersection of the required first semicircle with the preimage of the positive semicircle has length at least $1/(2m)$. Indeed the translation is neither zero nor a half turn and all endpoints are multiples of $1/(2m)$. The intersection is a single interval in the selected half. Its unit count is positive by section 3 since $2m\varphi(m)\le1012$. This gives a miss directly.

## 5. Odd character

Now $\chi(-1)=-1$. We first bound $J=E\chi(z)s(z)$. The character modulo $f>1$ is primitive, with complete twisted exponential sums bounded by $\sqrt f$ by the prime calculation above. The unnormalized discrete Fourier transform of the sign on $f$ equally spaced points, taking sign zero at zero, has magnitude $\cot(\pi k/(2f))$ at odd $0<k<f$ and $\tan(\pi k/(2f))$ at even $0<k<f$. This follows by summing the sine series on the positive half as a geometric sum. The zero frequency vanishes. Pairing $k$ with $f-k$ gives total magnitude at most

$$
 \frac{4f}{\pi}\sum_{\substack{1\le k<f\\k\ {\rm odd}}}\frac1k
 \le \frac{2f}{\pi}(2+\log f).
$$

Fourier inversion bounds the unnormalized character times sign sum modulo $f$ by $(2/\pi)\sqrt f(2+\log f)$. To lift to $d$, exclude by inclusion-exclusion primes of $d$ absent from $f$. In each term with a divisor $e$ of their product, substitute $z=ew$. The residual length $d/e$ is an odd multiple of $f$. On its positive half the full periods of the character cancel and exactly the ordinary half-period modulo $f$ remains, up to the character of $e$. The negative half follows by reflection. Thus the multiplier is bounded by $2^{\omega(d/f)}$, and $2^{\omega(d/f)}\le (2/\sqrt3)\sqrt{d/f}$ by multiplying prime bounds. Consequently

$$
 |J|\le \frac{2}{\pi}\sqrt3\,(2+\log d)d^{-2/5}<0.047.
$$

The last expression decreases in this range.

If there is no miss, expanding the nonnegative indicator product and using negation gives

$$
 0=E(1+\delta\chi)(1+\alpha s)(1+t)
   =1+\alpha E(st)+\delta(\alpha+\chi(T))J.
$$

In particular $1+\alpha E(st)<0.094$. When both orders are at least five, one order is at least 2048 and the **ordinary** additive averages give $2|Euv|\le1/4+0.006$. Pointwise,

$$
 |u|+|v|-|u-\alpha v|\le 1+\alpha st,
$$

since the left side is zero for opposite signs of $u,\alpha v$ and otherwise at most two. Hence

$$
 1+\alpha E(st)>1.258-\sqrt{1.006+0.256}>0.13,
$$

a contradiction.

Finally, if one order is three, on each of the two unit classes modulo three the second angle is $\eta z/d\pm1/3$. The fraction of a continuous circle on which $t=\alpha s$ is either $1/3$ or $2/3$, a union of at most two intervals in the two halves. Section 3 bounds the discrete probability from below by $1/3-4/4000$. Since $1+\alpha E(st)$ is twice this probability, the last case is impossible as well.

This proves the lemma for every odd $d$ in combination with the finite check.
