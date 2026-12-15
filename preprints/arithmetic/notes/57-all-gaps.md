# Both signs, every dyadic gap and every required level

Research derivation • 14 December 2026

Here the target is the **stronger** property behind the fast positive decisions. For every allowed $L$ and every prime power $D=p^h>1$ dividing $M=dL^2+\sigma$, at least one of

$$
                \lfloor aL^2/D\rfloor,\qquad \lfloor RL^2/D\rfloor
$$

must be odd. This condition implies divisibility, and a failure only disproves the condition. Higher levels can compensate, as in [note 56](56-square-offsets.md).

Write $d\ge3$ odd, $R=2^s$ with $d<R<2d$, $\sigma=\pm1$. Allow $a=0$ or $a=2^k<R$ for **any integer** $k$, including negative values. Take all positive even $L$ such that $aL^2$ is even. The case $a=0$ uses one coefficient. A positive result gives the original dyadic predicate at $L=2^m$ whenever the indices are legal.

## 1. Classification

These and only these cases work. In every positive case the conclusion holds even for **all divisors** $D>1$ of $M$.

1. For $d=3,\sigma=+1$ every $a$ works.
2. For $a=1,d=R-1$ both signs work.
3. For $a=2,d=R/2+1$ the negative sign works. The positive sign works exactly when $d-2$ has **no** prime divisor congruent to 1 or 3 modulo 8. This includes $d=3$ by the empty condition.
4. For $(d,\sigma,a)=(3,-1,1/2)$ the result holds.
5. The seven further pairs in [note 54](54-square-classification.md) work for the prescribed sign $-\sigma d\equiv1\bmod4$.

This is a structural classification. Deciding the prime-divisor condition on a large $d-2$ has no polynomial-time guarantee here.

## 2. Why a missed residue gives a missed prime

For an odd unit $y$ define

$$
 \psi(y)=\begin{cases}
 (y/d)&-\sigma d\equiv1\bmod4,\\
 (y/d)(-1)^{(y-1)/2}&-\sigma d\equiv3\bmod4 .
 \end{cases}
$$

Quadratic reciprocity gives $\psi(y)=(-\sigma d/y)$ for positive $y$, and $\psi(\sigma)=1$ as a character value. Any actual cofactor $y=M/D$ has $\psi(y)=1$ by the square calculation of [note 53](53-square-identities.md).

Conversely suppose $\psi(y)=1$ and both ideal floors $\lfloor ay/d\rfloor,\lfloor Ry/d\rfloor$ are even. For $a=2^{-t}<1$ take $J=\max(2,t+1)$, otherwise take $J=2$. Choose a prime $p>R$ in the class $\sigma y^{-1}\bmod 2^Jd$ using [Dirichlet's theorem](https://ocw.mit.edu/courses/18-785-number-theory-i-fall-2021/mit18_785f21_lec18.pdf). Since $\psi(p)=1$, solve $dL^2\equiv-\sigma\bmod p$, imposing also $L\equiv0\bmod 2^J$ by the Chinese remainder theorem. Then $M/p\equiv y\bmod 2^Jd$. The exact floors at $p$ have the ideal parities. For integral multipliers this is the $p>R$ estimate in note 54, and for $a=2^{-t}$ the distance from the boundary is at least $1/(2^td)$ while the change is $1/(2^tdp)$. The zero multiplier needs no estimate. Thus the prime level fails. This argument works for square $d$ too.

When $dX^2+\sigma$ is irreducible, the equidistribution argument of note 54 applied to $d\,2^{2J}X^2+\sigma$ also ensures $RL^2<p^2$ by choosing $L=2^J X$ sufficiently small relative to $p$. In those cases a missed ideal residue disproves uniform divisibility itself. This extra conclusion does not apply to a failure caused solely by small-prime rounding.

## 3. Integral multipliers and the rounding exception

For the first character in section 2 the ideal test is precisely [note 55](55-residue-proof.md). For the second character **every** odd unit modulo $2d$ lifts to a permitted class modulo $4d$, because adding $2d$ flips the extra sign. The only surviving integral cases are the complementary pairs of note 54. Indeed note 55 excludes all others except its special cases, and for those the fifth column in note 53 supplies an unfiltered miss.

The exact-floor argument in note 53 proves the positive statements except possibly $a=2,d=R/2+1,\sigma=+1$. Here $R=2d-2$ and any loss requires $D\mid R-d=d-2$. If $p\mid D$ then $2L^2+1\equiv0\bmod p$. By the supplementary laws of [quadratic reciprocity](https://dlmf.nist.gov/27.9), this requires $p\equiv1,3\bmod8$. Conversely, for any such prime dividing $d-2$ choose even $L$ with $2L^2\equiv-1\bmod p$. Write $2L^2=kp-1$ with $k$ odd and $Y=M/p$. Then

$$
         RL^2=2M-2L^2-2=(2Y-k)p-1.
$$

Both floors at $p$ are even, as claimed.

## 4. Why only the half multiplier can add a case

For $a=2^{-t}$ a simultaneous miss requires the odd lift of $y\bmod 2^{t+1}d$ to lie below $2^t d$ while the large bit is zero. In the first character case every permitted class modulo $2d$ has a lift in this lower half for $t\ge1$. Thus $R$ must suffice alone. In the second case every permitted class modulo $4d$ has such a lift for $t\ge2$. The large multiplier alone never works there. This leaves $t=1$ with $-\sigma d\equiv3\bmod4$.

Write $\chi(z)=(z/d)$, and define $S(z),C(z)$ as the signs of $\sin(2\pi z/d)$ and $\cos(2\pi z/d)$ on units. Put $z=y/4\bmod d$. The unique permitted odd lift is

$$
              y\equiv4z+\eta d\bmod 4d,\qquad
              \eta=\chi(z)\chi(-1).
$$

Indeed the extra sign in $\psi$ is $\eta\chi(-1)$, and 4 is a square. The lift is below $2d$ exactly when $C(z)=\eta$. The large bit is zero exactly when $S(2Rz)=+1$.

If $\chi(-1)=1$, then $d\ge5$. Both $z=1,-1$ have $C(z)=\eta=1$ and one has the required sine sign. If $\chi(-1)=-1$, absence of a miss forces the identity

$$
              S(2Rz)=\chi(z)C(z)
              \qquad\text{on every unit}.
$$

Indeed, a positive left side forces the right side positive, and negation flips both sides. The next section proves that this happens only at $d=3$, where note 53 already proves exact coverage.

## 5. A rigidity argument using doubling

The identity implies, by evaluating also at $2z$ and using the double-angle formula,

$$
             C(2Rz)=\chi(2)C(z)C(2z).
$$

For odd $d\equiv3\bmod4$, $7\le d<2^{14}$, the [finite check](square-halves.csv) evaluates the preceding section's sine identity on $z=1,\dots,d-1$ coprime to $d$ until the first mismatch. Use $S(x)=+1$ iff $2[x]_d<d$, and $C(x)=+1$ iff $4[x]_d<d$ or $4[x]_d>3d$. All 4,095 parameters fail, with the largest first mismatch at 23. The table also tests the rounding criterion on the 23 distinct-prime occurrences of $2^{s-1}-1$ for $3\le s\le14$. Ten admit an even $L$ producing the double miss.

For $d\ge2^{14}$ write $\theta=\{2R/d\}$. The sine identity at 1 forces $0<\theta<1/2$. At $z=2^k$ for $0\le k\le s-4$ we have $z<d/8$, so $\cos(2\pi 2^k\theta)$ has the constant sign $\chi(2)$.

If $\chi(2)=1$, the orbit starts below $1/4$ and must stay there through these steps, since doubling from this interval cannot reach the upper positive arc. Thus $0<\theta<4/R$. Write $2R=\ell d+h$, where $\ell=2$ or 3 and $1\le h<4$. Since $d\equiv7\bmod8$, for $\ell=3$ this forces $h=3$, impossible since $3\nmid2R$. For $\ell=2$ it gives $h=2$. The sine identity would then read $S(2z)=\chi(z)C(z)$, forcing $\chi(z)=S(z)$ by doubling. This fails at the pair $z=(d-1)/2,2z=d-1$ since the signs differ but $\chi(2)=1$.

If $\chi(2)=-1$, the successive fractional parts stay in $(1/4,3/4)$, alternating between its two halves. The orbit of $1/3$ follows the same branches. At the last step the distance from the corresponding $1/3$ or $2/3$ is less than $1/6$, so

$$
 |\theta-1/3|<1/(6\cdot2^{s-4}),\qquad
 6R=j d+h,\quad j\in\{7,10\},\quad 0<|h|<8.
$$

Here $h=0$ is excluded since $d>3$ is odd. If $3\nmid d$, use $z=3$. Then $2Rz/d=j+h/d$ has positive cosine, contradicting the doubling condition for $z<d/8$. If $3\mid d$, then $h=\pm3,\pm6$. Choose a unit with $1/10<z/d<1/8$, taking $z\equiv2\bmod3$ for positive $h$ and $z\equiv1\bmod3$ for negative $h$. Such a unit exists by the interval count of note 55, because $4.5d^{-13/20}<1/80$ and the expected proportion is $1/80$. Now $2Rz/d=jz/3+(h/3)(z/d)$ has positive cosine, since $j\equiv1\bmod3$ and the displacement has magnitude between $1/10$ and $1/4$ in the indicated direction. This again contradicts doubling. This exhausts the half case.

The sharp difference between arbitrary even $L$ and $L=2^m$ in the rounding exception is taken up in [note 58](58-lucas-blocks.md).

## 6. Direct parameter check

[The independent check](square-gaps.csv) used both signs and every allowed odd $d$ through 255, testing $a=0$ and powers of two from $1/16$ through $R/2$. For the 38 positive parameter choices, all 18,983 divisor tests with eligible even $L$ through 256 passed. For each of the 3,024 other choices, a prime and an explicit even base realizing an actual double miss were found. The largest first prime needed by this search was 277. The negative examples establish failed levels, without presuming absence of compensation.
