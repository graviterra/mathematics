# A rational-span criterion for a modular square root or a split

Research derivation and finite checks • 15 December 2026

The useful direction need not be an integer combination of the available columns. **A rational combination suffices.** This permits an ordinary linear solve with no constraint that its determinant be odd. We give the precise family, the construction and the cost. The remaining question is how to generate enough directions efficiently for general inputs.

## 1. Signed valuation coordinates

Assume $N>1$, $N\equiv3\bmod4$. Use $D=-N$ in the projective group of [note 223](223-dyadic-saturation.md). Let $S$ be distinct odd primes, coprime to $N$, at which $-N$ is a square. Use primitive rows $(x,y)$ with positive $x$, $\gcd(x,N)=1$ and odd norm $q=x^2+Ny^2$ supported on $S$. For each $p\in S$ choose one root of $-N$ as positive. Let $E_p$ be $v_p(q)$ when $x/y$ modulo $p$ is that root and $-v_p(q)$ for the other. Set $E_p=0$ when $p\nmid q$.

The map $E$ is additive under multiplication of projective classes. At each odd $p$ in the support, lift the roots as in [note 218](218-external-character.md), evaluate at the two opposite roots, and subtract the valuations in the corresponding order. Removing rational content subtracts equally on both sides. Primitivity makes one valuation zero. These coordinates are injective on this subgroup because all zero coordinates imply norm one and hence the projective identity.

The subgroup is closed under the successful halves of note 223. If a primitive pair $(a,b)$ squares to a given class, the content of its raw square divides two since it divides $2N$ and $a$ is a unit at $N$. Thus no new odd prime enters the norm. If its norm were even then both entries would be odd, and $a^2+Nb^2$ would be divisible by four. The primitive square would then have even norm, a contradiction. In particular every successful half divides each signed coordinate by exactly two.

Write $E$ also for the matrix of these columns, indexed by $S$ vertically. For a vector $w\in\mathbb Z^S$ set $R(w)=\prod_p p^{w_p}\bmod N$, using inverses when needed. For a primitive pair $u=(x,y)$ in the subgroup the value
$$
           r(u)=x\prod_{p:E_p(u)<0}p^{E_p(u)}\pmod N
$$
satisfies $r(u)^2=R(E(u))$. Indeed the ordinary norm has the absolute exponents, and the square of the correction supplies the missing signs.

## 2. The construction

**Theorem.** Given any integral $w$ in the rational column span of the displayed $E$, there is a deterministic polynomial-time calculation returning a proper divisor of $N$ or a square root of $R(w)$ modulo $N$. If the target is a nonsquare at any hidden prime, a proper divisor is forced.

Clear denominators of a rational solution to obtain
$$
                        Ea=d w,\qquad d=2^t h,\qquad h>0\text{ odd}.
$$
Use $a\in\mathbb Z^m$, with negative entries allowed. Write $a=b+2^t c$, $0\le b_i<2^t$. Then $Eb$ is divisible by $2^t$. Start with the identity and read the $t$ digits of each $b_i$ from least significant to most significant. At each bit multiply the current class by all generators with that bit set. The new signed coordinates are even because the partial sum before dividing by the next two agrees with $Eb$ modulo the corresponding power of two. The norm is therefore a positive square. Use the gcd in note 223. A split ends the calculation. Otherwise take the unique half and continue.

If all divisions succeed the resulting class $u$ has signed vector
$$
                    E(u)=Eb/2^t=h w-Ec .
$$
Consequently
$$
            r(u)\prod_i r(u_i)^{c_i} R(w)^{-(h-1)/2}\pmod N
$$
squares to $R(w)$. This also handles $t=0$ with $u$ the identity. The calculation uses a polynomial number of bit steps. Rational elimination has polynomial bit complexity, as can also be seen by solving on a maximal nonsingular minor and bounding its determinants. Heights of evaluated prefixes are bounded as in section 4 of note 223. The remaining exponents use modular powering. We never expand the product with its original possibly enormous integer exponents.

Taking $w$ to be a coordinate vector targets one auxiliary prime. Solving for a basis of the integral points of the rational span exposes more possibilities, as [note 227](227-saturation-rank.md) shows. A prime outside the rational span is simply ineligible for this calculation. A modular root returned for a square target can be globally consistent and give no split.

## 3. A finite test with known verification factors

[The small sample](rational-targets.csv) comprises the 756 section 224 inputs congruent to three modulo four. The search uses only $N$. Let $b$ be the bit length. Use the first twelve odd split primes, take $1\le y\le b$, $1\le x\le2b^2$ in increasing $y$ then $x$, and keep primitive pairs of opposite parity with unit $x$ and norm supported on those primes. Keep a column in the basis exactly when it increases rational rank. Stop on reaching rank twelve or exhausting the box.

Each accessible coordinate was tested separately, even after a different target had already succeeded. On 9,023 accessible targets the algorithm returned 6,121 verified splits and 2,902 verified modular roots. The generating factors were consulted afterwards. All 4,849 targets that were nonsquares at a hidden prime gave splits. A split can also occur for a square target. The largest power of two in any reduced solution denominator was $2^8$. The longest path to a split used two divisions.

| Search on the same scanned prefixes | Inputs split out of 756 |
|---|---:|
| Ordinary parity on the independent columns |741|
| Ordinary parity on all smooth rows encountered |746|
| Separate coordinate targets |752|
| Repeated halves on the independent columns |753|

The last method solved seven inputs where even all the encountered smooth rows failed in the ordinary parity test. One input, $105463$, was soluble by parity although no individual coordinate vector lay in the rational span. This is why the coordinate test is sufficient and incomplete.

## 4. Failure on wider inputs

[The original width test](rational-targets-wide.csv) used eight trials at each odd prime width from nine through 33. The 104 trials contain 103 distinct products. The width-nine trials include $93011$ twice and overlap section 224 on $93011,85039,95663$. Counts in this paragraph are by trial. The same twelve-prime rule yielded coordinate-based splits on eight, four and one input at widths nine, eleven and thirteen respectively. There were no accessible coordinate targets at any larger width. From width seventeen onwards not one admissible smooth row occurred. Across the test, 156 eligible targets yielded 112 splits and 44 roots. Changing the linear algebra cannot create the missing rows. [Note 226](226-real-prefixes.md) tests a different source on the same inputs.

The box is deliberately small. This experiment establishes neither a speedup over general factoring nor a mechanism forcing wide-input coverage. In particular a rank hypothesis must name the actual rational span attained from $N$, not just a larger ambient vector space.
