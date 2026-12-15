# A valuation search with an exact exponent certificate

Research derivation • 15 December 2026

To test the missing relation from [note 212](212-independent-units.md) we simplified to one quadratic order and the rational integers. The ring maps and the collection of small prime factors follow familiar ideas in [the number field sieve](https://pub.math.leidenuniv.nl/~stevenhagenp/ANTproc/old/04pshold.pdf). Here the linear equations are solved over the rationals and the output is a verified exponent. This follows the order-extraction perspective of [Brox, section 4](https://github.com/JoseBrox/Factoring_after_Google/blob/main/docs/monic_polynomial_mark_factorer.md). We give an elementary argument for this setting. We do not claim a new general factoring bound.

## 1. Two unit calculations

In the real quadratic order $\mathbb Z[\theta]$ with $\theta^2-N\theta-1=0$ the map $\theta\mapsto1\bmod N$ is valid. The positive root greater than one generates the units up to sign. Indeed, for a real unit $u=a\theta+c$ strictly between one and $\theta$, its conjugate $u'$ has absolute value $1/u$, and
$$
 |a|\sqrt{N^2+4}=|u-u'|\le u+1/u<\theta+1/\theta=\sqrt{N^2+4}.
$$
This forces $a=0$, impossible for such a unit. Divide any positive unit by a power of $\theta$ to land in $[1,\theta)$. Thus every unit reduces to $\pm1$. The norm of $a\theta+c$ is $c^2+Nac-a^2$.

In the imaginary quadratic calculation put $m=\lfloor\sqrt N\rfloor$, decreasing it by one if $N-m^2\le1$, and $D=N-m^2>1$. Use $\theta^2=-D$, with $\theta\mapsto m\bmod N$. The norm $c^2+Da^2$ shows that the only units in the polynomial order are $\pm1$, even when it is not the full ring of integers. The smaller norm scale made this choice more useful in the finite tests.

## 2. A certificate from linear marks

Use primitive $a\theta+c$ with $a>0$ and $\gcd(a,c)=1$. Keep only marks with modular image a unit, nonzero norm prime to the polynomial discriminant, and known prime factors on both sides. In the experiment we require that the absolute norm and the absolute value of the rational image before reduction have only prime factors through $B$.

Record a column of valuations. For each rational prime $p$ in the norm, put the exponent in row $(1,p,-c/a\bmod p)$. This is well defined since $p\mid a$ would imply $p\mid c$ by the norm formula. For every prime $p$ of the rational image, put its exponent in row $(0,p,0)$. Call the matrix $V$. For a unit prime base $t$ try to solve
$$
                    Vz=E\,e_{(0,t,0)},\qquad E>0,\quad z\text{ integral}.
$$
A missing target row is failure. Otherwise solve for right side $e_{(0,t,0)}$ over the rationals and clear denominators. These are polynomial bit operations in the table size and input lengths by determinant bounds. The equation can be checked without any precision decisions.

**Conclusion.** Every verified solution implies $t^{2E}=1\bmod N$. Write the numerator and denominator of the signed product of algebraic marks as $\alpha,\beta$ in the polynomial order. At each prime in either norm, the two distinct roots of the defining quadratic lift to every power of $p$ by the elementary correction of a simple root. On these two components each linear mark is a unit at one root. Its norm valuation belongs entirely to the root recorded in its column. Equality of the algebraic rows gives equal valuations for $\alpha$ and $\beta$ on each component. If $p^k$ exactly divides the absolute norm of $\beta$, the element $\alpha\bar\beta$ vanishes on both components modulo $p^k$, since conjugation swaps them. Interpolating a linear expression at the two roots shows both coefficients are divisible by $p^k$. Thus $\alpha/\beta$ belongs to the polynomial order. Its norm has absolute value one, so it is a unit. The rational rows give the modular image $\pm t^E$, while section 1 gives $\pm1$. Squaring proves the conclusion.

Write $2E=2^j u$ with $u$ odd. Starting at $t^u\bmod N$, take the gcd of one less than each successive square, including the starting element, with $N$. Any proper result is verified. A common local order profile can yield no split. The next base is then a genuinely different test.

## 3. Evidence from the input alone

[The table](valuation-search.csv) uses the 24 previous controls. In the imaginary calculation 14 produced a proper factor. The other ten had no target solution in the tested box at the last bound. In particular the largest ordinary controls were missed. The gcd used to discard nonunit candidate images was deliberately excluded as a source of answers to isolate order extraction. Earlier trivial factors are still possible. For example $79523=281\cdot283$ already shares 281 with its rounded-down square root.

[Three explicit certificates](valuation-certificates.csv) can be checked row by row. At $79523$, base two gives $E=1645$ with no split. Base three gives $E=39480$ and separates 283. At $4912686799$, base two gives $E=1928215911052441680$ and separates 74,687. Only the nonzero integer weights are listed. They represent products that would be impractical to expand. Checking the valuation sums and modular powers suffices.

An exploratory real-order search at bounds through 251, with coefficients through half the current bound, split 15, 143 and 91. It found no target at the final bound for 79523, 367993, 478661, 1397537, 1022117, 57426217 or 4912686799. This is a small test with a different box and should not be used as a speed comparison.

[Note 216](216-specialization.md) gives a reason this approach cannot simply scale up with larger fixed polynomial boxes. [Note 214](214-square-kernel.md) retains more rows by looking for parity dependencies instead of a designated valuation vector.
