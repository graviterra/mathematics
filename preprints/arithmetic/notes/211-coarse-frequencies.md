# Recovering all prime levels from coarse readings, even without phase

Research derivation • 15 December 2026

[Note 210](210-majority-crossing.md) used a change of a comparison bit to locate a nonunit. Inconsistent errors near the threshold could create false changes. Here we give a different deterministic recovery theorem. The readings can have **position-dependent errors**, and we can discard **all Fourier phases**. The decoder recovers the individual prime powers even though their orderings on different grids are unrelated. The unresolved part is still the efficient production of the readings from the input.

The starting point is the earlier work on [loudness and nonunit frequencies](49-loudness.md). There are three differences in the calculation. The components are square waves whose frequencies are the cofactors themselves. Integer multiplication on the frequency axis removes their unwanted harmonics. Finally the squared frequencies give a polynomial over the integers with roots $p^2$, after removing redundant powers. This is a conditional algorithm and experimental study. No claim about priority is intended.

## 1. Two sufficient measurements

Take an odd integer $N$ of bit length $b$. Let $\lambda\ge1$ be an integer lower bound for $\log_2 p$ at every prime divisor. One can always use one. Set $H=\lceil 16 b/\lambda\rceil$ and remove primes through $H$ by trial division before the calculation. We can retain the original $b$ as an upper bound. Take odd primes $r>H^2$ coprime to $N$. Put
$$
       F_r(j)=\log_2 N-2\log_2 A_N(\lfloor jN/r\rfloor)
               \quad(0\le j<r),\qquad
       F_r(j+r)=-F_r(j).
$$
Use normalized Fourier coefficients on the $2r$ positions, with exponential $\exp(-2\pi i k j/(2r))$. Either of the following sources suffices on a prescribed polynomial list of grids.

* **Coarse readings.** Supply approximate values on the first half, with mean absolute error at most $\lambda/16$ per grid. Extend by the negative values on the second half. Individual large errors are allowed. Quantization to the nearest multiple of $\lambda/8$ meets this bound.
* **One bit per odd frequency.** For each odd $k$ say whether $|\widehat F_r(k)|^2>\lambda^2/9$. Even arbitrary answers in the gap between $|\widehat F_r(k)|\le\lambda/4$ and $|\widehat F_r(k)|\ge 3\lambda/8$ suffice. Equivalently the exact power is the Fourier transform of the circular autocorrelation $C(t)=\mathbb E_j F_r(j)F_r(j+t)$. This identity follows by interchanging the two finite sums.

The second source can be used with no value or sign of $F_r$ supplied. For example estimates of the autocorrelation with mean absolute error at most $\lambda^2/64$ suffice to distinguish the two guaranteed regions at the displayed power threshold. This is a sufficient tolerance in **absolute** units. Estimating the autocorrelation by sampling still requires access to the underlying signal or another way to compute its averages.

## 2. Frequencies and their multiples

For the proof index all $p^h\mid N$, $h\ge1$, by $m_i=p_i^{h_i}$ and let $c_i=N/m_i$. By equation (1) of note 210,
$$
           F_r(j)=\sum_i \log_2(p_i)\,X(c_i j),\qquad
           X(t)=(-1)^{\lfloor [t]_{2r}/r\rfloor}.
$$
Indeed $\lfloor\lfloor jN/r\rfloor/m_i\rfloor=\lfloor j c_i/r\rfloor$. The extension is valid since $c_i$ is odd. At a signed odd frequency $a$ with $0<|a|\le r$,
$$
 \widehat X(a)=\frac{1-i\cot(\pi a/(2r))}{r},
 \qquad |\widehat X(a)|\le1/|a|.
$$
This follows from a geometric series. At $a=1$ the negative imaginary part exceeds $1/2$ for $r\ge3$, by $\sin u\le u$ and $\cos u\ge\sqrt3/2$ for $u\le\pi/6$. The other sign has opposite imaginary part.

Call a grid good if the following accidental congruences are absent modulo $r$.

1. $a c_i=d c_j$ for distinct levels and signed odd $a,d$ of absolute value at most $H$.
2. $c_i=h a c_j$ for any two levels including equal ones, odd $3\le h\le H$ and signed odd $|a|\le H$.
3. $m_i^v=p_j$ or $m_i^{2v}=p_j^2$ for $2\le v\le b$ and any underlying prime $p_j$. Also exclude $m_i=\pm m_j$ at distinct levels, already covered by rule 1.

The differences being excluded are nonzero as integers. For distinct levels a prime larger than $H$ occurs in the reduced ratio, and cannot divide $a,d$ or $ha$. For the same level $ha$ cannot equal one. A strict positive power of a prime power cannot be prime. Each difference has polynomial bit length, so the number of bad primes is polynomial. For example
$$
          B= 20(b+1)^3 (H+1)^2
                    (2b^2+2\lceil\log_2(H+1)\rceil+4)
$$
is a crude upper bound by counting the listed choices and the bits in each difference. There is no need to identify good grids in advance.

On a good grid, at any odd frequency $k$ there is at most one contribution with $k=a c_i\bmod 2r$ and $|a|\le H$. The sum of magnitudes of all other terms is at most $\log_2 N/H\le\lambda/16$. This yields two bounds.

* If no such term occurs, the exact magnitude is at most $\lambda/16$.
* At $k=\pm c_i$, the exact magnitude exceeds $7\lambda/16$. The negative imaginary part has the expected sign and absolute value above that bound.

For approximate values each coefficient changes by at most the mean absolute error. Mark all odd $k$ for which the estimated magnitude exceeds $\lambda/3$. The same argument works using the absolute imaginary part for a signed readout. Even an extra numerical error of $\lambda/64$ in that comparison leaves the two conclusions separated. With just the power bits mark their positive answers. Take the union with the negatives if needed to obtain a symmetric set $S$. In either model it contains every $\pm c_i$ and is contained in the low odd multiples of these frequencies.

Now perform the single set operation
$$
                 S_*= S\ \setminus\
                 \bigcup_{\substack{3\le h\le H\\h\ {\rm odd}}} h S
                      \qquad\text{in }\mathbb Z/(2r).
$$
Every marked higher harmonic is removed since its fundamental is present. No fundamental is removed by rule 2. The deletion uses the original set throughout. This proves $S_*=\{\pm c_i\}_i$. The gap answers can therefore vary arbitrarily. In the signed version keep the representative with negative imaginary part to get the actual $c_i$ modulo $2r$.

## 3. Recovering the integer polynomial without matching frequencies

On a good grid take one element from each pair of signs and form the set
$$
 U=\{(N k^{-1})^2\bmod r:k\in S_*\}=\{m_i^2\bmod r\}_i .
$$
Reject the zero residue as a candidate on any grid. Remove from $U$ every element that is $u^v$ for some $u\in U$ and $2\le v\le b$. This removes all the higher powers, as each base prime also contributed a level. Rule 3 protects each prime square. Thus the monic polynomial with roots the survivors is the reduction of
$$
                  P(Z)=\prod_{p\mid N}(Z-p^2).
$$
Its coefficients are bounded in absolute value by
$$
             \prod_{p\mid N}(1+p^2)\le N^2
             \exp\left(\sum_{p\mid N}1/p^2\right)<2N^2 ,
$$
using $\sum_{j\ge3}1/j^2\le1/2$. In the signed version use $N k^{-1}$ without squaring, obtaining roots $p$. The corresponding bound is $2N$ since $\sum_{p\mid N}1/p\le b/H$ need not be small for large $\lambda$, but the sharper bound $\omega(N)\le b/\lambda$ gives $\sum_{p\mid N}1/p\le b/(\lambda H)\le1/16$.

A simple deterministic proof uses disjoint batches of $2b+3$ grid primes. At least one of $B+1$ batches consists entirely of good grids. Reconstruct the coefficients by CRT with centered representatives whenever the degrees in a batch agree. Its modulus exceeds $4N^2$, so a good batch gives the integer polynomial. Recover its positive integer roots by polynomial factorization, take exact square roots in the unsigned version and test primality. Divide out all copies of each verified prime. Accept only when these account for the entire input. On a bad grid one may discard a polynomial of degree above $b$. The elementary prime count in note 210 supplies the polynomial sieve bound. The algorithm uses only polynomial extra work, including polynomial factoring as in [note 49, section 6](49-loudness.md). All probes can be fixed before seeing any answers.

### Correcting wrong polynomials of the right degree

The following option avoids waiting for a long run of clean grids. Group the grids by the degree of their polynomials. For the correct degree let $R$ be the product of the grid primes in that group so far, $E$ the product of those giving a wrong polynomial, and $x$ one coefficient reconstructed modulo $R$. For its true value $y$, $x-y$ is a multiple of $R/E$. Therefore
$$
                 x/R=t/E+y/R,\qquad |y|\le2N^2.
$$
When $4N^2 E^2<R$, the rational $t/E$ is the unique closest rational to $x/R$ with denominator at most
$$
                     D=\left\lfloor\sqrt{(R-1)/(4N^2)}\right\rfloor .
$$
Indeed $E\le D$ and two such distinct rationals are separated by at least $1/D^2>4N^2/R$. Subtract the closest fraction and multiply by $R$. The continued fraction calculation needs no value of $E$. Try this once $D\ge1$ and verify the answers as above. A failed attempt discards no earlier grid. The disjoint batch algorithm can be run alongside it to retain the polynomial guarantee.

## 4. Checks with deliberately coarse readings

We used rounded samples stepping in units of $\lambda/16$, rounding down at even grid indices and up at odd indices, including an upward step when exactly aligned. This choice explicitly allows the same underlying value to be reported differently at different positions. It preserves the mean error bound. Grid calculations used a numerical FFT. All resulting integer factors and all masses were checked exactly. The smallest observed distance to the normalized amplitude threshold in the unsigned run exceeded 0.009. This is a diagnostic, not an interval-arithmetic certificate.

* [Signed readout](coarse-frequencies.csv) recovered all 310 directional masses on ten inputs. It used 176 grids, of which 41 had an incorrect level or prime set. Failed batches were restarted.
* [Phase-free readout](power-frequencies.csv) used only the binary mask of Fourier magnitudes after transforming the rounded samples. The decoder received no Fourier phase. All 310 masses again agreed. Of 148 grids, 48 had an incorrect level or prime set. In case i the successful degree group included a wrong polynomial at 16,381. The rational correction recovered the coefficients despite this error.
* The initial unsigned run restarted on conflicting degrees or failed reconstruction. It failed to finish case g within 400 grids. Retaining earlier information by degree and applying rational correction completed that input in 38 grids, using 19 of the successful degree. This is a comparison on that input only.

For a–d the source iterated the gcd product using the input alone. For e–j the generating factors supplied the readings from (1) of note 210. In particular the 131-bit case g and 127-bit case i are **decoder controls**. Their size says nothing about how rapidly the readings can be produced without those factors. We simulated the power mask from the coarse endpoint data. A separate efficient physical or arithmetic source of power measurements has not been found.

## 5. What this changes

The two signs of a frequency give the same squared prime residue. Its orientation is therefore dispensable because the positive integer root can be recovered after lifting. This removes one possible obstruction to a phase-free arithmetic measurement. It leaves a specific question about amplitude. Can the autocorrelation of the alternating log gcd product, or just the gap decisions on its spectrum, be computed without visiting the intervening states? The conditional reconstruction proof supplies no such evaluator.
