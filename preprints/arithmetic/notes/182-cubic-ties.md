# An input-only calculation after ten tied probes

Research derivation • 14 December 2026

Here is a small case of the [rationality test](178-infinitesimal-test.md) where the whole label algebra has rank three. It has a deterministic guarantee under explicit congruence conditions. A shorter version actually ran on six composite inputs using only the public integers.

## 1. Fixed algebra and guarantee

Take $E:y^2=x^3-264x-1694$ with invariant $-32^3$. Suppose $N$ has distinct prime factors $p,q$ satisfying $4v-1=11y_v^2$ for $v=p,q$ and
$$
       p\equiv q\equiv3\pmod5,\qquad
       p\equiv-1\pmod7,\quad q\equiv3\pmod7.
$$
Other factors are allowed. First remove fixed exceptions by trial division through 4451. In the rank-three algebra with defining equation
$$
                  \alpha^3+\alpha^2-2\alpha-1=0
$$
use $t=5\alpha^2$ and the two coordinates of note 178. The three labels are $\zeta_7^i+\zeta_7^{-i}$, $i=1,2,3$. They are all rational at $p$, while Frobenius at $q$ acts in one three-cycle. The constant 5 is a nonsquare at $p$ by quadratic reciprocity. These fixed coordinates avoid having to search for a separating projection or shift.

In fact the determinant of multiplication by $t(t+1)$ is 37625 and the discriminants of the characteristic polynomials of the coordinates are respectively
$$
 \frac{84268149986073361}{159507579456000000},\qquad
 \frac{450981941802011962890625}{10208485085184}.
$$
The numerator prime supports are $\{7,11,4451\}$ and $\{5,7,11,659\}$. Consequently both slots are injective on the three labels at $p$. The per-label success and within-slot distinctness test passes at $p$ and fails at $q$ by note 178 if both have multiplicity one. A repeated promised prime is handled first by the singleton derivative with $t=5$, whose denominator is a unit and whose successful order-$v$ point has derivative valuation $v_v(N)-1$.

For clarity one can implement the remaining decision just with ranks over the input ring. In each slot intersect the successful subset with the algebra by idempotents as in note 178. If a rank is 1 or 2 at $p$, that same rank is impossible at $q$ because the three labels form one orbit. Otherwise one slot has rank three at $p$. If its rank is three at $q$ too, the characteristic polynomial of multiplication by $D_N^2$ in that slot has discriminant nonzero at $p$ and zero at $q$. A gcd therefore splits. The use of a rank or discriminant is essential to the guarantee. A single norm gcd may tie.

## 2. What ran

In the [six constructed cases](cubic-ties.csv), each composite was supplied alone to the recovery calculation. The values $x=0,\ldots,7$ and the two rational coordinates at $t=5$ were tested first. In all 60 probes, both the division polynomial gcd and the derivative gcd were trivial, meaning 1 or $N$. In each of the six moduli this included at least one ordinary zero modulo the entire modulus and at least one unit.

We then used only
$$
                 \gcd\left(N,\det m_{\psi_N(x_i(5\alpha^2))}\right)
                       \qquad (i=0,1),
$$
where $m$ is multiplication in the cubic algebra. The first slot gave a split in four cases. The second gave one in all six. This used modular operations in the cubic ring throughout. The longer rank and collision fallback was unnecessary in these cases and has not been run as a global algorithm. The count of two cubic tests is specific to these hypotheses.

The samples range from 76 to 321 bits and have very different factor sizes. They were deliberately selected for the ten ties and the prescribed congruences. No distributional or security inference follows. The [replay guide](REPLAY.md) specifies exactly which local data were used in sample generation and which were withheld from recovery. The full [trace reconstruction](179-trace-sidon.md) addresses the harder case in which no particular small cyclic extension has been promised to separate two factors.
