# Could primes be coordinates?

Independent research assignment • 14 December 2026 • summary of the prime-coordinate agent's findings

## What the coordinates fix

By unique factorization a positive integer is a finite list of nonzero prime exponents. Multiplication adds the coordinate vectors. Assigning the labels 2, 3 and 5 to carbon, hydrogen and oxygen, the formula for ethanol corresponds to $2^2 3^6 5=14580$. Dimethyl ether gets the same number. Counts alone leave bonding and geometry unspecified.

With multiplication alone any permutation of the primes acts as a symmetry. A metric invariant under every such permutation assigns the same distance to every distinct pair of primes. If one adds ordinary numerical size, there is still freedom. Both
$$
 d_1(m,n)=|\log(m/n)|,\qquad
 d_2(m,n)=\sum_p |v_p(m)-v_p(n)|\log p
          =\log\frac{\operatorname{lcm}(m,n)}{\gcd(m,n)}
$$
are unchanged by multiplying both arguments by a common positive integer and give $d(1,n)=\log n$. For 101 and 103 the respective distances are approximately 0.0196 and 9.2498. One measures numerical proximity and the other measures the cost of removing and adding factors. The triangle inequality gives $d_1\le d_2$ with equality exactly when one integer divides the other. A shortest path from 1 to $N$ in the second metric can therefore visit precisely the divisors of $N$. Computing a distance to a given point is easy by gcd. Locating a nontrivial point on such a path is the outstanding arithmetic task.

## What stretching time could mean

Any finite ordered list of primes can be mapped to any equally long increasing list of dates by piecewise linear interpolation. A model needs an independent rule. If a nondecreasing clock adds time under multiplication, comparing $m^a$ with consecutive powers of $n$ and taking $a$ to infinity forces $t(m)=c\log m$. It is unbounded for $c>0$.

Suppose instead that multiplying by $n$ always uses the same fraction of *remaining* time, with $t(1)=0$ and $0\le t(n)<T$. This means $R(n)=1-t(n)/T$ satisfies $R(mn)=R(m)R(n)$. Applying the preceding argument to $-\log R$ yields the unique nonconstant monotone family $t(n)=T(1-n^{-\alpha})$, $\alpha>0$. Neither timing rule identifies the labels with observed events. A cosmological interpretation would need independently measured quantities and predictions, for example the relation between redshift and [lookback time in Hogg, section 10](https://arxiv.org/pdf/astro-ph/9905116#page=8).

## A test for interaction

In a quantum model with energies $E(n)$ for basis states indexed by integers, let the independently addressable subsystems be the prime-exponent modes. For coprime $a,b>1$, the equal-amplitude superposition of $1,a,b,ab$ starts as a product across their two disjoint groups of modes. After time $t$, local phases leave a coefficient matrix proportional to
$$
 \begin{pmatrix}1&1\\1&\exp(-it\Delta/\hbar)\end{pmatrix},
 \qquad \Delta=E(ab)-E(a)-E(b)+E(1).
$$
For $\Delta\ne0$ the two rows become orthogonal and equally long at $t=\pi\hbar/|\Delta|$. This gives maximal two-level entanglement while the four probabilities stay equal. If these states never entangle, $E(n)-E(1)$ is additive on coprime arguments. For nondecreasing energies [Erdős, Theorem XI](https://www.renyi.hu/~p_erdos/1946-06.pdf#page=17) then gives $E(n)=E(1)+c\log n$. This separates into independent modes, as in the [bosonic Riemann gas](https://arxiv.org/pdf/1401.8190#page=4). If one separately postulates a bounded energy $E_0(1-n^{-\alpha})$, the interaction equals $-E_0(1-a^{-\alpha})(1-b^{-\alpha})$. Changing time labels by itself supplies no such interaction.

A superposition of prime labels occupies one prime mode at a time. Across any partition of the modes there are only two alternatives for the side with that excitation. Its Schmidt rank is at most two. In contrast the six primes below 16 encoded in four binary digits, split into the two high and two low digits, give an amplitude matrix with rows 0011, 0101, 0001 and 0100 divided by $\sqrt6$. It has rank three and about 1.206 bits of entropy. This illustrates the role of [which subsystems are accessible](https://arxiv.org/abs/quant-ph/0308043) in [studies of the quantum prime state](https://arxiv.org/abs/2005.02422).

These are deductions about specified models. They supply neither a physical identification of prime coordinates with spacetime nor a new way to read hidden factors in polynomial time.
