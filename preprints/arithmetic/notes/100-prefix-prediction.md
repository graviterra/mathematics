# Weak prediction on short grids suffices for deterministic recovery

Research derivation • 14 December 2026

The parity in [note 98](98-carry-lift.md) has a robust version. **It suffices to have inverse-polynomial correlation on a fixed public batch of polynomial-size grids, separately for each input.** No adaptivity in the fractions, exact responses, independence of errors or known sign of the correlation is needed. We give an ordinary prefix version for two primes and a filtered version covering arbitrary composites. The predictor is an additional hypothesis in both results.

## 1. Public experiment on two primes

Let $N=pq$ be a product of distinct odd primes and let $b$ be its bit length. Fix an integer $B\ge1$ bounded by a specified polynomial in $b$. Set
$$
 H=128B^2,\qquad C=(2H+1)^2,\qquad D=2C(8BC)^2,\qquad
 R=32DB^2(b+1).
$$
Take the first $R$ primes $\ell>2H$. They have polynomial size by the elementary counting estimate in [note 30](30-mixed-residues.md). Check for divisors among these and all smaller primes first. We may assume none divide $N$. The conservative sample count is impractically large. [Note 101](101-weighted-prefix.md) gives a smaller sufficient batch and experimental results with weighted interpolation.

Choose $\ell$ with probability proportional to $w_\ell=\lfloor\log_2\ell\rfloor$, then $j$ uniformly from $0,\ldots,\ell-1$. Put $a=[2j]_\ell$ and
$$
 S_\ell(j)=(-1)^{\#\{1\le x\le\lfloor aN/\ell\rfloor:\gcd(x,N)>1\}} .
$$
Suppose deterministic polynomial-time answers $G_\ell(j)\in[-1,1]$ of polynomial bit length satisfy
$$
       \mathbb E_{\ell}\left|\mathbb E_j G_\ell(j) S_\ell(j)\right|
                                      \ \ge\ 1/B.                    \tag{1}
$$
The absolute value of the overall signed correlation reaching $1/B$ also suffices. For signs, a success probability at least $1/2+1/(2B)$ is one sufficient condition. This is a promise for each $N$, without averaging over the inputs.

**Theorem.** Under (1) one can factor every such $N$ deterministically in polynomial time. Conversely the factors give perfect predictions from the two floor functions. Thus, on this promise, a uniform solver for the [coefficient predicate](02-linear-reduction.md) and a predictor as above each suffice to construct the other.

## 2. Recovering short residue lists

Define $\psi_\ell(x)=(-1)^{\lfloor 2[x]_\ell/\ell\rfloor}$. The multiple count below $N$ and the evenness of $p+q$ give
$$
                S_\ell(j)=\psi_\ell(jp)\psi_\ell(jq).               \tag{2}
$$
Indeed subtracting $\ell$ from $2j$ changes the sum of the two floors by $p+q$. Each factor in (2) is a permutation of the same wave. With normalized Fourier coefficients, its unscaled constant coefficient is $1/\ell$ and its other magnitudes are at most $1/|h|$ for centered nonzero $h$. This follows by summing the geometric progression over the positive interval and using $\sin(\pi |h|/\ell)\ge2|h|/\ell$.

Call a prime good if the absolute inner correlation is at least $1/(2B)$. The total good weight fraction is at least $1/(2B)$ since the other absolute correlations are bounded by $1/(2B)$ and all are at most one. Truncate each wave to $|h|\le H$. Its normalized mean-square norm of the error, after taking the square root, is at most $\sqrt{2/H}$ by Parseval. For the product, the change of correlation is at most $2\sqrt{2/H}=1/(4B)$ by telescoping and Cauchy–Schwarz, using that a truncation has norm at most one in this mean-square sense.

On every good prime the truncated correlation thus has magnitude at least $1/(4B)$. The pair $(h,k)=(0,0)$ costs at most $1/\ell^2<1/(16B)$. The remaining at most $C$ terms have coefficients of magnitude at most one. Hence some $(h,k)\ne(0,0)$ with $|h|,|k|\le H$ satisfies
$$
 z\equiv hp+kq\bmod\ell,\qquad
                |\widehat G_\ell(z)|\ge3/(16BC).
$$
In fact one can use the stronger bound $(1/(4B)-1/\ell^2)/C$. The frequency $z=0$ must be allowed, even though the pair $(0,0)$ was removed.

For explicit threshold margins, $1/\ell^2<1/(32B)$, so the lower bound is greater than $7/(32BC)$. Compute all magnitudes to absolute error at most $1/(32BC)$ and keep approximations at least $3/(16BC)$. This retains a witness and every retained magnitude is greater than $1/(8BC)$. There are at most $(8BC)^2$ retained frequencies by Parseval. Ordinary finite summation with bounded-angle rational approximations suffices in polynomial time since $\ell$ itself is polynomial.

For each retained $z$ and all indicated nonzero pairs, list roots modulo $\ell$ of
$$
                          hX^2-zX+kN .                              \tag{3}
$$
This polynomial is not identically zero since $\ell>2H$ and $\ell\nmid N$. Enumeration of field elements is allowed here. Equation (3) has at most two roots and includes $p\bmod\ell$ for a witnessing pair. The list length is at most $D$ at **every** prime. Its coverage is proved only at good primes.

## 3. Correcting the errors without identifying good primes

Pad each residue list to length $D$ with zeros and multiply the corresponding monic linear factors over that field. Chinese remainder their coefficient vectors to one monic polynomial $f$ modulo $M=\prod_\ell\ell$. The good primes divide $g=\gcd(M,f(p))$. Since $w_\ell\le\log_2\ell\le2w_\ell$, we get
$$
        \log_2 g\ge\frac{\log_2 M}{4B},\qquad
        \frac{(\log_2 g)^2}{D\log_2 M}
            \ge\frac{\log_2 M}{16B^2D}\ge2(b+1).
$$
This exceeds $\log_2 N$. Apply the one-polynomial case of [note 30, sections 1–2](30-mixed-residues.md) with radius $N$ to recover $p$ among polynomially many integers. Its lattice construction and polynomial factorization use [Lenstra, Lenstra and Lovász](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1982f/art.pdf). The degree, modulus bit length and dimension are all polynomial in $b$ and $B$. Test returned candidates by division. This argument requires no knowledge of $g$ or the signs at good primes.

## 4. A variant for every odd composite

For $1\le x<N$ the additive order of $x$ modulo $N$ is $d_N(x)=N/\gcd(x,N)$. In the prefix count, now keep only positions for which
$$
             1<d_N(x)\le T,\qquad d_N(x)\equiv u\bmod r .          \tag{4}
$$
Try every power of two $T\le 2^b$, every one of the first $b+1$ primes $r$, and every $u\bmod r$. Each point can be checked by elementary arithmetic. We require (1) only on settings where the qualifying divisors of $N$ consist of **one prime**. Even a single such setting satisfying (1) per input suffices. Outputs on all other settings may be arbitrary bounded values, with a polynomial running time throughout.

Let $p$ be the least prime factor of the current odd composite. The first power of two above $p$ obeys $p<T<2p$. Every divisor of $N$ in $(1,T]$ is then prime. Some $r$ in the chosen list separates $p$ from all other such primes simultaneously. Otherwise the product of the $b+1$ distinct auxiliary primes divides the positive product of $|q-p|$ over the other such primes $q$. The first product exceeds $N$, while the second is at most $N$. Thus $u=p\bmod r$ isolates $p$ for one of the settings tried. Repetitions of $p$ in $N$ cause no extra terms.

For a singleton prime order $p$, the qualifying positions are exactly $iN/p$ for $1\le i<p$. The prefix has size $\lfloor ap/\ell\rfloor$. Multiplying its sign and the supplied answer by the public correction $(-1)^{\lfloor 2j/\ell\rfloor}$ changes the target to $\psi_\ell(jp)$ since $p$ is odd. Repeat section 2 with one wave, removing the constant term of size $1/\ell$ instead of $1/\ell^2$. The truncation error is only $1/(8B)$ and $1/\ell<1/(32B)$, so the same thresholds work. Use $h\ne0,k=0$ in (3), or simply list $z/h\bmod\ell$. Section 3 yields a proper factor. All unpromised runs are bounded and their outputs checked by division.

Remove powers of two directly, test primality at each recursion node and repeat on both children of verified splits. There are at most $b$ factors counted with multiplicity. This gives full classical polynomial-time recovery **conditional on** the predictors, and hence a solution by [note 01](01-signatures.md). Conversely known factors permit a predictor under the singleton promise by testing just the distinct prime factors for (4). If exactly one prime qualifies, use its floor count. Any additional composite divisor meeting (4) would put that setting outside the promise. There is no need to enumerate all divisors.

## 5. Local checks and the unresolved operation

[The table](prefix-order.csv) checks 340 odd composites through 1023, including 83 divisible by the square of their least prime. In 21 cases more than one prime met the size cutoff. A separating $r\le5$ sufficed in this sample. Direct gcd scans supplied 57,260 order-filtered signs and 33,338 ordinary two-prime signs for checking (2) and (4).

As a local corruption test, on each of 2,514 coprime grids we flipped the first $\lfloor\ell/5\rfloor$ signs after correction, for 10,191 flips. The Fourier list at threshold 0.23 always included $p\bmod\ell$. Indeed the uncorrupted magnitude there is $1/(\ell\sin(\pi/(2\ell)))>2/\pi$ by the geometric sum, and the loss is at most $2/5$. At most nine frequencies survived in any tested grid. This verifies a local effect with stronger input quality. It did not run the large theoretical batch, search for a predictor, or perform lattice recovery on noisy lists.

The remaining task is **generating the correlation in (1)** from the input alone in polynomial time. Computing each individual membership test quickly does not show how to predict parity over a long prefix. Nothing in the finite tests or the error correction proves that generation step.
