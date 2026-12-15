# What the product hides from local predictions

Both [the mixed residue method](30-mixed-residues.md) and [the weak predictor](28-disagreement.md) use patterns among small primes. The natural question is whether the small residues of $N$ can supply these patterns themselves. There is a quantitative obstruction. This note also treats predictors that choose very different functions for different masks.

## 1. The counting argument for mixed residues

Suppose $p,q$ are the two primes in the interval $I=[3S/4,S)$ of [note 31](31-reciprocal-phases.md). Let $M\le S$ be a fixed squarefree product of primes smaller than both factors. A proposed $A$ may be an **arbitrary function of the entire residue** $N\bmod M$. It can even be chosen from a menu of $2^h$ such functions using $h$ unrestricted bits about the input.

For a fixed unit $w\bmod M$ the possible ordered unit pairs with product $w$ are
$$
                    (u,w/u),\quad u\in(\mathbb Z/M)^\times .
$$
For each $d\mid M$ at most $M/d$ of them satisfy $u=A(w)\bmod d$. Thus there are at most $M\tau(M)/T$ with $\gcd(u-A(w),M)\ge T$. In the integer box each pair of residues occurs at most $(S/M+1)^2$ times. Sum over the at most $M$ choices of $w$ and over the menu. There are at most
$$
                       4 S^2\,2^h\tau(M)/T                      \tag{1}
$$
ordered integer pairs meeting the target. Restricting to distinct primes and dividing by their population costs only a factor $O(b^2)$ relative to $S^2$.

For the initial prime products of note 30 the choice of $M$ can vary with $N$, but there are at most $b+1$ possibilities. Also $\tau(M)=2^{O(b/\log b)}$, since $t$ distinct primes have product at least $t!$. As $\log_2 M=b/2-O(\log b)$, the threshold in (3) there is $T=2^{b/\sqrt8-O(\log b)}$. This condition can hold for either factor on at most a
$$
                   2^{h-b/\sqrt8+O(b/\log b)}
$$
fraction of those semiprimes. The exact probability may be much smaller. On a complete product fiber with $A$ a unit the number of hits is exactly
$$
                  \sum_{d\mid M,\ d\ge T}\prod_{r\mid M/d}(r-2),
$$
with $r$ prime. The menu cost is nearly sharp in the exponent for this covering task. If $M\ge T$, multiply consecutive available primes until a divisor $d\ge T$ is reached. Listing all $d$ possible residue choices covers every $u$, and $d$ is at most $T$ times the largest prime used. That menu is exponentially large in the application.

Equation (1) limits one **sufficient guarantee**. A short polynomial can recover a factor even below that guarantee. This count does not bound arbitrary lattice methods.

## 2. Why a weak signal over many fields needs a different proof

The batch of [note 28](28-disagreement.md) has product much larger than $N$. The preceding box count on that whole product is uninformative. We can instead use a moment over small subsets, and use symmetry to control one term of the moment even when each mask has a different predictor.

Let $\delta=1/B$ for $2\le B\le\operatorname{poly}(b)$. Use that note's semiprime batch, choosing the doubling search to start at or above $((b+1)B)^{10}$, with $X$ polynomial in $b$, $W\gg X$, $q\le X$, $q-1=r_q\ell_q$ and $r_q\le X^{1/3}$. These properties are supplied for sufficiently large $b$ by the estimates in notes 27 and 28. For the semiprimes in $I$ the factor count parameter in the field-selection tests can be fixed at its worst-case value for the bit length. Use the same fields on all inputs. Every field prime is smaller than both factors for large $b$. Discard $q<X^{7/8}$, losing at most $O(X^{7/8}\log X)=o(\delta W)$ weight. On the remaining batch
$$
                  \ell_q\ge \tfrac12 X^{13/24}.
$$
Use normalized weights proportional to $\lfloor\log_2 q\rfloor$. The largest weight is $O(\log X/X)$.

Write $P_{q,s}(N)\in\{-1,1\}$ for a predicted sign at mask $s$. Suppose each such function, on all products of integers in $I$, has a representation as a finite sum of $e(\alpha N)$ with sum of absolute coefficients at most $L\ge1$. Representations may differ across fields and masks. Let $c_q$ be its correlation as in note 28, evaluated at the true squared difference of the multiplicative labels.

**Claim.** If $\log_2 L=o(b)$, the fraction of the specified prime pairs on which the weighted absolute correlation reaches $\delta$ in the original batch is smaller than every inverse polynomial in $b$. For $L$ polynomial in $b$ it is $2^{-\Omega(b)}$. This applies even to arbitrarily many distinct small-modulus lookup tables, one per mask. By (2) of note 32 it also applies if each individual sign uses $o(b)$ adaptively chosen input bits. There is no requirement that the different masks read the same bits.

The condition on $L$ is a restriction on the predictors. A polynomial-time operation can have much larger Fourier norm. The claim does not exclude general polynomial-time prediction.

## 3. Symmetry at fixed product

For arbitrary integers $u,v\in I$ use
$$
 D_q(u,v)=(a_q(u)-a_q(v))^2
$$
when both are units modulo $q$, with the logarithmic map of note 27. Set the corresponding correlation to zero otherwise. On a complete unit fiber of prescribed product, $a_q(u)$ is uniform in $\mathbb F_{\ell_q}$, and $a_q(v)=a_q(uv)-a_q(u)$. Since 2 is invertible, the difference is uniform, **independent of the prescribed product**. The square has one preimage of zero and two of every nonzero square. For distinct fields these laws are independent on a complete fiber by Chinese remaindering.

For a binary mask $z$ let
$$
       \lambda_q(z)=\ell_q^{-1}\sum_{a\bmod\ell_q}
                           (-1)^{\langle z,a^2\bmod\ell_q\rangle}.
$$
Orthogonality gives
$$
 \mathbb E_z|\lambda_q(z)|\le
 \sqrt{\mathbb E_z|\lambda_q(z)|^2}
           =\sqrt{2\ell_q-1}/\ell_q\le\sqrt{2/\ell_q}.            \tag{2}
$$
The square moment counts ordered pairs of field elements having equal squares. The masks are uniform on all words of length $\lceil\log_2\ell_q\rceil$.

## 4. Stability of the symmetry against an arbitrary linear frequency

Take a set of distinct fields with product $R$. Fix a mask $z_q$ for each. Define the periodic function
$$
 H(u,v)=1_{\gcd(uv,R)=1}\left(
    \prod_{q\mid R}(-1)^{\langle z_q,D_q(u,v)\rangle}
                  -\prod_{q\mid R}\lambda_q(z_q)\right),
$$
evaluated as zero when the labels are undefined. It has magnitude at most 2. Its mean over every unit fiber is zero. With $u,v$ independent uniform **integers** in $I$, for every real $\alpha$,
$$
           |\mathbb E H(u,v)e(\alpha uv)|
                    \ll R\, S^{-1/4}\sqrt{\log S}.               \tag{3}
$$

Here is an elementary proof. By pigeonholing fractional parts choose a reduced $a/d$ with $1\le d\le Q=\lfloor S^{3/2}\rfloor$ and $|\alpha-a/d|\le1/(d Q)$. If $d\le\sqrt S$, use complete squares of side $dR$ in the interval box. If $dR>S$ the desired bound is already trivial. On each complete square the sum of $H e(a uv/d)$ vanishes. Indeed multiplying the first coordinate by a unit $t$ modulo $dR$ and the second by its inverse preserves $uv\bmod dR$. Reduction of those units onto the units modulo $R$ is surjective by the prime-power form of the Chinese remainder theorem. Averaging over $t$ therefore gives the whole unit fiber modulo $R$ whenever $H$ can be nonzero. The remaining exponential $e((\alpha-a/d)uv)$ varies by at most $O(R/\sqrt S)$ over a square. Boundary strips have relative area $O(dR/S)$, which gives the estimate.

For $d>\sqrt S$, separate the $R$ classes of $u\bmod R$. In each class the weight is a product of a bounded function of $u$ and one of $v$. For any such weights, Cauchy–Schwarz in $u$ followed by expanding the square and summing a geometric progression bounds the squared unnormalized sum by
$$
 O\left(S^2\left[S+\sum_{t=1}^{\lceil S\rceil}
                 \min(S,1/\|t\alpha\|)\right]\right).
$$
In every block of $\lfloor d/2\rfloor$ successive $t$, the points $t\alpha$ are separated on the circle by at least $1/(2d)$ because $|\alpha-a/d|\le1/d^2$. Each block contributes $O(S+d\log(2d))$ by summing over distances. Since $\sqrt S<d\le S^{3/2}$, the bracket is $O(S^{3/2}\log S)$. Take the square root, divide by the number of integer pairs and sum the $R$ estimates. This proves (3).

## 5. The moment argument

For any fixed $k$ distinct fields, expand the product $\prod c_q^2$ using two independent masks $s_q,t_q$ per field. Each character of the true target has combined mask $z_q=s_q\mathbin{\mathrm{XOR}}t_q$, which is uniform. For a fixed mask tuple the product of predicted signs has a linear-frequency expansion with coefficient sum at most $L^{2k}$. Apply (3) to its product with $H$. The remaining term has absolute expectation at most $\prod|\lambda_q(z_q)|$, since the signs have magnitude one. Average over masks and use (2). This gives
$$
 \mathbb E_{\rm integers}\prod c_q^2
       \le (2X^{-13/48})^k+O(L^{2k}X^k S^{-1/4}\sqrt{\log S}).
 \tag{4}
$$
In particular we did not take the absolute values of all individual Fourier terms before subtracting the fiber mean.

Now draw $k$ fields successively, without replacement, proportional to their remaining weights. On any successful prime pair the retained batch has average $|c_q|\ge\delta/2$, hence average $c_q^2\ge\delta^2/4$. If $k$ times the largest initial weight is at most $\delta^2/8$, each conditional expected next square is at least $\delta^2/8$, even after any earlier choices. Thus the mean product there is at least $(\delta^2/8)^k$. Since the product is nonnegative everywhere we can use the all-integer expectation (4) and pay only $O(b^2)$ for the density of prime pairs. The successful fraction is bounded by
$$
 O\left(b^2(8 B^2)^k\left[
        (2X^{-13/48})^k+L^{2k}X^k S^{-1/4}\sqrt{\log S}
                        \right]\right).                         \tag{5}
$$
Choose $k=\lfloor b/(128(\log_2 X+\log_2 L))\rfloor$. It tends to infinity under the hypothesis, and the weight condition follows from $X\ge((b+1)B)^{10}$. The first bracketed contribution after multiplying by $(8B^2)^k$ is at most $(16 X^{-17/240})^k$. The other is exponentially small since $S^{-1/4}=2^{-b/8}$ and the positive exponential cost is at most $2^{3b/128}$ for large $b$. This proves the claim. Only the moment analysis uses integer pairs that need not be prime. The conclusion concerns the prime inputs on which the original predictor is required to work.

## 6. What was measured?

The [fiber table](orbit-audit.csv) enumerates 1,846,016 ordered pairs of units across eleven moduli, including $7\cdot11\cdot23$. For each possible product it compares the full joint histogram against the independent square distributions. It also checks the exact second moment of the masks in (2). No deviations occurred. [Replay](REPLAY.md) gives the finite parameters. These experiments test the algebra of the fibers. The estimates on the incomplete integer box and the asymptotic statement are separate proofs.
