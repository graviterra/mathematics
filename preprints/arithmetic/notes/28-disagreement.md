# Detecting disagreement from slightly biased bits

## Result in plain language

Two unknown primes determine a sum in a small field that we can compute immediately. It gives their common average. The next moment measures how far apart their two labels are in that field. It turns out that one does not need to compute this second moment exactly, or even to get the right label at most of the auxiliary primes.

This note proves a **conditional algorithm**. A deterministic predictor with any fixed inverse-polynomial advantage for the specific bit below, averaged over finite auxiliary parameters **for each input**, would give deterministic polynomial-time factorization. We prove the assertion first with a discrepancy shared by both factors of a semiprime, then with a signal that can switch among arbitrarily many factors. There is no independence requirement on the errors. The simulations plant noisy signals and test their recovery. Constructing the predictor from the integer alone remains open.

The decoding ingredients are related to [Goldreich and Levin's inner-product construction](https://www.wisdom.weizmann.ac.il/~oded/gl.html) and [Goldreich, Ron and Sudan's Chinese remaindering with errors](https://www.wisdom.weizmann.ac.il/~oded/PSX/crt.pdf). The small alphabet lets us use full binary transforms. We give the specific list and integer-root bounds below, including the loss when the prime changes with the modulus.

## 1. A single quadratic measurement for semiprimes

Use $q=r\ell+1$ and $a(d)$ from [note 27](27-residue-counts.md), with $q\nmid N$ and $\ell$ odd. Choose $g$ deterministically by trying bases $2,3,\ldots$ and taking the first $r$th power different from 1. Write $N=uv$ for distinct odd primes. Put $A=a(N)$, $x=a(u)$ and $y=a(v)$. Then $A=x+y$ is available without the factors. The four divisor labels are $0,x,y,A$, including multiplicities if they coincide.

The mean is $A/2$. Write $V$ for the average squared deviation from this mean in $\mathbb F_\ell$. The two deviations associated with 1 and $N$ are $\pm A/2$. The other two are $\pm(x-y)/2$. Thus
$$
  \boxed{\displaystyle
   D_q(N)=8V-A^2
     =\frac12\sum_{\substack{d\mid N\\1<d<N}} (2a(d)-A)^2
     =(x-y)^2 \pmod\ell .}                                   \tag{1}
$$
In particular even a field where the two labels agree has a well-defined answer, zero.

Knowing $D_q$ gives $u^r+v^r\bmod q$. For either square root $z$ of $D_q$ it is
$$
                 g^{(A+z)/2}+g^{(A-z)/2}\pmod q .
$$
Compute the exponents in $\mathbb F_\ell$. For a batch with common $r$, once the product of the moduli exceeds $2N^r$, Chinese remaindering gives the integer $u^r+v^r$. Its square minus $4N^r$ is $(u^r-v^r)^2$. Extract the integer square root, separate the two powers, then take $r$th roots. The batch of note 27 is more than sufficient. Neither the Bernoulli restrictions nor a denominator-degree test is needed for this semiprime identity.

For example take $N=143$, $q=47$, $r=2$, $\ell=23$ and $g=4$. The two prime squares have sum $290\equiv8\bmod47$. Formula (1) needs only the squared difference of their labels, irrespective of which prime was called $u$.

## 2. The bit and the quantifiers

Use an auxiliary batch $\mathcal Q$ specified in section 5. It can have many different values $r_q\le Y$. Put
$$
       w_q=\lfloor\log_2 q\rfloor,\qquad W=\sum_{q\in\mathcal Q}w_q,
       \qquad h_q=\lceil\log_2\ell\rceil .
$$
Represent a field value $z$ by the $h_q$ bits of its least nonnegative residue. For a binary mask $s$ of this length ask for the bit $\langle s,z\rangle$, the parity of the selected digits. Let $P(N,q,s)$ be any proposed deterministic prediction bit. Its correlation at $z$ is
$$
  c_q(z)=2^{-h_q}\sum_{s}(-1)^{P(N,q,s)+\langle s,z\rangle}.
$$
The distribution on auxiliary primes has weight $w_q/W$, and within each field the mask is uniform. These are finite averages. The algorithm will examine every mask. It uses no random sampling.

Fix $\delta=1/B$ for an integer $B\ge2$ bounded by a fixed polynomial in $b$. Consider either of the following hypotheses.

* **Semiprime.** For each input in this promise family, the weighted average of $|c_q(D_q(N))|$ is at least $\delta$.
* **General.** For every odd composite $N$, the weighted average of $\max_{p\mid N,\ p\ {\rm prime}}|c_q(a(p)^2)|$ is at least $\delta$.

In the second condition no prime is named for the algorithm. The best prime, and even the sign of the correlation, can change at every $q$. An ordinary success probability at least $1/2+\delta/2$ for the semiprime bit implies the first condition, since a signed correlation is twice the excess over $1/2$.

There is also a specific bit defined entirely by the small divisor counts of note 27 that works in the general case. Reverse the reduced denominator in that note's formula (4). Use its least root in $\mathbb F_\ell$ as the label, or 0 when there are none. When there is a root, it is $a(p)^2$ for a genuine prime divisor. Section 5 bounds the total weight of the empty cases by $\delta$. Thus a predictor of this bit with average success at least $1/2+\delta$ satisfies the general hypothesis. The decoder never asks which cases were empty.

## 3. Turning a weak prediction into lists of candidate residues

For each $q$ use every mask to compute the binary transform $c_q(z)$ on the $2^{h_q}$ possible words. This requires at most $4\ell^2$ direct sign operations up to the cost of the dot products, or the usual faster sum-and-difference transform. Orthogonality gives $\sum_z c_q(z)^2=1$, since each predicted sign squares to one. Retain all words representing field values with $|c_q(z)|\ge\delta/2$. There are at most $4/\delta^2$ of them.

Make a list $L_q$ of nonzero residues $j\bmod q$ by trying $1\le j<q$.

* On the semiprime promise include $j$ when $(2a(j)-a(N))^2$ is a retained word.
* In the general case include $j$ when $a(j)^2$ is a retained word.

Each word admits at most two labels, each with exactly $r_q$ preimages. Consequently
$$
            |L_q|\le D=\lceil 8Y/\delta^2\rceil.
$$
If the hypothesis holds, a fraction of the total weight of at least $\delta/2$ has a correct label on its list. Otherwise the average would be below $\delta$ by bounding the contribution of all remaining correlations by $\delta/2$. At each such $q$ at least one prime divisor is on the list. By pigeonholing over at most $b$ distinct primes, **one fixed prime** $p\mid N$ satisfies
$$
      \sum_{\{q:\ p\bmod q\in L_q\}} w_q\ \ge\ \eta W,
       \qquad \eta=\delta/(2b).                                 \tag{2}
$$
We do not know this prime or the good fields. On the semiprime promise both primes are present in each successful field, so $\eta=\delta/2$ would suffice there.

## 4. Reconstructing a factor in the presence of false entries

Let $Q=\prod q$. For each list form a monic degree-$D$ polynomial modulo $q$
$$
          F_q(Z)=Z^{D-|L_q|}\prod_{u\in L_q}(Z-u).
$$
Use Chinese remaindering on the coefficients to form a monic integer polynomial $F$ of degree $D$. The true prime $p$ from (2) satisfies $F(p)=0$ modulo an unknown product $J$ of primes with $\log_2 J\ge\eta W$. We also have $\log_2 Q\le2W$.

Set $n=\lceil4D/\eta\rceil$. In coefficient order form the $n$ rows of
$$
    QZ^j\quad(0\le j<D),\qquad
    F(Z)Z^{j-D}\quad(D\le j<n).
$$
Scale column $j$ by $N^j$. The lattice determinant is $Q^D N^{n(n-1)/2}$ by triangularity. Every integer combination, read as a polynomial $H$ after removing the scales, satisfies $J\mid H(p)$.

Use [LLL with parameter $3/4$](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1982f/art.pdf). As in [note 08](08-two-intervals-and-small-roots.md), it gives a nonzero $H$ satisfying
$$
    \sum_j |H_j|N^j\le
    \sqrt n\,2^{(n-1)/4}Q^{D/n}N^{(n-1)/2}.
$$
The logarithm to base two of this bound is at most $\eta W/2+n(b+1)$, using $2D/n\le\eta/2$. Select the batch so that
$$
                       W>2n(b+1)/\eta.                          \tag{3}
$$
Then $|H(p)|<J$. The divisibility implies $H(p)=0$ over the integers. List all integer roots by rational polynomial factorization, and try gcds with $N$. At least one gives a proper divisor. No root or polynomial with degree comparable to the value of $N$ is required.

To factor in general, recognize primes by [deterministic primality testing](https://doi.org/10.4007/annals.2004.160.781), remove powers of two directly and repeat on the two strictly smaller factors. The number of leaves is at most $b$. For a semiprime a single split suffices. Apply [the valuation formula](01-signatures.md) to the resulting prime powers, keeping the original coefficient indices.

## 5. The batch can be constructed efficiently

For the general condition that refers to the pole in note 27, take $w$ from that note. As there, double $X$ from 8, set $Y=\lfloor X^{1/3}\rfloor$, and use every prime $\sqrt X<q\le X$ with $q\nmid N$, $q-1=r_q\ell$, $r_q\le Y$, $\ell^2>q$ and (2) of note 27. Use the union over $r_q$. Test (3) and
$$
                    W>(6w+1)bY(Y+1)/(2\delta).                   \tag{4}
$$
Use the first successful batch. The integer $E_r$ of note 27 is divisible by every lost modulus at that $r$. The logarithm of the product of all such $E_r$ for $1\le r\le Y$ is at most $(6w+1)bY(Y+1)/2$. Thus (4) bounds the discarded weight of even **all** lost degrees by $\delta W$. This justifies the specified pole bit in section 2. For the prime-label condition without a prescribed pole, or the semiprime condition, the same batch works without relying on that last observation.

To verify polynomial cost, use the shifted-prime and Bernoulli estimates in [note 27](27-residue-counts.md). At sufficiently large $X$ polynomial in $b$ with exponent at least seven, the available $W$ is $\gg X$. Removing all $q\mid N$ loses at most $b$. The right side of (3) is $O(X^{1/3}(b+1)^3 B^4)$ and that of (4) is $O(X^{2/3}(b+1)^2 B)$. For instance take $X$ in the range from $((b+1)B)^{10}$ to twice this value for all sufficiently large parameters. Both bounds are $o(X)$ there. Further doubling works for the bounded initial cases. Thus $X$ and the lattice dimension are polynomial in $b$ for every fixed polynomial bound on $B$. The enumerations are polynomial in $X$ and the lattice entries have $O(W+nb)$ bits for bounded representatives of the coefficients.

This size dependence is important. A correlation arising only from guessing one of the $\ell$ answers in a small group is insufficient in general. The predictor must meet the asserted advantage on the batch chosen at that advantage. No inference about typical inputs is enough to establish a guarantee for every composite.

## 6. Testing the mechanism

[The six certificates](noisy-decoding.csv) use deliberately small instances of the construction. All use $r=2$. They test finite lattices and **do not** run the conservative worst-case parameter choices of sections 3–5. At the inner level we selected a single largest absolute transform coefficient. At the outer level we used the observed list width and chose a small lattice dimension. The direct certificate checks insert the known target only after constructing the lists and the polynomial.

* Two semiprime runs used (1). With common $r=2$ one selected field label gives at most one candidate for $u^2+v^2\bmod q$. The integer sum is below $N^2$. For $143$ only 20 of the 40 fields gave the correct label. The polynomial had the required root 290.
* In the run called switch, the target label cycled among $a(3)^2,a(5)^2,a(11)^2$ for $165$. A selected label gave at most four residues. Just 26 of 91 lists contained $3\bmod q$. Their product had 296 bits, exceeding the scaled polynomial norm of 254 bits. The polynomial contained all three primes as roots. Its additional integer or rational roots illustrate the importance of checking candidates.
* The other three switching tests used a smaller list by folding the two signs into $N^2(g^z+g^{-z})\bmod q$ for a square root $z$ of the selected label. The target corresponding to $p$ is $Y_p=N^2p^2+(N/p)^2$. From a candidate $Y_p$, solve $N^2Z^2-Y_p Z+N^2=0$ for the integer root $Z=p^2$. Each recovered prime must divide $N$.
* The folded lattice search used scale $N^4+N^2$. For the 67-bit example the resulting norm had 1,243 bits and the agreement product for the smallest prime had 1,230 bits. That comparison alone failed to certify the root. Since the smallest prime of a composite is at most $\sqrt N$, its target is at most $N^3+N^2$. At this scale the very same polynomial has norm of only 1,038 bits, proving the root. All three targets were also verified by exact substitution. This smaller scale need not cover an arbitrary chosen larger factor.

The six runs used 728 fields in total, with 5,453,056 supplied mask bits. We introduced both whole-field substitutions and within-field flips. The 14 distinct target values across runs all appeared as exact roots. The [replay guide](REPLAY.md) specifies the noise generation, software issue, and direct certificate checks.

## 7. What would finish this approach?

The algebra now tolerates errors at two scales. A correct residue need only be one entry among a polynomial number of possibilities. The same prime need only appear at a small fraction of the moduli. The first moment $a(N)/2$ is already available exactly. We need a method that uses the arithmetic of $N$ to get even a weak correlation with the **second** quantity (1) for semiprimes, and a usable prime-label correlation in general. Supplying the correlations by computing the factors would be circular. The theorem shows how to exploit a bias should one be found. It provides no such bias on arbitrary inputs.
