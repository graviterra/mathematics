# A smaller batch by scoring every local candidate

Research derivation • 14 December 2026

A predictor can be checked **locally** against a candidate pair modulo a small prime. This does not require either actual factor. The crucial bound below controls the sum of the squared local scores for every possible prediction vector. It permits direct weighted interpolation and gives a quantitative test of how much information a proposed predictor can obtain from local data alone.

For the experiment of [note 100](100-prefix-prediction.md), with inverse correlation parameter $B$, the required total weight of the auxiliary primes can be reduced to
$$
                        O\big(b B^2\log^4(2B)\big).
$$
For constant advantage this is linear in the input length. **The weight here measures bits of the product of auxiliary primes, not the number of individual answers.** The proof below specifies a sufficient threshold. It still needs the predictions.

## 1. A squared-score bound with no dependence on the prime size

Set
$$
 H=512 B^2,\qquad R=3+2\lceil\log_2 H\rceil .
$$
At any prime $\ell>2H$ coprime to $N$ let $n=[N]_\ell$. Let the proposed signed answers $G(j)$ be arbitrary rationals in $[-1,1]$. For each $u\ne0\bmod\ell$ put $v=[nu^{-1}]_\ell$ and
$$
 c(u)=\left|\frac1\ell\sum_{j=0}^{\ell-1}
                   G(j)\psi_\ell(ju)\psi_\ell(jv)\right|,\qquad
 a(u)=\max(0,c(u)-1/(4B)).
$$
Here $\psi_\ell(x)=1$ for $2[x]_\ell<\ell$ and $-1$ otherwise. All scores are computable by ordinary summation. **For every such vector**
$$
                          \sum_{u\ne0}a(u)^2\le2R^4.                \tag{1}
$$

As in [note 100](100-prefix-prediction.md), truncate each wave at centered frequencies $|h|\le H$. The error in the correlation is at most $2\sqrt{2/H}=1/(8B)$. Discarding the pair $(0,0)$ costs at most $1/\ell^2<1/(8B)$. The remaining absolute value bounds $a(u)$ from above. For each nonzero pair $(h,k)$ the vector indexed by $u$ with entries
$$
                     \widehat G(-hu-kn/u)
$$
has Euclidean norm at most $\sqrt2$. Indeed every frequency has at most two preimages because the equation becomes a nonzero polynomial of degree at most two after multiplication by $u$. Parseval gives $\sum_z|\widehat G(z)|^2\le1$. The sum of the absolute truncated coefficients of one wave is at most $1/\ell+2\sum_{h=1}^H 1/h\le R$. The vector triangle inequality therefore bounds the norm of the truncated correlation by $\sqrt2 R^2$, proving (1). This uses only Fourier analysis for the estimate. No transform or rounding of trigonometric functions is needed in the algorithm.

For the single corrected wave of note 100, section 4, omit the second wave. The constant costs $1/\ell$, the single truncation costs $\sqrt{2/H}$, and a nonzero frequency multiplier has one preimage. Bound (1) still holds.

## 2. Interpolation with different multiplicities at the same prime

This step is related to [Guruswami, Sahai and Sudan on soft-decision decoding for Chinese remainders](https://people.csail.mit.edu/madhu/papers/2000/gss-conf.pdf). We give the construction explicitly, including the case of multiple scored symbols at one prime. For the lattice and integer root steps see [Lenstra, Lenstra and Lovász](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1982f/art.pdf).

For each $\ell$ give each residue $u$ a nonnegative integer multiplicity $m_{\ell,u}$, with all omitted multiplicities zero. We need a degree below $d$ polynomial $F$ with
$$
      \prod_\ell \ell^{m_{\ell,[x]_\ell}}\mid F(x)
                           \qquad\text{for every integer }x.       \tag{2}
$$
For a single prime, begin with the assigned multiplicities and monic polynomial 1. At step $t$, record the current polynomial $P_{\ell,t}$ and largest remaining multiplicity $e_{\ell,t}$. Multiply by $X-u$ at a largest remaining entry and decrease that entry by one. After all entries vanish multiply by $X$ for later steps. Then $P_{\ell,t}$ is monic of degree $t$ and
$$
            \sum_{t=0}^{d-1} e_{\ell,t}
              \le\sum_u m_{\ell,u}(m_{\ell,u}+1)/2 .
$$
The positive recorded numbers remove one copy of each initially available level per entry in descending order, with the list possibly cut short.

For each $t<d$ put $A_t=\prod_\ell\ell^{e_{\ell,t}}$. Construct a row polynomial of degree $t$ with leading coefficient $A_t$. Chinese remainder its lower coefficients so that it agrees with $A_tP_{\ell,t}$ modulo $\ell^{\max_u m_{\ell,u}}$ at each prime. For $x\equiv u\bmod\ell$, every removed copy of $u$ contributes one power of $\ell$ and the leading multiplier pays for any remaining copies. Thus (2) holds for the row and every integer combination. Equivalently the coefficient of $Z^i$ at $X=u+Z$ is divisible by $\ell^{m_{\ell,u}-i}$ for $0\le i<m_{\ell,u}$. This is a direct certificate test.

Scale column $i$ by $S^i$ for a positive integer $S$. Triangularity gives determinant at most
$$
              S^{d(d-1)/2}\prod_\ell\ell^{\sum_u m_{\ell,u}(m_{\ell,u}+1)/2}.
$$
LLL at $3/4$ supplies a nonzero combination with weighted norm $\sum_i |F_i|S^i$ at most $\sqrt d\,2^{(d-1)/4}$ times the $d$th root of this determinant bound. Every $x$ in $[-S,S]$ where the product in (2) exceeds this norm is an integer root of $F$. Extract all integer roots and test by division. Taking least nonnegative coefficients in the Chinese remaindering stage keeps the whole computation polynomial in the dimension, bit lengths and total assigned multiplicity.

## 3. Choosing the parameters

Use $d=128 B^2R^4$, $S=N$, and any public batch of polynomial-size primes above $2H$ with
$$
          W=\sum_\ell w_\ell\ge d(b+1),\qquad w_\ell=\lfloor\log_2\ell\rfloor .
$$
One may stop at the first crossing in increasing order. As usual first test the small primes for actual divisibility. Assume the absolute correlations of [note 100](100-prefix-prediction.md) average at least $1/B$ under the weights $w_\ell/W$. At each prime assign $m_{\ell,u}=\lfloor4B a(u)\rfloor$. Then
$$
 \sum_u m_{\ell,u}(m_{\ell,u}+1)/2
       \le\sum_u m_{\ell,u}^2\le32 B^2 R^4 .
$$
For the target $p$, $m_{\ell,[p]_\ell}\ge4B c([p]_\ell)-2$. The logarithm in base two of the product in (2) at $p$ is therefore at least $2W$, using first that every multiplicity is nonnegative and $\log_2\ell\ge w_\ell$. The base-two logarithm of the norm bound is at most
$$
 \tfrac12\log_2 d+\tfrac{d-1}4+\tfrac{d-1}2 b
                    +64 B^2R^4 W/d
       \le d(b+1)+W/2\le 3W/2 .
$$
Thus the polynomial must vanish at $p$. The construction is deterministic and polynomial in $b,B$ for the specified batch. The same argument applies after the order filtering and correction for the single-wave case. The new batch is its own prediction hypothesis. An average promised only on some larger batch need not persist on a chosen sub-batch.

## 4. What we actually computed

[The saved polynomials](prefix-weighted.csv) come from four semiprimes with bit lengths 21, 29, 37 and 45, each tested three ways. We generated the exact signs from the reference primes and introduced structured errors. Two versions replace every seventh whole grid starting at index zero by the answers for local residues $1,N\bmod\ell$. These are plausible local alternatives with the right product. The decoy may coincide with the actual signs. Other grids have a deterministic initial segment flipped, in some cases nearly half the positions.

The decoder saw only $N$ and the corrupted arrays. It enumerated each local $u$, scored it by exact dot products, and used multiplicity 2 for $c\ge0.79$, 1 for $0.62\le c<0.79$ and zero otherwise. It used dimension 13 and $S=\lfloor\sqrt N\rfloor$. These are experimental settings. The worst-case proof uses the larger parameters above.

Across 320 grids there were 10,499 changed answers out of 57,302. All 12 trials returned the correct smaller factor by exact polynomial root extraction. In eight the actual norm was strictly below the agreement product at the target. In the four shorter decoy trials this sufficient inequality failed. The saved polynomial still vanishes there, which is independently checkable by evaluation. All 12 polynomials satisfy the local coefficient divisibilities. [Replay details](REPLAY.md) give the exact masks and certificate checks.

The full $N$ remains available to any proposed generator. [Note 102](102-local-information.md) shows why using just its residue at the current small prime, with a short common label, cannot usually supply these predictions.
