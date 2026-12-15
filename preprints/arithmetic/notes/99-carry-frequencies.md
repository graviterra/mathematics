# Two large Fourier coefficients at one fixed binary cutoff

Research derivation • 14 December 2026

For $N=pq$ with distinct odd primes, take $U=2^t$ and $M=2U$. **Either the factors already satisfy an easy congruence, or the sum and difference are both visible with amplitude above $1/32$.** This holds even when only odd numerators are allowed at the one fixed denominator $U$. A deterministic decoder uses polynomially many exact samples. It does not obtain them for free.

## 1. A product of square waves

Let $\sigma_L(x)=1$ for $[x]_L<L/2$ and $-1$ otherwise, with $L$ a power of two. Define
$$
                         F(a)=\sigma_M(ap)\sigma_M(aq).
$$
On $0\le a<U$ this is $(-1)^{P_N(a/U)}$ by the multiple count of [note 98](98-carry-lift.md). It has period $U$, since shifting $a$ by $U$ flips both signs. Consider two functions of $j$.

| Samples | Length $L$ | Function $f(j)$ | Shifts $(c_p,c_q)$ |
|---|---:|---|---|
| Full grid | $M$ | $F(j)$ | $(0,0)$ |
| Odd grid | $U$ | $F(2j+1)$ | $((p-1)/2,(q-1)/2)$ |

In both cases $f(j)=\sigma_L(pj+c_p)\sigma_L(qj+c_q)$. The shifts for the odd case follow by writing $(2j+1)p=2(jp+(p-1)/2)+1$. They are used only for the proof. Odd samples can be obtained equivalently from the low bit $K_t([2j+1]_U)$ and a known correction.

## 2. Bounding all possible cancellation

Normalize the discrete transform by $1/L$ with negative exponential. For $L\ge32$ suppose
$$
                             p\not\equiv\pm q\pmod {L/2}.             \tag{1}
$$
Then
$$
          |\widehat f(p+q)|>1/32,\qquad |\widehat f(p-q)|>1/32 .    \tag{2}
$$
In fact arbitrary integer shifts in the two waves are allowed.

By the geometric sum, the magnitudes of the transform of $\sigma_L$ vanish at even $h$ and equal
$$
                  c(h)=\frac{2}{L|\sin(\pi h/L)|}
$$
at odd $h$. Use representatives of smallest absolute value. Then $2/\pi\le c(1)<0.65$ and $c(h)\le c(5)<0.14$ for $|h|\ge5$ on the odd support. For example the upper bounds follow at $L=32$ using $\sin x\ge x-x^3/6$, and $L\sin(\pi a/L)$ increases with $L$ for $a=1,5$ here.

At the target $p+e q$, $e=\pm1$, the convolution pairs satisfy $hp+kq\equiv p+eq\bmod L$. For every $h$ exactly one $k$ occurs and conversely, as $p,q$ are units. The shifts affect phases only. The term $(1,e)$ has magnitude $c(1)^2$. Terms with neither coordinate equal to $\pm1$ have total absolute value at most $1-2c(1)^2$ by Cauchy–Schwarz and Parseval.

Among other terms with a coordinate $\pm1$, only $h=-1$ or $k=-e$ can occur. For $h=-1$, $2p\equiv(k-e)q\bmod L$. Values $k=\pm1,\pm3$ give either an impossibility modulo four or $p\equiv\pm q\bmod L/2$. The same reasoning applies with the two coordinates exchanged. These at most two terms cost at most $2(0.65)(0.14)$. The reverse triangle inequality gives the lower bound
$$
                   12/\pi^2-1-2(0.65)(0.14)>1/32.
$$
This proves (2) uniformly over all signs, shifts and admissible odd multipliers.

## 3. Locating those coefficients deterministically

The following argument uses exact samples and small Fourier norm. For broader background on significant Fourier coefficients see [Galbraith, Laity and Shani](https://arxiv.org/abs/1607.01842). Write $\|\cdot\|_A$ for the sum of absolute normalized Fourier coefficients. By $c(h)\le1/|h|$ on the support, each wave has norm at most $R=2+2\log_2 L$. The product has norm at most $R^2$ by convolution.

To test the frequencies congruent to $r\bmod 2^d$ use
$$
 E_{d,r}=\mathbb E_{x\bmod L,\ y\bmod 2^d}
   f(x) f(x+(L/2^d)y)\cos(2\pi r y/2^d)
       =\sum_{k\equiv r\bmod 2^d}|\widehat f(k)|^2 .
$$
Orthogonality proves the identity, with equal energies at opposite frequencies since $f$ is real. The integrand on the product group has norm at most $R^4$. Pullback along a group homomorphism cannot increase that norm and the cosine costs at most one.

Approximate this average using the product of the two explicit distributions of [note 49, section 4](49-loudness.md), with nontrivial character bias at most $1/(8192R^4)$ separately. The construction uses odd auxiliary primes and their inverses, so applies to each power of two. Use a singleton for modulus one. Every nonconstant product character has at least one nonconstant coordinate. Consequently the total bias error is at most $1/8192$. Compute cosines to absolute error less than $1/8192$, reducing the angle to a bounded interval before using a Taylor approximation. The number of samples and the arithmetic precision are polynomial in $\log L$.

Start at the single bin and split each retained bin into its two children at the next depth. Keep estimates at least $1/2048$. All bins containing a coefficient of magnitude at least $1/32$ survive since their true energy is at least $1/1024$. Every retained bin has energy greater than $1/4096$. There are at most 4096 retained bins per depth. Thus the full list of candidates takes polynomial work, without a length-$L$ transform.

## 4. From the list to factors

Take $t\ge\max(5,\lceil b/4\rceil+1)$. For each pair of candidate frequencies whose sum is even, try half their sum modulo $L/2$. Under (1) the result includes $p\bmod L/2$ by (2). Also try all roots of $X^2\equiv\pm N\bmod L/2$. Each sign gives at most four roots by odd-root lifting. These cover the exceptional case because $p\equiv\pm q$ implies $p^2\equiv\pm N$. No advance detection of the case is needed. Reduce candidates to the required depth and apply [note 93, section 3](93-binomial-lifts.md). For sufficiently large $t$ division alone suffices using the smaller prime, available by also taking half differences.

## 5. Numerical checks

[Full-grid transforms](carry-spectrum.csv) tested 8,176 odd ratios with $p=1$ and $32\le M\le8192$. [Odd-grid transforms](carry-spectrum-odd.csv) tested 16,352 ratios with $64\le M\le16384$. These are synthetic slope pairs. Among the 8,140 and 16,280 nonexceptional cases respectively, every tested magnitude exceeded $1/32$. The smallest observed magnitudes were approximately 0.266373 and 0.230970. These are floating-point observations. The general guarantee follows from section 2. The enumeration used full numerical transforms and did not implement the small-bias decoder.

This fixed-cutoff result needs exact access on a chosen sample set. [Note 100](100-prefix-prediction.md) gives a different guarantee when only weak average agreement is available.
