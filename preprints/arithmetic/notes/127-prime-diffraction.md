# Prime diffraction and an exact test for a narrow peak

Research derivation with Astra Ultra • 14 December 2026

What could it mean for primes to touch the same underlying space? There are two concrete interpretations here. One concerns how divisibility defines distances. The other concerns where waves from a set of integers reinforce each other. The cubic calculation links them for a pair of hidden factors.

## 1. Two kinds of distance enter the same calculation

Each prime $\ell$ gives a way to measure a nonzero rational separation $v$, namely $|v|_\ell=\ell^{-\nu_\ell(v)}$. The ordinary absolute value supplies another measurement. The product formula
$$
                          |v|_\infty\prod_\ell |v|_\ell=1
$$
follows by cancellation of the prime factors in numerator and denominator. Up to equivalence these are all the nontrivial absolute values on the rationals. See [Ostrowski's theorem and the product formula, MIT 18.785](https://ocw.mit.edu/courses/18-785-number-theory-i-fall-2021/lecturenotes1.pdf#page=3). A prime in this language determines a *place*. The different places describe the same rational point.

A simple consequence does real work in [note 123](123-carry-curve.md). An integer divisible by $D^2$ whose ordinary size is strictly below $D^2$ must vanish. For dyadic $D$ one controls distance to zero at the prime 2 together with ordinary size. This gives an exact equation. Individual prime distances alone do not expose the unknown factors of $M$.

## 2. What crystallization means in this comparison

[Torquato, Zhang and de Courcy-Ireland](https://arxiv.org/abs/1802.10498) study scattering by populations of primes in large intervals. At special rational frequencies the phases reinforce and sharp peaks appear. Their [longer analysis](https://arxiv.org/abs/1804.06279) makes the dependence of its multiscale structure-factor result on the Hardy–Littlewood conjecture for prime pairs explicit. There is no assertion here of physical crystallization or of an ordinary periodically repeating prime sequence.

One elementary fixed-frequency calculation illustrates the effect. For fixed $d>1$ and $\gcd(h,d)=1$, the limiting mean amplitude of primes at frequency $h/d$ is
$$
             \frac{1}{\varphi(d)}\sum_{(a,d)=1}e^{2\pi i h a/d}
                           =\frac{\mu(d)}{\varphi(d)} ,
$$
where the sum is over residue classes. Equidistribution follows from the [prime number theorem in fixed progressions](https://ocw.mit.edu/courses/18-785-number-theory-i-fall-2021/mit18_785f21_pset9.pdf#page=7). To see the equality insert $\sum_{k\mid(a,d)}\mu(k)$ and sum each geometric progression. Only $k=d$ survives. Thus the limiting mean amplitude is zero at denominators $2^j$ for $j\ge2$. This one-frequency calculation does not establish a full diffraction limit.

For an individual pair of sites $p,q$ define a normalized intensity
$$
  I(V)=\tfrac14|e^{2\pi i p/V}+e^{2\pi i q/V}|^2
      =\cos^2\!\left(\frac{\pi(q-p)}{V}\right).
$$
It depends on their difference, even in frequency ranges where an average of many single-site phases cancels. This identity holds for all integer sites. Primality is used when a proper split of $M$ identifies the intended pair.

## 3. Computing a peak test from the product alone

Retain the near-square conditions and scales of [note 122](122-paired-cubic.md). Use $B=(q-p)/2$ and $R$ from [note 126](126-gap-grid.md). For every public integer $0\le r_0\le\min(R,U/2)$, the following test is possible in deterministic polynomial time from $M$ alone with the stated parameters.
$$
                 I(2U)\ \ge\ \cos^2(\pi r_0/U).                  \tag{1}
$$
The test is equivalent to $\operatorname{dist}(B,U\mathbb Z)\le r_0$. If that holds, an integer multiple $n$ of $U$ meets the first grid constraint since $r_0\le R\le T_0$. It is also a multiple of $J$. Use the enlarged second bound of note 126 to guarantee a split. On a split compute the exact residue and distance. If the search finds nothing then (1) is false. This avoids numerical evaluation of cosines, and works even when $J<U$ gives additional splits. The conclusion is conditional on the size promise. It does not need a diffraction oracle.

### Why a wider peak would matter

Suppose on arbitrary distinct odd semiprimes we could instead test $I(2^t)\ge1/2$ for all $t=1,\ldots,b+1$ in polynomial time. Put $\Delta=q-p$ and $\rho_t=\operatorname{dist}(\Delta,2^t\mathbb Z)$. Start at $\rho_0=0$. The next distance is one of $\rho_{t-1}$ and $2^{t-1}-\rho_{t-1}$. A bright answer selects the smaller since the threshold distance is $2^{t-2}$. At equality both values coincide. Ultimately $\rho_{b+1}=\Delta$ since $\Delta<2^b$. Then $(p+q)^2=4M+\Delta^2$ gives both primes. So a sequence of half-intensity comparisons recovers every semiprime. The narrow threshold and restricted inputs in (1) remain essential limitations of the present proof.

## 4. Testing higher harmonics

For an odd multiplier $d$ use scaled coordinates $dp,dq$ around $dP$. The half-gap becomes $dB$ and the frequency is multiplied by $d$. The search acts on $d^2M$, retaining $U,G$ since $d$ is odd. For a candidate $W\equiv d^2 M\bmod U$ and $T\equiv(d^2 M-W)/U\bmod G$ put
$$
 K=(d^2 M-d^2 P^2-W-UT)/(UG).
$$
Solve
$$
              ((dL/G)S'-K)(S'^2-4W)=(U/G)T^2 .
$$
Only keep $S'$ divisible by $d$ and test $2P+S'/d$ as a sum for the original $M$. This last verification excludes spurious splits of the known multiplier. If $\operatorname{dist}(dB,U\mathbb Z)\le R$ and $d$ has polynomial magnitude, one may take $|W|\le (d^2+1)R^2$ and $|T|\le\lceil2(dH+R)R/U\rceil$. Indeed $W=d^2X^2-(dB-n)^2$ and $UT=2n(n-dB)$ at a nearest multiple $n$. This generalizes the narrow test to polynomial harmonics. Large multipliers increase the list cost.

There is a much cheaper special test. Take just the least nonnegative $W$ and the two representatives $-2G\le T<0$. The nine previously constructed misses deliberately had offsets near opposite thirds of $U$. The reviewer identified this structure from the records. [At $d=3$](scaled-thirds.csv) these two cubics per input sufficed to factor all nine. This was a post hoc fit to constructed data. Their negative coefficient decisions were already correct.

[The independent control](scaled-controls.csv) reuses the 4,839 fresh misses of note 126. In order $d=1,3,5,7,9,11,13,15$, the same narrow two-cubic rule gave respectively 0, 26, 11, 9, 11, 8, 11, 5 new splits. A total of 4,758 remained. The experiment tested the cheap special rule only. The selection effect in the nine constructed examples is large. A universal prescription for choosing a useful harmonic from the product remains open.
