# One scalar period and comparisons of neighboring ranges

The earlier construction used a large ring to carry a particular short displacement. This note removes the auxiliary ring from two sufficient conditions. The first needs only a parity predictor for **ordinary scalar powers** modulo the input itself. The second dispenses with parity prediction and asks for a systematic difference between two nearby distributions. A concrete experiment used exact integer comparisons of weighted counts.

The two sufficient conditions are unproved. [Note 43](43-digit-orbits.md) forces statistical separation for every order using one bit of a count, with the cost of computing that bit left open.

## 1. Why the shift can be changed

Let $\lambda$ denote the exponent of the unit group modulo $N$, the least positive integer such that $a^\lambda=1$ for every unit $a$. For any period $R$ of the relevant power map, every publicly chosen $t$ satisfies
$$
                        a^t=a^{t-R}\pmod N .
$$
One can choose $t$ from a polynomial grid near a trial scale for $R$ and ask for the small signed error $t-R$. An explicit formula for $R$ as the difference of a known number and a small divisor sum is unnecessary.

For motivation, in the quadratic algebra with $Z^2=D$ and $\gcd(2D,N)=1$, a norm-one unit has local order dividing $p-\chi_p(D)$ at each prime $p$. This follows from Frobenius on $Z$, which acts by $\chi_p(D)$. At a distinct semiprime $pq$ the resulting common multiple is
$$
                 N-\chi_q(D)p-\chi_p(D)q+\chi_p(D)\chi_q(D).
$$
Choosing a nonsquare at the larger prime when it is 1 modulo 4, and a square otherwise, leaves an odd-order part of size at least $(q-1)/2$ in the local norm-one group. In the split case this group is the nonzero scalars and in the nonsplit case it is the kernel of the field norm, cyclic of size $q+1$. The sign at $q$ is hidden but a uniform unit $D$ gives either sign with probability one half. This led to asking if one could use the *actual exponent* of a group in place of a prescribed multiple. The following argument works on the ordinary integers regardless of the number of prime factors.

## 2. An elementary scalar parity condition for all inputs

Take $N>1$ odd of bit length $b$ and let $R$ be the odd part of $\lambda$. For four independent uniform units $v_i$ set $h_i=v_i^{2^b}$. All modular powers in this note are componentwise on tuples. The $h_i$ are independent uniform elements of the odd-order subgroup. This follows by splitting a finite abelian group into its odd and 2-primary parts. Rejection sampling units has expected polynomial cost, since $N/\varphi(N)\le 1+\log_2 N$ by the elementary product bound from note 39. A proper gcd is itself useful.

With probability at least $1-\sum_{\ell\ge3}\ell^{-4}>0.97$, the order of the tuple $h$ is exactly $R$. Indeed for each prime $\ell$ dividing $R$, the elements killed by $R/\ell$ form a proper subgroup of index at least $\ell$, since the map given by that power has nontrivial image of exponent $\ell$. All four would have to lie in the subgroup for the tuple to miss the full $\ell$-power. The sum over all integers from 3 bounds the prime sum. Hence for $L\le R$ the exponents $0\le x<L$ give distinct points on at least this fraction of tuples. This also holds under any common number of squarings. If $R=1$ the trial below already includes it.

Assume that for a public polynomial bound $B\ge2$ a bounded predictor $f(N,L,h,h^x)$ has absolute signed correlation
$$
     \left|\mathbb E_{h,x} f(N,L,h,h^x)(-1)^x\right|\ge1/B
$$
at the largest power of two $L\le R$, with $x$ uniform on $[0,L)$. The bound above ensures an unrestricted predictor can do this. No efficient predictor is supplied. The hypothesis needs only one exponent per example and the tuple uses at most $8b$ bits for the bases and points together.

Try every dyadic scale through $2^b$. For $L<256B$ enumerate the candidate $R$ in $[L,2L)$. Otherwise try grid points $t$ covering $[L,2L]$ with mesh $\lfloor L/(128B)\rfloor$. For at least one such point the signed integer $w=t-R$ has magnitude at most $L/(128B)$. Start at $s_0=0$. Given $s_j=w\bmod 2^j$ in least nonnegative form, put
$$
   h_j=h^{2^j},\qquad Y_j=h^{t-s_j}=h_j^{(w-s_j)/2^j}.
$$
On fresh bases compare the signed correlation above to
$$
         \mathbb E_{h,x} f(N,L,h_j,h_j^xY_j)(-1)^x.
$$
The two agree up to the sign of the hidden residual parity and error at most $2(|w|+1)/L<1/(16B)$ by translating the interval. The base law is unchanged. Signs of estimates accurate to $1/(8B)$ therefore give the bit to add at position $j$ in $s_{j+1}$. At $b+2$ bits use signed representatives and return $t-w$ as a candidate. This is the one-dimensional calculation of [note 40](40-parity-readout.md). Polynomially many bounded averages can be estimated simultaneously by the same variance and union bound, conditioning on previous correct answers along the successful branch.

Multiplying the recovered odd candidate by $2^b$ gives a candidate multiple of $\lambda$. Section 4 explains verification by splitting. No test that a particular scale or prediction was correct is needed for safe acceptance.

## 3. No bit predictor is needed if a scalar statistic has enough contrast

For a second route let $F(t)$ be any real function on integers bounded in absolute value by 1 with **some** positive period $R\le2^b$. Its evaluation may itself be an expectation of a bounded public experiment. For example $F$ can depend on the values $a_i^{P_i(t)}\bmod N$ for units $a_i$ and integer polynomials $P_i$ of polynomial degree and bit size. All such observations have period $\lambda$ since congruent inputs remain congruent after polynomial evaluation. In particular a translation of the argument can update several powers coherently. A function that reads the unreduced integer $t$ directly must still satisfy the period hypothesis.

Here is the quantitative requirement. There is a known start $u$ and length $L$ with $R\le K L$, for a polynomial $K$, such that
$$
  A(t)=L^{-1}\sum_{i=0}^{L-1} F(t+i),\qquad
  \delta=A(u+L)-A(u),\qquad |\delta|\ge\gamma=1/B.
$$
We can also try a polynomial list of public settings. The bit lengths of the settings must be polynomial. A comparison of the first range against a long uniform range also suffices if their lengths differ by a polynomial factor that is a power of two. Telescope the means over successive doublings. At each step the change in mean is half the difference of two adjacent equal-length ranges. The resulting loss is at most the number of doublings, up to the factor of two.

Define the second average $H(t)=L^{-1}\sum_{j=0}^{L-1} A(t+j)$. For any integer $z$,
$$
 \left|H(u+z)-H(u)-\frac{z\delta}{L}\right|
                         \le\frac{2|z|(|z|+1)}{L^2}.            \tag{1}
$$
Indeed $L(H(t+1)-H(t))=A(t+L)-A(t)$. Moving either average by one changes it by at most $2/L$. Sum the resulting slope error forwards or backwards. Both averages can be sampled with independent uniform integer offsets without traversing the ranges.

For explicit constants take $M=\lfloor\gamma L/128\rfloor$. If $M<8$, enumerate all candidates through $K L$, a polynomial number in this case. Otherwise use a grid of mesh $M$ from zero through $K L$ with a final endpoint. On the correct branch $|t-R|\le M$. Start $c_0=0$ and at step $j$ use the observation
$$
 H(u+2^j t-c_j)-H(u)=H(u+z_j)-H(u),\qquad
                 z_j=2^j(t-R)-c_j .
$$
Estimate $\delta$ to error $\gamma/64$ and the displayed difference to error $\gamma M/(64L)$. Discard settings with estimated slope magnitude below $\gamma/2$. Multiply the estimated difference by $L$ and divide by the estimated slope to obtain $\widehat z_j$. If $|z_j|\le M$, its error is less than $M/8$ by (1). In detail the numerator error after scaling, including the slope error times $|z_j|$, is bounded by $2M(M+1)/L+2\gamma M/64$, and the denominator is at least $63\gamma/64$ on this branch. Put
$$
                   c_{j+1}=\operatorname{round}(2(c_j+\widehat z_j)).
$$
The next residual is bounded by $M/4+1/2\le M$. After $J$ steps with $2^J>2M$, rounding $c_J/2^J$ recovers $t-R$. All precisions are inverse polynomial. One may cap incorrect branches at the same size limits. No knowledge of the smallest period is required, provided the intended period satisfies the size and grid assumptions.

If a public number $t_0$ lies within $K L$ of a known-to-exist period, use the grid around $t_0$ instead. For example $R=\varphi(N)$ and $t_0=N$ allow a range of width $O(bN/P_0)$ for least prime $P_0$. For balanced semiprimes this becomes $O(\sqrt N)$. A period substantially smaller than $L$ precludes large contrast, since complete cycles give the same mean.

There is a connection with classical reductions from partial information about discrete logarithms, including [Long and Wigderson on recovering logarithms from high bits](https://doi.org/10.1137/0217021). The target here can be the unknown period itself. The input statistic in (1) can also use multiple polynomial powers under the same translation. The argument above is self-contained and makes no claim of historical priority.

## 4. From a positive multiple to the requested decision

If a positive candidate $E$ is a multiple of $\lambda$, write $E=2^s u$ for odd $u$. Pick a fresh uniform unit $a$, and compute gcds of $a^{2^j u}-1$ with $N$ for $0\le j\le s$. For two different odd prime factors $p,q$ the first indices at which the corresponding field components become 1 are independent. In a cyclic field unit group with 2-part $2^v$, the index is zero with probability $2^{-v}$ and $i$ with probability $2^{i-1-v}$ for $1\le i\le v$. No probability exceeds $1/2$. Thus the two indices differ with probability at least $1/2$, which ensures a proper split even with repeated factors. The same reasoning applies to an exact order of the sampled $a$ when it is found using that same base, because its odd part removes every odd part of the local orders. For the standard background see [Dasgupta, Papadimitriou and Vazirani, chapter 10](https://people.eecs.berkeley.edu/~vazirani/algorithms/chap10.pdf#page=15).

Check divisibility on every returned candidate. Wrong periods cannot introduce a false factor. Strip powers of 2, use deterministic primality testing and perfect-power recognition by integer roots, and recurse on verified splits. This gives expected polynomial time if the corresponding sufficient condition holds at every remaining input and the required operations are efficient. Use [the local valuation calculation](01-signatures.md) with the original indices for the final decisions.

## 5. A finite procedure using only comparisons after calibration

Take $F(t)=[2(2^t\bmod N)>N]$ and let $C(t)=L^2H(t)$, an ordinary integer. This is the triangularly weighted number of ones in a stretch of the binary expansion of $1/N$. Its first difference is the count in the second block of $L$ digits minus the count in the first. For balanced odd semiprimes $p<q<2p$,
$$
 N+1-\lfloor\sqrt{9N/2}\rfloor\le \varphi(N)
                    \le N-\lfloor\sqrt{4N-1}\rfloor .
$$
This uses $2\sqrt N\le p+q\le 3\sqrt{N/2}$ and integrality. Let $M$ be half the width rounded up. Choose $L$ the least power of two above or equal to $\sqrt N$. Find a reference $v$ such that all the differences on $[v-M,v+M]$ have the same nonzero sign. This calibration can fail and is checked directly.

For every trial $x$ in the displayed interval, $C(v+x)=C(v+x-\varphi(N))$ by Euler's theorem. The difference $C(v+x)-C(v)$ multiplied by the sign of the calibration slope gives the ordering of $x$ against $\varphi(N)$ **provided** $|x-\varphi(N)|\le M$. During ordinary bisection this condition holds at every queried midpoint, since the true integer stays in the current interval and every midpoint is within its half-width rounded up of either endpoint. Recover $p+q=N+1-\varphi(N)$ and check the quadratic roots.

[The finite runs](power-slopes.csv) cover 16 deliberately generated inputs from 12 through 42 bits. All split, with 162 comparisons in total. On the largest input the 17 comparisons used blocks of length 2,097,152. The initial gap there was $-665/2097152$, not a demonstrated inverse-polynomial bound. The digit operations have exponential length in $b$. This implementation illustrates the readout at a cost that does not meet the goal.
