# One weighted coefficient per small prime recovers every factor

Research derivation and finite checks • 15 December 2026

[Note 270](270-one-contrast.md) used a prime order and two label classes. For arbitrary cyclic order there is a public integer weight $W$ that cancels every nontrivial subgroup average simultaneously. With this weight **one scalar residue per auxiliary prime** suffices to recover all the prime factors, then all [the requested averages](196-interval-masses.md). No restriction on the prime multiplicities or prime distribution in growing progressions is needed. This establishes a deterministic polynomial-time equivalence to evaluating the scalar family. Efficient public evaluation of the scalars is still open.

## 1. A filter independent of the hidden primes

Fix a cyclic label $\chi$ modulo $m\ge2$, additive on products. Write $[a]$ for the corresponding basis vector, with multiplication $[a][b]=[a+b]$. Let $S_h f(a)=f(a+h)$ on coefficient lists and form
$$
                    L=\prod_{\substack{p\mid m\\p\ \mathrm{prime}}}
                                      (I-S_{m/p}).
$$
This requires only the small public $m$. For any nonzero $v$, its cyclic subgroup contains $m/p$ for some prime dividing its order. Thus $L$ annihilates all lists constant on cosets of that subgroup. Also $(L[0])(0)=1$, since no nonempty subset of the distinct $m/p$ sums to zero modulo $m$. For a selected $p$ in such a subset reduce the sum modulo $p^{\nu_p(m)}$.

For $v$ of order $d$, define $g_v(0)=0$, put
$$
             g_v(jv)=m(2j/d-1),\qquad 1\le j<d ,
$$
and put zero outside the subgroup. These are integers since $d\mid m$. Set $f_v=Lg_v$.

**Separation.** The $f_v$ are all different except that $f_0=f_{m/2}=0$ for even $m$. To prove this, evaluate the lists as polynomials at one primitive complex $m$th root $\zeta$. The filter multiplies by $\prod_{p\mid m}(1-\zeta^{-m/p})$, nonzero. For $v\ne0$ let $z=\zeta^v$. Differentiating the finite geometric sum yields
$$
             \sum_a g_v(a)\zeta^a
                 =m\sum_{j=1}^{d-1}(2j/d-1)z^j
                 =m\,\frac{z+1}{z-1}.
$$
The last function is injective away from one and vanishes only at $-1$. For order two the full list is zero. This proves the exact exception. Complex arithmetic appears only in the proof.

Compress all lists to one integer each. Choose an integer vector $\alpha$ avoiding orthogonality to $L[0]$ and all pairwise differences of distinct $f_v$. With $r$ forbidden rows, use coordinates in $0,\ldots,r$ in increasing index order. When fixing a coordinate, avoid the values making a row vanish whose **last nonzero** coefficient occurs there. Each such row excludes at most one value. Negate $\alpha$ if necessary to make the pairing with $L[0]$ positive. Define
$$
 W=L^t\alpha,\qquad w_0=W(0)>0,\qquad
 T_v=\alpha^t f_v,\qquad B=\max_v|T_v|.
$$
Thus $T_v$ has exactly the same separation property. All magnitudes are polynomial in $m$ since $r\le1+\binom m2$, $\|g_v\|_\infty\le m$ and $L$ contains at most $2^{\omega(m)}\le m$ signed shifts. The weight depends only on $m$.

## 2. Why the unknown factors separate under this weight

For the proof write $N=\prod_i P_i$, $P_i=p_i^{e_i}$ and $v_i=\chi(p_i)$. In the group ring put
$$
   D_i=\sum_{j=0}^{me_i}[jv_i],\qquad
   Y_i=\sum_{j=0}^{me_i}j[jv_i],\qquad D=\prod_i D_i .
$$
For $v_i\ne0$ of order $d$, $D_i$ is $[0]$ plus $me_i/d$ copies of the subgroup. For $v_i=0$ it is $(me_i+1)[0]$. The filter commutes with all convolutions. Consequently
$$
           LD=C L[0],\qquad C=\prod_{v_i=0}(me_i+1).
$$

The marked version is particularly simple. Set $h=me_i/d$. At $jv_i$ for $1\le j<d$, the indices are $j,j+d,\ldots,j+(h-1)d$. Twice their sum minus $me_i$ times their count is $h(2j-d)$. At zero the corresponding difference vanishes by symmetry. The same zero statement holds for $v_i=0$. Hence the following is an exact identity before filtering.
$$
                      2Y_i-me_iD_i=e_i g_{v_i}.
$$
Every other nonzero subgroup term vanishes after filtering. For a zero label the right hand side is already zero. Therefore
$$
    \sum_{u\mid N^m}W(\chi(u))=w_0 C,\qquad
    2\sum_{u\mid N^m}W(\chi(u))\nu_{p_i}(u)
                        =C e_i(mw_0+T_{v_i}).                          \tag{1}
$$
This distinguishes prime labels even when passing to $P_i$ would have erased the label.

## 3. The one scalar and its decoder

Remove threes as in note 270. Choose the first power $R=3^s>2w_0 N^{m+2B}$, put $k=2R/3$, and request
$$
             \boxed{S=\sum_{u\mid N^m} W(\chi(u))u^k\bmod R^2.}         \tag{2}
$$
Its bit length is polynomial in $m,\log N$. Take the nonnegative representative. As in note 270 write $\lambda(u)=(u^k-1)/R\bmod R$ for units. By (1) the low digit of $S$ is exactly $w_0 C$. Divide by the ordinary integer $w_0$ to obtain $C$. Set $g=\gcd(C,R), Q=R/g$. The high digit gives
$$
 U=\frac{2\lfloor S/R\rfloor}{g}(C/g)^{-1}
                     +(B-mw_0)\lambda(N)\pmod Q .
$$
The division by $g$ is exact. This equals $\lambda(X)\bmod Q$ for the integer
$$
                     X=\prod_i P_i^{B+T_{v_i}}\le N^{2B}.
$$
The uniform shift makes every exponent nonnegative. Since $Q>2N^{2B}$, the smaller representative of $\pm4^{U/\lambda(4)}\bmod 3Q$ is $X$, with exponent division modulo $Q$. This is precisely the inversion proved in note 270.

For $j\ge0$, compute
$$
        \frac{\gcd(X,N^{j+1})}{\gcd(X,N^j)}
                          =\prod_{i:B+T_{v_i}>j}P_i .
$$
Taking successive quotients at the known sorted values $j=B+T_v$ starting with $N$ recovers each entire block product by signature. This remains valid for repeated labels and repeated prime powers.

## 4. From signatures to exact prime powers

Use odd auxiliary primes $q\ge5$ not dividing $N$ in increasing order until their product exceeds $N^2$. These have polynomial magnitude by the elementary primorial bound of [note 65](65-small-grid-factoring.md). Deleting the excluded primes costs at most a factor $6N$ in the product. For each prime take $m=q-1$ and the discrete log modulo $q$ to a primitive root, tabulated by enumeration of this small group. Use one measurement (2) for this $q$.

Partition $N$ by the signatures just obtained. Refine the running partition by all pairwise gcds with the new one and discard ones. Throughout, every block consists of whole maximal prime powers. There are at most $\log_2 N$ nontrivial blocks. If two different primes $p_i,p_j$ remain together after a particular measurement, either their labels agree or they are the exceptional pair. In both cases $p_i^2=p_j^2\bmod q$. Remaining together for every measurement would force a nonzero difference of magnitude less than $N^2$ divisible by a larger product. So the final blocks are exactly the $P_i$. Integer roots and primality tests supply the prime bases.

Conversely a known factorization computes (2) by multiplying the cyclic tables $\sum_{j=0}^{me_i}p_i^{kj}[jv_i]$ modulo $R^2$, followed by the dot product with $W$. This costs polynomial time. The equivalence concerns the entire family of measurements. It does not imply a lower bound for a particular fixed mass or the original two-index predicate.

## 5. Worked filter and checks

For $m=12$ the deterministic rule taking the least admissible coordinate produces, in residue order,
$$
 W=(1,0,1,2,0,2,-1,0,-1,-2,0,-2),\qquad
 T=(0,-60,-12,-24,-4,-36,0,36,4,24,12,60).
$$
The signatures at zero and six agree and every other value is unique. A table of all labels is unnecessary as **input**. The algorithm builds the weight from the small modulus, then needs one scalar.

[Local checks](cyclic-profiles.csv) verified both equations (1) for a single prime at every label, exponents $1,2,3,5$ and orders 2 through 80. All 12,956 cases matched. Eight orders had $3\mid w_0$. [Direct trials](cyclic-filter.csv) on 33 small inputs used 113 auxiliary fields and 4,929 divisor visits. The scalar was generated by the same public enumeration as in note 270. Each decoded signature product, the full $X$ and the final blocks agreed with the reference. These are deliberately small tests of an exponential evaluation, including composite orders 4, 6, 10 and 12. No speedup of the scalar summation follows from the compressed output.
