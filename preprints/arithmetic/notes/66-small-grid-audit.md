# Small-grid linear certificates and finite checks

Research derivation • 14 December 2026

The proof in [note 64](64-small-grid-inversion.md) gives generous sufficient denominators for the recovery in [note 65](65-small-grid-factoring.md). The following method certifies smaller ones on the actual instance. It does not have to build either group convolution.

## 1. Constructing each certificate from public data

Fix $N$, an odd prime $\ell\nmid N$, and try $D=\ell L$ with $L=2,4,8,\ldots$. Use one column for **every unit** $d$ modulo $4D$ and put $m_d=[N d^{-1}]_{4D}$ in that column. Row zero consists of ones. The other rows and targets are
$$
 R_{a,d}=\sum_{j=0}^{m_d-1}\lfloor adj/D\rfloor\bmod2,\qquad
 T_{u,d}=[d\equiv\pm u\bmod\ell].
$$
Use odd $a=1,3,\ldots,2D-1$ and $1\le u\le(\ell-1)/2$. Compute these short floor sums by the Euclidean recursion in [note 59](59-gauss-lift.md).

**Why the table suffices.** Adding $4D$ to $d$ has no effect on the floors modulo two. Adding $4D$ to the summation length adds two complete periods of the bit and also has no effect. Thus each true divisor contributes exactly its column. If $T_u$ is a sum of rows, use those same rows of actual answers, including the coefficient total at row zero. This works for every hidden list at once. For unknown total impose the even normalization of note 64 by including the invisible column $N\bmod4D$ if necessary.

There is a polynomial stopping guarantee. At the bound of note 64 take any vector in the nullspace of the rows. Its total is zero. The extension to pairs $(d,m_d)$ in that theorem gives zero for every target on the same vector. The orthogonal complement of the nullspace is the row span. This proves success by that bound, without assuming all synthetic columns are actual divisors.

**The table is not a factorization algorithm.** Constructing the identities is public. Applying them still needs the unknown parity values. At the largest test prime 257 in the kernel audit, the sufficient $D$ from the proof is 538,968,064. Only the base kernels and their first folds were tested there. The full matrix at that bound would be impractical.

## 2. Two independent finite checks

[The kernel check](small-grid-kernels.csv) used all 54 odd primes through 257. For the first convolution the rows at $L_0=8n_0$ had rank $\ell-1$. For the second, at $W_0=4n_0$, they had rank $(\ell-1)/2$. There were 17,448 row comparisons between a base kernel and the sum of two rows at double length, all matching. The second calculation represented the polynomial ring over $\mathbb F_2$ by bit vectors and used
$$
        (1+Z^e)^{-1}=\sum_{1\le v<\ell,\ v\ {\rm odd}} Z^{ev}
                              \pmod{1+Z+\cdots+Z^{\ell-1}} .
$$
Multiplying by $1+Z^e$ leaves all the nonzero powers of $Z$, whose sum is one, for $\ell\nmid e$.

[The direct recovery check](small-grid-recovery.csv) used three kinds of filter on 13 odd composites. The tests selected actual positions one by one and evaluated the selected floor sums literally. The synthetic column computations used no true divisor labels. For the comparison and stopping check, independently known factors supplied the target lists. The test skipped a Jacobi-negative unit on the square 225, since no such unit exists there. The symbol O in the table denotes $\Omega$ parity.

| Counted item | Total |
|---|---:|
| Filter and modulus combinations | 38 |
| Auxiliary-prime lists compared with exact signed classes | 459 |
| Literal parity evaluations through the last comparison in each row | 16,858 |
| Selected position visits in those evaluations | 10,435,832 |
| Exact integer lists recovered | 38 |
| Entries in those integer lists, with repetitions across experiments | 110 |

For $N=1,022,117=1009\cdot1013$ the ordinary filter recovered all of $1009,1013,N$ by prime 79, with 873 parity calls and maximum denominator 632. For the Jacobi filter with $r=2$ the single selected prime was 1013. Its reconstruction took 66 calls, with maximum denominator 136. The two-element list from the $\Omega$ filter took 216 calls. For $N=3645=3^6\cdot5$, both selected-power checks recovered all seven powers after including prime 97.

The first cutoff at 67 left five lists incomplete. Those were the ordinary tests at $255,385,1,022,117$ and the two prime-power tests at 3645. Raising the cap to 157 allowed every list to match by 97. The failure at 67 concerned the size of the integer reconstruction. All the individual residue checks already passed.

The recorded first-match counts are diagnostic. The experiment compared with truth to determine that a complete list had appeared. A blind algorithm can accept a verified split early or use the proven product bound from note 65 to guarantee full reconstruction. The finite runs neither implement that full worst-case bound nor supply polynomial-time implementations of the input parities.

## 3. Other paths considered

* At denominator $4N$ one gets a truncated Gauss sum of floors, rather than the complete Jacobi expression at $2N$. For odd $m,R$ coprime and $F_R$ the flip count of [note 60](60-primitive-rank.md),
$$
 \sum_{x<m,\ x>0}\lfloor Rx/(4m)\rfloor
       \equiv \frac{F_R(2m)-F_R(2)+F_R(m)}{2}\pmod2 .
$$
To check it transpose the thresholds. The parity equals the number of flips by $2m$ on the nonflips by 2 among $0<j<R/2$. The Hamming distance of those two full flip words is $F_R(m)$. This accounts for the **integer** division by two. Knowing the three Jacobi signs alone does not implement the formula. If $N=pq$ and $2N\equiv1\bmod R$, then $F_R(2p)=F_R(q)$ and $F_R(2q)=F_R(p)$ by inversion of a signed permutation. The unweighted answer at $R/(4N)$ then reduces to $F_R(p)+F_R(q)-F_R(2)$ modulo two, the Jacobi sign bit of $2N$ over $R$, hence zero. For $2N\equiv-1\bmod R$, the same substitution gives $(R-1)/2-F_R(2)$ modulo two. These are direct special evaluations only.

  [The quarter-grid audit](quarter-grid.csv) matched all 6,820 flip comparisons. For distinct odd semiprimes satisfying the appropriate congruence it also matched 3,496 positive-sign and 3,456 negative-sign evaluations.

* A lone odd auxiliary prime may leave dependencies among sign patterns. The two folding arguments retain a dyadic coordinate until the end. In a different setting [Dummit, Dummit and Kisilevsky](https://msp.org/pjm/2019/298-2/pjm-v298-n2-p03-p.pdf) study ranks of circular-unit signatures over $\mathbb F_2$. Their results are background for the rank question. They are not used as a full-rank hypothesis here.
* For unrestricted ordinary nonunits the squarefree support can be large. Over a cyclic label group, the formal distribution of all squarefree divisors is $\prod_{p\mid N}(1+[p])$. Its collisions in characteristic two prevent the direct application of the odd-characteristic logarithm of [note 27](27-residue-counts.md). No sparse recovery for that product in general has been established here.
