# Two measurements of ordered triples determine exact products in every label class

Research derivation • 15 December 2026

Let $N>1$ be odd, $b$ its bit length, $k=b-1$, and $R=\mathbb Z/2^k$. A label $L$ is a public homomorphism on the multiplicative monoid of integers coprime to a conductor prime to $N$, with values in a finite abelian group $G$ written additively. The group, its operation and its relevant labels have polynomial cost. Write $[v]$ for a basis element of the group ring $R[G]$, with identity $[0]$.

For each ordered triple $xyz=N$ of positive pairwise coprime integers, record the label of $x$ and an additive measurement of $y$. The third position makes the first measurement invertible. We will recover
$$
 Q_v=\prod_{\substack{P=p^e\parallel N\\L(P)=v}}P
$$
for every $v$, including $v=0$ and repeated labels. Neither input array requires a supplied factorization. A direct search for the triples remains expensive.

## 1. An exact additive measurement of an odd integer

Let $\lambda(u)$ be the logarithm to base 5 of the sign of $u$ that is 1 modulo 4, taken in the units modulo $2^{k+2}$. This has values in $R$. Indeed $\nu_2(5^{2^j}-1)=j+2$ by successive squaring, so 5 generates the subgroup of order $2^k$. Normalization by sign respects multiplication. To find the logarithm lift the exponent one bit at a time. At step $j$ multiply the running power by $5^{2^j}$ exactly when its residue fails the comparison modulo $2^{j+3}$. Thus $\lambda$ is polynomial-time computable.

For every odd $1\le u\le N$, knowing this residue recovers the exact positive integer. Take the smaller of the two positive representatives of $\pm5^{\lambda(u)}$ modulo $2^{b+1}$. This works because $N<2^b$. In particular the inverse at zero gives 1. The bounded range is used after adding logs, since every desired product still divides $N$.

## 2. Separating the slots

Define
$$
 D=\sum_{xyz=N}^{*}[L(x)],\qquad
 E=\sum_{xyz=N}^{*}\lambda(y)[L(x)]
$$
where the star means pairwise coprime. For the proof only, let $P_i=p_i^{e_i}$ be the maximal prime powers and put $v_i=L(P_i)$. Every $P_i$ goes wholly into one of three slots. Hence
$$
 D=\prod_i(2+[v_i]),\qquad E=\sum_i\lambda(P_i)\prod_{j\ne i}(2+[v_j]).
$$
In the second sum choosing the marked $P_i$ forces it into the second slot. All other choices remain free. Modulo two $D$ is $[L(N)]$, a unit. With two slots the corresponding product would have even augmentation and fail this test. Invert $D$ by translating by $-L(N)$ and using the finite geometric series for the resulting identity plus an even element.

Let $A=E/D$ and $B=\sum_i\lambda(P_i)[v_i]$. Define the linear map $T_j[v]=[jv]$. Then
$$
 A=\sum_i\frac{\lambda(P_i)}{2+[v_i]}
   =\sum_{j=1}^k(-2)^{j-1}T_{-j}B .
$$
This follows by factoring out $[v_i]$ from each denominator. After applying $T_{-1}$ the right side has the form $(I+U)B$ with $U$ even. Thus $B$ is obtained by $k$ iterations $B_{\rm new}=T_{-1}A-U B_{\rm old}$ starting at zero. Each step fixes one more bit. No $T_j$ for $j>1$ needs an inverse, even on groups with 2-torsion. The coefficient at $v$ is $\lambda(Q_v)$, as required.

For a linear test $a:G\to\mathbb F_\ell$ of prime order write $C=\sum_{a(v)=0}A_v$. There is also a direct scalar readout. Put
$$
 c=1/3,\qquad q=\frac{(-2)^{\ell-1}}{1-(-2)^\ell},\qquad
 \lambda\left(\prod_{a(v_i)=0}P_i\right)=\frac{C-q\lambda(N)}{c-q}.
$$
A zero label under $a$ contributes the full geometric sum $c$, and a nonzero label contributes just the indices $j$ divisible by $\ell$, of weight $q$. The denominator is odd. If no $e_i$ is divisible by $\ell$, this product is the target $H_z$ of [note 196](196-interval-masses.md) for $a(v)=z\cdot v$. An exponent divisible by $\ell$ can create a false hit for this shortcut.

## 3. Obtaining prime labels in complete generality

These measurements on a polynomial batch of small groups in fact suffice for **unconditional deterministic factoring**. Take $G=(\mathbb Z/r)^\times$ for successive odd primes $r\nmid N$, writing its multiplication as the group law and using the residue itself as label. Stop once their product exceeds $N$. The elementary primorial bound in [note 65](65-small-grid-factoring.md) gives a polynomial cutoff even after excluding the primes dividing $N$.

For each $r$ the nontrivial $Q_v$ give a partition of $N$ into pairwise coprime products. Refine partitions by taking all pairwise gcds between current blocks and new blocks, dropping ones. There are always at most $b$ nontrivial blocks. Two distinct $P_i$ cannot have identical residues at every chosen $r$ since their nonzero difference has magnitude below $N$. The final blocks are exactly the $P_i$. Integer roots and primality tests give $p_i,e_i$. This handles arbitrary multiplicities in the original question. Conversely known powers supply both arrays by multiplication in the group ring. This is an equivalence for the full batch. It does not require a single fixed measurement to distinguish every input.

## 4. A linear-size representation of the weighted sum

Here is a direct way to put the nonlocal logarithm on the small-degree networks of [note 26](26-contraction.md). Use $t=\max(2,\lceil b^{2/3}\rceil)$, $y=u+2^t h$ with $0<u<2^t$ odd. In $R$,
$$
 \lambda(y)=\lambda(u)+
 \sum_{j=1}^{J}
 \frac{(-1)^{j-1}2^{tj-2-\nu_2(j)}h^j}
      {(j/2^{\nu_2(j)})u^j(\log(5)/4)},
 \qquad J=\left\lceil\frac{k+2}{t-1}\right\rceil .
$$
Here $\log(1+x)=\sum_{j\ge1}(-1)^{j-1}x^j/j$ on multiples of four. The formal identity for the log of a product follows by differentiating the series in each variable and checking the constant term. The valuations allow substitution and rearrangement. The first term of $\log(5)/4$ is one and the others are even. The logarithm divided by four vanishes modulo $2^k$ on $1+2^{k+2}\mathbb Z_2$, so the ratio of logs agrees with section 1 on the normalized units. Apply it to $y/u$. A term has valuation at least $(t-1)j-2$, proving the truncation. Every denominator remaining in the displayed expression is odd.

Split $h$ into blocks $h_i$ of $t$ bits, so $h=\sum_i 2^{it}h_i$. Select $j$ and an ordered list of $j$ block indices, padding unused fields canonically. The empty choice supplies $\lambda(u)$. The low block returns the scalar coefficient of $h^j$. High block $i$ contributes $(2^{it}h_i)$ raised to its occurrence count, with exponent zero contributing one. Invalid choices have zero weight. Summing the products over the selectors gives exactly the displayed expression.

The selector needs $O(b^{1/3}\log b)$ bits. Copy it by equality constraints to the $O(b^{1/3})$ blocks. This adds $O(b^{2/3}\log b)$ edges besides the input wires, and all new vertices have degree $O(b^{2/3})$. No long list of monomials needs to be written down. The selector still has many possible settings.

Use exact multiplication to enforce $xyz=N$. For each pair $x,y$ certify coprimality by $sx=1+ty$ with $1\le s\le y$ and $0\le t<x$, using fresh witness variables for each pair. A coprime pair has a unique witness including when $y=1$. The equation forces coprimality in the other direction. For the labels used here enforce a residue of $x$ at the small conductor by a quotient and remainder with their usual bounds. Use full product widths and unique carry equations for comparisons and sums. All variable words have $O(b)$ bits for polynomial conductors. Pin unused bits and subdivide edges by equalities for bipartiteness.

The size statement for multiplication uses [Akshima et al., Theorem 3 and section 4.2](https://opencryptology.org/2026/3187.pdf) as in note 26. This gives $O(b)$ edges and maximum degree $O(b^{3/4})$. Under the external [Boolean contraction theorem](https://github.com/openai/math/blob/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-reduction.tex) and [its quantitative proof](https://github.com/openai/math/blob/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex), applied as stated in note 26 over $R$, polynomially many such scalar contractions cost $2^{O(b/\sqrt{\log b})}$ deterministic time. This use of external results is separate from the algebra of sections 1–3. It is a direct subexponential representation of these measurements, with no claim of a factoring speed record. We did not implement the contraction theorem.

## 5. Checks

[Direct enumeration](unitary-moments.csv) produced 522 ordered triples across the 14 public controls of note 196. The decoder agreed with the 125 label products on each input, and the scalar and full-array readouts agreed on all 434 normalized queries. The 14 answer digests also matched the earlier window calculation. This enumeration scans potential divisors through the square root, even in the branch with first factor one. It is an exponential-time check.

[Logarithm tests](log-blocks.csv) compared the truncated expression to exponent lifting on 4,454 odd arguments at widths through 1,024. At widths through 64 the selector calculation explicitly summed 82,854 terms including the empty selections. The larger tests used modular powers for the high part. They tested the weight formula alone. [Note 200](200-unitary-parity.md) removes both logarithms and high precision by changing the observable.
