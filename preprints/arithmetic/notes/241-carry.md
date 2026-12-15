# A sign bit from the carry in an additive character

Research derivation and independent audit • 15 December 2026

[Note 238](238-restricted-signs.md) extended a sign from a dependency basis to all columns. There is a second route. **Evaluate a character on each term separately and retain the carry lost on reducing modulo its order.** This can supply the extra row of the rank test before any kernel vector is constructed.

## Formula

Let $\chi:(\mathbb Z/N)^\times\to\mathbb Z/2^s$ be a multiplicative character written additively, $s\ge1$. Fix integral representatives of its values. Suppose we have positive integers $q_j$, residues $x_j^2=q_j\bmod N$, and a decomposition
$$
 q_j=t_j^2\prod_i d_i^{E_{ij}},\qquad t_j>0 .
$$
All factors used are units modulo $N$. Require that an integer square product of the columns is equivalent to $Ev=0\bmod2$ for the chosen subset vector $v$. Prime valuations with $t_j=1$ work. So do disjoint nonsquare gcd bases with the removed square part in $t_j$.

Define the integer carry reduced modulo two
$$
  c_j=\frac{2\chi(x_j)-2\chi(t_j)-\sum_i E_{ij}\chi(d_i)}{2^s}\bmod2 .
$$
The division is exact by the congruence defining $x_j$. For any kernel vector,
$$
 \chi(z(v))=2^{s-1}\sum_j c_jv_j\bmod 2^s ,
$$
where $z(v)$ is the ratio of the modular and positive roots in note 238. Indeed the positive root is $\prod_j t_j^{v_j}\prod_i d_i^{(Ev)_i/2}$. Substituting and using the integral representatives before reducing gives the formula. Changing a representative of a base value by $2^s$ changes the carry row by a row of $E$ and cannot affect any kernel value. Lifts of the $x_j,t_j$ values themselves do not affect the bit.

If $\chi(-1)=0$, a one bit on a kernel vector proves a split. A zero need not prove failure unless the character distinguishes all relative signs of interest. Several characters give a matrix of these extra rows. The rank increase upon stacking the rows is the dimension of the observed sign space. This follows by restricting the characters to the kernel. The formula does not assume these rows are independent.

## An independent local calculation

For the five larger products $N=pq$ with two distinct primes we used the known construction factors for an audit only. For each prime $p$ put $2^s$ equal to the exact two-part of $p-1$ and $m=(p-1)/2^s$. Choose the least positive quadratic nonresidue $g$ and define $\chi_p(x)$ by
$$
     (g^m)^{\chi_p(x)}=x^m\pmod p.
$$
The character sends $-1$ to $2^{s-1}$ and on a sign it detects exactly whether the sign is negative. Compute the two carry rows at their respective orders and XOR the resulting **bits**. Their sum detects sign disagreement without any assumption that the orders are equal. This audit enumerated each small two-primary subgroup on these inputs. No polynomial bound for such enumeration on arbitrary primes is used.

For each surviving value we independently factored the positive integer, verified its product, used actual prime valuations, and checked the square-form construction against PARI class powers and the direct linear root formula. The [audited restrictions](pooled-ranks.csv) use the prime matrix and these local carries. The [public test](pooled-public.csv) instead uses a gcd basis, actual square congruences and no knowledge of $p,q$. Both procedures agreed on the minimum group counts and the productive counts at every tested cardinality. The carry prediction also matched every one of 9,804 basis decisions on the five larger controls, of which 4,900 split. The two calculations need agree only on the kernel, not entry by entry outside it.

The next question is how much of this information is computable without the audit factors. [Note 242](242-public-signs.md) treats the ordinary Jacobi character. [Note 245](245-quartic.md) shows an example in which a fourth-power character recovers all the missing bits.
