# How rational valuations force independent hidden signs

Research derivation and multifactor checks • 15 December 2026

The coordinate calculation of [note 225](225-rational-lift.md) gives either a modular square root or a split. A dimension result gives more information. **If the virtual prime products in the rational span carry $d$ independent patterns of nonsquares at the hidden primes, repeated halving exposes at least $d+1$ blocks.** The rank bound can be proved without knowing which products will split. Its numerical value in our tests uses the generating factors only during verification.

## 1. Statement

Use the odd-norm imaginary quadratic hypothesis of note 225, including $N\equiv3\bmod4$. Let $L\subset\mathbb Z^S$ be the lattice spanned over the integers by the oriented columns. For a subgroup $B$ of the ambient integer lattice define
$$
       B^{(2)}=\{v\in\mathbb Z^S:2^jv\in B\ \text{for some }j\ge0\}.
$$
Write $V=L^{(2)}$. Let $P_S$ be the image under signed valuations of **all** eligible projective elements supported on $S$. Put $U=V\cap P_S$. These are lattices of the same rank as $L$ except that $P_S$ can have larger rank. Because the map from the eligible group is injective and eligible halves stay in it, $U$ corresponds exactly to the final subgroup of [note 223](223-dyadic-saturation.md).

Let $p_1,\ldots,p_k$ be the distinct prime divisors of $N$. Define the linear character map
$$
    \chi(v)_j=\left[\left(\frac{\prod_{\ell\in S}\ell^{v_\ell}}{p_j}\right)=-1\right]\quad
    (1\le j\le k),
$$
with negative powers taken modulo the relevant prime. Denote by $\rho$ the rank of the resulting sign image of square-norm elements of $U$, modulo changing every sign at once. Then
$$
           \boxed{\ \dim\chi(V)\le\rho=\dim_{\mathbb F_2}(V/U)[2]\le k-1\ }.    \tag{1}
$$
The notation $C[2]$ means the elements killed by two in an abelian group $C$. One can replace $V$ inside $\chi$ by the integral points of the rational span of $L$. For such a point some positive integer multiple lies in $L$. Removing the odd part of that multiplier puts an odd multiple of the point in $V$, which preserves its character.

## 2. Proof

First, $V/L$ is a finite 2-group. Indeed the two lattices have the same rational span, finite index follows from independent integer columns on a maximal nonzero minor, and every coset has order a power of two. Thus $C=V/U$ is a finite 2-group as well.

An eligible element of valuation $u$ has square norm exactly when $u$ is even coordinatewise. Inside $U$ these elements have valuations $U\cap 2V$, since $V$ is closed under taking integral halves. By the half criterion, the simultaneous sign is trivial exactly for $2U$. Hence the attainable sign space is isomorphic to
$$
                  (U\cap 2V)/2U\ \simeq\ C[2].
$$
For the second isomorphism take $v+U$ killed by two to $2v+2U$. It is well-defined, injective because the ambient lattice is torsion-free, and surjective by definition.

The map $\chi$ kills $P_S$ because every eligible norm is a square modulo $N$ and the orientation correction is a rational square. Therefore $\chi(V)$ is an image of $C/2C$. On a finite abelian group the kernel and cokernel of doubling have equal cardinalities. Both are vector spaces over $\mathbb F_2$, so $\dim C/2C=\dim C[2]$. This proves the lower bound. The upper bound is the dimension of the sign space modulo its constant vector. As in note 223, the sign space forces at least $\rho+1$ blocks. If $\dim\chi(V)=k-1$, all whole prime powers are separated.

This establishes a link between the **characters of prospective norm products** and the **signs eventually obtained from actual products**. The argument does not assume the patterns coincide individually. It compares dimensions through a finite quotient. Two examples below have strict inequality.

## 3. Computing and checking the dimensions

For the exact kernel procedure, maintain the rationally independent columns of note 225. Every binary dependency whose sign vanishes can be halved. Use independent such dependencies with distinct highest pivot positions and replace their pivot columns simultaneously. Each former pivot is twice its replacement minus earlier columns, so the enlarged group contains the former one by triangular substitution. Rational independence is preserved because the change of generators is invertible over the rationals. Thus a stage with no zero-sign vector other than zero certifies termination. The polynomial-bit alternative uses Hermite forms and digit reconstruction as in note 223.

To compute the bound independently, start with the same signed integer columns. Find the binary kernel of their parities, ignoring signs at $N$. Divide the actual integer column sums for a binary basis by two and replace their highest pivots as above. Every replacement is integral and decreases the lattice index by two. If no dependency remains, an integral half of any lattice vector is already in the lattice, so the procedure gives $V$. Only after the search evaluate its character rank on the generating primes.

[The 286 controls](saturation-multiple.csv) use distinct products of three through five primes, congruent to three modulo four. The initial lists and stopping rules are in [the replay record](REPLAY.md). The bound held on all 286. On 165 it equaled $k-1$. In 284 cases it equaled the observed final sign rank. For $34615$ the lower and actual ranks were one and two. For $1758055$ they were two and three.

Five instances gained a sign dimension. Three gained complete partitions, raising the total from 180 to 183 and supplying 5,673 mass values. In the remaining instances the procedure returns only the blocks it has separated. For $208335$ the initial blocks $5,17,43,57$ became $3,5,17,19,43$. The other two new completions were $968919$ and $3597251$. All final ranks, blocks and pass counts agreed with separate Hermite-form reconstruction from the original rows.

The proof gives a sufficient rank criterion. The search can compute $\rho$ without knowing the prime factors. The lower bound $\dim\chi(V)$ is useful for reasoning and for independent audits. We have no general procedure forcing the rational span to carry enough independent characters within a polynomial row budget.
