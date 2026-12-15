# How a binary derivative selects a whole layer of primes

Research derivation and finite checks • 15 December 2026

[Note 274](274-original-parity.md) used random Jacobi signs to recognize a prime in different fields. One can dispense with the signs, randomness and cross-field matching. The trick is to increase the dyadic precision **only when all the remaining primes agree**. In each step use a cyclic coordinate with polynomially many states even if it starts far into the binary expansion.

[Note 277](277-residue-layers.md) proves the resulting deterministic reduction for ordinary divisors. [Note 278](278-affine-cycle.md) gets the squarefree variant from a full cycle of ordinary gcd tests. The gcd tests themselves remain numerous. [Note 279](279-dyadic-prefixes.md) specifies the much shorter description of the missing sums.

## 1. A coordinate that is valid until the first disagreement

Work with odd $N>1$. For an odd positive integer $d$ set $a(d)=d$ if $d=1\bmod4$ and $a(d)=-d$ otherwise. This choice is multiplicative. Define
$$
       J(p)=\nu_2(a(p)-1)-2,\qquad E=2^{j+2}.
$$
At the start of stage $j$ require $J(p)\ge j$ for every $p\mid N$. Stage zero is always valid. Equivalently $a(d)=1\bmod E$ for every divisor $d$. For a power of two $W\ge4$ put
$$
       (1+E)^{h(d)}=a(d)\pmod{EW},\qquad h(d)\in\mathbb Z/W .
$$
Squaring $1+2^c u$ with $u$ odd and $c\ge2$ raises the valuation of its difference from 1 by exactly one. Thus $1+E$ has order $W$, generating the $W$ possibilities. The coordinate is additive on multiplication and can be found one bit at a time by comparing the two lifts. It is odd on a prime precisely when $J(p)=j$. If all the primes have even coordinates we can start one bit later. For any prime divisor $p$, $2^{J(p)+2}\le p+1\le N+1$, so some stage succeeds within the bit length.

There is no assumption that $J(p)$ is known. Computing $J$ at $N$ alone can give the wrong level. For example $N=257\cdot769=197633$ has $J(257)=J(769)=6$ but $\nu_2(N-1)-2=8$. The odd coordinates cancel on multiplication.

## 2. Taking the derivative before discarding the coordinate

Let $q=r\ell+1$ be prime, $\ell$ an odd prime, $q\nmid N$. Choose a primitive root $g$ and write $v(d)=\log_g(d)\bmod\ell$. This is a table lookup at the small prime $q$. It ignores sign since $r$ is even. Work over
$$
 A=\mathbb F_2[T]/\Phi_\ell(T),\qquad R=A[V]/(V^W-1).
$$
Consider the parity array
$$
 D=\sum_{d\mid N}T^{v(d)}V^{h(d)}
    =\prod_{p^e\parallel N} (1+x_p+\cdots+x_p^e),\qquad
 x_p=T^{v(p)}V^{h(p)} .
$$
For the version with $d\mid\operatorname{rad}N$ set every local exponent to 1. The reduction to $A$ simply adds the all-ones relation in the first coordinate. The input to the next step can already be reduced.

Discard the field if $D(T,1)$ is a nonunit. Otherwise $D$ is invertible since $(V+1)^W=0$. Compute
$$
       L=\frac{V\partial_V D}{D}.
$$
The derivative descends through the relation since $W=0$ in characteristic two. By the product rule this sum contains **only the factors with odd $h(p)$**. Write $s=e+1$, $H(x)=x/(1+x)$. If $v(p)\ne0$, then $1+x_p$ is a unit and the accepted field also has $1+x_p^s$ a unit. The local contribution for a selected prime is
$$
         H(x_p)+[e\text{ even}] H(x_p^{s}) .
$$
This follows by differentiating $(1+x_p^s)/(1+x_p)$. When $v(p)=0$ the unit test discards odd $e$. For even $e$ the local ratio of the odd powers to all powers is unchanged by $V\mapsto V^{-1}$, by reversing the exponents. It therefore contributes zero to every paired coefficient $[V^i]L+[V^{-i}]L$. This exceptional case matters because the separate fractions would have poles there.

Consequently define the integer list
$$
 {\cal Y}_j=\bigcup_{p^e\parallel N,\ J(p)=j}
       \big(\{p\}\cup\{p^{e+1}: e\text{ even}\}\big).
$$
For squarefree-divisor data retain just the primes. These are sets, by unique factorization. All the exhibited terms have odd dyadic coordinate. The paired coefficients determine the parity of the multiplicity of every **nonzero** $v(y)$ up to sign for $y\in{\cal Y}_j$. Here is the proof of that last inversion.

## 3. A precision bound and a smaller certified width

Let $h_0=(\ell-1)/2$, $s_0=2^{\nu_2(h_0)}$, $n_0$ the least power of two at least $\ell$. The width $W=4s_0n_0$ suffices. In fact a much shorter width can be tested publicly.

For an odd index $i$ put $k=[ih(y)^{-1}]_W$ using residues from zero. Expand $1/(1+x)$ by multiplying its first $W$ geometric terms by $1/(1+x^W)$. The constant in $H=1+1/(1+x)$ has no effect. The paired coefficients are sums of
$$
       J_W(k;T^v)=\frac{T^{vk}+T^{v(W-k)}}{1+T^{vW}},\quad v=v(y).
$$
The kernel ignores the sign of $k$ and the sign of $v$ separately. This is the second inversion of [note 64](64-small-grid-inversion.md), now with two coordinates obtained from different moduli. Use the basis $T^u+T^{-u}$ for $u=1,\ldots,h_0$ of the inversion-fixed space. Indeed $T,\ldots,T^{\ell-1}$ are a basis of $A$. Dilation by $v$ permutes the paired basis by multiplication on $G=(\mathbb Z/\ell)^\times/\{\pm1\}$. The other coordinate is the cyclic group of odd residues up to sign modulo $W$, of order $W/4$ with generator 5. Thus the linear map is a group convolution.

Here are details of the precision argument. Write $\delta$ for 1 plus the first generator, so $\delta^{W/4}=0$. Folding $J_W$ to half width by adding terms $k$ and $k+W/2$ gives $J_{W/2}$. At width $4n_0$, for $u=2n_0$ the rows are
$$
       (T^u+T^{-u})^{-1}(T^{k-u}+T^{u-k}).
$$
The odd $0<k<2n_0$ cover all residues modulo $\ell$. The rows therefore span the paired space, as the common multiplier is an invariant unit. In each character of the odd part of $G$, set its two-primary part to 1. The specialized kernel has $\delta$-order at most $n_0-1$ by this span. Raising to $s_0$ kills the two-primary group elements and gives the $s_0$-th power of the specialization. Any vector killed by the original convolution must thus be divisible by $\delta^{W/4-s_0(n_0-1)}$, as is seen after splitting the odd part over the algebraic closure. At the sufficient width this gives at least one coefficient. Reducing modulo $\delta$ sums over the dyadic labels. This proves the assertion without any assumption about 2 generating the group of units modulo $\ell$.

In practice construct the binary matrix of paired coefficients with a column for each $(\pm h,\pm v)$ and attach the output vector with a one only at $\pm v$. Eliminate the columns and apply the same XORs to the attached vectors. A dependency with nonzero attached vector disproves recoverability at this width for the unrestricted linear map. If every dependency maps to zero, reducing the observations against the pivots returns exactly the required bits. This tests the requested output even when the whole matrix is singular.

The [width table](layer-widths.csv) checks 42 odd primes through 191. Width four sufficed for 19. The first certified widths were 8, 16, 32, 64, 128 and 512 for 9, 6, 3, 1, 3 and 1 primes respectively. At $\ell=97$ the successful matrix had rank 6,032 in dimension 6,144. The discarded directions do not affect the desired sums. The obstruction column records the output of a dependency at the preceding width. These failures concern this linear inversion alone.

## 4. What the coordinate buys

There is one parity per residue cell and no Jacobi test. It would be incorrect simply to project $D$ to $V=1$ before differentiating. The extra coordinate records which factors move at this level. A proof that an empty reading permits advancing the level requires enough fields to rule out collisions. That proof is in [note 277](277-residue-layers.md).
