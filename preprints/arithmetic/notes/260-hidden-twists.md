# How much information survives in a relation chosen from visible squares?

Research derivation and exact finite counts • 15 December 2026

The full sign space can be generated with high probability by [note 259](259-paired-axes.md). Now hide the choice of a square root of each class while looking for exponent relations. One rank determines the **entire conditional probability of separating the prime powers**, including walks through dependent powers. The rank can be measured without the factors. The probability law assumes a precise source of randomness.

Class group factoring by relations among squares has a long history, including [Schnorr and Lenstra](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1984c/artc.pdf) and [Lenstra and Pomerance](https://hdl.handle.net/1887/2148). The specific point developed here is the role of the parity of each starting exponent on a whole relation space, including dependencies on which all such parities cancel.

## Hiding the halves

Fix one field of [note 259](259-paired-axes.md) where the generated subgroup $H$ contains $G[2]$. Let $t=\omega(N)$, so the target relative signs form $B=\mathbb F_2^t/\langle\mathbf1\rangle$. The map from $G[2]$ to $B$ sends an exact-divisor class to its set of negative signs on the maximal prime powers of $N$, up to complement. By [note 252](252-powered-saturation.md) it is a homomorphism. It is onto since every subset of prime powers gives an exact divisor. Its kernel has size one if $k=1$, two otherwise.

Draw $d$ independent uniform $X_j\in H$ and reveal only $Y_j=X_j^2$. Conditional on the visible tuple, each half is independently uniform on a coset of $G[2]$. The relation finder can choose its queries adaptively based on $N$, the public generators, the $Y_j$ and its own independent coins. It cannot use the secret exponents that produced $X_j$, the halves, or any previously revealed signs for this conditional law.

For each column $i$ let its class be
$$
       A_i=\prod_{j=1}^d Y_j^{e_{ji}} .
$$
Choose a primitive form value $q_i>0$ coprime to $N$ in that class. A nonunit can instead be handled by its gcd. Let $V$ denote the binary valuation matrix of $q_i$, $K=\ker V$, and $E=(e_{ji}\bmod2)$. Record
$$
      r=\dim E K=\operatorname{rank}\binom{V}{E}-\operatorname{rank}V,\qquad
      K_0=K\cap\ker E .
$$
Only the binary kernel is needed, so the gcd procedure of [note 214](214-square-kernel.md) suffices. Multiple evaluations of one form have identical exponent columns.

## Conditional law

After choosing the list, use the original halves $\prod_j X_j^{e_{ji}}$ for the transported roots of [note 237](237-failed-roots.md). For each $v\in K$, let $\sigma(v)\in B$ denote its relative sign as in [note 238](238-restricted-signs.md). Substituting a different half $X_j T_j$ changes this sign by precisely
$$
                       \sum_j(Ev)_j\,\tau(T_j).
$$
Here $\tau$ is the exact-divisor sign map. To see this, write the product of equivalent ideals for $v$ as a rational factor times a square. The class of the product of the chosen halves divided by that square root is an involution. Changing the halves multiplies it by the indicated $T_j$ powers. The local calculation in note 252 identifies its divisor with the sign. This argument does not need the auxiliary projection or a prescribed Jacobi symbol on $k$.

Consequently $\sigma$ on $K_0$ is fixed by the visible data, independent of which halves were used. On any $r$ representatives in $K$ mapping to a basis of $EK$ the signs are conditionally independent uniform members of $B$. Indeed a binary matrix of row rank $r$ maps independent uniform vectors onto the full product $B^r$, and a fixed translation preserves uniformity.

Three versions are useful.

1. Testing just those $r$ representatives gives a proper split with probability $1-2^{-r(t-1)}$.
2. Testing the whole kernel gives this same probability if $K_0$ has no split. Otherwise a split is certain. A projected rank of zero can therefore coexist with a successful full test.
3. Let $\mathcal P$ be the partition of the $t$ hidden prime powers by all signs on $K_0$. The probability of separating all prime powers by the entire kernel is
$$
             \prod_{C\in\mathcal P}\frac{(2^r)_{|C|}}{2^{r|C|}},
$$
where $(a)_j$ is a falling factorial, zero for $j>a$. To prove this, append a random global flip to each uniform relative sign. Each prime power now receives an independent uniform $r$-bit word. Distinct words are required inside each existing block. Global flips have no effect on equality. In particular the failure probability is at most $\binom t2 2^{-r}$ even if $K_0$ is ignored.

A rank of $\lceil2\log_2 b\rceil+s$ therefore suffices for all prime powers with failure probability below $2^{-s}$ under this sampling law. The rank is a property of the visible list. Finding such a list within a polynomial budget remains open.

## Sampling without the group order

Let the public list have $m$ generators. In each product choose independent exponents uniform in $[0,2^L)$. The distribution modulo any generator order differs in total variation from uniform by at most $4M/2^L$, using the group size bound of [note 229](229-reduced-powers.md). Uniform exponents modulo their true orders would give a uniform element of $H$ by the equal sizes of homomorphism fibers. The joint error for $d$ products is at most $4dmM/2^L$ by coupling. Choosing $L$ above $\log_2(4dmM)+s$ makes this below $2^{-s}$.

For this implementation the error bound applies to the probability of a **joint event**, including any visible-data selection or stopping rule. It does not guarantee the same pointwise conditional bound on a rare observed tuple. A safe statement is that the probability of reaching rank at least $R$ yet failing to separate all factors is at most $\binom t2 2^{-R}+4dmM/2^L$ in a good field. The generator failure probability is additional.

## Exact finite check

[All twists](hidden-twists.csv) were enumerated at two starts for each of the 1,648 fields of [note 259](259-paired-axes.md). Each list used two evaluations on each of six powers or products, subject to unit checks determined by the visible forms. Projected rank was zero on 18 lists, one on 488 and two on 1,142. On 909 lists $K_0$ alone forced a split. Across 23,872 choices of the two hidden involutions the exact counts were 3,196 nonsplits and 19,565 complete separations. The other 1,111 splits left at least two prime powers together. Both probability formulas matched within every list. These counts are over complete fibers, independent of how often a randomized solver visits a particular visible tuple.
