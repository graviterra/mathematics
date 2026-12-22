# Simultaneous shears in the dyadic rank completion

**Graviterra · Gaussian flags and reconstruction · Written proof**

Let $\mathcal M_{\mathbb Q}$ be the metric completion of the union of $M_{2^k}(\mathbb Q)$ under repeated diagonal inclusion, with $d(A,B)$ the ordinary matrix rank of $A-B$ divided by the matrix size.

**Theorem.** Given any countable matrix of positive integers $(q_{\ell h})_{\ell,h\ge1}$, there are units $L_\ell,U_h$ in $\mathcal M_{\mathbb Q}$ satisfying
$$
 [L_\ell,L_k]=[U_g,U_h]=0,\qquad
            L_\ell U_h L_\ell^{-1}=U_h^{q_{\ell h}}.
$$
Here brackets denote additive commutators. All the units are limits of explicitly nested approximations by permutation matrices. Every nonzero rational polynomial in the $U_h$ is a unit. More generally every finite sum
$$
             \sum_{a} p_a(U) L^a,\qquad a\in\mathbb Z^{(\mathbb N)},
             \qquad p_a\in\mathbb Q[t_1,t_2,\ldots]                 \tag{1}
$$
with at least one nonzero coefficient is a unit. These operators generate the corresponding skew field of fractions described below.

One can take a first row of threes and each subsequent row all ones except a three in a separate column. This gives one common conjugator and a private conjugator for every variable. For just one pair, $q_{11}=3$ gives the [one-variable skew field](DIFFERENCE.md). Countably many algebraically independent commuting variables is sharp inside this particular ring. Every division subring is discrete in the rank metric since its distinct members differ by a unit, and the countable union of rational matrix algebras is dense.

General embeddings of amenable group algebras into completions of ultramatricial algebras appear in [Elek, *Connes embeddings and von Neumann regular closures of group algebras*](https://arxiv.org/abs/1006.5378). The explicit construction here works directly in the specified dyadic system and proves invertibility for these expressions by finite rank estimates.

## 1. One pair with cubing

Write $[m]=\{0,\ldots,m-1\}$. For $n=1,2,4,\ldots$ and $m=2^{4n}$ take the permutation matrices of
$$
 U_n(i,j)=(i,j+3^{n-1-i}\bmod m),\qquad
 L_n(i,j)=(i+1\bmod n,j)
$$
on $[n]\times[m]$. The conjugacy equation holds except possibly on $i=0$, a fraction $1/n$. Two permutations agreeing on all but a fraction $\epsilon$ of a basis have rank distance at most $\epsilon$.

To make the permutations converge, identify the next grid $[2n]\times[m^2]$ with repeated copies of the old one. On levels $n,\dots,2n-1$ the increments coincide with the old increments, so use consecutive intervals of length $m$ in the second coordinate. On levels $0,\ldots,n-1$ the increments are multiplied by $3^n$. In each residue class modulo $3^n$ group consecutive members in blocks of size $m$ in increasing order. Fewer than $m3^n$ positions are left over. Group these arbitrarily into blocks of length $m$, possible by divisibility of $m^2$. Use the same partition on all levels within each half and label each block by $[m]$ in its chosen order. Each tile of $n$ levels and one such block is a copy of the old grid, with its previously chosen labeling.

The level shift disagrees with the repeated old one on at most a fraction $1/n$. For the other permutation, on each regular tile only the last $3^{n-1-i}$ positions of a block at local level $i$ can disagree. Including leftovers, its rank discrepancy is at most $2\cdot3^n/m$. These errors are summable along the dyadic sequence. The limits are units since taking inverses of permutations preserves rank distance. The conjugacy error goes to zero.

On each level $U_n$ is an $m$-cycle because its increment is odd. For a nonzero polynomial $p$ of degree $d<m$ the rank of $p(U_n)$ on a cycle is at least $m-d$. Indeed on the first $m-d$ consecutive basis vectors in cyclic order this is ordinary multiplication of polynomials with no wrap. Thus the limiting rank is one.

Every rank-one element in this normalization is invertible. For finite approximating matrices of ranks tending to one, keep each map unchanged on a chosen complement of its kernel and send the kernel isomorphically to a complement of its image. This changes rank distance by the nullity fraction and gives invertible approximations. Inverses preserve rank distance on invertibles by $A^{-1}-B^{-1}=A^{-1}(B-A)B^{-1}$. Multiplication is jointly continuous by subadditivity of rank and rank contraction under multiplication. Passing to the limit proves the assertion.

## 2. Countably many variables and conjugators

For dyadic $n$ put
$$
       D_n=\Big(\max(2,\max_{1\le \ell,h\le n} q_{\ell h})\Big)^{n^2}.
$$
Choose a dyadic size $m_n$ recursively, with $m_1\ge2D_1$ and
$$
                  m_{2n}\ge 2^{2n} D_{2n}m_n .
$$
Define a grid $[n]^n\times[m_n]^n$, writing its coordinates $(i,j)$ with entries indexed from 1. On this grid $L_{\ell,n}$ increments $i_\ell$ cyclically, and $U_{h,n}$ increments $j_h$ cyclically by
$$
                       s_{h,n}(i)=\prod_{\ell=1}^n
                              q_{\ell h}^{n-1-i_\ell}\le D_n .
$$
Use these approximations for each fixed index once $n$ reaches it. The required commutations hold exactly, and the conjugacies hold off $i_\ell=0$.

Pass to $2n$. Fix the extra level coordinates $i'_{n+1},\ldots,i'_{2n}$, the extra horizontal coordinates $j'_{n+1},\ldots,j'_{2n}$, and a half for each of the first $n$ level coordinates, so $i'_\ell=i_\ell+n b_\ell$ with $b_\ell\in\{0,1\}$. The new increment on the $h$th old horizontal coordinate is the old increment multiplied by
$$
              c_h=\prod_{\ell\le n} q_{\ell h}^{n(1-b_\ell)}
                    \prod_{n<\ell\le2n} q_{\ell h}^{2n-1-i'_\ell}
                      \le D_{2n},
$$
constant throughout this choice of level box. For each $h\le n$ independently partition its new horizontal coordinate into ordered blocks of length $m_n$ with stride $c_h$, using residual blocks as in Section 1. Products of blocks give copies of the old grid. The resulting labeling of the new grid repeats the old labeling on each copy. Its size and the repetition factor are powers of two, so this is exactly a diagonal inclusion in the chosen matrix system.

For a fixed old shift $L_\ell$ the disagreement fraction is at most $1/n$. For a fixed old horizontal increment $U_h$ the disagreement fraction is at most
$$
             \frac{D_n}{m_n}+\frac{m_n D_{2n}}{m_{2n}}
                          \le 2^{-n}+2^{-2n}.
$$
Only leftovers in that one horizontal coordinate need to be charged. Both series converge. This gives all the required units and relations in the completion.

## 3. Invertibility with mixed shifts

Fix a level $i$. On each horizontal coordinate $h$ the cycles have length
$$
          b_h=m_n/\gcd(m_n,s_{h,n}(i))\ge m_n/D_n .
$$
On each product of cycles, a fixed nonzero polynomial $p$ in the first $r$ variables of respective degrees $d_1,\ldots,d_r$ has rank fraction at least
$$
               \prod_{h=1}^r (1-d_h/b_h)
                      \ge 1-\Big(\sum_{h=1}^r d_h\Big)D_n/m_n
$$
for $n$ sufficiently large. This again follows by using ordinary polynomial multiplication on the part of the box with no wrap. The bound is uniform in the level and tends to one.

For (1) use the first $r$ shifts, enlarging $r$ as needed, with every exponent of absolute value at most $d$. Retain input levels satisfying $d\le i_\ell<n-d$ for $1\le\ell\le r$. Choose the lexicographically largest active exponent index $a_*$, meaning the largest $a$ with $p_a\ne0$, including $a=0$ if appropriate. Retain output levels $i+a_*$ for precisely those input levels. In lexicographic order the resulting block matrix is triangular. The diagonal on input level $i$ is $p_{a_*}(U)$ on level $i+a_*$. There is no wrap in any exponent used. Its rank is at least the sum of the diagonal block ranks, as can also be seen by restricting each input to a subspace on which its diagonal block is injective. The retained fraction of levels is $(1-2d/n)^r$. The two bounds give limiting rank one, proving invertibility.

## 4. The division ring

Let $K=\mathbb Q(U_1,U_2,\ldots)$, a rational function field by Section 3. Set
$$
           K_\infty=\bigcup_{b\in\mathbb N^{(\mathbb N)}}
                                L^{-b} K L^b .
$$
The union is directed under coordinatewise maximum because $L^b K L^{-b}\subseteq K$ for $b\ge0$. Conjugation by each shift induces an automorphism of the union, sending $U_h$ to $U_h^{q_{\ell h}}$ for shift $\ell$. Consider the skew Laurent algebra of finite sums $\sum_a c_a L^a$ with $c_a\in K_\infty$ and multiplication by these commuting automorphisms. Every nonzero formal sum maps to a unit. Indeed conjugate first by a single $L^b$ to put all coefficients in $K$, then multiply on the left by a common polynomial denominator and apply Section 3. In particular the algebra embeds, including in cases where the automorphism action has a kernel.

Any two nonzero sums $P,Q$ have a common nonzero right multiple. Take a finite number $r\ge1$ of shift coordinates containing both supports in $[-d,d]^r$. Let $V_m$ be the right $K_\infty$-space of sums supported in $[-m,m]^r$. The spaces $P V_m,Q V_m$ inside $V_{m+d}$ each have dimension $(2m+1)^r$, and twice this exceeds $(2m+2d+1)^r$ for sufficiently large $m$. Their intersection is nonzero. Common right multiples permit the usual addition and multiplication of right fractions, and inversion exchanges nonzero numerator and denominator. Thus the embedded division ring is exactly the right fractions of this algebra.

The construction takes place in the abstract dyadic completion. A unital copy inside any ring of operators transports the displayed units, their identities, and their inverses. When an application needs ranks of tests involving additional distinguished subspaces together with these graphs, it must separately supply a ranked extension interpreting those tests.
