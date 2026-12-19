# Every arrangement of minimum total cost

Use the labelled [seven-line problem](Packing.md) with point group $H$. This note classifies the arrangements attaining the least **sum** of the seven errors. A minimizer of the worst error alone need not minimize the sum.

**Theorem.** After fixing the three axes and the diagonal, the minimum-total arrangements are in bijection with ordered internal direct decompositions of $2H$ into seven subgroups, allowing zeros. Up to ambient isomorphism preserving the labels, only the seven group isomorphism types matter.

## A normal form

Use the frame $A,B,C$ as coordinates on $H^3$. Each projection of $G$ onto an axis is an isomorphism by the frame replacing that axis by $G$. Identify the three axes with $G$ by these projections. Thus $G$ is diagonal. By other frame replacements the remaining subgroups have unique parametrizations

$$
 D=(I,I+P,Q),\qquad E=(I,R,I+S),\qquad F=(T,I,I+U).
$$

The entries are endomorphisms of $H$, acting on a common argument in each column. For instance $D$ projects isomorphically to the first coordinate since $D,B,C$ is a frame. We use $B_0,C_0$ for two endomorphisms unrelated to the point names. Project along $D+E$ onto the second axis, giving the row $\lambda=(B_0,I,C_0)$. Both $B_0$ and $C_0$ are automorphisms since the first and third axes also complement $D+E$.

The seven error maps below are indexed by their corresponding lines.

| Index | Line | Map $w_i$ |
|---|---|---|
| 0 | $DEF$ | $\lambda F$ |
| P | $CDG$ | $-P$ |
| Q | $ABD$ | $-C_0Q$ |
| R | $ACE$ | $R$ |
| S | $BEG$ | $C_0S$ |
| T | $BCF$ | $-B_0T$ |
| U | $AFG$ | $-C_0U$ |

Each image is isomorphic to its error group. For example reducing the diagonal modulo $C+D$ leaves the second-coordinate difference $-P$. For $ABD$ the third coordinate is $Q$, and postcomposition by $-C_0$ preserves the image type. The other rows follow by the same coordinate projections.

From $\lambda D=\lambda E=0$ we obtain

$$
 B_0=-I+w_P+w_Q,\qquad
 C_0=I-w_P-w_Q-w_R-w_S.
$$

Substituting into $\lambda F$ yields $\sum_i w_i=2I$ as an identity of endomorphisms. [Lean verifies the additive identity](lean/TetraStereo/Combinatorics/FanoEquality.lean) pointwise.

## Necessity

Let $H_i=\operatorname{im}w_i$. Addition sends $\prod_i H_i$ onto a subgroup containing $2H$. The minimum total is $\log_2|2H|$, so at equality this addition map must be injective with image precisely $2H$. In particular $w_i(h)$ is the unique $i$th component of $2h$.

On $H_i$ the map $w_i$ acts by doubling and every other $w_j$ vanishes. Thus $B_0$ acts by $+I$ on $H_P,H_Q$ and $-I$ on the others. The map $C_0$ acts by $-I$ on $H_P,H_Q,H_R,H_S$ and $+I$ on the others. Inverting the table therefore recovers the entire arrangement by

$$
 (P,Q,R,S,T,U)=(-w_P,w_Q,w_R,-w_S,w_T,-w_U).
$$

## Sufficiency

Given such a direct decomposition define $w_i$ by projecting $2h$ and use the displayed reconstruction. Every frame matrix gives an automorphism of $H^3$. On $(H/2H)^3$ it is the binary frame matrix. On $(2H)^3$ it preserves each $H_i^3$ and acts there by an integral matrix with determinant $\pm1$. Indeed in each summand only one $w_i$ becomes $2I$. [Lean enumerates](lean/TetraStereo/Combinatorics/FanoEquality.lean) the 35 unordered triples in each of the seven patterns. In every pattern the same 28 triples have odd determinant, all of absolute value one. Invertibility on a subgroup and the quotient implies invertibility on the full group.

Define $B_0,C_0$ by the displayed sums. They act by the indicated signs on $2H$ and by signs modulo $2H$, so they are invertible. The images of the six perturbation maps lie in the prescribed summands. The sign actions give $-C_0Q=w_Q$, $C_0S=w_S$, $-B_0T=w_T$, $-C_0U=w_U$. Substitution gives $\lambda D=\lambda E=0$ and $\lambda F=w_0$. Thus all seven errors are realized as prescribed. The argument allows decompositions of $2H$ that have not been lifted to any decomposition of $H$.

## Counting up to labelled isomorphism

An ambient isomorphism preserving the three axes and the diagonal is a common automorphism of $H$ on the three coordinates. It conjugates the normalized columns and carries each $H_i$ to the corresponding summand. Conversely, isomorphisms on corresponding summands combine into an automorphism of $2H$. Every automorphism of $2H$ lifts to one of $H$.

For that last assertion the odd-primary part requires no change. Write the 2-primary part as a sum of order-two factors and a group $K$ whose cyclic factors all have order $2^{n_i}$ with $n_i\ge2$. Keep the order-two factors fixed. On $2K$, lift a matrix of the automorphism to $K$ using integer representatives relative to generators $2e_i$ and $e_i$. The divisibility condition for an entry from factor $j$ to $i$ is the same in both groups, divisibility by $2^{\max(0,n_i-n_j)}$. The lift is invertible modulo $2K$ since multiplication by two identifies $K/2K$ with $2K/4K$. Successively lifting through the powers of two gives surjectivity, hence invertibility on $K$.

Consequently if $m_{p,a}$ counts the factors of order $p^a$ in the primary cyclic decomposition of $2H$, the number of minimum-total arrangements up to label-preserving isomorphism is

$$
 \prod_{p,a}\binom{m_{p,a}+6}{6}.
$$

This counts the choices of seven multiplicities for each type. A cyclic point group of order $2^n$ for $n\ge2$ has exactly seven such minima. Their normalized forms are also unique because the only nonzero summand is all of $2H$.
