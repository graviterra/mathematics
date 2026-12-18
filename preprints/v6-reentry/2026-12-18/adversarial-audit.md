# Adversarial checks on the six-spin ground diagram

This audit distinguishes the Hamiltonian transcription, symbolic checks and the Lean statements. All energies use the spin convention $\mathbf S_i=\boldsymbol\sigma_i/2$. The explicit calculations below can be repeated without the encoded basis columns.

## Source comparison

The primary comparison is to [Torrico and Plascak, arXiv:2011.12266v1](https://arxiv.org/abs/2011.12266v1). [Physical Review E 102, 062116](https://doi.org/10.1103/PhysRevE.102.062116) is the associated journal article. The accessible [journal-formatted text](https://www.researchgate.net/publication/347462386_Ground_state_and_thermodynamic_properties_of_spin-12_isosceles_Heisenberg_triangles_for_V6_-like_magnetic_molecules) also shows the same Eq. (20), Table I entry and rounded field discussed here. The audit uses the versioned preprint for page and equation references.

1. [Eq. (1)](https://arxiv.org/pdf/2011.12266v1#page=2) has two identical triangles, four equal leg exchanges $x$, two base exchanges $y$ and six intertriangle exchanges $z$, one for each pair of unequal site labels across triangles. No site couples to its own label on the other triangle. Counting each edge once gives the fully polarized energy $x+y/2+3z/2-3B$, in agreement with [Eq. (2)](https://arxiv.org/pdf/2011.12266v1#page=3). Direct use of unscaled Pauli matrices gives different exchange and field coefficients.
2. The zero-field intercept $p$ of [Eq. (20)](https://arxiv.org/pdf/2011.12266v1#page=4) is $(y-x)/2-z-\sqrt{9x^2-10xz+5z^2}/2$. Equating $p-B$ with $(y-x)/2-2B$ from Eq. (6) gives $z+\sqrt{9x^2-10xz+5z^2}/2$. This is exactly the entry for FI2₂ and FI1₄ in [Table I](https://arxiv.org/pdf/2011.12266v1#page=6).
3. At $x=1,y=1/2,z=3/10$ that expression gives $1.5698425099\ldots$, consistent with the rounded 1.57 in the [discussion of Fig. 2(b)](https://arxiv.org/pdf/2011.12266v1#page=5). The discussion calls the intervening state spin 1 but cites a line of slope $-2$. We compare the displayed energies directly. No inference about the authors' software follows.
4. The four slices in [Fig. 4](https://arxiv.org/pdf/2011.12266v1#page=7) use $y/x=0.5,0.8,1,1.5$. None lies strictly between $1/2$ and $(5\sqrt{85}-23)/38$. This sampling observation by itself does not establish novelty.

## Independent construction without the proof tables

Number the sites $1A,2A,3A,1B,2B,3B$ in order. In the sector of magnetic projection $m=0,1,2,3$, index rows by the subsets of $3-m$ down spins. For an exchange $J$ on $i,j$, add $J$ to the diagonal of $4H_m$ when the bits agree. When they disagree, add $-J$ to the diagonal and $2J$ in the column with both bits flipped. Here $H_m$ is at zero field. The matrix sizes are 20, 15, 6 and 1.

Set $C_m(E)=4^{-\dim H_m}\det(4EI-4H_m)$ and $C_4=1$. In the isotropic problem each spin-$S$ multiplet contributes once to each projection from $-S$ to $S$. Therefore the ratios $f_S=C_S/C_{S+1}$ count one copy per spin multiplet. Exact division gave zero remainder in each case, with degrees $5,9,5,1$. The singlet ratio contains the cubic $P(A-E)$, and the triplet ratio contains the quartic $Q(A-E)$ of the research note, with zero remainders. This construction uses neither the packed integer columns nor the total-spin projection algorithm of the main Python replay.

For any candidate energy $F$ at $B\ge0$, expand the **four** polynomials
$$
g_S(u)=(-1)^{\deg f_S}f_S(F+BS-u).
$$
Nonnegative coefficients and a positive leading coefficient exclude a lower energy, since $g_S(u)>0$ for every $u>0$. The lowest nonzero power of $u$ counts multiplets attaining $F$ in their energetically preferred projection. At zero field multiply these orders by $2S+1$ for the physical dimension. At positive field the lowest projection energy occurs only at $m=S$.

All the following cases passed the coefficient test exactly, using the indicated quadratic extensions where needed. Write $A=-x-y/2-3z/2$, $z_*=(2\sqrt{85}-13)/19$ and $y_*=(1+5z_*)/4$ in units $x=1$.

| $(x,y,z)$ | $B$ | $F$ | Orders $S=0,1,2,3$ | Dimension |
|---|---|---|---|---|
| $(1,y_*,z_*)$ | 0 | $A$ | 2,1,0,0 | 5 |
| $(43,24,7)$ | 0 | $-149/2$ | 1,1,0,0 | 4 |
| $(1,0,1)$ | 0 | $A$ | 2,1,0,0 | 5 |
| $(1,(1+\sqrt{13})/2,1)$ | 0 | $A$ | 2,1,0,0 | 5 |
| $(1,3,1)$ | 0 | $-2-\sqrt{7}$ | 1,1,0,0 | 4 |
| $(1,1,1)$ | 0 | $-3$ | 1,0,0,0 | 1 |
| $(1,1,0)$ | 0 | $-3/2$ | 4,4,0,0 | 16 |
| $(1,1,3)$ | 6 | $-12$ | 0,0,3,1 | 4 |
| $(1,1/2,3/10)$ | $31/20$ | $-67/20$ | 0,0,1,0 | 1 |
| $(1,1/2,3/10)$ | $39/20$ | $-83/20$ | 0,0,1,1 | 2 |

These checks show why qualifications matter. The peak is unique on the zero-field crossing curve **within** $0<z<x$ at fixed $x$. On the excluded plane $z=x>0$ two further fivefold cases occur. In fact

$$
P(s)=(s+y)(s^2+4xs+3x^2+xy-y^2),\qquad
Q(s)=(s+2x+y)P(s).
$$

At $y=0$ or $y=x(1+\sqrt{13})/2$, $P$ and $Q$ both have simple zeros at $s=0$ and no positive zero. The scalar singlet at $A$ supplies the second singlet. At larger $y$, the common lowest energy moves below $A$, leaving the two spin sectors tied with four independent states. This case also illustrates why the set of winning spins cannot determine degeneracy.

At the Fig. 2(b) couplings, all four $g_S$ are strictly positive at and below $F=p=-(11+\sqrt{645})/20$ for $B=0$. For the lowest triplet we checked positive coefficients at $F=-1.790781781156$ and a negative constant term at $F=-1.790781781155$. The intermediate value theorem and the first sign test isolate the lowest root between these endpoints. The same test places the lowest singlet strictly between $-1.786385555861$ and $-1.786385555860$. The field $31/20$ thus separates the two predicted orderings without depending on a rounded crossing.

## Why the lower endpoint is delicate

The following symbolic perturbation calculation is independent of the Lean proof of the return window. Fix $x>0$ and $0\le y<x$ while $z\to0$. The decoupled lowest energy in each of the spin-0 and spin-1 sectors is $E_*=-2x+y/2$. The isolated triangle has doublet energies $-x+y/4,-3y/4$ and quartet energy $x/2+y/4$. Thus the product of the two lowest doublets supplies one singlet and one triplet, isolated from all other multiplets. This isolation fails at $x=y$.

Use the cubic and quartic above with $s=A-E$, taking their full $z$ dependence from the research note. At $(E,z)=(E_*,0)$ the derivatives in $E$ are $-6x(x-y)$ and $-9x^2(x-y)$ respectively. Both are nonzero. The real analytic implicit function theorem gives the corresponding simple root branches locally. Continuity and the finite spectral gap at zero preserve the lowest root in each spin sector for sufficiently small $z$.

To check the expansion directly set $s=x-y-3z/2-cz^2-kz^3$. In both residuals the constant and linear terms vanish. The coefficients of $z^2$ and $z^3$ are

| Polynomial | Quadratic coefficient | Cubic coefficient |
|---|---|---|
| $P$ | $-[24cx(x-y)+7x-4y]/4$ | $[40c(x-y)-48kx(x-y)+9]/8$ |
| $Q$ | $-x[72cx(x-y)+29x-28y]/8$ | $[152cx(x-y)-144kx^2(x-y)+39x-32y]/16$ |

Solving these two triangular systems gives $e_S=E_*+c_S z^2+k_S z^3+O(z^4)$, where

$$
\begin{aligned}
c_0 &= -\frac{7x-4y}{24x(x-y)}, &
k_0 &= -\frac{2x-5y}{36x^2(x-y)},\\
c_1 &= -\frac{29x-28y}{72x(x-y)}, &
k_1 &= -\frac{50x-61y}{324x^2(x-y)}.
\end{aligned}
$$

Consequently
$$
e_1-e_0=
\frac{2y-x}{9x(x-y)}z^2-
\frac{4(2x-y)}{81x^2(x-y)}z^3+O(z^4).
$$

The common linear shift vanishes. At the lower endpoint $y=x/2$ even the quadratic difference vanishes. The leading term is then $-4z^3/(27x^2)$, selecting the triplet for sufficiently small positive $z$. A fixed numerical tolerance can easily turn this splitting into an apparent tie. The local expansion alone cannot establish the second crossing or the global window. The analytic continuation argument and the finite coefficient checks are separate from the formal global result.
