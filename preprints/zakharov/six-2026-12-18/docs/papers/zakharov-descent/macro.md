# A restriction on the four-support obstruction from the original heights

[Descent](README.md) · [The binary levels](fibers.md) · [Gluing the levels](cliques.md#replacing-the-levels-around-cycles)

Consider an admissible array with two free coordinates. Suppose there are exactly four maximal active supports, each of deficiency one, intersecting pairwise, with distinct directions, and every site on their union carries at least three labels. **No independence of the shared sites is assumed.**

If the four directions have rational cross-ratio, the usual change of basis works. Otherwise use the [two paths](fibers.md#the-four-cycle-condition), calling $13,14,23$ the edges of color zero and $12,24,34$ those of color one. Flip the primary binary readings individually so that the color of a shared site is the level doubled there on both supports. All shared sites are triples and no three supports meet. Write $\ell_i$ for the resulting signed height functionals and $\Delta_{ij}=\det(\ell_i,\ell_j)$.

**Theorem.** Consider these four signed equalities,
$$
\begin{array}{ll}
  (I)\quad \Delta_{24}=-\Delta_{34},&
  (II)\quad\Delta_{13}=-\Delta_{23},\\
  (III)\quad\Delta_{12}=\Delta_{24},&
  (IV)\quad\Delta_{13}=-\Delta_{14}.
\end{array}
$$

* If zero, one, or all four hold, the configuration has a rational hollow replacement with the same projection and populations.
* If exactly two hold, at least one of the two layers has a rational hollow replacement over the projection with just one free coordinate. In particular, a counterexample to stabilization requires the layer specified below, including all labels outside the four supports, to have **strictly less than half** the total population.

The equalities refer to the binary readings after their levels have been oriented. The distinction between equal and opposite determinants matters.

## Normalization and a circulation

Choose vertical coordinates with $\Delta_{13}=1$ and write $t=\Delta_{24}$. Then $t$ is irrational, and for nonzero rational parameters $A,B,D,E$ the remaining determinants are
$$
\Delta_{14}=B,\qquad \Delta_{23}=1/A,\qquad
\Delta_{12}=Dt,\qquad \Delta_{34}=t/E.
$$
The four tests in order are $E=-1,A=-1,D=1,B=-1$. Put $u=1/t$. Plücker's identity gives
$$
u^2=(A/B)u-AD/(BE).
$$
Use the following rows and columns, with $v_i=(-\ell_{i,2},\ell_{i,1})^t$ and $\ell_i w_i=1$.
$$
\begin{array}{c|c|c}
i&\ell_i&w_i^t\\ \hline
1&(1,0)&(1,0)\\
2&(0,Dt)&(0,u/D)\\
3&(-u/(AD),1)&(0,1)\\
4&(-1/D,B)&(0,1/B)
\end{array}
$$
Indeed the first two rows have the correct determinant so can be put in this form by a determinant-one change. The other two are determined by the required determinants against the first two. Let $m_i$ be the row with $m_iw_i=0$, $m_iv_i=1$. Thus $\det(\ell_i,m_i)=1$.

Use $b$ for a projected column including its constant entry $1$. A **flow** assigns rational numbers $\lambda_{ij,b}=-\lambda_{ji,b}$ to shared sites, satisfying
$$
\sum_j\sum_{b\text{ on }ij}\lambda_{ij,b} b=0\qquad\text{at each }i. \tag{1}
$$
The edge sums $W_{ij}=\sum_b\lambda_{ij,b}$ are a circulation by the constant entry. Write it uniquely as
$$
x(123)+y(124)+z(134)
$$
using oriented triangle cycles. In particular
$$
(W_{12},W_{13},W_{14},W_{23},W_{24},W_{34})
=(x+y,-x+z,-y-z,x,y,z).
$$

The key implication of the **existing algebraic heights** will be
$$
(E+1)x=(A+1)(x+y)=(D-1)(y+z)=(B+1)z=0. \tag{2}
$$
It holds for every flow. Thus unless at least two tests hold, **every edge sum is zero** even when the flows themselves are nonzero.

## Two means determine each other

The primary reading at support $i$ is $\ell_i Y+f_i(b)$ for free height column $Y$ and a linear form $f_i$ over $K=\overline{\mathbb Q}$. Use the [secondary readings](cliques.md#replacing-the-levels-around-cycles) on its two levels. After rational rescaling they have the form
$$
h_i^0=m_iY+g_i^0(b),\qquad h_i^1=t m_iY+g_i^1(b).
$$
Indeed the height part of the secondary reading on level $c$ has determinant against $\ell_i$ in the class of $t^c$, by evaluating a double on a shared site of that color. Rescale to determinant $t^c$ and absorb a multiple of $\ell_i$ into the affine term since the primary reading is constant on that level. Both $h_i^c$ have rational values on their respective levels. Each level, with $b$ and its secondary reading, is rational hollow. Along each edge the absolute double gaps match between its ends.

For an oriented edge write
$$
\alpha_{ij}=\ell_jw_i,\qquad
\ell_j=\alpha_{ij}\ell_i+\Delta_{ij}m_i,\qquad
\alpha_{ij}/\Delta_{ij}=P_{ij}+u Q_{ij},
$$
where $P_{ij},Q_{ij}$ are rational. Write $d$ for the edge color. Define
$$
s_{ij}^0=P_{ij}+\frac{1-d}{2\Delta_{ij}},\qquad
s_{ij}^1=-Q_{ij}-\frac{dt}{2\Delta_{ij}}. \tag{3}
$$
These are rational numbers independent of the site on this edge.

Let $M_i^c(b)$ denote the mean of $m_iY$ over the one or two labels on level $c$ at a shared site. The change in the mean of the other primary reading from level zero to level one is $-1/2$ for either color. Indeed the three binary pairs are the corners of the square except $(1-d,1-d)$. Therefore
$$
M_i^1(b)-M_i^0(b)=\frac{-1/2-\alpha_{ij}}{\Delta_{ij}}
=u s_{ij}^1-s_{ij}^0. \tag{4}
$$

For any rational relation of shared sites at $i$, the sums of $M_i^0$ and of $t M_i^1$ against the relation are rational, by the rational values of $h_i^c$. Apply the relation to (4). Independence of $1,u$ over $\mathbb Q$ shows that $M_i^0-s_{ij}^0$ and $M_i^1-u s_{ij}^1$ both vanish on the relation. They are identical by (4). Hence on all shared sites of $i$ they are one common linear form $k_i(b)$ over $K$. This uses only that rational relations span all relations after extension of scalars, since the sites are rational.

In particular the means of $h_i^c$ on these sites differ from $s_{ij}^c$ by a rational affine function, separately on each level. Indeed their differences are rational-valued and annihilate all rational relations. Subtract these two affine functions locally. This preserves hollowness and the gaps while making each secondary mean constant along each edge.

## Why the circulation is restricted

Correct the original heights locally to
$$
Y_i'=Y+w_i f_i(b)-v_i k_i(b).
$$
Then $\ell_i Y_i'$ is the primary reading and $m_iY_i'$ has mean $s_{ij}^0$ on level zero and $u s_{ij}^1$ on level one. At every shared site select the label with binary pair $(d,d)$. Its corrected height is the same on every site of this edge when viewed from $i$. More precisely its value is
$$
U_{ij}=v_iP_{ij}-d\,v_j/\Delta_{ij}.
$$
For $d=0$ the selected label has $m_i$-value $s_{ij}^0-1/(2\Delta_{ij})=P_{ij}$. For $d=1$ the value is $u s_{ij}^1+1/(2\Delta_{ij})=-u Q_{ij}$, and
$w_i-v_i\alpha_{ij}/\Delta_{ij}=-v_j/\Delta_{ij}$.

Now $C_{ij}=U_{ij}-U_{ji}$ is a difference of local affine corrections on every shared site, since the original height was the **same** at the two ends. Equation (1) implies
$$
\sum_{i<j} W_{ij} C_{ij}=0.
$$
For verification, the only nonzero $P_{ij}$ are
$$
P_{14}=-1/(BD),\quad P_{24}=-A/E,\quad
P_{32}=-AE,\quad P_{42}=-D/B.
$$
Substituting in $U_{ij}$ gives these oriented sums of $C$,
$$
\begin{array}{c|cc}
123 & 1-AE & -(1+E)u/D\\
124 & 1+A & (1/D-1)/B\\
134 & (1+B)Eu & (1+B)Eu/(BD)+(1/D-1)/B .
\end{array}
$$
Taking the $u$-part of the first coordinate gives $(1+B)z=0$. The $u$-part of the second now gives $(1+E)x=0$. The rational parts give the remaining two equations of (2), using $x(1-AE)=x(1+A)$. This proves (2).

## Gluing with signs

For either level $c$, put $S_i^c=2\sum_j W_{ij}s_{ij}^c$. A choice of signs $\epsilon_i$ works on this level if
$$
\sum_i\epsilon_i S_i^c=0\qquad\text{for every flow}. \tag{5}
$$
Indeed the equations for local rational linear adjustments $a_i$ are
$$
a_i(b)-a_j(b)=\epsilon_j s_{ji}^c-\epsilon_i s_{ij}^c
$$
at every shared site on each edge. Their left nullspace is exactly (1), so (5) guarantees a solution by rational linear algebra. Multiply the locally adjusted secondary readings by the signs and add $a_i$. The means now agree and the absolute gaps match. This gives one rational height on this level agreeing with each local configuration up to permutation of labels at each site. Any forbidden comparison would lie in a maximal active support, where the level is hollow. All labels outside the four supports can be included in one chosen layer with arbitrary rational heights since none can occur in a projected comparison.

If all edge sums vanish, every choice of signs works on both layers. For the other cases, direct formulas from (3) are
$$
\begin{aligned}
S_1^0&=-x+z-(y+z)(1-2/D)/B,&
S_1^1&=-(x+y)/D+2(-x+z)/(AD),\\
S_2^0&=Ax-2Ay/E,&
S_2^1&=-(x+y)(1+2A)/D-y,\\
S_3^0&=-x+z+Ax(1+2E),&
S_3^1&=2(x-z)BE-zE,\\
S_4^0&=-(y+z)/B+2yD/B,&
S_4^1&=-y-z(1+2/B)E .
\end{aligned}
$$
For example the nonzero $Q_{ij}$ are $Q_{13}=-1/(AD)$, $Q_{23}=Q_{24}=A/D$, $Q_{32}=Q_{34}=BE$ and $Q_{43}=-E/B$.

If all four tests hold the two vectors simplify to
$$
S^0=(-x-y,-x-2y,z,-y+z),\quad
S^1=(x-y-2z,x,2x-z,-y-z).
$$
The signs $(+,-,-,+)$ and $(+,+,-,-)$ respectively give (5). When exactly two tests hold the following table gives a working layer, by substitution using (2).

| Tests | Constraints | Layer | Signs in support order |
|---|---|---:|---|
| I, II | $y=z=0$ | 0 | $+,-,+,+$ |
| I, III | $x=-y,\ z=0$ | 0 | $+,+,-,-$ |
| I, IV | $x=z=-y$ | 1 | $+,+,-,+$ |
| II, III | $x=z=0$ | 1 | $+,+,+,-$ |
| II, IV | $x=0,\ y=-z$ | 1 | $+,-,-,+$ |
| III, IV | $x=y=0$ | 0 | $+,+,+,-$ |

Two successful layers give a rational lift using one additional binary coordinate to distinguish the layers. A single successful layer of size $M$ gives a rational configuration of size $2M$ in the original dimension by taking its product with a binary coordinate. In either construction a comparison forces the binary coordinate to be constant. This proves the theorem.

The argument does not exclude exactly three equalities or the unfavorable population split with exactly two. A flow with nonzero edge sums is necessary in either unresolved case. Equation (2) alone gives no assurance such a flow is supported by sites of an admissible array.
