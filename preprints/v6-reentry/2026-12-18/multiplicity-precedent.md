# How much of the five-state result has precedent?

**Literature and scope audit · 18 December 2026**

Two singlets and a triplet have occurred together in an exactly solvable exchange model before. A five-state crossing has also been reported for the V₆ Hamiltonian itself, at nonzero field. The defensible contribution here is the **location and multiplicity along a particular zero-field boundary**. It links a change of singlet branch to the upper endpoint of an interval of reentry.

## What is counted

Write $x=J_1$, $y=J_2$, $z=J_3$ with positive antiferromagnetic exchanges. On the singlet–triplet boundary at $B=0$, $0<z<x$ and $y\ge0$, the real ground eigenspace has dimension four except at

$$
(z/x,y/x)=\left((2\sqrt{85}-13)/19,\ (5\sqrt{85}-23)/38\right).
$$

There its dimension is five. The spin content is $0\oplus0\oplus1$ in spin labels, with dimensions $1+1+3$. A spin-2 quintet would have the same dimension and a different spectrum of total spin squared. A field selects magnetic projections, so a count of five phases at a nonzero field also needs a separate interpretation. The [phase diagram](README.md) uses total spin as the label, while the dimension proof counts independent eigenvectors, including all superpositions.

## Explicit antecedents for the same spin content

**An exact finite example.** Kuramoto and Hoshino, [J. Phys. Soc. Jpn. 83, 061007 (2014)](https://doi.org/10.7566/JPSJ.83.061007), [§2, Fig. 1 and Eqs. (1)–(3)](https://arxiv.org/pdf/1403.5634#page=2), explicitly identify two singlets and a triplet at the ground energy of a four-spin exchange model. For $I=J$ and $\Delta=2J$ their Eq. (1) reduces, up to an additive constant, to $J\,\mathbf T\cdot\mathbf S$, where $\mathbf S$ is the first pair spin, $\mathbf s$ the other and $\mathbf T=\mathbf S+\mathbf s$. Taking $S=0$ leaves the other pair free to be a singlet or a triplet. Taking $S=s=1$ and $T=0$ supplies the second singlet. This verifies the count independently of the printed energy offset. An earlier description by [Schlottmann and Rasul (1990)](https://doi.org/10.1016/0921-4526%2890%2990264-U) identifies the corresponding four-spin critical coupling $J=2K=2T_K$ in their notation.

**Other uses of the same count.** [Raghu et al., p. 7](https://arxiv.org/pdf/cond-mat/0002099#page=7) discuss a two-singlet and one-triplet pattern in a comparison with an open dimerized spin chain. They explicitly discuss size-dependent splitting. [Kuzmenko, Kikoin and Avishai](https://doi.org/10.1103/PhysRevB.69.195109) discuss a nearly degenerate manifold with these spins in [a triple quantum dot](https://arxiv.org/pdf/cond-mat/0306670#page=11). Their dynamical symmetry analysis requires additional operators. Counting five states here gives no evidence by itself for an enlarged SO(5) symmetry.

## The same six sites

**A quintuple point already in the phase diagram.** [Torrico and Plascak, Fig. 3(c) and accompanying discussion](https://arxiv.org/pdf/2011.12266v1#page=6) mark a quintuple point on the $z/x=1$ slice. The uniform octahedron at $x=y=z=J>0$ and $B=2J$ provides a direct check. With edges counted once, [Schnack and Luban, Eq. (8)](https://arxiv.org/pdf/cond-mat/0009330#page=5) give the exchange Hamiltonian in terms of spin sums on the three pairs of opposite vertices. In the present convention this is

$$
H_{\mathrm{ex}}=\tfrac{J}{2}\left(S_{\mathrm{tot}}^2-\sum_{i=1}^3 T_i^2\right).
$$

The exchange minima in order of total spin are $(-3,-2,0,3)J$, attained with three spin-one pairs. Coupling three spin ones gives multiplicities $(1,3,2,1)$. At $B=2J$ the field-shifted minima are $(-3,-4,-4,-3)J$. The five winning vectors therefore come from three $S=1,M=1$ copies and two $S=2,M=2$ copies. This spin decomposition is our reading of the uniform spectrum. It distinguishes that finite-field point from the two-singlet crossing.

**The exceptional face $x=z$.** Even at zero field, uniqueness requires the restriction $0<z<x$. The following check uses the determinant formulas of the [research note](README.md). It is separate from the interior boundary theorem. At $x=z>0$ the factors become

$$
P(s)=(s+y)R(s),\qquad Q(s)=(s+b)P(s),\qquad
R(s)=s^2+4xs+3x^2+xy-y^2.
$$

At $y=0$ and at $y=(1+\sqrt{13})x/2$, both $P$ and $Q$ have a simple root at $s=0$ and no positive root. In the first case the vanishing factor is $s+y$, in the second it is $R(s)$. Each case therefore has the scalar singlet, one further singlet and one triplet at the minimum. The second example lies outside the vertical range of the illustrated zero-field map. At larger $y$ the positive root of $R$ gives an ordinary four-state tie below the scalar level. Neither point changes the reentry window. These are algebraic deductions for this study, not claims attributed to the earlier authors.

## Screening related Hamiltonians

| Source | What matches and what changes |
|---|---|
| [Kowalewska and Szałowski, Eq. (1)](https://arxiv.org/pdf/1909.00242#page=3) | The three exchange classes match after a sign change. The article studies a molecular parameter set and field dependence. A fixed parameter set cannot identify the maximum over two continuously variable exchange ratios. |
| [Karl’ová, Strečka and Richter, §3.2 and Fig. 6](https://arxiv.org/pdf/1611.03281#page=9) | The same octahedral graph occurs. Their XXZ anisotropy varies spin components on equivalent bonds. Our couplings distinguish edges while preserving spin isotropy. |
| [Deb and Ghosh, Heisenberg hexagon](https://doi.org/10.1140/epjd/e2017-80179-5) | Removing the diameters gives the octahedral graph. Their distance classes have six edges each on that graph. At our peak the three distinct exchange values occur on four, two and six edges, which excludes a simple site relabeling. |
| [Ghassemi Tabrizi and Kühne, Eq. (14) and Table 8](https://doi.org/10.3390/magnetism4030013) | Exact spin and point-group reductions of symmetric clusters provide methodological precedent. The uniform octahedral spectrum is a check on one line through the present family. |

## Search limits

The search combined scholarly web results, arXiv full-text searches and reference tracing. Phrases included “five-fold degenerate”, “two singlets and one triplet”, “Heisenberg octahedron”, “distorted octahedron”, “V6 coupled triangles”, “octahedral hexamer”, “Rasul Schlottmann four spins”, “open chain five ground states” and “SO(5) triple quantum dot”. We checked which graph, exchange classes, magnetic field, spin content and limiting procedures were involved. References to Torrico and Plascak use [arXiv v1](https://arxiv.org/abs/2011.12266v1).

No source located in this search stated the same four-to-five-to-four dimension law at the exact peak of the specified interior V₆ boundary. Papers with other parameterizations, inaccessible texts or unindexed calculations could contain equivalent results. The comparison supports describing the derivation and the boundary theorem explicitly. It does not establish historical priority.
