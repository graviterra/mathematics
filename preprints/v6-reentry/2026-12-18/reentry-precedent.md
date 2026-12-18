# Which part of the singlet return has precedent?

**Literature and scope audit · 18 December 2026**

Exchange-driven singlet reentry was known in frustrated Heisenberg systems. Earlier work on the same V₆ Hamiltonian had also identified a quartic equation for the triplet. The narrower question is whether the literature already supplied a **necessary and sufficient interval** for reentry in this six-site family. No such interval was located in the sources examined. Historical priority remains open.

## The comparison to make

Use the [six-spin model](README.md) with $x=J_1>0$, $y=J_2\ge0$, and zero field. Increase the antiferromagnetic intertriangle exchange $z=J_3$ with $x,y$ fixed. The test asks for three strictly increasing positive values of $z$ at which the only winning total spins are respectively $0,1,0$. A degeneracy at $z=0$ cannot supply the first singlet. A triplet has three magnetic projections even when it is the only winning spin.

The exact window is

$$
\tfrac12<y/x<(5\sqrt{85}-23)/38.
$$

The two crossings involve different singlet branches. At the upper endpoint they meet the same triplet at $z/x=(2\sqrt{85}-13)/19$. The [multiplicity audit](multiplicity-precedent.md) treats the resulting five-dimensional ground space separately.

## The closest work on this Hamiltonian

**A molecular parameter set and a quartic precedent.** P. Kowalewska and K. Szałowski, [J. Magn. Magn. Mater. 496, 165933 (2020)](https://doi.org/10.1016/j.jmmm.2019.165933), use the same twelve exchanges in [Eq. (1)](https://arxiv.org/pdf/1909.00242#page=3). Their minus sign in front of the exchange sum changes their parameters to $(x,y,z)/k_B=(65,7,0.3)$ K here. That gives $y/x\simeq0.108$, outside the window. Their [Fig. 2 and discussion](https://arxiv.org/pdf/1909.00242#page=4) identify a zero-field triplet and successive spin-2 and spin-3 ground sectors as field increases. In [Appendix A, Eqs. (A.1)–(A.10)](https://arxiv.org/pdf/1909.00242#page=11) they explicitly say that the triplet energy and first critical field require fourth-order equations. They omit the long formulas and give a weak-coupling approximation. Their saturation field reduces to $3(x+z)/2$ in energy units, the active branch for these exchanges.

**A broader phase diagram.** J. Torrico and J. A. Plascak, [Phys. Rev. E 102, 062116 (2020)](https://doi.org/10.1103/PhysRevE.102.062116), treat the exchange parameters as variables. Their [Fig. 3](https://arxiv.org/pdf/2011.12266v1#page=6) fixes $z/x$ and varies field and $y/x$. Their [Fig. 4](https://arxiv.org/pdf/2011.12266v1#page=7) makes the complementary cuts at $y/x=0.5,0.8,1,1.5$. The first touches the excluded endpoint and the others lie above it. None samples the open interval. A plot at $y/x=0.55$ tests the prediction directly.

The zero-field energies printed for FI1₄ and AF₃ in [Eqs. (20) and (26)](https://arxiv.org/pdf/2011.12266v1#page=4) have the same affine part. Subtracting the radicand in (20) from the one in (26) gives $8z(z-x)$. Thus those two expressions cannot coincide for $0<z<x$. Their equality alone cannot describe the rising branch. The present comparison uses the lowest roots in the full spin sectors. It makes no inference about which expressions generated any earlier figure.

The equation numbers here refer to [arXiv v1](https://arxiv.org/abs/2011.12266v1). The [author-posted journal text](https://www.researchgate.net/publication/347462386_Ground_state_and_thermodynamic_properties_of_spin-12_isosceles_Heisenberg_triangles_for_V6_-like_magnetic_molecules) also displays the same Eq. (20), the rounded lower field 1.57 in the discussion of Fig. 2(b), the FI2₂–FI1₄ row of Table I and the same four cuts in Fig. 4. The online text extraction is a secondary transcription check. It cannot exclude a later correction.

## An algebraic link to the weak-exchange approximation

For $0\le y<x$, take trial energies $T_i=-2x+y/2+c_i z^2+k_i z^3$ for the singlet and triplet respectively. Substitution in the two determinants of the [research note](README.md), using $s=A-T_i$, cancels every term through degree three in $z$ for

$$
\begin{aligned}
c_0&=-\frac{7x-4y}{24x(x-y)}, & c_1&=-\frac{29x-28y}{72x(x-y)},\\
k_0&=-\frac{2x-5y}{36x^2(x-y)}, & k_1&=-\frac{50x-61y}{324x^2(x-y)}.
\end{aligned}
$$

The [triplet approximation in Eq. (A.2)](https://arxiv.org/pdf/1909.00242#page=11) translates to a quadratic coefficient of $-29/(72x)$. The cancellation above reproduces that value at $y=0$. At $y/x=7/65$ it gives $xc_1=-563/1392$ instead. The earlier paper explicitly describes an approximation. This comparison isolates the dependence on the base exchange.

The trial difference factors as

$$
T_1-T_0=\frac{2y-x}{9x(x-y)}z^2-\frac{4(2x-y)}{81x^2(x-y)}z^3 .
$$

The quadratic term changes sign at the exact lower endpoint. At $y=x/2$ it vanishes and the cubic term is $-4z^3/(27x^2)$. The Lean module `UniversalMolResonancePhaseWeak` proves polynomial identities, including the factor $z^4$ in each determinant residual. A residual of that order alone does not give an eigenvalue error bound. The global sign test and reentry proof determine the actual winning spin independently.

## Precedent under other names

- **Reentrant singlets in frustrated Heisenberg systems.** Giri et al., [Phys. Rev. B 95, 224408 (2017)](https://doi.org/10.1103/PhysRevB.95.224408), [§§IV–V, Figs. 6–8](https://arxiv.org/pdf/1705.07293#page=5), obtain the sequence $0,1,3,0$ on a periodic 24-site 3/5 ladder as rung exchange increases and describe a reentrant singlet on a 5/7 ladder. See also [Das et al., §IV](https://arxiv.org/pdf/2311.05000#page=10). A still broader precedent for repeated singlet–triplet switching is [Marlo-Helle et al., Fig. 1](https://arxiv.org/pdf/cond-mat/0408178#page=2), where the control is magnetic field in a two-electron quantum dot.
- **Octahedra, antiprisms and rings.** [Schnack and Luban, Eq. (8)](https://arxiv.org/pdf/cond-mat/0009330#page=5), and [Boča, Rajnák and Titiš, Table 19](https://doi.org/10.3390/magnetochemistry9110226), give useful uniform octahedral references. In cyclic site order $(1A,3B,2A,1B,3A,2B)$, the six $z$ edges are nearest neighbours. The next-neighbour edges form the two triangles. Removing the diameters in [Deb and Ghosh, Eq. (1)](https://arxiv.org/pdf/1706.08787#page=3) thus gives the $x=y$ slice. The interior reentry region requires $x\ne y$.
- **Real V₆ compounds.** [Luban et al., Eq. (1) and p. 10](https://jun.ucsd.edu/files/publications/PRB54407_Jun.pdf#page=10) treat approximately independent triangles with weak intertriangle exchange. [Rousochatzakis et al., Fig. 1](https://arxiv.org/pdf/cond-mat/0502114#page=2) and [Peng et al., Fig. 1](https://arxiv.org/pdf/0907.4610#page=2) examine anisotropic intertriangle coupling. The exact window concerns a specified isotropic Hamiltonian. It does not establish that an experimental compound traverses the window.

## Search limits

Searches combined arXiv full text, scholarly web results, bibliographic databases and backward and forward references. Terms included “V6-like”, “vanadyl”, “isosceles Heisenberg triangles”, “intertriangle exchange”, “spin hexamer”, “distorted octahedron”, “trigonal antiprism”, “reentrant singlet”, “singlet-triplet-singlet”, “erratum” and the decimal endpoints. Comparison required the same weighted graph, control parameter, zero field and spin sequence.

[OpenAlex](https://api.openalex.org/works?filter=cites:W3108499993&select=display_name,doi,publication_year&per_page=100) returned nine records citing the Torrico–Plascak paper and [27 citing the Kowalewska–Szałowski paper](https://api.openalex.org/works?filter=cites:W2977314339&select=display_name,doi,publication_year&per_page=100) when checked. These were screened by title with targeted full-text follow-up. [OpenCitations](https://opencitations.net/index/api/v2/citations/doi:10.1103/PhysRevE.102.062116) also indexed preprint records. [Crossref](https://api.crossref.org/works/10.1103/PhysRevE.102.062116) showed no linked correction in the record inspected. Coverage and record counts differ between services and can change. Inaccessible full texts, differently parameterized models and unindexed work remain possible sources of equivalent results.
