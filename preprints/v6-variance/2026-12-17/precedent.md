# Historical precedent and scope of the six-spin variance result

The six-spin vector has an explicit published antecedent. The best-supported contribution of this study is the calculation for **twelve independently variable exchanges**. The same four alternating loops that give four expansions of a singlet also factor its exchange covariance. This identifies the energy variance with a squared distance in coupling space and separates two questions about edge deletion. Can the state still be drawn in different ways? Is it still an eigenstate?

## Identifying the state

**Antipodal pairs.** [Schnack and Luban, Eq. (8), p. 5](https://arxiv.org/pdf/cond-mat/0009330#page=5) solved the uniformly coupled octahedron in terms of the total spin and the three spin sums on opposite vertices. In the convention used here, with each edge counted once and a positive antiferromagnetic exchange, their operator becomes

$$H=\frac{J}{2}\left(S_{\mathrm{tot}}^2-T_A^2-T_B^2-T_C^2\right).$$

For six spin-½ sites, the sector with three triplets and total spin zero gives energy $-3J$. [Ghassemi Tabrizi and Kühne, Eq. (14) and Table 8](https://doi.org/10.3390/magnetism4030013) also treat this uniform case. The triplet on each pair supplies a spin-one space. [Sólyom and Zittartz, Eq. (4), p. 2](https://arxiv.org/pdf/cond-mat/9910356#page=2) wrote down the alternating spin-one trimer singlet in a chain model. Embedding those three spin-one spaces in the opposite pairs produces the state studied here up to a global phase.

**An exact match in the six-site basis.** [Deb and Ghosh, *European Physical Journal D* **71**, 173 (2017)](https://doi.org/10.1140/epjd/e2017-80179-5) already gave the normalized hexagon eigenvector $\Psi_{38}$. Encode spin up by 1. Their [two seeds on p. 17](https://arxiv.org/pdf/1706.08787#page=17) are 110010 and 101001. Their [expression on p. 21](https://arxiv.org/pdf/1706.08787#page=21) sums the six cyclic shifts of the second seed and subtracts the six shifts of the first. This gives precisely $D/\sqrt{12}$, including signs in the stated convention. Their [energy table on p. 18](https://arxiv.org/pdf/1706.08787#page=18) gives $-3(a+b)/2+3c/4$ for weights $a,b,c$ on hexagon distances one, two and three. The diameter term is easy to understand. Each opposite pair is a triplet, so each diameter contributes one quarter of its exchange. The three distance classes differ from the three interaction classes of the V₆ magnet.

## What the molecular evidence supports

[Luban et al. (2002)](https://doi.org/10.1103/PhysRevB.66.054407) studied V₆ compounds with two triangles of V(IV) spins. They obtained a useful approximation with independent triangles and discussed evidence for a weak intertriangle interaction [on p. 10](https://jun.ucsd.edu/files/publications/PRB54407_Jun.pdf#page=10). [Rousochatzakis et al.](https://arxiv.org/pdf/cond-mat/0502114#page=1) invoked anisotropic intertriangle exchange in interpreting pulsed-field experiments. These observations matter when deciding how far to take an isotropic calculation.

[Kowalewska and Szałowski, Eq. (1)](https://arxiv.org/pdf/1909.00242#page=3) specified the twelve exchange paths used here. Their Hamiltonian uses a minus sign in front of the exchange sum. Reversing that sign convention gives the positive antiferromagnetic parameters $(65,7,0.3)$ in kelvin. The six equal weak interactions are a modelling choice. Exchange paths can pass through ligands. They do not establish twelve direct V–V chemical bonds.

[Torrico and Plascak](https://doi.org/10.1103/PhysRevE.102.062116) published the three-parameter energy. The present calculation reproduces [Eq. (22) of their preprint](https://arxiv.org/pdf/2011.12266v1#page=4). The support check concerns the product strings transcribed from Eq. (23) of that version. A failure of the singlet test for those strings does not identify the source of the discrepancy or establish that it affected any thermodynamic calculations. The independent expression for $\Psi_{38}$ predates this work. Its agreement with $D$ identifies a consistent vector, without establishing which vector the authors intended.

## Methods with established precedent

| Question | Primary precedent and its scope |
|---|---|
| Can distinct pairings give the same state? | [Beach and Sandvik, Eq. (25) and Fig. 2](https://arxiv.org/pdf/cond-mat/0605103#page=5) give the four-spin relation and the bipartite permutation description. [Wildeboer and Seidel, p. 8](https://arxiv.org/pdf/1101.1621#page=8) explicitly discuss dependence of nearest-neighbour dimerizations on tetrahedra. The octahedron calculation selects eight edge matchings and resolves their entire coefficient freedom. |
| Can alternating exchange sums decide stationarity? | [Schmidt, Theorem 1, Eq. (10)](https://arxiv.org/pdf/cond-mat/0407104#page=6) gives the necessary and sufficient four-edge balance for a product of singlet dimers. [Eq. (50)](https://arxiv.org/pdf/cond-mat/0407104#page=16) factors a transition amplitude by that alternating sum. [Schmidt and Richter, Theorem 1, Eqs. (29)–(32)](https://arxiv.org/pdf/1006.4299#page=18) characterize couplings between singlet trimers by four balances and matrix orthogonality. [Petrovich, Rossignoli and Canosa, Theorem 2 and Lemma 3](https://arxiv.org/pdf/2311.04426#page=4) use covariances to study factorization into singlet clusters. Here the twelve exchanges act *within* one cluster whose three antipodal pairs are triplets. |
| How does an eigenvector constrain a Hamiltonian? | [Greiter, Schnells and Thomale, Eqs. (1)–(5)](https://doi.org/10.1103/PhysRevB.98.081113) use a Gram matrix of operator images. [Chertkov and Clark, Eqs. (1)–(2)](https://arxiv.org/pdf/1802.01590#page=3) and [Qi and Ranard, Eq. (2.5)](https://arxiv.org/pdf/1712.01850#page=6) express the variance as a covariance quadratic form whose kernel gives admissible Hamiltonians. This general method applies directly. |
| What does distance mean? | [Moon et al., p. 3](https://arxiv.org/pdf/2403.11995#page=3) compare coefficients of a target Hamiltonian and a normalized reconstruction selected from a covariance eigenvector. Here the comparison minimizes over the whole unnormalized nine-dimensional space preserving one fixed state. |

## The specific calculation

Write $GJ$ for the four differences between the two alternating matching costs on the specified six-edge loops. Reverse the signs of the last three rows of $G$ to form $B$. Each of its twelve columns has one $+1$ and one $-1$. They exhaust the ordered pairs of distinct vertices of an auxiliary $K_4$. Its four vertices represent the loops, and its two opposite arcs on each edge carry independent exchanges.

Thus $BJ$ is the vector of outgoing minus incoming weights. The spin calculation gives $\operatorname{Var}_D(H)=\|BJ\|_2^2/8$. Once this factorization is known, the rest follows from incidence algebra. With $\mathbf1$ the four-vector of ones,

$$BB^\mathsf{T}=8I-2\mathbf1\mathbf1^\mathsf{T},\qquad
P=B^\mathsf{T}B/8,\qquad P^2=P=P^\mathsf{T}.$$

The rank is three. In the twelve **unscaled, unordered exchange coordinates**, each counted once, the covariance is the orthogonal projector $P$. Consequently the variance is exactly the squared Euclidean distance to $\ker B$, with unique closest point $J-PJ$. This equality depends on the coordinate metric. General covariance reconstruction alone gives a positive semidefinite quadratic form and need not give an orthogonal projector.

**Binary weights.** [Liskovets, *Journal of Integer Sequences* **3** (2000), §4.1.7, p. 12](https://cs.uwaterloo.ca/journals/JIS/VOL3/LISK/Derseq.pdf#page=12) explicitly lists **152** labelled balanced digraphs on four vertices, including disconnected ones. His connected count is 118. Here 152 counts the zero-or-one exchange choices preserving $D$, including the zero Hamiltonian. The separate matching calculation gives 19 supports retaining signed ambiguity. Their intersection has seven elements. The full graph qualifies, losing one arc breaks balance, and each of the six allowed double deletions removes a reverse pair of arcs. The connection to the spin problem and the overlap with the matching criterion are the relevant observations.

## Search scope and priority assessment

The search covered primary articles and author manuscripts found through web and arXiv literature searches. Terms included “Heisenberg octahedron opposite pairs”, “spin-one trimer singlet”, “frustrated Heisenberg hexagon RVB”, “V6 isosceles triangles”, “nearest-neighbor valence bond linear dependence”, “dimerized ground states balance”, “Hamiltonian reconstruction covariance variance”, “Hamiltonian-reconstruction distance” and “balanced digraphs”. The comparison used explicit states, operator conventions and equations where available. Page references point to the linked versions.

I found no source in this search giving the same four-loop factorization for twelve independent weights together with the directed-graph correspondence and matching-deletion comparison. Equivalent results could appear under different bases, in unindexed literature or in treatments of more general spin systems. These findings support a claim about the derivation and the precise correspondence established here. They do not establish historical priority.
