# Four ring drawings of one six-spin eigenstate

**TetraStereo research note · 17 December 2026**

A restriction to edges still permits exact signed ambiguity in some chemical rings. The cleanest direct example uses the four phosphorus nuclei of white phosphorus. A molecular magnet gives a second result. In a published model of V₆, four different loops yield the same singlet. The alternating sums of the exchange strengths on those loops determine the energy variance of that singlet exactly.

Here a drawing is a perfect matching of spin sites. Its vector is a product of oriented spin-½ singlets. For sites ordered $i<j$, write $[ij]$ for the amplitude $s_j-s_i$ on bits $s_i,s_j\in\{0,1\}$. Omit the common normalization factor. Two different lists of real coefficients exhibit **signed ambiguity** if they give the same nonzero vector at every spin string. This is stronger than equality of probabilities. A global reversal of the single-spin bit convention changes at most a common sign.

## What counts as a ring edge?

| Physical system | Vertices and edges | Exact conclusion under those assumptions |
|---|---|---|
| White phosphorus, $^{31}\mathrm P_4$ | One nuclear spin per atom, six direct P–P bonds | Three pairings, one independent relation. Every edge is necessary. |
| The same P₄ skeleton, fixed-orbital model | Three singly occupied orbitals per atom, with any lone pairs fixed | One product equals a signed sum of five others at all 4,096 amplitudes. All six bonds occur once in each drawing. |
| Carbido carbonyl cluster $[\mathrm{Rh}_6\mathrm C(\mathrm{CO})_{13}]^{2-}$ | Eight selected spin-½ nuclei, direct skeletal contacts | The original bipartite one-versus-five identity holds within a subfamily of matchings. |
| V₆ polyoxovanadate | Six electronic spins, twelve exchange interactions | Eight matchings, three independent relations and one shared eigenstate in the published symmetric model. |
| Haydeeite | Electronic spins on a kagome hexagon, six side and three diameter interactions | The original bipartite identity holds locally. Deleting any one interaction restores independence in that family. |

A direct bond, a metal cluster contact and a term in a spin Hamiltonian answer different physical questions. None of these calculations exhibits two distinct ordinary Kekulé expansions using only neighbouring carbon pairs in a benzenoid. The earlier [independence result](https://github.com/graviterra/stereolib/blob/main/TetraStereo/Combinatorics/UniversalMolResonanceIsolateGraph.lean) assumes a bipartite graph with a suitable elimination order.

## The direct test on phosphorus

[Structural evidence for white phosphorus](https://doi.org/10.1002/chem.202303762) gives six equivalent P–P bonds in the gas-phase tetrahedron. [Phosphorus-31 has nuclear spin ½](https://imserc.northwestern.edu/guide/eNMR/chem/P.html). Lean checks the isotope-labelled string `[31P]12[31P]3[31P]1[31P]23` against the parser and verifies all six edges and their triangular cycles. With $A=[01][23]$, $B=[02][13]$, $C=[03][12]$,

$$ B=A+C,\qquad (a,b,c)\mapsto (a+t,b-t,c+t). $$

This familiar four-spin recoupling identity gives the **entire** coefficient freedom. Each pair of drawings spans a two-dimensional space. Removing any edge removes a required drawing. No fixed two-colouring separates the ends of all six edges.

The [parser certificate](lean/TetraStereo/Combinatorics/UniversalMolResonancePhosphorus.lean) also checks that the input has one formal allocation with zero aromatic increments. [The spin calculation](lean/TetraStereo/Combinatorics/UniversalMolResonanceTetrahedron.lean) verifies the relation, the full kernel and the unnormalized ket corresponding to the dimer product in [Zaharko et al., p. 1](https://arxiv.org/pdf/0801.1507#page=1). Their four copper spins give another interpretation using exchange paths.

For an [electronic construction on P₄](lean/TetraStereo/Combinatorics/UniversalMolResonancePhosphorusOrbitals.lean), keep three singlets on the opposite triangle fixed. The remaining three orbitals on atom 0 can be matched to one remaining orbital on each of atoms 1, 2 and 3 in six ways. The even and odd permutation sums agree because every binary triple has a repeated bit. Rearrangement gives one drawing as a signed sum of the other five. The number of left spin strings for which all active drawings prescribe the same right string changes from 64 to 16. This quantity depends on the expansion. The model assigns distinct fixed orbitals, an additional assumption beyond the [usual electron count](https://web.mit.edu/5.03/www/readings/phosphorus/phosphorus.pdf#page=1). It predicts no orbital occupations for physical P₄.

## A bipartite example with one spin per nucleus

[Albano, Braga and Martinengo](https://doi.org/10.1039/DT9810000717) reported a carbide inside a distorted rhodium octahedron with bridging carbonyls. See also [Fig. 3, structure 2](https://boa.unimib.it/bitstream/10281/35001/1/23_co2rh4C.pdf#page=2). Select a model isotopologue with [six ¹⁰³Rh](https://imserc.northwestern.edu/guide/eNMR/chem/Rh.html) and [two ¹³C](https://imserc.northwestern.edu/guide/eNMR/chem/C.html), the carbide and one bridging carbonyl carbon. Take all other C and O nuclei to be spinless. Use the twelve octahedral Rh–Rh contacts, the six Rh–carbide links and the two Rh–bridge links.

Label the opposite Rh pairs 03, 14, 25, the carbide 6 and the carbon bridging 01 as 7. Fix the pair 07. Every site of $(2,5,6)$ is directly connected to every site of $(1,3,4)$. These nine edges give a complete bipartite subgraph on the remaining spins. With orientations fixed from left to right, the same permutation identity holds. The [eight-site proof](lean/TetraStereo/Combinatorics/UniversalMolResonanceRhodium.lean) checks distinctness, triangle membership, all 256 amplitudes and the change from 16 to four common strings. This construction selects six matchings. Other matchings are available. The isotope selection and spin state are theoretical choices.

An electronic analogue occurs in the exchange model of [Boldrin et al., Fig. 1](https://arxiv.org/pdf/1503.08023#page=1). Its fitted interactions include the three diameters, so the [six-site proof](lean/TetraStereo/Combinatorics/UniversalMolResonanceHaydeeite.lean) uses edges of four-cycles. A perimeter-only hexagon has just two matchings. The local construction makes no statement that an isolated singlet occurs in this ordered solid.

## Four loops in one actual molecular magnet

[Luban and co-workers](https://doi.org/10.1103/PhysRevB.66.054407) measured two V₆ compounds with two triangles of V(IV) ions, each carrying spin ½. The experiments motivated an approximation with uncoupled triangles. [Kowalewska and Szałowski, Eq. (1)](https://arxiv.org/pdf/1909.00242#page=3) include six weak intertriangle couplings. We test this latter model. Its twelve exchange edges are a model input. The equality of the six small couplings is an assumption.

Label the sites $1A,2A,3A,1B,2B,3B$ by $0,1,2,3,4,5$. The only missing pairs are 03, 14, 25. The graph is an octahedron. The same proof applies to [the octahedral metal skeleton of Rh₆(CO)₁₆](https://www.sciencedirect.com/science/article/abs/pii/S0020169311002702) as a nuclear-spin construction. The magnetic energy statements below concern the V₆ model.

| Loop in cyclic order | $P_i$ | $N_i$ |
|---|---|---|
| 012345 | 01 · 23 · 45 | 05 · 12 · 34 |
| 015342 | 01 · 24 · 35 | 02 · 15 · 34 |
| 021354 | 02 · 13 · 45 | 04 · 12 · 35 |
| 042315 | 04 · 15 · 23 | 05 · 13 · 24 |

Each row contains the two alternating matchings of its loop. Orient each pair by its site numbers, including the closing edge. These four loops account for all eight matchings. The graph also has other loops. The striking identity is

$$P_0-N_0=P_1-N_1=P_2-N_2=P_3-N_3=D\ne0.$$

The three **missing** pairs give a short formula for the common vector. Let $a=s_0+s_3$, $b=s_1+s_4$, $c=s_2+s_5$. For every spin string,

$$2D(s)=(a-b)(a-c)(b-c).$$

Only the permutations of the counts $(0,1,2)$ survive. Within a missing pair the two spins can be exchanged freely. Swapping two entire pairs reverses the sign. This is an alternating state of three symmetric spin pairs. Its squared norm is 12 in the unnormalized convention.

The [edge enumeration and amplitude proof](lean/TetraStereo/Combinatorics/UniversalMolResonanceOctahedron.lean) and [full kernel](lean/TetraStereo/Combinatorics/UniversalMolResonanceOctahedronKernel.lean) classify all signed ambiguities. For coefficients $a_i,b_i$ of $P_i,N_i$, respectively, the state determines exactly the four sums $a_i+b_i$ and the one sum $\sum_i a_i$. Four spin strings isolate one row each, then one string with $D(s)\ne0$ determines the last sum. Equivalently, every allowed shift is $(a_i,b_i)\mapsto(a_i+t_i,b_i-t_i)$ with $\sum_i t_i=0$.

### Which edges matter?

Two intact rows suffice and are necessary. The [deletion criterion](lean/TetraStereo/Combinatorics/UniversalMolResonanceOctahedronDeletion.lean) says all omitted edges must belong to a single pair in the following list.

$$ (01,34),\ (02,35),\ (12,45),\ (04,13),\ (05,23),\ (15,24). $$

Thus one can lose any single edge, or both edges of one listed pair. [Exactly 19 of the 4,096 labelled subgraphs](lean/TetraStereo/Combinatorics/UniversalMolResonanceOctahedronCount.lean) qualify, including the full graph. With both triangles intact, the least number of weak connections is four, with the two missing ones matched as above. Removing all weak connections leaves two odd triangles and no perfect matching.

### When is this common vector stationary?

Use $H=\sum_e J_e\,\mathbf S_i\cdot\mathbf S_j$, with positive antiferromagnetic $J_e$. This reverses the coefficient signs in Kowalewska and Szałowski. For spin ½, $4\mathbf S_i\cdot\mathbf S_j=2\,\mathrm{Swap}_{ij}-I$. Define the gap of row $i$ by

$$g_i=\sum_{e\in P_i}J_e-\sum_{e\in N_i}J_e.$$

For arbitrary real edge weights the [eigenstate criterion](lean/TetraStereo/Combinatorics/UniversalMolResonanceExchange.lean) and [variance calculation](lean/TetraStereo/Combinatorics/UniversalMolResonanceExchangeVariance.lean) give

$$\langle H\rangle_D=-\tfrac14\sum_e J_e,\qquad
\operatorname{Var}_D(H)=\tfrac18\sum_{i=0}^3g_i^2.$$

Hence $D$ is an eigenstate exactly when every loop balances. Only three constraints are independent, since $g_3=g_0-g_1-g_2$ and the edge weights on 05, 15, 04 can independently vary the first three gaps. Starting from a balanced system, changing the weights on one listed edge pair by $x,y$ gives variance $(x-y)^2/4$. Start with all twelve exchanges nonzero and all four gaps zero. Removing any single exchange preserves the signed ambiguity and destroys stationarity. Removing both exchanges of an equally weighted pair from the list preserves both properties.

Let $J_1$ label 01, 02, 34, 35, $J_2$ label 12, 45 and $J_3$ label the six remaining edges. Then $D$ is an exact singlet with energy $-J_1-J_2/2-3J_3/2$, even in a uniform longitudinal field. At $(J_1,J_2,J_3)/k_B=(65,7,0.3)$ K this gives $E/k_B=-68.95$ K. At zero field, $P_1$ has expectation $-97.725$ K in the same units. The [trial-state comparison](lean/TetraStereo/Combinatorics/UniversalMolResonanceTrial.lean) therefore rules out $D$ as a ground state at those parameters.

## A check on a displayed eigenvector

[Torrico and Plascak, arXiv:2011.12266v1, p. 4](https://arxiv.org/pdf/2011.12266v1#page=4) give the same energy in Eq. (22). Their displayed Eq. (23) lists twelve product strings for a spin-zero state. In that basis, examine the output of total spin raising at $|++-;-++\rangle$. Of the four possible inputs, only $|++-;-+-\rangle$ appears. Its coefficient survives unchanged. Arbitrary signs and complex phases cannot make that output vanish while retaining the displayed support. A singlet must give zero.

The [support test](lean/TetraStereo/Combinatorics/UniversalMolResonanceSingletAudit.lean) verifies the obstruction on a manual transcription and checks that $D$ is killed by both collective ladder operators and has zero magnetization. The normalized $D/\sqrt{12}$ supplies a consistent state at the energy of Eq. (22). The discrepancy concerns the displayed ket in that preprint version. It leaves open whether a typesetting error occurred and whether the same expression entered any numerical results.

## Evidence boundary

The Lean files prove statements about the encoded graphs, spin tensors and operators. Sources for the molecular structures and chosen interactions remain empirical inputs. The isotope choices, fixed-orbital subspace and omission of other interactions are explicit modelling decisions. No preparation of these states or historical priority is claimed. For general background on overcomplete valence-bond descriptions see [Beach and Sandvik](https://arxiv.org/abs/cond-mat/0605103).
