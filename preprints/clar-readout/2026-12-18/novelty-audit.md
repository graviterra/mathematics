# The Clar number and hidden spin phases

**Literature and falsification audit · 18 December 2026**

Companion to *How many phases can a benzenoid hide?*

## What survives the tests

Call each perfect matching a drawing. Place a spin singlet on each edge of a drawing and take the complex span of all such products. The Clar number gives an exact answer to a measurement question. On a solid hexagonal system with a perfect matching, the largest number of pure matching rays sharing every labelled, sitewise $X/Z$ probability is $2^{\mathrm{Cl}(G)}$. One can attain this number with mutually orthogonal states. A ray identifies vectors differing only by global phase. A fiber is the set of rays giving the specified data.

**The same assertion for a common spin axis fails.** A solid 50-site example has Clar number seven and a circle of solutions. In the first experiment each spin can have its own choice of axis. In the second all spins use the same axis. Rotating that common axis leaves singlet statistics unchanged.

The graph count, factorization methods, matrix rank tests and several numerical bounds have substantial precedents. This audit separates them from the steps that require the matching geometry, the prescribed spin bases or the measurement restrictions. It makes no claim of priority.

## From drawings to rays

A Clar cover partitions the sites into hexagonal faces and isolated matching edges. The Clar number is the largest number of faces in such a cover. Each of its $k$ hexagons admits two alternating resolutions. [Klein, section 14](https://biochempress.com/Files/iejmd_2003_2_0814.pdf#page=12) discusses the $2^k$ drawings and their linear combinations. [Zhang, Shiu and Sun, Theorem 2.8](https://match.pmf.kg.ac.rs/electronic_versions/Match70/n2/match70n2_477-492.pdf) identify the Clar covering polynomial with the cube polynomial of the resonance graph. These counts describe the resolutions of a cover. The drawings themselves can have different spin probabilities.

On a solid hexagonal system the Clar number equals the largest number of disjoint cycles that alternate simultaneously in **one** perfect matching. [Pachter and Kim](https://www.sciencedirect.com/science/article/pii/S0012365X97002665) relate alternating cycles to forcing in planar bipartite graphs. [Xu, Bian and Zhang, Theorem 9](https://match.pmf.kg.ac.rs/electronic_versions/Match70/n2/match70n2_493-500.pdf#page=3) assume an elementary system. [Zhou and Zhang, Theorems 1.3, 1.4 and 3.1](https://match.pmf.kg.ac.rs/electronic_versions/Match74/n1/match74n1_161-174.pdf#page=3) cover the scope needed here, including systems with fixed bonds. Their Lemma 3.2 and the [outer-face theorem of Zhang and Zhang](https://www.sciencedirect.com/science/article/pii/S0166218X00002043) explain why equality allows straight strips of rings. A hidden phase can extend over an entire strip. The release gives a formal proof of the known packing equality in its coordinate model.

Three more steps turn this count into a statement about spin measurements.

1. **Isolate a bond.** [Chayes, Chayes and Kivelson, Theorems A and B](https://www.math.ucla.edu/~lchayes/lchayes_website_folder/v_old_publications_folder/rvb.pdf#page=11) identify a honeycomb projector kernel and prove dimer independence. [Wildeboer and Seidel](https://arxiv.org/abs/1101.1621) treat additional lattices. Here two computational strings each isolate the same drawing and differ only on a designated bond. If its coefficient is nonzero, a tensor factor cannot cut the bond. This argument survives zeros in the other coefficients.
2. **Count the allowed conjugations.** Factor replacement is familiar from multidimensional phase retrieval. See the account of Hayes’ theorem by [Bendory, Beinert and Eldar, Theorem 3.21](https://arxiv.org/pdf/1705.09590#page=19). The real-direction parametrization turns conjugate reversal into coefficient conjugation. Multilinearity separates the site variables of the factors. Bond isolation forces every factor with a genuine phase choice to contain an alternating cycle. That supplies the graph bound.
3. **Attain the bound with orthogonal rays.** On a hexagon the two normalized, consistently oriented dimer products $A,B$ have overlap $1/4$. The states $(A\pm iB)/\sqrt{2}$ share real probabilities but still have overlap of magnitude $1/4$. First choose a real orthonormal basis of their span, then apply the two imaginary signs. Independent choices on a Clar cover give the orthogonal family.

**Boundary test.** Delete the common edge of two fused hexagons and retain their perimeter. The ten-cycle still has two matchings and one alternating cycle, but no hexagon. The general packing formulation gives ambiguity two. Replacing the packing by a sextet count here would give one.

## What a common axis forgets

The overlap and loop rules are standard in the valence-bond basis. See [Beach and Sandvik, equation 45](https://arxiv.org/pdf/cond-mat/0605103#page=7) and [Tang, Sandvik and Henley, section II](https://arxiv.org/pdf/1010.6146#page=4). A pair of drawings gives an edge multiset. Common-axis probabilities retain only its component partition. After rescaling, the columns are a restriction of the fair partition-colouring matrix of [Forsström and Steif](https://arxiv.org/pdf/1911.00513#page=2). The ambient rank leaves open which restricted columns coincide or become dependent.

| Solid example | Largest pure sitewise $X/Z$ fiber | Largest pure common-axis fiber | Test of the explanation |
|---|---|---|---|
| 28 sites, 34 drawings | 16 | 16 | The restricted columns have full rank. |
| 38 sites, 136 drawings | 32 | 32 | One lost coordinate allows a four-ray example splitting into two conjugate pairs under $X/Z$. Every common-axis fiber remains finite. |
| 50 sites, 680 drawings | 128 | Continuum | A repeated partition with a shared drawing permits a circle of phases. |

Thus repeated columns alone do not imply a continuum. In the 50-site construction the shared drawing allows nonzero superpositions with disjoint computational supports. Their relative phase disappears from every common-axis probability. A connected system on $50h$ sites with Clar number $7h$ supports a fiber of dimension $2^h-1$ by assigning phases to $2^h$ disjoint supports. This construction allows correlated coefficients across the regions.

A test on the 38-site witness illustrates the importance of retaining the other spins. Fix the spectator spins as in the manuscript and measure $X$ at $L_4$ and $R_3$. The two states give physical $++$ probabilities $1/2^{23}$ and $5/2^{23}$. The stored polynomial coordinates reverse the left sign. Confusing the two conventions reverses the contrast. A joint probability with specified spectators is a different statistic from the two-site marginal.

The **complete** common-axis table also records zeros. In a graph where every nonempty induced subgraph has a vertex of degree at most two, the total singlets supported on admissible spin words form exactly the matching span. A word is admissible when its opposite-spin edges contain a perfect matching. The support test extends full-table results to rivals supported in the singlet sector. A rotationally invariant mixture may occupy other total-spin sectors. A short list of selected probabilities can also omit the zeros needed for the test.

## Finite fibers and typical recovery

The real-frame criterion is the complement property of [Balan, Casazza and Edidin, Theorem 2.8](https://arxiv.org/pdf/math/0412411#page=9), published in [Applied and Computational Harmonic Analysis](https://doi.org/10.1016/j.acha.2005.07.001). For the coordinate readout here, two nonzero vectors with disjoint measured supports give a circle by changing their relative phase. Their orthogonality keeps the norm fixed. That normalization argument requires care for a general frame with a separately imposed norm.

The upper bound $\binom{2n-2}{n-1}$ for a space of dimension $n$ has two especially close precedents.

- [Huang, Lai, Varghese and Xu, Theorem 2.8, page 7](https://arxiv.org/pdf/1810.09061#page=7) give the same number as $\prod_{j=0}^{n-2}(n+j)/(1+j)$ for the nonempty zero-dimensional lifted solution set they study. See also the [published chapter](https://doi.org/10.1007/978-3-030-57464-2_6). They use the degree of the rank-one variety.
- [Haagerup, Lemma 5.1 and Theorem 5.3](https://arxiv.org/pdf/0803.2629#page=14) obtains the same central binomial coefficient as the multiplicity of a complex bilinear map in prime length. Setting the second vector equal to the conjugate of the first gives coordinate and Fourier intensities. Multiplicity of complex solutions differs from a count of distinct physical rays. [Zhou](https://arxiv.org/pdf/2608.06335#page=2) studies the disjoint-support obstruction at composite lengths.

Here interpolation gives the bound uniformly over the nonzero data of a fixed measurement with no disjoint-support pair. A polynomial on a phase-fixed fiber reduces to degree at most $n-1$ in $n-1$ affine variables. The dimension of that polynomial space gives the count. The number itself has a clear precedent.

**Almost every ray is a separate question.** [Evans and Lai](https://doi.org/10.1016/j.laa.2019.11.001) describe the real Gram invariant for recovery up to conjugation. [Rong, Wang and Xu, Theorem 4.9](https://arxiv.org/pdf/1707.09112#page=20) study generic matrix measurements. [Gortler, Healy and Thurston, Corollary 2.36](https://arxiv.org/pdf/0710.0926#page=15) and [Xu, Theorem 2.6](https://arxiv.org/pdf/2608.15003#page=5) illustrate related parity arguments. Here $n$ is the number of drawings and the manuscript selects actual common-axis outcomes on a solid system. The known physical norm and nonzero Gram overlaps remove competing sign choices almost everywhere. With both rays in the matching space the optimum up to conjugation is zero for $n=1$, two for $n=2$ and $2n-1$ for $n\ge3$. This leaves room for the exceptional circle above.

## One prescribed product basis

A setting specifies one local axis per spin. Repeated preparations yield a joint probability table. A single run gives just one string of outcomes.

**Compression is an established principle.** [Řeháček et al.](https://doi.org/10.1103/PhysRevLett.103.250402) show how commuting projectors can induce an informationally complete measurement on a known subspace. [Heinosaari, Mazzarella and Wolf](https://doi.org/10.1007/s00220-013-1671-8) give operator-space dimension and injectivity criteria. [Shu, Theorem 2](https://arxiv.org/pdf/2112.13052#page=3) gives the compressed-effect test. In [Weaver’s terminology](https://arxiv.org/pdf/1601.01259#page=3), the desired subspace is a quantum clique for the diagonal algebra. General existence results let the subspace vary. Here the matching space is prescribed and only local rotations of the physical spins are available.

[Stricker et al.](https://doi.org/10.1103/PRXQuantum.3.040310) demonstrate single-setting tomography using extra levels for local generalized measurements. [Oren et al.](https://arxiv.org/abs/1704.06695) use an enlarged space and low-rank reconstruction. The [valence-bond shadows proposal by Lawler, Gyawali and Martin](https://meetings-archive.aps.org/smt/2026/mar-j40/2/) describes a random walk and coherence witnesses in the spin-zero sector. The present theorem uses two outcomes per spin, no auxiliary levels and no rank promise within the matching span.

**Where the discrete problem enters.** Products of spinor brackets occur in [classical invariant theory](https://math.stanford.edu/~vakil/files/hmsv2-121109.pdf#page=2). With freely variable spinors, edge values on a bipartite graph form selected entries of a rank-at-most-two matrix after a change of coordinates. [Király, Theran and Tomioka, Theorem 44(ii)](https://www.jmlr.org/papers/volume16/kiraly15a/kiraly15a.pdf#page=25) put all algebraic circuits inside the 3-core, empty on a finite honeycomb chart. This explains independence with continuous inputs. Restricting each site to two orthogonal outcomes can destroy it. For instance, assigning perpendicular Pauli axes across every edge makes every single drawing give the same uniform law.

The distinction is also visible in the [double-dimer model](https://arxiv.org/pdf/1404.3317#page=2) and in [componentwise products of linear codes](https://arxiv.org/pdf/1312.0022#page=3). Real rows see the sums of matrix entries with a common doubled edge multiset $P+Q$. Let $D$ count those multisets. Complex rows can distinguish all $n^2$ ordered pairs. The prescribed binary evaluations must retain the respective dimensions, including at outcomes where individual edge amplitudes vanish.

| Pattern on the chart | What the complete law determines within the matching span | Selected probabilities at trace one |
|---|---|---|
| All right sites use $Z$. Left sites use $X$ on odd rows and $Z$ on even rows. | Every real product probability | $D-1$ |
| Right sites use $y-x$ modulo three and left sites use $y-x-1$. Read residues $0,1,2$ as $Z,X,Y$. | Every complex density operator | $n^2-1$ |

**Remove the support promise.** Dephasing in the measured product basis preserves every outcome of that basis. The manuscript proves the stronger obstruction that even two fixed product bases fail against unrestricted rivals when $n\ge2$. Three suffice by adjoining uniform $Z$ and $X$ settings to the patterned Pauli basis. The separate $n^2$ scalar count for nonempty systems allows one aggregate leakage test formed from two tables.

## Phase retrieval beyond the graph

[Conca, Edidin, Hering and Vinzant](https://doi.org/10.1016/j.acha.2014.06.005) give the generic $4d-4$ complex phase-retrieval result. [Kim’s preprint](https://github.com/rkka02/phase-retrieval-4d-5/blob/main/paper/main.pdf) studies $4d-5$, develops the polynomial separation method used here and asks in section 10 whether 26 rank-one measurements suffice in dimension eight. The release extends the construction through conditions that survive deletion and replacement of probes. It proves existence of 26 distinct polynomial evaluation points in dimension eight. The same count is attainable by measuring selected product outcome probabilities on three qubits. The unrestricted minimum in dimension eight is left between 24 and 26.

- Write $\alpha(j)$ for the number of ones in the binary expansion of $j$. The construction gives $4d-6$ measurements if $\alpha(d-1)\ge3$, and $4d-7$ for $d=4r+4$ with $\alpha(r)\ge2$. These are existence results. They supply no uniform noise guarantee.
- The converse classification for $4d-6$ when $d>4$ invokes [Wang and Xu, Theorem 5.2](https://arxiv.org/pdf/1605.08034#page=27) on Hermitian measurements and the spinor obstruction in [Kim, Theorem 7.3](https://github.com/rkka02/phase-retrieval-4d-5/blob/main/paper/main.pdf). The formal statements retain the external hypotheses.
- On the 50-site patch, give all real product probabilities for free and count additional fixed scalar product probabilities for a pure matching target against any pure rival. Write $M$ for the least size of a sufficient list. Restricting the probes to the prescribed horizontal line on the product curve requires 1,357. The discrete Wronskian argument has a precedent in [Mukhin, Tarasov and Varchenko](https://doi.org/10.1007/s11005-011-0521-x). Allowing other product probes gives **$1190\le M\le1353$**. Raising the lower endpoint to 1,341 uses an external obstruction to a nonsingular bilinear map via [Adem’s immersion criterion](https://boletin.math.org.mx/pdf/2/13/BSMM%282%29.13.95-104.pdf) and [Davis and Mahowald](https://doi.org/10.2307/1997791). The gap remains open.

## Which marginals identify a state?

[Chiribella, D’Ariano and Perinotti, Lemma 17](https://arxiv.org/pdf/0908.1583#page=17) give a real pure-versus-mixed discrimination result. [Teng et al., Appendix D.2](https://arxiv.org/pdf/2406.00193#page=39) treat random local $X/Z$ data for real pure states. [Carmeli et al.](https://doi.org/10.1088/1751-8113/47/7/075302) and [Baldwin, Deutsch and Kalev](https://arxiv.org/abs/1605.02109) explain how the positive and negative eigenvalues of invisible differences govern bounded-rank tomography. [Hardy and Wootters](https://doi.org/10.1007/s10701-011-9616-6) track the parity of imaginary factors. [Ma et al.](https://doi.org/10.1103/PhysRevA.93.032140) and [Li, Sun and Zeng](https://arxiv.org/abs/2610.12320) study selection of Pauli observables.

The question here fixes one cover with $k\ge1$ rings and supplies **all** reduced densities up to a given number of physical sites. For targets supported on that cover with rank at most $r$ and arbitrary physical rivals, the exact threshold is $2k+\min\{k,1+\lfloor\log_2r\rfloor\}$. An extra bound on the rank of the entrywise real part can lower it. The proof combines an inertia estimate based on the least number of $Y$ factors with the physical cost of encoding each logical Pauli operator on six spins.

The two-dimensional ring space has a precedent in [Caspers, Emmett and Magnus](https://ris.utwente.nl/ws/files/7046773/majumdar.pdf#page=2). [Tsunetsugu](https://arxiv.org/pdf/cond-mat/0103231#page=2) studies conjugate chiral singlets, and [Walck and Lyons](https://arxiv.org/abs/0808.0859) study marginal ambiguity for GHZ states. To test sharpness here, take the positive and negative parts of an explicit logical difference. They meet the rank budget and agree on every marginal one site below the threshold. The upper proof must also rule out leakage into the rest of the physical spin space.

## Testing with finitely many copies

Two experiments illustrate why exact identifiability and sample cost require separate arguments.

**A fixed pattern and two drawings.** For distinct drawings $P,Q$, let $d$ count the north bonds belonging to exactly one of them. Under the prescribed Pauli pattern the equal-prior error for $(|P\rangle\pm i|Q\rangle)/\sqrt2$ from $N$ independent copies is $\tfrac12(1-2^{-1-d/2})^N$. Some outcomes reveal the sign perfectly. All other outcomes give identical likelihoods. The overlap of these two states has magnitude $|\langle P|Q\rangle|$. This formula only evaluates the stated experiment.

**An orthogonal pair with adaptive measurements.** [Walgate et al.](https://doi.org/10.1103/PhysRevLett.85.4972) show how local operations and communication distinguish two orthogonal pure states. [Gupta, He and O’Donnell](https://arxiv.org/pdf/2506.11355#page=3) give both efficient adaptive certification and lower bounds under restrictions. [Senge’s separate report](https://github.com/ssenge/LAIF/blob/eed24c0d3138b37a92e6788444067fa6929f9f9c/laif/xyz-measurement-certification-lower-bound/README.md) treats a rotated product cat under adaptive finite-alphabet measurements. [Goldar et al.](https://arxiv.org/abs/2604.26043) study the benefit of adaptation between copies in structured tomography.

Here $k$ simultaneous Clar hexagons support a particular pair of orthogonal real matching states. Even allowing adaptive Pauli measurements on individual spins, with interleaving across a finite pool of copies and each spin used once, the copy cost of testing this pair at success probability at least $2/3$ is of order $\sqrt{k+1}\,\lambda^{-k}$ for both a cap and the expected number of copies used. The constant $\lambda<1$ depends on the alphabet. The reduction to two Bernoulli laws explains the [Chernoff exponent](https://www.jstor.org/stable/2236576) and the [large-deviation prefactor](https://doi.org/10.1214/aoms/1177705674). With continuously variable real axes, four rounds suffice on one copy. The sharp Pauli upper bound concerns this pair. The corresponding lower bound also applies to reconstruction guarantees strong enough to distinguish it.

## Limits of this audit

The search followed primary articles, preprints and their references across chemical graph theory, dimer models, phase retrieval, matrix completion, spin measurements, tomography and statistical testing. The comparisons above identify where hypotheses and measurement resources differ. Coverage of recent, paywalled and non-English work is incomplete. Preprint statements and conference abstracts carry their own limits. Neither a literature search nor machine checking establishes historical priority or independent peer review.

The model uses ideal labelled spin probabilities. It supplies no molecular Hamiltonian, experimental aromaticity measurement, stability prediction or synthesis result.
