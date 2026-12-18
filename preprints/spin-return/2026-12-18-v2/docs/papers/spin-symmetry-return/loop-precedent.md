# From permutation cycles to a ground-space character

**Literature audit for [When the spin returns, which symmetry comes back?](README.md) · 18 December 2026**

The closest computational precedent is a finite-cluster calculation by **Fukushima and Kuramoto**. They explicitly evaluate both ordinary moments and moments with an exchange inserted. The closest physical comparison in the sources reviewed here is the work of **Kumar and Soos**. They follow the lowest triplet and the lowest singlet of opposite site-inversion symmetry in frustrated chains. These precedents substantially narrow the claim one can make about the eight-site calculation.

## What a permutation counts

Let $U(p)$ permute the sites of $(\mathbb C^D)^{\otimes L}$. A product-basis label contributes to its trace exactly when the label is constant on each cycle of $p$. Hence $\operatorname{Tr} U(p)=D^{c(p)}$, counting one-cycles. For a spin-½ system with exactly $r$ down spins the corresponding trace is

$$
[x^r]\prod_{C\text{ cycle of }p}(1+x^{|C|}).
$$

Each cycle can be all up or all down. Already on four sites, permutations of cycle types $(3,1)$ and $(2,2)$ both have trace four on the full space. Their traces at two down spins are zero and two. Thus replacing the full cycle type by its cycle count before restricting magnetization can lose information. The cycles here belong to a **product of site permutations**. They need not be circuits of the exchange graph.

* D. C. Handscomb introduced [a Monte Carlo method for quantum systems (1962)](https://doi.org/10.1017/S0305004100040639) and [applied it to the Heisenberg ferromagnet (1964)](https://doi.org/10.1017/S030500410003752X). An explicit, accessible account is [A. J. F. de Souza, U. M. S. Costa and M. L. Lyra, §II, Eqs. (2)–(5), pp. 5–6](https://arxiv.org/pdf/cond-mat/0004176#page=5). It expands traces with an observable inserted, assigns weight $2^{c(p)}$ to an exchange word and explains how an insertion splits or joins cycles.
* [N. Fukushima and Y. Kuramoto, *High Temperature Expansion for the SU(n) Heisenberg Model in One Dimension*, p. 2, immediately after Eq. (6)](https://arxiv.org/pdf/cond-mat/0110550#page=2), compute $\operatorname{Tr}(H_\ell^m)$ and $\operatorname{Tr}(P_{ij}H_\ell^m)$ for a range of powers on finite clusters. [Fukushima, *A New Method of the High Temperature Series Expansion*, p. 5, Eq. (33) and following paragraph](https://arxiv.org/pdf/cond-mat/0212123#page=5), gives the normalized trace $n^{c(p)-\ell}$ and the effect of multiplying by a transposition. At $n=2$ each such step doubles or halves the unnormalized trace. A bond exchange can serve as a correlation probe even when it fails to commute with $H$.
* [B. Tóth's 1993 work on the ferromagnet](https://doi.org/10.1007/BF00739568) is a related probabilistic route. [D. Ueltschi, §2, Eq. (4)](https://arxiv.org/pdf/1211.4141#page=4), explains the loop weight and the distinction between the ferromagnetic and antiferromagnetic constructions. In a pure interchange process the closed time loops follow the cycles of the endpoint permutation. The signed expansion of a frustrated antiferromagnet used here needs no positive probability measure. A general loop with reversals requires separate treatment.
* In molecular spectroscopy, [R. Schmied and K. K. Lehmann, p. 1, function *CycleFactor*](https://arxiv.org/pdf/physics/0404095#page=1), compute nuclear-spin statistical weights from cycles and symmetry characters. Their formula includes nuclear exchange statistics. A site permutation in the distinguishable-site spin Hamiltonian carries no additional fermionic sign. Neither calculation by itself assigns a molecular electronic ground state.

## Which symmetry is being measured?

For spin-½, $\mathbf S_i\cdot\mathbf S_j=P_{ij}/2-I/4$ in units with $\hbar=1$. The full permutation algebra can generate a Hamiltonian even when very few individual permutations preserve the couplings. The global spin action commutes with all site permutations. The spatial group used to label an energy level must in turn preserve the Hamiltonian. The same spatial action must be used at both endpoints.

[P. Nataf and F. Mila, pp. 1–2, Eq. (1) and discussion of Young tableaux](https://arxiv.org/pdf/1408.5341#page=1), exploit the relation between the global $\mathrm{SU}(D)$ action and the symmetric-group algebra in exact diagonalization. This is the Schur–Weyl setting. [T. Ishino, R. Saito and H. Kamimura, *J. Phys. Soc. Jpn.* **59**, 3886–3897 (1990), abstract](https://doi.org/10.1143/JPSJ.59.3886), explicitly project fixed-total-spin functions onto irreducible representations of a commuting permutation group and discuss ground-state degeneracy.

For rings, [K. Bärwinkel, H.-J. Schmidt and J. Schnack, pp. 6–7, Eqs. (20)–(24)](https://arxiv.org/pdf/cond-mat/9906382#page=6), subtract adjacent magnetization dimensions and resolve translation sectors. In the present setting the same subtraction works for traces of any operator commuting with global spin. Each spin-$S$ multiplet contributes one copy at every magnetic weight $M=-S,\ldots,S$. Subtracting the trace at $M=S+1$ from that at $M=S$ isolates the trace on the spin-$S$ multiplicity space. [Bärwinkel, P. Hage, Schmidt and Schnack, p. 1](https://arxiv.org/pdf/cond-mat/0303386#page=1), also study translation quantum numbers of relative ground states on antiferromagnetic rings. A shift quantum number requires translation symmetry, which the chorded example lacks.

For a particularly close physical precedent, [M. Kumar and Z. G. Soos, p. 2, discussion of $E_m$ and $E_\sigma$](https://arxiv.org/pdf/1309.7542#page=2), treat finite antiferromagnetic systems with a singlet ground state. They track the magnetic gap to the triplet and the energy of the lowest singlet of opposite site-inversion parity. Their singlet degeneracies and excited-state crossings already show why one must specify the levels being compared. In the chorded ring the triplet itself occupies the ground space over an interval. The two lowest singlets can exchange order **above that triplet**. The two sweeps test whether that happens before the ground spin returns.

## How to isolate the bottom of the spectrum

For a finite Hermitian $H$ and a commuting symmetry $U(g)$, write $\chi_E(g)=\operatorname{Tr}(U(g)P_E)$ with $P_E$ the full spectral projector. Then

$$
\operatorname{Tr}\!\left(U(g)e^{-\beta H}\right)
=\sum_E e^{-\beta E}\chi_E(g)
=\sum_{m\ge0}\frac{(-\beta)^m}{m!}\operatorname{Tr}(U(g)H^m).
$$

This identity gives a direct challenge to a broad novelty claim. [L. Chen, H.-X. Wang, L. Wang and W. Li, p. 2, discussion of Fig. 1(i)](https://arxiv.org/pdf/1708.04034#page=2), explicitly insert a spatial reflection in a thermal trace. [W. Tang, X. C. Xie, L. Wang and H.-H. Tu, §§II–III](https://arxiv.org/pdf/1805.01300#page=2), discuss the lattice reflection and apply Klein-bottle methods to XXZ chains. At fixed finite size, multiplying the displayed trace by $e^{\beta E_0}$ and taking $\beta\to\infty$ gives the ground character. Dividing instead by the ordinary partition function gives the character **per ground dimension**, which loses overall multiplicity. This fixed-size limit is an elementary consequence of the spectral expansion. It differs from the scaling limit used to extract a conformal entropy.

The finite calculation uses a polynomial instead. [T.-C. Yen, R. A. Lang and A. F. Izmaylov, p. 3, Eq. (8)](https://arxiv.org/pdf/1905.08109#page=3), describe spectral projection by Lagrange interpolation. Recovery of spectral support from scalar moments also has classical antecedents in Prony's method. See [S. Kunis, T. Peter, T. Römer and U. von der Ohe, pp. 1–2](https://arxiv.org/pdf/1506.00450#page=2), for an annihilating polynomial followed by a Vandermonde solve. Their introductory formulation uses nonzero nodes and two-sided moments. Here only nonnegative powers are required, and zero energy is allowed.

In fact, ordinary moments through order $N$ already determine the characteristic polynomial of an $N$-dimensional matrix by Newton's identities. Given its distinct roots, interpolate a polynomial equal to one at $E_0$ and zero at every other root. Its degree is at most $N-1$. Applying its coefficients to the twisted moments recovers the entire ground character, including degeneracies. This alternative is why the ordinary-moment bound $2N-1$ in the [residual test](README.md) should be described as sufficient. The residual test certifies a candidate directly without first listing every other root. Neither route promises favorable scaling or numerical stability.

## Defensible scope

The sources establish cycle weighting, inserted exchange traces, spatially twisted thermal traces, projection within fixed spin and comparisons of low levels by parity. For a finite group, equivalence by equality of complex characters is also [standard representation theory](https://ocw.mit.edu/courses/res-18-012-algebra-ii-student-notes-spring-2022/mit18_702s22_lect4.pdf#page=4).

The specific contribution documented here is the combination of a finite ordinary-moment certificate with permutation-derived symmetry traces and a comparison of **whole endpoint ground representations** under a fixed group. The paired eight-site calculation illustrates the distinction between a singlet returning with its original parity and a different singlet taking its place. The cited works do not establish priority for this particular combination or example. The search covered the primary texts and abstracts linked above, with page numbers referring to the linked PDFs. It cannot exclude an equivalent construction elsewhere. The Lean statements, independent finite computations and physical interpretation have separate scopes, detailed in the [research note](README.md).
