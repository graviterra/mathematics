# Reconstruction under affine pooling — prior work and the claim boundary

## Assessment

The strongest apparent contribution is the combination of an unbounded sequence of **exact first separating orders** for affine, color-blind measurements on cyclic binary words, a minimum orbit distance of four, and persistence of every finite sequence of orders on common ring lengths. The finite-difference, averaging, gluing and signed-cycle arguments have important precedents. Historical priority for the combination remains unverified.

The review examined work on cyclic decks, reconstruction under group actions, hypercube reconstruction, signed-graph switching, parity constructions, and invariant orbit recovery. Search terms included affine action, cyclic multiplier, holomorph, necklaces, higher-order correlations, k-deck, reconstruction number and switching. I used primary articles, author manuscripts, publisher abstracts and formalization documentation. Sources available only as abstracts support only the claims stated there. This is a targeted review, without a complete citation-index search or independent reviewer.

## 1. Which version of the cyclic reconstruction problem?

For a set X in the additive group of integers modulo n, a translation deck records how often each chosen small shape T satisfies a + T ⊆ X. The identity of the relative displacement pattern T is retained. Our count averages over both starts and steps, including nonunits. An invertible change of generator permutes the steps, and a global color exchange preserves even parity. This changes which distinctions the data retain.

* F. Alberto Grünbaum and Calvin C. Moore studied discrete diffraction, cyclic positions and higher invariants in [The use of higher-order invariants in the determination of generalized Patterson cyclotomic sets](https://doi.org/10.1107/S0108767394009827) (1995). Their circle of equally spaced candidate positions gives a physical motivation for the binary model. A diffraction experiment does not in general implement the uniform affine pooling assumed here.
* Luke Pebody's [The Reconstructibility of Finite Abelian Groups](https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/abs/reconstructibility-of-finite-abelian-groups/AC34CE37E4EADC905C023A24E93C9951) (2004) gives, in particular, a six-deck upper bound for cyclic sets up to translation. His [Reconstructing Odd Necklaces](https://doi.org/10.1017/S0963548306007875) (2007) evaluates the set reconstruction number for odd cyclic groups. The word “necklace” here needs the group action specified.
* Tamás Keleti and Mihail N. Kolountzakis characterize when three-point data determine every cyclic subset and also study typical behavior in [On the determination of sets by their triple correlation in finite cyclic groups](https://arxiv.org/pdf/math/0603415) (2006). See the introductory definitions and main theorem. The distinction between every input and a typical one is essential here.

The new six-site counterexample is consistent with the six-deck upper bound. For a simple demonstration, the pattern at a specific displacement d and the pattern at a unit multiple of d are recorded at different addresses in the translation deck. Averaging over all steps identifies such alternatives. Although the target equivalence under affine transformations is also coarser, the construction proves that the extra information loss can win.

## 2. Reconstruction under a larger group

The combinatorial tradition includes N. Alon, Y. Caro, I. Krasikov and Y. Roditty, [Combinatorial Reconstruction Problems](https://doi.org/10.1016/0095-8956(89)90016-6) (1989), and A. J. Radcliffe and A. D. Scott, [Reconstructing subsets of Zₙ](https://people.maths.ox.ac.uk/scott/Papers/reconzn.pdf). These provide background for deck arguments and bounds depending on the acting group or modulus.

The closest general framework for the affine action is Radcliffe and Scott's [Reconstructing under group actions](https://people.maths.ox.ac.uk/scott/Papers/actions.pdf#page=13). Their Theorem 4 bounds multiset reconstruction for an action by a product involving a normal subgroup and its quotient under a local finiteness hypothesis. In the finite affine action, translations form a normal subgroup with the units as quotient. This helps explain why bounded complexity for translations does not immediately imply a uniform bound after generator pooling.

Their result is an upper-bound method. Applying it numerically here would require tracking precisely which deck convention, quotient action and color information are used. No numerical bound from that reduction is assumed in the Lean proof.

## 3. The closest lower-bound precedent

**Luke Pebody, [Set Reconstruction on the Hypercube](https://arxiv.org/pdf/1607.05675#page=3) (2017), Theorem 2 and Corollary 3.** These are the most important results to cite in a manuscript.

Pebody partitions two sets into corresponding pieces in separate cosets. If deleting any corresponding pair of pieces leaves translates, smaller decks agree. He constructs the obstruction using cosets whose total intersection is empty although deleting one requirement restores consistency. His hypercube result already shows that reconstruction order can grow without bound across groups.

Our [Mobile.blind](../lean/TetraStereo/Combinatorics/FourRiseMobile.lean) uses the same mathematical idea. Each monomial of degree below r misses one class. A generator change that confines the discrepancy to that class gives equality after averaging. Here the sites live on a single cyclic group, the acting subgroup consists of units acting by multiplication, and the classes distinguish patterns of zero coordinates under the Chinese remainder theorem. They need not be cosets of a subgroup of the additive ring.

The extra work is to preserve ambiguity after allowing all translations and global color exchange, then prove exactly when the ambiguity disappears. The upper bound uses the coordinate projection {−1,0,1} to force the translation, followed by a signed-cycle obstruction. The distance argument uses two disjoint copies of the witness. These steps need separate justification even if one starts from Pebody's deletion strategy.

## 4. Signed cycles and movable parity

The sign mechanism is classical. Thomas Zaslavsky's [Signed graphs](https://doi.org/10.1016/0166-218X(82)90033-6) (1982) develops switching. His [Petersen Signed Graphs, Proposition 4.1](https://people.math.binghamton.edu/zaslav/Tpapers/petersen.pdf#page=8) attributes the classification by cycle signs to Sozański and Zaslavsky. On a cycle, switching a vertex reverses the two incident signs. A path of switches moves an exceptional sign. The product of signs around the cycle is unchanged.

In this formalization a coordinate sign change is realized by a single unit of the cyclic ring. Switching a prefix moves the failed relation. The coordinate classes keep the sampled site's edge identity fixed. The switched cycle is encoded as ordinary occupied sites, with two opposite sites per edge. The theorem does not claim to discover the switching classification.

A separate analogy is the Cai–Fürer–Immerman construction for graph identification. See [An optimal lower bound on the number of variables for graph identification](https://pure.psu.edu/en/publications/an-optimal-lower-bound-on-the-number-of-variables-for-graph-ident/) and the [Cslib formalization of edge and walk twists](https://www.cslib.io/cslib-frontier/CslibFrontier/Foundations/Combinatorics/SimpleGraph/CFI/General.html). The common feature is the ability to move a parity defect away from locally inspected data. Logical variable count and polynomial measurement order are different resources. This proof establishes no bound for Weisfeiler–Leman refinement.

## 5. Invariant theory and measurement

A. S. Bandeira and collaborators connect invariant degree to statistical orbit estimation in [Estimation under group actions](https://arxiv.org/abs/1712.10163). Their observation model includes random group elements and Gaussian noise. Our comparison is exact, uses no noise distribution and assumes access to all specified counts. The present hierarchy alone gives no sample complexity for that statistical problem.

Dan Edidin and Josh Katz's [Orbit recovery from invariants of low degree in representations of finite groups](https://arxiv.org/abs/2503.00009) addresses generic recovery, including a degree-three result in the regular representation over infinite fields. The present examples concern particular sparse binary points of a permutation representation. Generic recovery results and exceptional high-order collisions can coexist.

## 6. What to claim and what to check next

A defensible manuscript claim is that the accompanying Lean development constructs, for the specified action and scanner, an explicit family of cyclic binary pairs of fixed minimum Hamming distance whose first separating order runs through every even integer at least four. It also proves that any finite sequence of these thresholds can coexist at one length and all its multiples.

I found no exact statement of that combination in the sources reviewed. That is insufficient for a priority claim. Before submission, a specialist should check the group reconstruction literature for the holomorph of a cyclic group, especially results expressed as reconstruction of permutation actions, affine decks and separating invariants on Boolean orbits. A second check should compare the linear number of marks and fixed orbit distance with lower-bound constructions for other actions. The most relevant mathematical question is how tightly the number of independent coordinate factors controls the upper bound.
