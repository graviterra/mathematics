# Publication assessment

**Michael J Reale, Ph.D. and ChatGPT Astra · Graviterra · 22 December 2026**

## Recommendation

Circulate *Sharp margins and integer delay under pairwise exclusions* for expert review first. The main theorem converts an optimization over all finite real gain tables into an attained minimum over vertex orders. It permits a different length limit on every pair and no lower bound on losses. The two-way loss exchange is the proof to emphasize. The order formula and its proof stand independently of the open question about strict wins with arbitrary positive entries.

A separate earlier paper, *One more copy*, already addresses reconstruction and the emergence of generators. Its 30-page source and PDF remain in the workspace at `output/replication-reconstruction/paper/article.tex` and `output/pdf/one-more-copy.pdf`. The present paper concerns the later weighted-graph problem. It is self-contained.

## What to claim in the graph paper

| Result | Assessment |
|---|---|
| Sharp common margin \(1/P\) over every legal table | Lead with this. The proof must explain why allowing extra columns and reciprocal losses cannot improve the optimum. |
| First strict win \(P\) with rowwise constant positive gains | Include as a second main conclusion. The integer residual can be less than one. The determinant calculation is what recovers the full lower bound. |
| Common absolute target \(t\) costs \(tP\) | State as a consequence of the margin theorem and its unit-score construction. This result allows unequal positive gains. |
| Unrestricted strict delay on weighted odd cycles and cliques with one heavier edge | Include. These are exact statements for heterogeneous families. The lower bounds apply to arbitrary winning words. |
| Priced equivalence and unbounded additive gaps from a single failure | Include. The numbers of rows and probe types stay fixed along the resulting sequence. The weights vary. |
| Balanced-row criterion | Include as the exact finite geometric formulation. The bound on distinct supporting words gives no explicit bound on multiplicities. |
| General unrestricted equality | Open here. No counterexample is reported. The 42-position count in the earlier six-vertex study passes necessary tests only. That example's actual minimum is 44. |

## Where the prior literature comes closest

Four independent searches covered games and positive systems, graph orientations, colored matchings and convex representations. Additional review checked the matrix change of variables, the matching reduction and the formal statements. This is a targeted search and internal review. It cannot establish priority or substitute for external mathematical refereeing.

* **A fixed game is already known.** [Hansen, Ibsen-Jensen and Miltersen, Lemma 17](https://arxiv.org/pdf/1007.1812v3#page=12) evaluate an affine version of the triangular table for complete support of constant weight. After reversing the indices their optimal frequencies are the geometric counts. [Veinott](https://doi.org/10.1016/0024-3795(68)90002-5) gives the relevant matrix sign convention. [Duan, Jafarpour and Bullo](https://arxiv.org/pdf/1905.05868#page=15) provide a cycle-gain explanation of the matching obstruction once the reciprocal products are at least one half. Our proof forces this threshold after the lattice reduction, then controls the cost on the whole graph while changing one pair.
* **Counting paths has substantial precedent.** [Wigderson and Yehudayoff, p. 35](https://www.math.ias.edu/~avi/PUBLICATIONS/WigdersonYe_ML2016.pdf#page=7) give the unit-weight recurrence with reversed arrows and take a maximum over vertices. [Gitter et al.](https://pmc.ncbi.nlm.nih.gov/articles/PMC3045580/) maximize sums of products along selected paths. [Hakimi, Schmeichel and Young](https://www.cs.ucr.edu/~neal/publication/Hakimi97Orienting.pdf) count reachable pairs. [Lécuyer et al.](https://arxiv.org/pdf/2203.04774) give the exact two-edge term at unit weight. [Bal](https://arxiv.org/pdf/2603.03087v2#page=16) relates the minimum directed two-edge count to the cut defect and odd-cycle packings. The paper's additional task is to get lower bounds from a legal winning word before an orientation has been given.
* **The complete graph of common weight is a priority hazard.** [Gyárfás, Conjecture 5](https://www.renyi.hu/~emlektab/booklet_1Beta.pdf#page=7) states the color-omitting matching problem. [Gyárfás, Sárközy and Selkow](https://www.renyi.hu/~gyarfas/Cikkek/160_coverbys.pdf#page=6) prove the graph case. [Bushaw et al.](https://arxiv.org/pdf/1209.2033v2#page=1) give the twelve-vertex case, and [Terpai](https://doi.org/10.37236/2324) treats the broader matching-size problem. [Gyárfás and Sárközy, p. 2](https://www.renyi.hu/~gyarfas/Cikkek/190_disc3.pdf#page=2) list the uniform assertion among proved cases. The inspected passage does not supply a proof or a specific general reference for that item. The implication for our uniform lower bound is given in Section 2. We make no claim to the uniform numerical threshold or to settling the general hypergraph problem. Clarifying the general attribution with a specialist would improve the historical record.
* **Separation and fractional matching are classical.** See [Alon, Huang and Sudakov](https://doi.org/10.1016/j.jctb.2011.12.002). Section 6 formulates the particular simultaneous marking constraints for all tested pairs, with repetitions and unequal budgets, and proves the converse realization.

None of the sources examined gave the full weighted extremum over legal tables, the exchange with fractional residuals, or the gap dichotomy. The 21 references in the paper distinguish background from results used for comparison. The mathematical proofs of the graph bounds do not assume the historical matching assertion.

## Other promising papers

1. **Next candidate — fixed support measurements.** For two profiles in \([0,B]^d\) with opposite coordinate leads at least \(g\), \(0<g<B\), the nonadaptive nonnegative panel needs exactly \(d^2\) measurements and the optimal integer length cap is \(1+\lceil B/g\rceil\). The mandatory directions and the sharp three-coordinate exception for larger families would support a separate paper. Compare the adaptive, signed-direction segment reconstruction of [Audet and Hare, §4.2](https://arxiv.org/pdf/1609.02928#page=13) and general orbit-separating filters of [Cahill et al.](https://doi.org/10.1007/s10208-024-09656-9). The model restrictions must stay in the title or abstract. These results have separate Lean records in the quantitative convexity and extensions folders.
2. **Strongest candidate awaiting proof review — auxiliary points after re-embedding.** The working note claims worst-case cost \(\Theta_d(rn^{d-2})\) in fixed dimension \(d\ge2\) for \(r\) target labels, allowing all labels to move. Compare [Kashiwabara, Nakamura and Okamoto](https://doi.org/10.1016/j.comgeo.2004.05.001), [Chalopin, Chepoi and Knauer, Corollary 34](https://arxiv.org/pdf/2405.12660#page=16), and the convex-zone bound of [Raz](https://arxiv.org/abs/1306.2104). The lower bound against every re-embedding is the decisive claim. The recorded pruning and fixed-grid checks do not establish it. Keep this out of the verified graph paper.
3. **Reconstruction and entropy.** The existing reconstruction manuscript has its own hypotheses and partial verification record. The separate margin-hiding estimates warrant a focused comparison with [sparse strategies](https://www.cs.ucr.edu/~neal/Lipton94Simple.pdf#page=3) and [approximate Carathéodory bounds](https://arxiv.org/pdf/2207.03614#page=4). Emphasize which word lengths are excluded, the quantification over real centers and the finite error terms. Identifying a familiar entropy function alone would be a weak publication claim.

## Before external submission

Obtain human review of the mathematical correspondence and historical attributions. Check the chosen venue's policy on AI authorship and disclosure. The working draft uses the requested shared byline and identifies ChatGPT Astra as an AI system. No external submission, posting or contact has been made.
