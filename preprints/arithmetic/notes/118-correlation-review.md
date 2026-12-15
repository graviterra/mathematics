# TetraStereo research review and an arithmetic use of pair correlations

Astra Ultra review and separate arithmetic verification • 14 December 2026

The question was whether discoveries made in the original TetraStereo project since the side conversation began could change the arithmetic work. Two transfers stood up to direct tests. The constructive one is the pair reconstruction below. The adversarial one gives [two different centers with the same measurements](117-matrix-ambiguity.md). Both are deductions in this side investigation. The manuscripts that inspired them do not state these factoring results.

## 1. What the review covered

The review covered the TetraStereo project, its standalone Stereolib library and its six-vertex manuscript. See the [published collection](https://github.com/graviterra/mathematics/tree/71ca2fe8e232cf4b6da2a2abc4e7b2f3e5893347) for the later edition. The guide mathematics.md, lines 26–49, covers 78 PDFs and 90 top-level papers or guides in 219 groups across 18 subjects. The groups include familiar results, examples, conjectures and open questions. In the working table `novelty-review.csv`, 210 entries were unassessed. The numbers do not establish historical novelty.

At 15:12 Pacific on December 14 the two locations together had 88 distinct standalone PDF note names, totaling 1,250 pages. Their date distribution was as follows.

| December 2026 | 10 | 11 | 12 | 13 | 14 |
|---|---:|---:|---:|---:|---:|
| Notes | 11 | 7 | 22 | 26 | 22 |

The ten additions to the earlier library were nonnested, joint, seam, mate, centers, triples, lengths, reslift, nine and sixth. The live docs/papers/ sources contained 831 TeX and 207 Markdown files including chapters, wrappers and replay guides. The reviewer counted 308 with December 13 modification times and 298 with December 14 modification times. The manuscript guide was newer than the top-level documentation guide.

The reviewer extracted and screened the full text of all 88 standalone notes, read their openings, reviewed the catalog and 219 claim headings, and read selected proofs and scope statements closely. The 89 top-level live Markdown articles, 13 library companions and 62 older validation Markdown files were screened at heading or search level. This was a corpus-wide search with selective close reading. It did not include a line-by-line proof audit of 1,250 pages, Lean builds, large evidence replays or an external priority investigation. Scratch material, operational histories and redundant package copies were excluded. The source repository was read only.

## 2. What changed and where to look

The paths in this section are relative to docs/papers/ring-motion-manuscript/ unless indicated otherwise.

* **A resolved classification gap.** In sixth-replay.md, lines 7–28, the conclusion for dimension nine is that exactly the finite abelian groups on at most five generators occur as empty-simplex quotients. This updates the earlier gap in lengths-replay.md and nine-replay.md. For ten labels in $(\mathbb Z/n)^3$ with repetition allowed and at least two labels used, the worst minimum support of a length-$n$ zero sum is two for even $n$, three for odd multiples of three, six for 19 or 31 and five otherwise. The proof relies on a classification, finite computations and symbolic reductions. Classification of every extremal nine beyond 419 is separate.
* **Alignment under a common action.** In intrinsic-cyclic.tex, lines 30–54 and 111–118, correlations through order four recover registered binary features up to a common cyclic translation. In dihedral-replay.md, lines 7–11, the recorded sharp worst-case orders for rational populations are 10 in general, 8 at odd length and 4 at odd prime-power length. These are bounds on how many entries participate in a correlation. They require the appropriate full set of correlations and say little about the computational cost of producing it.
* **The same readings can support different models.** The seven-site classification in seven-replay.md, lines 7–17, has three families with identical reading multiplicities. In docs/papers/matched-sign-probes.md a nonzero reading determines a location for one further distinguishing measurement, while the best fixed plan needs three. The zero reading admits no distinction. In mate-replay.md and seam-replay.md, the results about unpaired arms and real versus binary solutions depend on the specified hypotheses. They do not settle every paired system.
* **Counting and existence differ.** In centers-replay.md and triples-replay.md, lines 7–23, an eight-sign relation needs three hidden signs for existence and four for unique witnesses. At the lower cost 64 legal words have 92 lifts with 28 unavoidable doubles. The classification of minimum solutions covers three through six disjoint triples. The general uniqueness statement has additional conditions beyond that range. This matters whenever a proposed reconstruction counts witnesses to infer an underlying number of objects.
* **Carries and residue choices.** In monophase-replay.md and nonnested-replay.md, lines 7–17, the conclusions on binary counters and the three-quarter threshold require the specified path coverage and tie conditions on real subset sums. In reslift-span.tex, lines 21–44, the identity $L_S=L_A+mL_S$ uses representatives from every occupied residue class of the integer points in one fixed convex set. The divisor hyperbola does not satisfy this convexity assumption. None of these results immediately supplies the hidden bases of the carries in [the binomial test](01-signatures.md).
* **Wrapped counts.** In joint-invisible.tex, lines 32–73, the sign covariance calculation folds a binomial row into residue classes on a circle. Its strict decrease result uses the exact walk. [Note 117](117-matrix-ambiguity.md) tests how much would survive if we retained short modular summaries and local recurrences alone.

These are project results with their own evidence boundaries. Their transfer here does not certify a chemistry claim or a universal factoring algorithm.

## 3. A conditional reconstruction from pairs

Let $M>1$ be odd. For every proper divisor $1<d<M$ of bit length $h$, write $d_j$ for its bits, least significant first. Define
$$
 a_t(d)=\sum_{j=0}^{h-1-t}d_jd_{j+t},\qquad
 A_{h,t}(M)=
 \sum_{\substack{d\mid M,\ 1<d<M\\\operatorname{bits}(d)=h}}
                         (M/d)a_t(d)\pmod M,\qquad 0\le t<h .
$$
These are unnormalized cyclic pair correlations after zero padding to length $2h$. The weights use ordinary integer division. They have a specific purpose. At a prime, the weights of competing primes vanish, while the weight of that prime retains exactly one missing power.

**Theorem.** An oracle supplying these residues suffices for deterministic factorization with polynomial overhead, including on nonsquarefree inputs. Conversely factoring suffices to supply the measurements actually required at the first occupied band and the preceding empty bands. No efficient evaluator of the unrestricted sums is assumed.

Ask for the first $h\ge2$ with $B=A_{h,h-1}\ne0$. A nonempty band of shortest divisors contains only primes because a proper prime factor of any composite divisor has strictly fewer bits. Since the two endpoint bits are one, $a_{h-1}=1$. At $p^e\parallel M$ in this band, the term $M/p$ has valuation $e-1$ and every other term has valuation at least $e$. Every prime power outside the band divides the sum. Hence
$$
                  M/\gcd(M,B)=\prod_{p\text{ in this band}}p .
$$
In particular the first nonempty band cannot give zero. If no band occurs below the bit length of $M$, then $M$ is prime. Otherwise a proper gcd splits $M$ and we recurse.

The remaining case has $B$ a unit. Then $M$ is squarefree with every prime in the same band. For each $t$ and $0\le c\le h$ compute
$$
                        \gcd(M,A_{h,t}-cB).
$$
At $p$ the ratio $A_{h,t}/B$ is $a_t(p)$, which lies between zero and $h$ and is less than $p$. A difference between any two lists therefore gives a proper split.

If all lists agree, let $\operatorname{rev}_h(p)$ reverse the $h$ digits. Multiplying out the binary expansions gives
$$
 p\,\operatorname{rev}_h(p)
   =2^{h-1}a_0(p)+\sum_{t=1}^{h-1}
         (2^{h-1+t}+2^{h-1-t})a_t(p).
$$
This value is the same for every prime of $M$. Any other prime $q$ must divide $\operatorname{rev}_h(p)$. Both numbers have $h$ bits, so they must be equal. Thus there are at most two distinct primes. In the composite case $M=pq$ and $B=p+q<M$ as an ordinary integer. The quadratic with that sum and product yields both primes.

There are at most quadratically many pairs $(h,t)$ per call, with at most linearly many nodes in the original bit length. The procedure needs neither a primality filter in the measured quantity nor an orientation marker in the binary words. The endpoint lag identifies a band. The integer multiplication identity resolves the remaining reflection ambiguity.

## 4. Independent check and limits

For $M=143$ the first band has $h=4$, list $(72,24,24,24)$ and $B=24$. The two primes 11 and 13 are reversals and the quadratic separates them. For $M=391$ the list is $(114,34,34,17,40)$ at $h=5$. Here $\gcd(391,34)=17$.

The reviewer tested all odd $M$ from 3 to 99,999 against trial division. A separate run [grouped by bit length](pair-bands.csv) reproduced all 49,999 outcomes. There were 39,904 immediate band splits, 487 correlation splits, 17 quadratic cases and 9,591 prime exits. The second run requested the full list at each visited band, totaling 1,409,419 scalar measurements with cached nodes. Either implementation explicitly supplies the divisor data by an exponential procedure.

For semiprimes alone the endpoint lag already suffices. It either isolates a prime or gives their sum. The additional correlations address many primes in the same band. They change the amount of information needed for **decoding**. The outstanding question is how to **obtain** it without enumerating divisors or their candidates. A universal polynomial-time solution of the original predicate has not followed from this review.
