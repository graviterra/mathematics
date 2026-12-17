# A five-dimensional consequence of excluding 32

Suppose the [proposed four-dimensional argument](THIRTYONE.md) is accepted. Every affine hyperplane then has at most 31 old vertices. A five-dimensional example with a nonconstant affine functional taking at most three values has at most **93** vertices by slicing. With at most two values the bound is **62**.

We also obtain **114** under the same family hypothesis as [the earlier conditional bound of 115](../proof/weighted/parallel.md). In the generated affine lattice, consider each pattern consisting of one or two carriers separately. The nonvertex sites with exactly this pattern must number at most three or lie on a chord joining two original vertices. A carrier is an inclusion-maximal face with an ambient nonvertex lattice point in its relative interior.

Use the earlier geometric estimates with 31 replacing 32 only in the incidence and ternary budgets. The earlier fixed-center bound of eleven and the parallel-chord prices still apply. For a contradiction take $n\ge115$ in the specified family. The argument works at n itself, so there is no need for the family condition to pass to subsets. There are $M\ge6$ carriers by $33M\ge 2n-64+M$. Write H for the number of same-parity pairs with nonprivate midpoint. As in the earlier argument, use c,t,h,g,e for a carrier's private colors, vertices of those colors, private pairs, net ternary contribution and twice its allowance for degree corrections. Use s,d,p,r for the size, degree total, pair count and degree correction in a remaining color. The strengthened budgets are

$$
  \sum d+\sum t\le31M,\qquad
  56H+495\sum g\le264(274-2n)\quad(M\ge8).
$$

The second follows by the same averaging as before. The contribution of the old vertices to the count of occupied residues and those occupied outside a given carrier increases to at least $2n-31$.

For $M\le7$ retain $256n\le25040+612M$ from the earlier proof. For the other ranges, the following linear estimates replace its tangents. All follow from the same pointwise hypotheses.

| M | Remaining colors | Carriers |
|---|---|---|
| 8 | $492s-1212\le56p+60(d+r)$ | $1212c-432t-56h+495g-30e\ge1091$ |
| At least 9 | $285s-870\le56p$ | $870c-285t-56h+495g\ge749$ |

Summing at eight gives $1020n\le264\cdot274+32\cdot1212+8(31\cdot60-1091)=117272$. At nine or more, $813n\le264\cdot274+32\cdot870-749M\le93435$. At 115 the contradictions have margins of 28 and 60, respectively.

[Lean proof of the numerical implication](../lean/TetraStereo/Combinatorics/TernaryFrontier.lean) · [Focused build](../evidence/TernaryFrontier.log) · [Independent kernel replay](../evidence/114-replay.log)

The [prior unrestricted argument](../proof/BOUND121.md) gives 121 as a written bound. The step here does not dispose of all patterns with four or more sites. A unit configuration above 114 would have to contain such a pattern escaping the stated chord condition.
