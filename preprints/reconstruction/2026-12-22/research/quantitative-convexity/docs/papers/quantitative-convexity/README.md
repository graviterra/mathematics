# Quantitative convex geometry under independent composition

**Graviterra · Research notes and Lean proofs**

A word $p$ counts how often each probe is used. One alternative stays fixed across the entire word, its scores add, and a family reports the maximum total. This leads to two different kinds of question. How much of the numerical score table do measurements determine? How much freedom remains if we retain only the closure, the rule saying which labels can be added without changing observations?

These notes extend the independent composition project. They address four questions and give one theorem connecting the results on margins and mixtures. Each note links the corresponding Lean statements. The earlier classification, adaptive reconstruction problem and unrestricted shelling problem keep their original scopes.

## Where to start

**[Recovering two profiles](pair-panels.md)** gives an exact experimental design. Suppose both profiles lie in $[0,B]^d$, $d\ge2$, and each leads the other by at least $g$ on some coordinate, with $0<g<B$. The least size of a fixed panel is $d^2$ and the least maximum integer word length is $1+\lceil B/g\rceil$. The same panel attains both. At this length the required directions are forced, and with $e$ erasures and $s$ arbitrary errors the exact cost is $d^2(e+2s+1)$. A decoder and a sharp local stability bound accompany the count.

**[How many rivals can hide a large margin?](margin-entropy.md)** gives two finite bounds with the same entropy term. Suppose each rival-minus-candidate row has range at most one. To lose $xd/(4N)$ per copy when replacing real frequencies by words, $0<x<1$, the number of rows must satisfy
$$
\log m\ge d I(x)-\sqrt d\,\operatorname{artanh}(x),\qquad
I(x)=\tfrac12((1+x)\log(1+x)+(1-x)\log(1-x)).
$$
For $d\le2N+1$ and $d(1-x)\ge8$, every integer $m>8d^9\exp(d I(x))$ suffices. The construction works against all lengths through $N$. It allows repeated rows. The exact finite optimum remains open here.

**[Mixture certificates and the first excluded cost](mixture-fibers.md)** uses a different normalization. Bound the sum of positive shortfalls of each rival by $B$. If the candidate is hidden through integer cost $N$, one mixture comes within $B/(N+1)$ per unit cost. For $B>0$, equality requires a unique maximizing direction. Scaled to cost $N+1$, it is an integer word using at least one probe exactly once. Every such word can occur. The proof also describes all targets admitting a mixture robust to prescribed changes in its weights.

**[One length can certify a protected mixture](joint-certificate.md)** combines the rounding and separation theorems. Each word may have a different blocking rival. If the winners cover their individual range allowances on the transformed table, a single mixture works for every allowed perturbation. This sufficient test uses a single length and depends on the number of rivals.

**[The cost of fixed labels](auxiliary-dimension.md)** deals directly with convex geometries. At most $8km+6$ fixed points in $\mathbb R^{k+2}$ carry $2^{m^k}$ distinct labelled closures for positive integers $k,m$. Selecting a set $S$ of cells costs exactly $|S|$ auxiliary points. Allowing $s$ errors in specified grouped queries reduces the optimum to $\max(0,|S|-s)$. The competing auxiliaries can move freely. The labels must stay fixed.

## Verification

[Replay guide](verification.md) · [Lean sources](../../../TetraStereo/Replication)

The 23 new modules passed bounded builds and kernel replay. The 85 distinct axiom reports use only standard Lean axioms. These results concern the stated mathematical models. They make no claim about the priority of these theorems, external peer review, or applicability to a physical experiment.
