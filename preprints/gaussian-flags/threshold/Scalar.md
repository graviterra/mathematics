# Which axioms could force continuity?

Even exact product distances, agreement on all chains of positive indicators and valid two-variable Gaussian laws do not by themselves force [the median condition](Median.md).

For equal-block partitions let $a(P\mid Q)$ be the largest number of $P$ labels appearing inside one cell of $Q$. Set

$$
 D^2(P,Q)=\log_2\big(a(P\mid Q)a(Q\mid P)\big),\qquad
 K(P,Q)=\tfrac12(H(P)+H(Q)-D^2(P,Q)).
$$

Each directed multiplicity is submultiplicative through any intermediate partition by counting the intermediate labels. Thus even $D^2$ satisfies the triangle inequality. It vanishes only for the same partition, and adds exactly on independent products of pairs since the maxima multiply. It is invariant under relabeling. It gives the entropy difference on nested pairs and the sum of entropies on independent pairs. Moreover $0\le K(P,Q)\le\min(H(P),H(Q))$. For the upper bound, the number of labels of $P$ is at most $a(P\mid Q)$ times the number of labels of $Q$, and conversely. So each pair separately permits the centered Gaussian law of covariance $K$ with the prescribed variances, and chains of positive indicators admit their usual common law.

For distinct fair questions both multiplicities are two. The covariance is always zero, even for arbitrarily small positive disagreement.

**The missing constraint is visible in a small test.** Take independent uniform eight-label coordinates $P,Q$. Let $R$ read the pair exactly outside a fixed two-by-two square and return a uniformly chosen label from that square inside it, using an independent four-point spectator. All 64 labels of $R$ are equiprobable. In either direction the maximum multiplicity for $R$ against the full pair is four. For $R$ against $P$ the two multiplicities are ten and two, and likewise for $Q$. Therefore

$$
 K(R,(P,Q))=4,\qquad
 K(R,P)+K(R,Q)=9-\log_2 20>4.
$$

That violates superadditivity for the disjoint sum. This example rules out a proof from the listed scalar laws alone. It supplies no counterexample to the full uniform axioms.
