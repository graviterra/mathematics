# The missing variability must persist after observing a pair sum

Assume the finite signed frame hypotheses of [the scale obstruction](ENTROPY.md) and $D_n\to0$, with positive singleton laws converging weakly to $\nu$. Use independent $a,b,c$ of law $\nu$, and put $h=a+c$, $F=a+b+c$. Assume finite second moments of $\nu$, as holds for a sequence with uniformly bounded centered second moments and bounded means.

For every Borel set $S$ of positive $F$ probability, write $\Pr_S$ and $H_S$ for probability and entropy after conditioning on $F\in S$. For $m\ge 2$ an integer,
$$
 \liminf_{w\downarrow0}
 \frac{H_S(\lfloor a/w\rfloor\mid h)}{\log_2(1/w)}
 \ \ge\ \frac{\Pr_S(a>c)/16-4/m}{\log_2 m}. \tag{9}
$$

Even knowing the exact value of the pair sum must leave positive lower information dimension whenever the conditioning allows distinct pair entries. In particular the limit has **at most one atom**. An atomless limit satisfies (9) with right side $31/12288$ for $m=4096$, which exceeds $1/400$. This is a written necessity argument. It does not rule out a Gaussian law.

## 1. Restricting rank to a total-score event

Keep the notation $A,B,C,U,V,X,Y,Z$ of [the scale obstruction](ENTROPY.md). Use a fixed finite interval partition of the $a,c$ coordinates with boundary points of zero $\nu$ mass. First take $S$ a finite union of intervals with boundary of zero limiting $F$ mass. At each stage let $E$ be the diagonal projection onto positions with $F\in S$ in the chosen signed frame. Statements with $o(1)$ refer to normalized rank as the stage tends to infinity at the fixed cuts.

For any fixed change of binary frame $g$, the two positive total upper cuts at a boundary of $S$ have symmetric rank distance $o(1)$. Indeed a paired basis position crossing the boundary is either within $\epsilon$ of it or pays at least $\epsilon^2$ in squared mismatch. Take the stage limit then $\epsilon\downarrow0$. If only elementary comparisons are bounded, telescope through a fixed finite chain of them. The same holds for the negative totals, giving the lower cuts. Intersections and sums of finitely many cuts inherit this estimate. Thus the range and kernel of $gEg^{-1}$ are close to those of $E$, respectively. The projections agree on the intersections of their ranges and on the intersections of their kernels. It follows that $[E,g]$ has normalized rank $o(1)$.

In particular $E$ commutes up to rank $o(1)$ with $X,Y,Z$ and also with $A,B,U,V$ since the diagonal cell projections commute exactly with $E$. All inverses of such invertible maps obey the same estimate, including $(U+I)^{-1}$. The restricted rank $\|M\|_E=\operatorname{rank}(ME)/N$ is therefore unchanged up to $o(1)$ by multiplication on the right by any of these invertibles. Left multiplication by an invertible preserves it exactly. The commutator argument of (1), including $U-U^{-1}=(U-I)(U+I)U^{-1}$, gives
$$
 4\|A-B\|_E\ge \|U-I\|_E-o(1). \tag{10}
$$

Here is a useful strengthening of a single cut. Number the cells in increasing order and let $P_i$ denote the upper cut of $p$ starting at cell $i$, and $R_i$ the same upper cut of $p+r$. Use zero for the cut beyond the last cell. Put $K=\operatorname{im}E\cap\ker(U-I)$. Because $UP_i=R_i$, we have $K\cap P_i\subseteq R_i$. Thus
$$
 \dim(K\cap P_i)-\dim(K\cap P_{i+1})
 \le \dim(\operatorname{im}E\cap R_i\cap P_i)
      -\dim(\operatorname{im}E\cap R_i\cap P_{i+1}).
$$
This follows by injecting the quotient on the left into the one on the right. Replace $\operatorname{im}E$ on the right by the corresponding total event in the frame $(p,q,p+r)$ at normalized cost $o(1)$. The three spaces now split in this frame. Sum the inequalities over the fixed partition, divide by $N$ and apply weak convergence of the frame product laws. Subtracting from the mass of the total event gives
$$
 \liminf_n\|U-I\|_E
 \ge \Pr(F\in S,\ \mathrm{cell}(a)>\mathrm{cell}(c)). \tag{11}
$$
This step uses only upper cuts of $p,p+r$. Their interval projections need not commute.

## 2. Resolving the pair sum before measuring grid entropy

Take any finite partition $J$ of $h$ into intervals with boundary points of zero limiting $h$ mass. The corresponding diagonal projections commute with $Z$ up to normalized rank $o(1)$. Indeed $Z$ preserves the exact $b$ decomposition. In each $b$ block the paired total scores differ by exactly the paired $h$ difference for the corresponding sign. Both signs of the $h$ discrepancy are therefore bounded by $D_n$, and the preceding cut argument applies. These projections likewise commute with $A,B$ up to $o(1)$, since they commute with every cell projection. Hence $A-B$ restricted to $E$ may be compressed to the diagonal blocks of $E$ and $J$ at a total rank cost $o(1)$.

Fix a mesh $w$ and a shift $z$. Take finitely many adjacent parent cells of width $w$, with the two exterior tails as extra cells. Refine each ordinary parent into $m$ children of width $r=w/m$. Choose $J$ to have mesh at most $r$ on a large bounded range, also with exterior tails. Mark the tails of all three partitions on $a,c,h$ inside $E$ for deletion. Choose the maximizing children before any deletion. In each ordinary $J$ cell choose, for each $a$ parent, a child of greatest mass conditional on that $J$ cell and $E$. Do the same for $c$. Delete the marked tails, positions outside the chosen children and positions within $2r$ of an $a$ or $c$ parent boundary.

Consider the surviving rows and columns in the same $E,J$ block. For $A-C$, source and target have the same $a$ parent, hence the same chosen $a$ child. Their $a$ scores differ by at most $r$. Their $h$ scores differ by at most $r$, so their $c$ scores differ by at most $2r$. They cannot be in distinct $c$ parents. Thus this part of $A-C$ vanishes. The same argument interchanges $a,c$ for $B-C$. Only deleted rows and columns can contribute to the remaining rank.

At fixed finite cuts all the relevant probabilities converge for almost every shift, and the maximum child mass is a continuous function of the list of child masses. Interpret $a,c$ tails as unrefined in calculating the entropy increment. As in section 5 of [the scale obstruction](ENTROPY.md), the conditional entropy increment bounds the unchosen mass. Summing over the two coordinates and paying for rows and columns costs a factor four. Averaging over shifts costs at most another $4/m$ inside this factor. First expand the finite grid range to the whole line, then refine $J$ to resolve $h$ and expand its range. These operations have vanishing tail cost. Conditional increments are bounded by $\log_2m$ and converge by conditional expectation convergence on increasing finite partitions generating the $h$ coordinate. Equivalently one can first restrict to finitely many parents and use convergence of the conditional child probabilities for each, with the remaining entropy contribution at most the omitted parent mass times $\log_2 m$.

Combining (10) and (11) and dividing by $\Pr(F\in S)$ gives
$$
 \bar H_{S,w/m}(a\mid h)-\bar H_{S,w}(a\mid h)
 \ \ge\ \frac{\mathbb E_z\Pr_S(\mathrm{cell}_{w,z}(a)>\mathrm{cell}_{w,z}(c))}{16}-\frac4m. \tag{12}
$$
The bars denote uniform averaging of the offset modulo the indicated mesh. The conditional entropy increments are also continuous under changing $S$ by a set of small probability when its mass stays positive. Indeed for fixed parent, child and $h$ variables, splitting a law into a common part and an exceptional part changes the conditional entropy of the child by at most the binary entropy of the exceptional mass plus that mass times $\log_2 m$. This follows by adding the binary part indicator to the conditioning and then dropping it. Approximation by finite unions with null boundary therefore extends (12) to all Borel $S$.

The cell comparison converges to the strict comparison $a>c$ as $w$ decreases, uniformly in the shift for each fixed pair of unequal scores. Telescope (12) along the geometric meshes and use the one-bit offset bound just as in section 6 of [the scale obstruction](ENTROPY.md), now with $h$ supplied. This proves (9).

## 3. Consequences for exact decompositions

Let $\rho(h)$ denote the total mass of the atomless part of the conditional law of $a$ given $h=a+c$. This conditional law is unchanged upon further conditioning on $F\in S$, wherever the resulting $h$ law has mass, because $b$ is independent. One has
$$
 \mathbb E_S\rho(h)\ \ge\ \frac{\Pr_S(a>c)/16-4/m}{\log_2 m}. \tag{13}
$$
Indeed for any fixed law $\lambda$ of finite second moment the upper information dimension is at most its atomless mass. Separate finitely many atoms and the remaining mass. On the finite part the entropy stays bounded. On the rest, conditioning on the integer part leaves at most $\lceil 1/w\rceil+1$ fine cells. The integer part has finite entropy by comparison with probabilities proportional to $(1+|k|)^{-2}$ on the integers. Include the one-bit indicator of the split and then exhaust the atoms. The same integer-part bound dominates the normalized entropies of the conditional laws by an integrable function for $w\le1/2$, since the conditional second moments are integrable. Taking an upper limit inside their integral gives (13).

If two marginal atoms $x>y$ existed, choose $S=\{2x+y\}$. Conditional on this sum, all three entries belong to the countable set of marginal atoms almost surely. For instance, given $b,c$, hitting the prescribed value of $a$ outside its atoms has probability zero. Thus the left side of (9) is zero, while the event $(a,b,c)=(x,x,y)$ has positive conditional probability. Taking $m$ large gives a contradiction. More generally (13) rules out a law in which the pair sum almost surely allows only countably many decompositions in the conditional law and the two entries differ with positive probability.

## 4. Variance cannot escape to remote levels

For the normalized stage laws (mean zero, variance one), the squares are automatically uniformly integrable along any sequence with $D_n\to0$. Center each stage at a median as in section 3 of [the scale obstruction](ENTROPY.md). The medians have absolute value at most $\sqrt2$, so $M_n\le3$. Keep $\kappa=2^{-12}$ and integrate (5) only over $t\ge s>0$. Write $R_n(s)=\mathbb E[a^2\mathbf 1_{|a|\ge s}]$ in these median-centered coordinates. Then
$$
 \frac3{64}R_n(2s)
 \ \le\ \frac{8M_n^2}{\kappa^4s^2}
       +\frac1{64}R_n((1-3\kappa)s)+\frac{4D_n}{\kappa^2}.
$$
For the left side, $(a^2-s^2)_+\ge 3a^2/4$ on $|a|\ge2s$. The squared-tail term follows from $\tau(\kappa t)\le M_n/(\kappa t)^2$. The boundary integral is restricted to $|a|\ge(1-3\kappa)s$, with the same coefficient as before. Taking the upper limit in the stage index, then sending $s$ to infinity, gives $3R\le R$ for the limiting tail mass $R$. Thus $R=0$. Each individual stage is finite, and the median shifts are bounded, proving the assertion for the original laws. Every weak limit therefore has mean zero and variance one.
