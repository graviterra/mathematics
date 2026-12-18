# How often must a sum leave a continuum of choices?

Let $a,b,c$ be independent with common law $\nu$, a weak limit as in [the conditional rank argument](CONDITIONAL.md). Put $F=a+b+c$ and $h=a+c$. Write $\rho(h)$ for the mass of the atomless part of the conditional distribution of $a$ given $h$. Equivalently, this is the conditional probability that the observed value of $a$ itself has zero point mass in that distribution. These are measurable quantities, for example by taking limits of the mass of shrinking intervals about the observation.

**For every event $G$ determined by $F$ and every real $x$,**

$$
\Pr(G,\ a\ne c)\ \le\ 4\,\mathbb E[\mathbf1_G\mathbf1_{b\ne x}\rho(h)]. \tag{19}
$$

Knowing the sum need not tell us which member of the pair came first. Merely having two possible orders, or even countably many possible decompositions, is insufficient. In particular for an atomless marginal at least **one quarter** of the pair observations must come from the diffuse part of their conditional laws. If a nonconstant marginal has an atom, its mass cannot exceed **$(9-\sqrt{33})/8$**, approximately 0.407.

## The finite matching test

Use any two finite interval partitions, one for $a$, one for $c$, with cell labels $i,j$. Also fix a finite interval partition of $h$. Avoid atoms at the boundaries. In each $h$ bin choose a matching of rows to columns in the table of $(i,j)$, so no row or column is used twice. Keep positions in the selected entries. The matching can be different in every bin.

Use the operators $A,B$ of [the rank proof](ENTROPY.md), extracting the diagonal blocks of $Z$ on the first and second partition respectively. On a block resolving $G$ and an $h$ bin, $A$ keeps exactly the entries of $Z$ with equal labels $i$, and $B$ keeps those with equal labels $j$. Between any two kept positions these tests agree. Thus the difference vanishes there. Its rank is at most twice the number of discarded positions, by paying once for discarded rows and once for discarded columns. This is the [Lean matching lemma](lean/TetraStereo/Combinatorics/PairMatching.lean).

Use (10) and (11) in [the conditional proof](CONDITIONAL.md) and its compression to the indicated blocks. Those estimates allow different partitions. The block extraction defining $B$ only has to commute with $X$ and be invertible. Movement in (11) uses the **first** partition for both compared labels. At fixed finite partitions the errors are $o(1)$. First take $G$ given by a finite union of intervals with null boundary mass. Pass to the limit to get

$$
\Pr(G,\ i(a)>i(c))/4\ \le\ 2\Pr(G,\ (i(a),j(c))\text{ discarded}).
$$

Extend to every Borel event of the total by approximation for fixed partitions and matchings. Refine the $h$ bins along increasing finite partitions generating its Borel sets. The best matching mass converges in mean to the best mass given exact $h$. Indeed each table entry weighted by $\mathbf1_G$ is a conditional expectation converging in mean, and the maximum of finitely many sums is continuous and bounded on probability tables. At fixed $h$, conditioning on $G$ leaves the conditional law of $a,c$ unchanged wherever $G$ has positive conditional probability, since $b$ is independent.

## Make errors coincide at the third reading

Fix $x$ and a frequency $r>0$. Use width $w=1/r$. Partition the event $G$ into countably many total-score intervals of length at most $w^2$, and work separately on each piece. Let $f$ be a representative value in its interval. Choose a shift $z$ uniformly modulo $w$ and set $z'=f-x-z$. Use the two grids

$$
i(a)=\lfloor r(a-z)\rfloor,\qquad j(c)=\lfloor r(c-z')\rfloor.
$$

For almost all shifts the boundaries avoid the marginal atoms. The finite test applies by keeping a large bounded set of cells, discarding the tails and then expanding that set. The comparison on the left tends to the full grid comparison. On the right we may use the optimal countable matching mass, defined as the supremum over finite matchings, since any matching can be exhausted by finite subsets.

Given $h$, match along the anti-diagonal $i+j$ for which the sum of cell centers is closest to $h$, breaking ties consistently. Put $d=\{r(h-f+x)\}$, with braces denoting fractional part. The fractional parts of $r(a-z)$ and $r(c-z')$ sum to either $d$ or $1+d$. For a fixed pair the first fractional part is uniform under the random shift, so the two possibilities have probabilities $d$ and $1-d$. The nearest anti-diagonal therefore discards a fraction

$$
\min(d,1-d)=\operatorname{dist}(r(h-f+x),\mathbb Z).
$$

This differs from $\operatorname{dist}(r(x-b),\mathbb Z)$ by at most $w$, since $|F-f|\le w^2$. In particular it tends to zero on $b=x$.

## Conditional atoms can always be kept

At a fixed $h$, take any finite list of conditional atoms of $a$. Their first coordinates and their second coordinates $h-a$ are distinct within each list. For all sufficiently small $w$ they form a matching uniformly in the offsets. Force those entries into the anti-diagonal matching by removing conflicting entries. A conflicting row or column places the first coordinate within $w$ of one of the listed atoms. The conditional diffuse mass of these neighborhoods tends to zero. The extra discarded atomic mass is at most the unlisted atomic tail.

Consequently the optimal discard probability exceeds the mass discarded by the nearest rule **on the diffuse part only** by at most a term tending to zero, uniformly over offsets for each fixed $h$. To integrate this statement without choosing a list measurably, use the positive part of the difference of those two discard probabilities. This is measurable, bounded by one, and tends to zero for every sequence of offsets by the finite-list argument and exhaustion. Its expectation tends to zero by bounded convergence, including when the offsets depend on the total interval.

Sum over the pieces of $G$ and average $r$ uniformly in $[R,2R]$. For every $b\ne x$ the distance of $r(x-b)$ to the integers has limiting average $1/4$, by integrating the triangle on one period. For $b=x$ it vanishes. Given $h$ and $b$ the conditional diffuse mass is $\rho(h)$. Bounded convergence now gives an upper bound of $\mathbb E[\mathbf1_G\mathbf1_{b\ne x}\rho(h)]/4$ on the limiting upper average of the discarded mass. The left side of the finite test converges to $\Pr(G,a\ne c)/8$ by exchangeability. This proves (19).

## At most one atom and its size

If $x>y$ were two atoms, take $G=\{F=2x+y\}$. Given this event the three values must all belong to the marginal atomic set almost surely, by conditioning on the other two. For any fixed marginal atom $x$, the event $a=x$ has zero probability of occurring at an $h$ where the conditional mass at $x$ vanishes. Hence the right-hand side of (19) is zero, whereas the triple $x,x,y$ makes the left side positive.

If the only atom is $x$ of mass $p$, a conditionally diffuse observation cannot have either $a=x$ or $c=x$, up to null sets. The assertion for $c$ follows by conditional symmetry. Consequently

$$
\Pr(G,\ a\ne c)\ \le\ 4\Pr(G,\ a\ne x,\ b\ne x,\ c\ne x).
$$

For a nonconstant law take the whole space. This gives $1-p^2\le4(1-p)^3$, hence $1+p\le4(1-p)^2$ and the stated bound. The same bound holds for every [exponential tilt](TILTS.md), by integrating the last measure inequality against the positive weight proportional to $\exp(\theta F)$. The three entries are again independent under this weight. We do not know whether an interior atom is achievable.
