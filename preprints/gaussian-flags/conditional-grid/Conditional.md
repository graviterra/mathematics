# Conditional halves on eight outcomes

Use bit entropy. Write $F_P$ for the positive unit-time flag of a partition $P$, and
$[P,Q]$ for its rank pairing with $F_Q$. For comparable partitions, (O2) says

$$
 \|F_P\|^2=H(P),\qquad d(F_P,F_Q)^2=|H(P)-H(Q)|.
$$

We use the midpoint inequality from [Definition 2.6](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=5) and the prescribed laws along chains. We also use the usual uniform frame laws on three fair bits. Disjoint addition and independence imply these distance identities on the indicated frames. The proof requires no arithmetic comparison.

## A common coarsening and a common refinement

Suppose $G\preceq P,Q\preceq J$, in order of increasing information, and let
$g=H(G)$, $j=H(J)$, $h=H(P)=H(Q)$, where $g<j$. Put $\lambda=(h-g)/(j-g)$.
The weighted path $Z$ with coefficients $1-\lambda,\lambda$ on $G,J$ lies on the same chain as $P$, and on the same chain as $Q$. For each comparison (O2) gives

$$
 d(F_P,Z)^2=d(F_Q,Z)^2=\frac{(h-g)(j-h)}{j-g}.
$$

The triangle inequality therefore gives

$$
 [P,Q]\ \ge\ h-\frac{2(h-g)(j-h)}{j-g}.
$$

Equality forces $Z$ to be the midpoint. This bound is useful even when neither $P$ nor $Q$ is comparable with the other.

## A grid with forced equality

Fix a balanced bit $A=X\mid Y$ on eight equiprobable outcomes. Index the three perfect matchings of $X$ by $i$ and those of $Y$ by $j$. Their unions are the nine uniform four-block refinements $M_{ij}$ of $A$.

Two distinct entries in a row have a common coarsening $G_i$ with the matching on $X$ and $Y$ undivided. They have a common refinement $J_i$ with the matching on $X$ and $Y$ discrete. The entropies are $3/2,2,5/2$, so the squared row distance is at most one. The same holds in a column with the roles of the halves reversed.

For two cells in distinct rows and distinct columns, pick a bit for each matching that labels its two pairs on each half by zero and one. Together with $A$ these two bits give a bijective coding by three bits, since two different pairings on four points distinguish the four points. Call the other two bits $B,C$, and the matchings $M,N$. By disjoint addition in this labeling we have $M=A\boxplus B$, $N=A\boxplus C$ and $T=M\boxplus C$ for the discrete partition $T$. Pairing any test flag with a sum is superadditive by the metric midpoint inequality, the midpoint norm identity and scaling, as in [the interpolation proof](https://github.com/graviterra/mathematics/blob/0cc34d52bac1640099691eba6b066c0f149d2532/preprints/gaussian-flags/absolute-independence/REDUCTION.md). Independence gives $[N,B]=0$. Comparable paths give $[N,A]=[N,C]=1$ and $[N,T]=2$. Consequently

$$
  1=[N,A]+[N,B]\le [N,M]\le [N,T]-[N,C]=1.
$$

The squared distance is therefore two. Both flags have squared distance $1/2$ from the midpoint on the chain $A,T$ by (O2), which identifies that point as their common midpoint.

The two diagonals in each $2\times2$ rectangle now have squared lengths two and two. In the midpoint inequality with one diagonal and the other two corners as tests, followed by the triangle inequality through that midpoint, the sum of the four squared sides bounds the sum of the two squared diagonals below. All four sides have square at most one, so every side has square one. It follows that

* $[M_{ij},M_{ik}]=3/2$ for $j\ne k$, and similarly in each column.
* Every row is a tripod with three arms of length $1/2$ and center the bisector on $G_i,J_i$. The column centers have the exchanged description.
* Every rectangle has the same diagonal midpoint, the bisector on $A,T$.

## Recovering the two conditional halves

Use $H_l$ for the column analogue of $G_i$ and $J'_l$ for that of $J_i$. Write $D_X$ for the partition discrete on $X$ with $Y$ undivided. One elementary consequence of the midpoint inequality will be useful. When $P,Q$ have the same flag midpoint as $B,C$, and $W$ lies on a chain with $B,C$, we have

$$
 [W,P]+[W,Q]\le [W,B]+[W,C].
$$

Indeed pairing with a test flag is concave along flag segments, and is affine along the latter segment by (O2).

Take $k\ne i$ and $j\ne l$. Test the common midpoint of $M_{ij},M_{kl}$ and $A,T$ against $G_i$. This gives $[G_i,M_{kl}]\le1$. Conversely $G_i,M_{kl}$ both lie between $A,J'_l$. Each has squared distance $(5/2-1)/4=3/8$ from the midpoint of $A,J'_l$ by (O2), so their squared mutual distance is at most $3/2$. This gives the reverse inequality and proves that they have that same midpoint.

Test this new midpoint against $G_k$ or $H_l$. Each lies on a chain with $A,J'_l$ and is coarser than $M_{kl}$, giving $[G_i,G_k]\le1$ and $[G_i,H_l]\le1$. Apply the common coarsening and refinement bound to $A,D_X$ in the first case and $A,M_{il}$ in the second. It gives the reverse inequalities and the midpoint identities

$$
 F_{G_i}\boxplus F_{G_k}=F_A\boxplus F_{D_X},
 \qquad
 F_{G_i}\boxplus F_{H_l}=F_A\boxplus F_{M_{il}}.
$$

Here $\boxplus$ is twice the flag midpoint. In particular even the three partial refinements inside one half form a tripod, and their cross-half sums recover the uniform matching sums. These constraints hold in the unrestricted rank geometry. The following exclusion concerns a specified class of proposed realizations.

## No mixture of three-dimensional projective assignments

In one slot over any field, suppose bits are lines in dimension three, uniform matchings are planes containing their coarsening lines, and every bit transversal to a matching lies outside that plane. Here transversal means that the bit separates the endpoints of every matched edge. Require the matching pairings of the model to be an average of slotwise intersection dimensions, with the same nonnegative weights of sum one for all pairs. This includes the standard independent exterior-score slots of dimension three. The argument also applies to a probability space of slots, since all the tests below are finite.

Two planes have intersection dimension one unless equal, in which case it is two. By the grid result, each row or column neighbor is equal with probability $1/2$. Opposite corners never have equal planes. For any one cell at most two of its four neighbors can share its plane, since any row neighbor and any column neighbor are opposite corners. The mean count is two, so equality holds almost surely for every cell. In each grid every slot therefore identifies precisely the rows or precisely the columns.

Fix one slot satisfying all these requirements. Two edge-disjoint perfect matchings cannot have equal planes. Their union is an alternating eight-cycle or two alternating four-cycles. Contract the first matching. Each resulting cycle is even, including the possible two-cycles. Two-coloring gives a balanced bit coarsening the first matching and transversal to the second.

A switch on two edges of a perfect matching replaces them by one of the other two pairings of their four vertices. Call the pair flexible if both switches preserve the plane. In a matching $M$ with edges $a,b,c,d$, each division of these four edges into two pairs has precisely one flexible pair, by the grid rule. Thus the three flexible pairs are pairwise intersecting, forming a star or a triangle.

Suppose $ab,ac$ are flexible. Switch $ab$ to $a'b'$ and call the new matching $M'$. Then $a'b'$ is flexible in $M'$. Neither $da'$ nor $db'$ can be flexible there. Indeed, switching either would give a matching disjoint from a matching obtained by switching $ac$ in $M$. The latter retains $b,d$ and has two crosses between $a,c$. The former retains $c$ and a cross between $a,b$ and has two edges meeting $d$. They cannot share an edge. They would have the same plane, which was just excluded. Consequently the flexible pairs at $M'$ must form the triangle on $a',b',c$. In particular $d$ is fixed.

This rules out a star at $M$, since if $ad$ were also flexible the same argument would make $c$ fixed at $M'$. Thus every matching has a unique fixed edge, and switches on its other three edges preserve that fixed edge. These switches connect all perfect matchings containing the fixed edge. To see connectivity, successively insert a desired edge by switching the two current edges meeting its ends, preserving those already installed.

The fixed edges of the classes are pairwise intersecting as edges of the eight-point set. Otherwise a matching containing two of them would have two fixed edges. Each class consists of all 15 matchings containing its fixed edge. There are 105 matchings in total and hence seven distinct fixed edges. Seven pairwise intersecting two-element sets have a common vertex $v$, since a family without a common vertex is contained in a triangle.

The seven planes indexed by the partners of $v$ are distinct. For two partners put them with $v$ and one further point in one half of a balanced bit. Varying the partner on that half varies the fixed edge, so varying the pairing on that half cannot preserve the plane. By the grid rule the planes are distinct. For any three partners, put them with $v$ in one half of the bit. The bit line belongs to all three partner planes. Hence all seven planes contain the intersection line of any two, and every balanced bit has that same line. This contradicts transversality.

The contradiction excludes even randomized assignments of this slot type. The [rank obstruction](Obstruction.md) extends the exclusion to all finite ranks under the specified incidence assumptions.
