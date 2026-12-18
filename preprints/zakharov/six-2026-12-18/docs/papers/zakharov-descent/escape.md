# One exceptional direction and the 101-label pyramid bound

[Formal ledger](FORMALIZATION.md) · [Lean proof](../../../TetraStereo/Combinatorics/ZakharovSixEscape.lean) · [Earlier 104 bound](pyramid3.md)

**Results.** One can promote a coordinate in the presence of one arbitrary exceptional terminal direction. This holds in every dimension. In the [spatial setting](spatial.md#setting-and-inputs) at **maximal rational rank three**, the model 10 pyramid satisfies
$$
 B\le44,\qquad N\le101,\qquad N\ge100\ \Longrightarrow\ B=42 .
$$
Here $B$ is the middle population. These geometric conclusions are written proofs using the inputs of the earlier pyramid argument, including middle-nine. [Lean](../../../TetraStereo/Combinatorics/ZakharovSixPyramidCover.lean) checks both exchange consequences, the cover by the ground and selected sides, and the middle bound for an active ground with the stated population and side tests. It also checks the final census from the two short sides and the line restrictions once $B\le42$ is given.

## Moving the obstruction to a single line

Use [the directional notation](directional.md#the-local-test). Write $P$ for the rational projection including constants, $U$ for the heights over a characteristic-zero field $K$, and $D_S$ for the rational relations of $P$ on a label set $S$. Write $E_S$ for the relations in $D_S$ missed by every covector taking rational values on $UD_S$. Let $A_S=\langle UE_S\rangle_K$. These spaces increase with $S$. By the [rank identity](centroid.md#at-most-one-more-terminal-set-than-heights), rational sets have $A_S=0$ and terminal sets have $\dim A_S\le1$.

Fix $v$ and a covector $f$ with $fv\ne0$. Only consider mixed comparisons agreeing on $P$. When a comparison on its exact positive support $S$ has a detector vanishing on $v$, it can be left out of the test. Of the remaining comparisons consider those with $v\in\langle UD_S\rangle_K$, called exposed.

**Exchange.** If $f$ kills $A_S$ for each exposed comparison, one height can be replaced by a rational coordinate. The projection and the number of labels are preserved.

Put $W=\sum E_S$ over the exposed supports. On each, some $d\in D_S$ missed by all detectors vanishing on $v$ has $fUd\ne0$. Otherwise project the heights by $R=1-v f/(fv)$. A detector for $RU$ gives a detector vanishing on $v$ for $U$. Thus $fU$ kills every invisible relation on $S$ for $RU$. Expand the finite-dimensional rational image of $fU$ in a rational basis of that image. Each coordinate is realized on $D_S$ by a covector on $RU$ by [double annihilation](../../../TetraStereo/Combinatorics/ZakharovSixSilent.lean). Recombining gives $fU=gRU$ there for a field covector $g$. This implies $fv=gRv=0$, impossible.

Now $fU$ kills $W$, so all the witnesses $d$ lie outside $W$. A single rational row killing $W$ and nonzero on one witness per support exists by finite avoidance. The [exposed exchange lemma](directional.md#two-ways-to-gain-a-rational-row) applies.

1. Suppose all active supports are covered by sets with $A_S\subseteq\ker f$ and sets with $A_S\subseteq Kv$, for some $f\ne0$. If $fv=0$, use [common promotion](centroid.md#a-common-direction-over-the-coefficient-field). Otherwise any exposed support inside the second family has $A_S=0$. Indeed if $A_S=Kv$, every detector kills $v$, contradicting exposure and admissibility. Thus **one extra reading on one parent, one arbitrary terminal parent and any number of rational parents suffice**.
2. Suppose all but one parent allow $f$, meaning $fA_S=0$. The last has a binary affine reading with height part $b$ and two rational layers. If $f$ is proportional to nonzero $b$, common promotion applies. Otherwise take $v\in\ker b$ with $fv\ne0$. A comparison crossing the layers has a positive binary mean strictly between zero and one and an integral signed mean. Thus $b$ already detects it. Within a layer $A_S=0$. The same conclusion holds when $b=0$ since no comparison crossing layers survives $P$.

## Scope of the field and maximality

We work over $K=\overline{\mathbb Q}$ and require that no admissible realization of the same size with four rational coordinates and two heights exists over $K$. This extra maximality hypothesis distinguishes the new bound from the bound on an individual projection in [the previous note](pyramid3.md). The replacement can move a configuration to rank four.

For the purpose of proving an upper bound one may maximize over this algebraic field afresh. Indeed an admissible array of size $N$ over any characteristic-zero field gives one over $K$. On every subset fix a rational basis of the rational-valued affine rows and record their affine realizations as finitely many polynomial equations over $\mathbb Q$. An algebraic solution exists by the weak Nullstellensatz. It retains the separating readings on each exact support. Rational rows may increase. This argument does not identify the algebraic maximum rank with that of any particular prime limit array.

## The small lists of coefficient spaces

For three heights a primary reading is one extra rational affine row modulo the projection, represented by a nonzero height covector $f$ up to scale. A proper terminal restriction contributes a two-dimensional covector space $A_S^\perp$, called a plane below. Rational restrictions contribute no condition. In a common basis making the selected coefficient spaces rational, [simultaneous specialization](triangle.md#rational-specialization-and-supports) retains the selected primary rows and all rational rows on every subset of a selected terminal restriction. An admissible rational replacement contradicts $N>L(6)$.

* Up to four terminal planes suffice at a maximum. If the normals span three dimensions, take three as axes and rescale them to make the fourth normal rational. Otherwise the planes share a nonzero covector and common promotion applies.
* One primary $f$, two terminal planes containing $f$ and at most two other terminal planes suffice when all supports are covered by these terminal sets or the parent with primary $f$, and the terminal children cover its tests surviving the primary. Complete the two planes through $f$ to a distinct pair through it if necessary, adding auxiliary planes. In the spanning case above their intersection makes $Kf$ rational. Otherwise all the planes contain $f$ and the unrefined parents allow $f$.
* In the preceding case replace one of the two other planes by a binary reading with height part $b$ and rational layers. If the remaining other plane contains $f$ or is absent, use consequence 2. If transverse, take that plane as a complement to $Kf$. In the complement normalize the two intersections with the planes through $f$ and the possible direction of the projection of $b$. Up to three directions in a two-dimensional space always admit rational coordinates. Scale the $f$ axis to make the remaining component of a representative of $Kb$ rational. This gives simultaneous specialization. A binary reading with zero height part needs no mark.

## Middle arithmetic and the comparison cover

Use $x_1+x_2+x_3+2z=4$ with nonnegative integer coordinates. As in [model 10](spatial10.md), write $A,B,h$ for the ground, middle and apex masses and sometimes for the corresponding label sets. Write $X=L(4)$ and $Y=L(5)$. By the 104 bound
$$
 97\le N=A+B+h\le104,\quad 4X\le2Y<N,\quad
 X\le25,\quad A,B\le Y,\quad 1\le h\le9 .
$$
In particular both layers have at least 40 labels. Every projected comparison is confined to the ground or to a side $D_i$ at $x_i=0$. Each side has a middle edge with opposite midpoint $v_i=e_j+e_k$ between $u_j=2e_j$ and $u_k=2e_k$. Use the site symbols also for loads. Its mass $m_i=u_j+v_i+u_k$ is at most $X$, and at most 19 when $v_i=9$. All sites cost at most nine.

On **any** such doubled triangle of mass at least 43 the following hold by [the checked inequalities](../../../TetraStereo/Combinatorics/ZakharovSixEscape.lean), permuting indices.

* Some edge costs at least 21. At most one edge satisfies both $m_i\le18$ and $v_i\le8$. Indeed two such edges sharing vertex $u$ give total at most $36-u+v$ and at most $25+u+16$, where $v$ is the remaining midpoint. This forces $u=2$ and $v=9$, contradicting the improved cap on the remaining edge.
* All midpoints occur. A missing vertex forces both incident midpoints to have nine and the opposite edge to have 25.
* At 45 every edge costs at least 19 and two cost at least 21. At 46 every edge costs at least 21, all midpoints cost at most eight and at least two vertices have five or more by [the heavy-edge calculation](spatial10.md#rationality-of-the-three-side-facets).

For $B\ge43$ select $D_i$ if it meets the ground and otherwise only its middle edge. In the latter case a comparison cannot mix apex and middle. A selected set at $m_i\ge21$ is rational and at $m_i\ge19$ terminal by the [straddled-line and line tests](spatial2.md#terminal-restrictions-and-binary-levels). A comparison at $u_i$ using other positions must involve the apex and $4e_i$, so both incident sides then meet the ground.

Here are details for the smaller edges. At a midpoint with nine labels use the union of all labels usable with positive weight there. This set has a positive representation by averaging and a signed one by any midpoint label. It is terminal. Indeed, if there were deficiency at least two, activity and the three heights would leave exactly one extra reading. Scale its nonzero integral relation image to $\mathbb Z$. The interval of strictly positive averages at the midpoint avoids the coset of signed values, so its closure has at most two possible values on the midpoint labels. Each value costs at most four by the two-dimensional cap. This contradicts nine. The argument includes a midpoint used only with itself. If a middle vertex is missing, this midpoint procedure suffices on both incident sides. All middle-vertex tests are then on the opposite rational side or are confined to an individual middle vertex there.

For an edge still untreated, both endpoints occur and the midpoint is occupied. Its whole selected set has a strictly positive representation at the midpoint. In the side case mix small equal total weights from ground and apex into the middle segment and adjust the endpoint weights. If nonterminal, the same interval argument gives a primary $f$ and at most two possible means after that reading. At each such mean take the union of the positive supports, retaining it if mixed and a signed representation exists on it. The mean is positive on the union by averaging. The primary is affine in the old projection on that union, since any variation along a projected relation changing its value would violate extremality. Activity on the union therefore supplies another reading independent of $f$ as a height covector. Each union is terminal with coefficient plane, if proper, containing $f$. Signed means on smaller supports are covered since their signed representations extend by zeros. At the extreme middle vertices use the other incident sides. The apex is covered by any full terminal side or any terminal midpoint support using it. If no selected set including the primary parent needs the apex, it can be filled separately with at most nine rational labels. The case where only a nonterminal primary parent covers the apex is treated below.

Thus at $B\ge43$ there is a rational side, at most one side needing a primary and two endpoint planes, and at most one other terminal plane. A second midpoint of nine in the missing-vertex case only contributes another terminal plane in place of the primary and its children.

## The numerical ceiling

If $N\ge100$ and $43\le B\le44$, then
$$
 A\ge N-53>\max(46,X+22),\qquad A\ge X+21.
$$
For $N=100$ use $X\le24$, and for $N\ge101$ use $X\le25$. The ground has lifted dimension five by $A>X$. By [the local five-dimensional bound](spatial2.md#a-local-bound-in-affine-dimension-five) it is terminal or has a binary reading. In the latter case both layers have at least $A-X\ge21$ labels in lifted dimension at most four and are rational. If only a nonterminal primary side $D_i$ covers the apex, neither other side meets the ground. Indeed in this case all middle vertices occur, and on a side meeting the ground the full side is usable at its midpoint. Then $x_j,x_k\ge1$ throughout the ground, so the ground lies in a translate of $2\Delta_2$. Its mass is at least 47 and all three edges are rational. Consequence 1 applies to the primary on $D_i$, retaining the whole parent including the apex, with at most one other terminal side and rational sets elsewhere. This handles apex-only comparisons without changing any apex entry separately.

In all other cases the small lists above give a contradiction. If there is no primary on a side, there are at most two side planes and a ground plane or line. Two planes and one line are rationalizable by taking coordinate planes and rescaling the entries of a generator of the line.

It remains to exclude $B\ge45$, which we do at every mass below. Then $N\ge100$ forces $B\le42$. Since $B\ge N-Y-9\ge\lceil(N+1)/2\rceil-9$, this forces $N\le101$ and $B=42$. At $N=101$ necessarily $(A,B,h)=(50,42,9)$ and at $N=100$ necessarily $(49,42,9)$.

## Excluding a middle of at least 45

At most one of the three side sets can be nonrational, and it is terminal. If the ground has an extra rational reading, consequence 1 gives promotion immediately. This is the implication verified as `pyramid_exchange`. In `Pyramid.middle_card_le` a single comparison supported on the entire ground gives the reading. Duplicating the vertical coordinate gives five simplex coordinates of sum four. On sides missing the ground, subtracting one from the vertical coordinate gives a bit, so a surviving comparison belongs to the middle or the apex. At most 27 ground labels can avoid all sides because the only interior sites are the three permutations of $(2,1,1)$. Thus some selected side handles the apex. Otherwise the full ground projection has rank two and its polygon is hollow in its generated lattice. Thus it has width one or embeds in a doubled unimodular triangle in that lattice. In either description tests stay on one of the two lines or on one of the three edges respectively.

**Middle 45.** Now $A\ge43$. In width one each line costs at least $A-X\ge19$ (at $A=43$ use $N=97$ and $X\le24$). Thus both are terminal. In a doubled triangle the 43 arithmetic above gives one rational edge and at most two other terminal edges, or one terminal edge and one primary with two endpoint planes in addition to the rational edge. The same interval proof works directly on the edges. A missing vertex requires only the opposite edge and single-site tests at the incident midpoints of nine. Including the possible terminal side from the middle gives precisely the small lists already resolved.

**Middle at least 46.** All the sides are rational. The [common frame argument](spatial10.md#common-coordinates-when-the-middle-carries-at-least-46) makes the entire exterior and the ground boundary $E$ rational in one frame after affine correction. In width one, two lines of size at least 19 suffice. Otherwise the larger line has at least 22 and is rational. If the smaller has at least three positions, a strictly positive average at a middle position gives an extra reading by activity. Use common promotion. With one or two positions it needs only single-site tests. Keep the boundary entries and independently fill private sites with rational configurations of at most nine labels.

Consider a normalized doubled triangle in the ground. Call a ground site private if it is outside $E$, so it is one of the three $d_i=\mathbf1+e_i$. An edge with at most two occupied positions requires only single-site tests. Its endpoints are handled by their other incident edges if those have all three sites. Any sites requiring only isolated tests can be kept on $E$ or filled privately. If a vertex is missing, at most one edge can have all three sites. An occupied triple has an extra reading by activity, so common promotion (or terminal specialization) suffices.

Suppose all three vertices occur. Their original ground coordinates agree modulo two since the map from the normalized lattice to the original one is integral affine. Thus at most one vertex is private. If it is $d_i$, the others must be $(0,3,1),(0,1,3)$ in coordinates ordered with $i$ first. The opposite edge lies on $x_i=0$. Denote the vertex load at $d_i$ by $x$ and the two incident midpoint loads by $q,r$. All other ground labels lie on $D_i$. Thus
$$
 x+q+r\ge N-Y-(B-m_i)\ge24
$$
because $B-m_i$ consists of one middle vertex and two midpoints of size at most eight each. Hence $x\ge6$. Two incident edges of mass at most 18 would give $A\le36-x+9\le39$, impossible. The opposite edge is rational, one incident edge is terminal, and the other either gives an extra reading or needs only single-site tests already treated. Consequence 1 applies.

Finally suppose all vertices are public. We fill the three edges independently, keeping the endpoints exactly. A private midpoint on a complete edge admits a primary $s$ by activity. On this edge keep $P'=(1,t,s)$ where $t$ is the three-level parameter, and use two rational linear combinations of the old heights complementary to the height part of $s$. They are rational at the endpoints. Every such edge has at least $40-27=13$ labels and so has lifted affine dimension four. Terminality therefore gives a further rational row beyond $(t,s)$. If the edge is terminal, use [fixed-data specialization](triangle.md#fixing-rational-data-on-part-of-a-support) on the whole edge with this base. Otherwise the midpoint interval gives at most two terminal sets for the tests surviving $P'$ at $t=1$, and [two-terminal specialization with fixed entries](pyramid3.md#two-overlapping-terminal-sets-with-fixed-entries) applies to those sets. Tests at $t=0,2$ are already handled by the fixed rational heights.

To reconstruct the three heights choose rational coefficients for the reading $s$ and its affine correction on $t$ agreeing with the fixed endpoint heights. Keep the height part complementary to the same two combinations. These are linear equations and one nonvanishing determinant witnessed by the old coefficients. Invert the resulting rational change on the edge. This retains the rational row $s$ and the fixed heights exactly. All three replacements agree on their intersections, and no comparison involves two different private midpoints since it lies on a single edge. This finishes the proof. $\square$

## Three patterns at 100 and 101

In fact only the following middle tables can remain at either of the last two masses, up to permuting indices. The three columns give the vertex loads, opposite midpoint loads and corresponding edge masses.

| Vertices | Midpoints | Edge masses |
|---|---|---|
| $(1,8,9)$ | $(8,8,8)$ | $(25,18,17)$ |
| $(1,9,9)$ | $(7,8,8)$ | $(25,18,18)$ |
| $(2,8,8)$ | $(8,8,8)$ | $(24,18,18)$ |

Only the last row is possible at $N=100$ since $X\le24$. This is an upper list of possibilities. No existence is asserted for any row.

We have $B=42$, $h=9$ and $A\ge49$. The ground is terminal or has two rational binary layers as before. The numerical steps here use the [Lean lemmas](../../../TetraStereo/Combinatorics/ZakharovSixEscape.lean) from `top_masses` to `no_279`.

First suppose all six sites occur. Use the same three side tests. If all three sides are terminal, a terminal ground makes at most four planes. For a binary ground, three side planes with independent normals admit coordinates as the three coordinate planes. Diagonal scaling makes the binary direction rational too. With dependent normals (or fewer planes) use consequence 2 with any common nonzero covector of the side planes.

If some side fails both tests, so $m_i\le18$ and $v_i\le8$, another side reaches 21. Indeed $2B=\sum_j(m_j+v_j)$, the first contribution is at most 26, and a side of mass at most 20 contributes at most 28 by middle-nine. With only one failure, use the preceding argument with one primary, including the case where only its parent covers the apex. Consequently two failures are necessary.

Here are the missing-site details.

* If $v_i=0$, the two incident vertices both have nine and the other two edges have mass 25. Any mean at the missing midpoint, if it has a mixed comparison, is usable on the whole selected side set by straddling or on the whole edge if there is no ground. The signed representation extends by zeros. If nonterminal, both nine-label vertices have width at least two in the normalized primary. Their half-sums alone have width at least two, impossible in the closed unit interval of attainable means. Thus either there is no such comparison or the set is terminal. Tests at occupied middle vertices lie on the two rational sides. If the apex is used by none of the required sets its own tests can be filled separately.
* If $u_1=0$, the opposite edge has at least 24 and at least one incident midpoint has nine. All comparisons at occupied middle vertices lie on the opposite rational side or its middle edge. For each incident midpoint take just the maximal usable set at that mean. Each midpoint occurs, since four occupied sites would give at most 36. The nine gives a terminal set and the other needs at most one primary with two terminal endpoint sets. This uses positivity on the maximal usable set, so it does not require the missing vertex. If the apex is needed only on this primary parent, the rational side misses the ground. The terminal midpoint set then uses no ground or apex and consists only of its own site, since there is only one other middle position on its edge. Fill that site privately, freeing its plane. The apex itself is terminal by the same nine-label argument, applied at its own position. Use its plane instead. The lists of coefficient spaces now suffice in all cases.

Number the two failing edges second and third with $u_2\le u_3$. The arithmetic leaves the three displayed rows and one more row
$$
 (u_1,u_2,u_3)=(2,8,9),\qquad(v_1,v_2,v_3)=(8,7,8).
$$
On this last row consider side two. Its middle line has profile $(2,7,9)$. Suppose its selected set is nonterminal. On the nine the primary has width at least two. Taking half-sums with the opposite two shows that the width is exactly two and the two are at one level. These half-sums fill the unit cell at the midpoint. Its seven labels therefore split into $p,q$ of sizes three and four at the two ends. In the nine the three level sizes $(a,b,c)$ must be $144,333$ or $441$ by the [exact line test](tetrahedron.md#model-8-within-a-facet). The two lines joining the two-label position to the two extreme positions of the nine in the enlarged projection have respective loads $(2,p,a)$ and $(2,q,c)$. Each costs at most eight since nine would require the first load to be one, three or four. But $p+a,q+c\le6$ is incompatible with all three profiles. Hence side two is terminal, leaving only one primary, already handled. This excludes the extra row. $\square$
