# One direction and four marks determine a spatial ring

**TetraStereo research manuscript · 16 December 2026**

## Abstract

A drawing fixes the planar coordinates of a polygon. The length of each edge fixes how far that edge travels in depth, but leaves a choice of sign. For an explicit family of $4n+2$ labelled edges, $n\geq 3$, we classify every lift in which the spatial polygon is simple. A reversal in the middle of one path forces a collision, either at two midpoints or at the one-third and two-thirds points of two edges. Conversely, excluding those reversals suffices. The resulting polygon requires at least $2n-2$ distinct vertex depths. Yet one direction and four marked positions determine its entire geometry up to depth translation. Every such record works. There are exactly $2\binom{2n+5}{4}$ lifts. Changing one vertex depth at a time gives two connected components, each the graph of four indistinguishable tokens moving along a path of $2n+5$ sites. The geometric argument explains why this closed ring gives a path and why the number of tokens stays fixed as the ring grows.

## 1. The ambiguity left by a drawing

On a particular 22-edge ring, **705,432** labelled depth assignments close and meet every prescribed length. Only **2,730** keep all the segments apart except at their intended joins. The simplest length solution alternates between two depths. Every simple solution needs at least eight. What information distinguishes the survivors?

Let $p_i$ be a projected vertex in a fixed Cartesian plane and $z_i$ its unknown depth. An edge of prescribed length $\ell_{ij}$ satisfies

$$
(z_j-z_i)^2=\ell_{ij}^2-\|p_j-p_i\|^2.
$$

This observation has a direct history in reconstruction [1, 2]. Kłopotek wrote down the signed sum of these square roots around a projected loop in 1994 [1, Eq. (4)]. We start from that equation with every square root equal to one. Closure then permits any balanced sign word. The question is which words survive the requirement that **whole straight segments** avoid one another.

We count labelled assignments with a fixed view and a fixed starting depth. We retain reflection in the drawing plane. All coordinates and lengths are exact. A bond in this model is a straight segment of zero thickness. The examples are constructed geometric data.

<!-- page -->

## 2. A ring with a forced direction

Fix $n\geq 3$ and put $m=2n+1$. Two paths of $m$ edges join $A=(2,0)$ to $B=(2,m)$ in the drawing. Index the vertices on each path from $0$ to $m$. Edge $L_i$ or $R_i$ joins vertex $i-1$ to vertex $i$ on its path. The left interior vertices $P_i$ and right interior vertices $Q_i$ are

$$
P_{2j-1}=(-1,-j),\qquad P_{2j}=(1,j)
\quad (1\leq j\leq n),\qquad
Q_i=(3,i)\quad (1\leq i\leq 2n).
$$

Give each projected edge $uv$ spatial length $\sqrt{\|u-v\|^2+1}$. The lengths vary. The common quantity is the absolute change in depth. Fix $z_A=0$. Both paths must assign the same depth to $B$. A lift is *simple* if two parameters on the resulting closed polygon give the same spatial point only when they represent the same point of the parameter circle.

**Theorem 1.** A closed lift with the prescribed lengths is simple if and only if the edges

$$
L_3,L_4,\ldots,L_{2n-1}
$$

all have the same signed change in depth. The minimum number of distinct vertex depths among simple lifts is $2n-2$.

![The projected 22-edge cycle and a lift using eight depths.](ring.svg)

*Figure 1.* The two paths meet at $A$ and $B$. Five left edges project through $O$. The view is stretched horizontally for legibility. The right panel shows the minimum-depth example in Section 4.

**Why the common crossing is insufficient.** The $n$ edges $L_{2j}$ all have projected midpoint $(0,0)$. Their spatial midpoints must have distinct depths, each a half-unit above its lower endpoint. This gives $n$ distinct lower levels and at least one higher level. For $n=5$ this argument detects six of the eight levels required. To obtain the sharp answer we use a second type of crossing.

**Two projection identities.** For $2\leq i\leq 2n$, let $E_i(t)=(1-t)P_{i-1}+tP_i$. Whenever the indicated edges are in this range,

$$
E_i(1/2)=E_{i+2}(1/2),\qquad
E_i(2/3)=E_{i+3}(1/3).
$$

Both follow by substitution. For example, writing $a_j=(-1)^j$ gives $P_j=(a_j,a_j(j/2+1/4)-1/4)$. The second identity follows from $P_{i-1}+2P_i=2P_{i+2}+P_{i+3}$. In both identities the edges have disjoint endpoint sets.

<!-- page -->

## 3. Exactly which signs survive?

**Necessity.** Consider four consecutive left edges from the range $L_2,\ldots,L_{2n}$. Suppose the middle pair reverse direction. If either neighboring pair also reverses, three successive steps have signs $s,-s,s$. The first and third have equal midpoint depths. The first projection identity makes this a collision.

Otherwise the four signs are $s,s,-s,-s$. Relative to the initial height the five depths are $0,s,2s,s,0$. The first edge at parameter $2/3$ and the fourth at $1/3$ both have depth $2s/3$. The second projection identity makes this a collision as well. Every adjacent pair in the asserted run occurs as such a middle pair. Hence all $2n-3$ central signs agree.

**Sufficiency.** The right path has strictly increasing projected ordinate. The path interiors lie on opposite sides of $x=2$. It remains to check the left path. Distinct projected vertices have distinct positions. Every vertex depth is integral, and every interior point of an edge has nonintegral depth. This disposes of all contacts involving a vertex.

Reverse the depth axis if needed and temporarily translate so that the vertices from $P_2$ through $P_{2n-1}$ have depths $2,\ldots,2n-1$. This part of the path is strictly increasing in depth. The open depth interval of $L_2$ can overlap only the first of its intervals, and that of $L_{2n}$ only the last. These two end intervals are disjoint since $n\geq3$. Adjacent edges that turn back over the same depth interval cannot meet again. At a common depth they would have the same fractional distance from their shared endpoint, forcing their other endpoints to coincide by linear interpolation.

The closing edge $L_m$ has $x>1$ in its interior and positive ordinate. It misses the inner edges and the opening edge. The latter has projection $(2-3s,-s)$. If its interior meets an inner edge at parameter $t$, equal depths force $s=t$ or $s+t=1$ because both edges have unit jumps between integers. The two forms of an inner projection are

$$
(-1+2t,-j+2jt),\qquad (1-2t,j-(2j+1)t).
$$

Equality in $x$ leaves only $(s,t)=(3/5,3/5)$ in the first case or $(3/5,2/5)$ in the second. The inner ordinate would be $j/5$ or $(j-2)/5$, respectively. Both exceed $-3/5$ for $j\geq1$. This proves sufficiency.

**Sharpness.** The forced run visits $2n-2$ different levels. Use the same depths on both paths. Read the middle list in unit steps.

$$
0,\ 1,\ \underbrace{0,\ 1,\ \ldots,\ 2n-3}_{2n-2\ \text{entries}},\ 2n-4,\ 2n-3.
$$

The paths close and the central signs agree. These depths attain the bound. $\square$

<!-- page -->

## 4. The four marks

Traverse the cycle from $A$ to $B$ along the left path and back to $A$ along the right. Write $c\in\{+1,-1\}$ for the common depth step on the forced run. After leaving that run, the remaining $M=2n+5$ edges occur in the linear order

$$
L_{2n},\ L_{2n+1},\ R_{2n+1},\ R_{2n},\ \ldots,\ R_1,\ L_1,\ L_2.
$$

A **mark** records a step equal to $c$ in this traversal. In the original numbering from $A$ to $B$, a marked right edge therefore has step $-c$.

**Theorem 2.** Simple labelled lifts, modulo depth translation, are in bijection with pairs $(c,S)$ where $S$ is any four-element subset of $\{1,\ldots,M\}$.

**Proof.** Exactly $2n+1$ of the $4n+2$ steps around a closed cycle must equal $c$. The run already supplies $2n-3$ of them. This leaves precisely four. Conversely, give the run and marked edges step $c$ and every other edge step $-c$. The total is zero. Starting at $A$ with depth zero, accumulate the signed steps to recover all vertex depths. Theorem 1 ensures simplicity. Taking consecutive differences recovers exactly the original signs and marks. $\square$

Thus the count is $2\binom{2n+5}{4}$. Ignoring intersections instead gives $\binom{4n+2}{2n+1}$ by choosing any half of the edges to rise. The four outer left signs are independent as a partial record since copying the left word onto the right in the original numbering closes the cycle. This yields $2^5=32$ possible left words, each admitting at least one completion.

| Edges | Minimum levels | Simple lifts | Lifts per direction |
|---:|---:|---:|---:|
| 14 | 4 | 660 | 330 |
| 22 | 8 | 2,730 | 1,365 |
| 42 | 18 | 25,300 | 12,650 |

**Example.** For $n=5$, choose $c=+1$ and mark slots $\{2,4,12,14\}$. They represent $L_{11},R_{10},R_2,L_1$. Each path in the original numbering has depths

$$
0,\ 1,\ 0,\ 1,\ 2,\ 3,\ 4,\ 5,\ 6,\ 7,\ 6,\ 7.
$$

This is a minimum-depth lift. Four positions require larger indices as the ring grows. The record has a fixed number of entries, while the bits required to distinguish all lifts grow logarithmically with $n$.

<!-- page -->

## 5. Changing one vertex at a time

Consider two different lifts adjacent if, after a common depth offset is added to every vertex of one of them, they differ at exactly one labelled vertex. This lets either shared endpoint move. Normalizing the starting depth again after a change at $A$ can shift the displayed depths of all the other vertices.

Write $P_M$ for the path graph on the ordered slots. A vertex of its **four-token graph** $F_4(P_M)$ is a set of four occupied slots. A move slides one token to an empty neighboring slot [6].

**Theorem 3.** The one-vertex move graph has two connected components, indexed by $c$. Each is isomorphic to $F_4(P_M)$. Within either component the minimum number of moves from $a_1<\cdots<a_4$ to $b_1<\cdots<b_4$ is

$$
d(a,b)=\sum_{i=1}^4 |a_i-b_i|.
$$

The component diameter is $4(2n+1)$.

**Proof.** The two neighbors of the changed vertex keep their depths. If they differ by two, the middle depth is uniquely determined. If equal, the middle depth can switch from one unit above them to one below or conversely. Thus every change swaps two adjacent opposite steps of the cyclic traversal.

At least one of the $2n-3\geq3$ central steps survives any such swap. Theorem 1 forces the entire run to keep that sign. A swap therefore lies wholly among the remaining slots. These form a path with ends separated by the run. Conversely, every adjacent exchange of a marked and an unmarked slot preserves closure and the forced direction. Only their common vertex changes depth, and Theorem 1 guarantees the result remains simple.

Tokens cannot pass one another. Each move changes one ordered position by one, giving the stated lower bound. Move the tokens that must go left to their targets in increasing index order. Earlier tokens are already farther left than the current target, either because they reached their targets or because they still have to move right. Then move the remaining tokens right in decreasing index order. This attains the bound and proves connectivity. Each $i$th position lies between $i$ and $M-4+i$. The first four and last four slots attain the maximum total separation $4(M-4)$. $\square$

In the example, sliding the mark at slot 2 to slot 3 lowers only $B$, from 7 to 5. This is a discrete substitution. A continuous change from one sign to the other would pass through zero depth difference and violate the prescribed length at fixed projection.

<!-- page -->

## 6. The routes determine a shared lift

**Every possible duration.** A route between two lifts with the same direction can have exactly the lengths $d+2r$ for integers $r\geq0$, where $d$ is the distance in Theorem 3. Each step changes the sum of the four positions by one in absolute value, so the length must have the stated parity. Every state has a neighboring vacancy at the boundary of some occupied block, since the path has both marked and empty positions. Taking one step and returning adds two to any shortest route, as often as desired.

**A median lift.** Choose three lifts of the same direction. There is exactly one lift which lies on some shortest route between each pair. Sort each record. Take the median of the three first positions, the median of the three second positions, and so on. The four results remain strictly increasing because each row of the input increases by at least one between successive ranks.

To see uniqueness, equality in the triangle inequality for the sum of four absolute differences requires equality at every rank. At each rank the intermediate position must lie between the positions of each pair. The only number in all three intervals is the median. This is the median graph property [12], expressed here in terms of the ring.

For example, take the rising central direction and the three sets

$$
\{1,2,3,4\},\qquad\{2,4,12,14\},\qquad\{12,13,14,15\}.
$$

The middle set is their median. Moving from the first to the middle costs 22 flips, then reaching the last costs another 22. Together these form a shortest route of length 44. In this example the median lift also attains the eight-level minimum.

![Moving the second slot's mark to the third slot lowers B by two units.](slide.svg)

*Figure 2.* A single slide starting at the middle record. Slot 2 ends at $B$ and slot 3 leaves it. [Try the flip and follow a shortest route](https://www.graviterra.org/discoveries#four-marks).

<!-- page -->

## 7. Historical context and scope of the result

**Depth reconstruction.** Kłopotek [1, §2] uses loop closure to infer unknown lengths from several orthographic images. The observation following his equation (4) suggests that knowing the lengths fixes each frame up to depth shift and reflection. For a particular frame, this inference needs a uniqueness condition on the signed sum. For instance, if the only zero-sum sign words are a pair of global opposites, integration gives just those two lifts. With the equal depth jumps studied here, even after imposing simplicity and identifying depth reflections, the 22-edge view has 1,365 solutions. This qualifies a uniqueness inference for exceptional views. It leaves the multiframe method for recovering lengths a separate question.

Taylor [2, §2] analyzes the ambiguity of segment depth in articulated figures under scaled orthographic projection. Liberti, Iommazzo, Lavor and Maculan [3] formulate distance geometry in terms of edge differences and cycle consistency. Both perspectives explain how local increments reconstruct vertices. Our extra test compares points in the interiors of the reconstructed edges.

**Knot projections and molecular counting.** Adams and coauthors [4] encode strand levels at a single multicrossing by a permutation in a petal projection. Here the common crossing at the origin supplies only a partial obstruction. Other crossings, including those at thirds, constrain the actual depths. Our count distinguishes coordinate assignments even if two yield the same knot type. In molecular distance geometry, Liberti and coauthors [5, §§6–7] give an almost-sure power-of-two count for a class of ordered distance graphs and exhibit exceptions. Their graph hypotheses, data and equivalence relation differ from ours. We prescribe the projection and lengths and require spatial simplicity. The resulting count does not estimate the number of stable conformers of a chemical ring.

**Lattice paths and reconfiguration.** Wilson [7, §3] describes binary words with fixed numbers of each letter, lattice paths in a rectangle and adjacent exchanges. Labbé [8] gives the height representation of exclusion dynamics on a segment. Our ordered list is exactly the path encoding for a $4$ by $(2n+1)$ rectangle. Once the geometry supplies that list, the diameter follows from Fabila-Monroy and coauthors [6, §3]. The distance formula is also a path case of minimum-cost matching [9, 10] or the tree formula of Fabila-Monroy and coauthors [11, Proposition 4.1].

The contribution we isolate is **the geometric equivalence in Theorem 1**. It explains why a ring with many projected crossings realizes every one of these familiar combinatorial states and permits exactly their elementary moves. We found no earlier classification of this particular family in the works examined. That search cannot establish historical priority. The proof uses exact coincidences in the drawing. It gives no comparable count under perturbation, finite bond thickness, or additional angle and stereochemical constraints.

<!-- page -->

## 8. Verification

The Lean development uses zero-based edge indices. Left edge $L_i$ here has index $i-1$ there. The formal definition of simplicity checks the entire real interval on every segment, including incident edges. [The exact criterion and minimum](lean/TetraStereo/Combinatorics/UniversalMolFluxDepthRingExact.lean) give Theorem 1. [The four-mark equivalence](lean/TetraStereo/Combinatorics/UniversalMolFluxDepthRingCount.lean) and [the passage to labelled lifts](lean/TetraStereo/Combinatorics/UniversalMolFluxDepthRingLifts.lean) give Theorem 2. [Traversal order](lean/TetraStereo/Combinatorics/UniversalMolFluxDepthRingTraversal.lean), [the geometric corner test](lean/TetraStereo/Combinatorics/UniversalMolFluxDepthRingPhysical.lean), [adjacent slides](lean/TetraStereo/Combinatorics/UniversalMolFluxDepthRingSlide.lean) and [the route theorems](lean/TetraStereo/Combinatorics/UniversalMolFluxDepthRingRoutes.lean) give Theorem 3 and Section 6.

An [independent enumeration](verify.mjs) tests all 705,432 closed sign assignments at 22 edges. It computes exact projected intersection parameters, compares interpolated depths, then retests possible flips. The 2,730 simple lifts give 8,008 undirected moves. The [proof package](https://github.com/graviterra/mathematics/tree/main/preprints/four-marks/2026-12-16) supplies the sources and verification instructions.


**[A second way to count moves](lean/TetraStereo/Combinatorics/UniversalMolFluxDepthRingMoveCount.lean).** In each direction there are $M-1$ pairs of neighboring slots. Fix such a pair. An undirected move uses one of its slots and leaves the other free, with the other three marks fixed anywhere outside the pair. Each choice specifies both ends of the move. Thus the number of moves over both directions is

$$
2(M-1)\binom{M-2}{3}.
$$

At $M=15$ this gives $2\cdot14\cdot286=8{,}008$. The enumeration below uses segment intersections, independently of this count.

| Edges | Closed assignments | Simple lifts | Minimum levels | Moves |
|---:|---:|---:|---:|---:|
| 14 | 3,432 | 660 | 4 | 1,680 |
| 18 | 48,620 | 1,430 | 6 | 3,960 |
| 22 | 705,432 | 2,730 | 8 | 8,008 |

**How the replay detects collisions.** For each projected intersection write the parameters as $r/D$ and $s/D$ with $D>0$, using the determinant of the two projected directions. If the starting depths are $u,v$ and the signed steps are $a,b$, the spatial points coincide precisely when

$$
D(u-v)+ra-sb=0.
$$

The calculation uses integers throughout. For parallel projected edges it checks that any collinear overlap is confined to an intended join. These finite checks cover the listed sizes. The mathematical argument applies to every $n\geq3$.

<!-- page -->

## References

1. M. A. Kłopotek. [Recovery of structure of looped jointed objects from multiframes](https://arxiv.org/pdf/1705.01148#page=3). *Machine Graphics & Vision* **3** (1994), 645–656. [Original publication record](https://home.ipipan.waw.pl/m.klopotek/mak/lp1998.htm), item 73.
2. C. J. Taylor. [Reconstruction of articulated objects from point correspondences in a single uncalibrated image](https://doi.org/10.1006/cviu.2000.0878). *Computer Vision and Image Understanding* **80** (2000), 349–363.
3. L. Liberti, G. Iommazzo, C. Lavor and N. Maculan. [Cycle-based formulations in Distance Geometry](https://doi.org/10.5802/ojmo.18). *Open Journal of Mathematical Optimization* **4** (2023), article 1.
4. C. Adams, T. Crawford, B. DeMeo, M. Landry, A. T. Lin, M. Montee, S. Park, S. Venkatesh and F. Yhee. [Knot projections with a single multi-crossing](https://arxiv.org/abs/1208.5742). *Journal of Knot Theory and Its Ramifications* **24** (2015), 1550011.
5. L. Liberti, B. Masson, J. Lee, C. Lavor and A. Mucherino. [On the number of realizations of certain Henneberg graphs arising in protein conformation](https://doi.org/10.1016/j.dam.2013.01.020). *Discrete Applied Mathematics* **165** (2014), 213–232.
6. R. Fabila-Monroy, D. Flores-Peñaloza, C. Huemer, F. Hurtado, J. Urrutia and D. R. Wood. [Token graphs](https://doi.org/10.1007/s00373-011-1055-9). *Graphs and Combinatorics* **28** (2012), 365–380. [Preprint](https://arxiv.org/pdf/0910.4774#page=5).
7. D. B. Wilson. [Mixing times of lozenge tiling and card shuffling Markov chains](https://doi.org/10.1214/aoap/1075828054). *Annals of Applied Probability* **14** (2004), 274–325.
8. C. Labbé. [Weakly asymmetric bridges and the KPZ equation](https://doi.org/10.1007/s00220-017-2875-0). *Communications in Mathematical Physics* **353** (2017), 1261–1298.
9. J. van den Heuvel. [The complexity of change](https://doi.org/10.1017/CBO9781139506748.005). *Surveys in Combinatorics 2013*, 127–160. [Theorem 4.3 and proof](https://arxiv.org/pdf/1312.2816#page=17).
10. K. Yamanaka, T. Horiyama, J. M. Keil, D. Kirkpatrick, Y. Otachi, T. Saitoh, R. Uehara and Y. Uno. [Swapping colored tokens on graphs](https://doi.org/10.1016/j.tcs.2018.03.016). *Theoretical Computer Science* **729** (2018), 1–10, §4.2.
11. R. Fabila-Monroy, S. G. Gómez-Galicia, P. Pérez-Lantero and A. Trujillo-Negrete. [Algorithmic distance problems in token graphs](https://arxiv.org/pdf/2612.12351#page=7). Preprint, December 2026.
12. H.-J. Bandelt. [Discrete ordered sets whose covering graphs are median](https://doi.org/10.2307/2045257). *Proceedings of the American Mathematical Society* **91** (1984), 6–8.
