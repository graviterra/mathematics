# An integer Helly proof and a sharp bound for lattice-free pyramids

**Graviterra** · Independent composition

[Prior work audit](PRIORITY.md) · [Every rank](FRONTIER.md) · [Maximal premises](CEILING.md) · [Earlier parity proof](NEAR-PARITY.md) · [Guide](CONVEXITY.md)

The classical upper bound and the attainment construction have different origins. This note gives a short derivation of the former and a consequence of the latter that does not mention experiments or scores. Both arguments here are written proofs.

## 1. The rank bound from discrete Helly theory

Let $g_i(p)$ be the score of a root minus the score of rival $i$ at a nonnegative integer count vector $p$. Each gain is linear, and the cost is $c(p)=\sum_j p_j$. The root wins if every gain is strictly positive. Suppose $m$ rivals are inclusion-minimal for blocking the root through cost $N\ge1$, and that the first win occurs at $T>N$. Let $w_1,\ldots,w_r$ be linearly independent winners of cost $T$.

**Claim.**
$$
 m+r+1\ \le\ h(D_T)
       =\sum_{j=0}^{\min(d,T)}\binom dj\ \le\ 2^d,\qquad
 D_T=\{p\in\mathbb Z_{\ge0}^d:c(p)\le T\}.
$$
Here $h(D)$ is the largest size of an inclusion-minimal family of convex constraints with no simultaneous solution in $D$. For the integer lattice the upper bound is [Doignon's theorem](https://doi.org/10.1007/BF01949705). For $D_T$ the exact formula follows from [the discrete empty-polytope characterization of Hoffman and Averkov, Lemma 2.2 here](https://arxiv.org/pdf/1508.02380#page=4). Two distinct vertices of an empty polytope on $D_T$ cannot share a parity, since their midpoint would be an additional point of $D_T$. All available parities occur on the binary vectors with at most $T$ ones. These are in convex position and their hull has no other lattice points.

For each rival choose a deletion witness of cost between $1$ and $N$ beating all the other rivals. Take $\epsilon>0$ small enough that replacing $g_i>0$ by $g_i\ge\epsilon c$ retains all required strict victories at these witnesses and the $w_j$. Choose affine functions $b_j$ with $b_j(w_i)=\delta_{ij}$ and $\sum_j b_j=1$ identically. This is possible by affine independence, extending the first $r-1$ barycentric coordinates and defining the last by subtraction. On $D_T$ impose
$$
 \begin{aligned}
    g_i(p)&\ge\epsilon c(p) &&(1\le i\le m),\\
    c(p)&\ge1,\\
    b_j(p)+M(c(p)-T)&\le0 &&(1\le j\le r).
 \end{aligned}
$$
Take $M$ so large that the last group holds everywhere in $D_T$ below layer $T$. The first two groups exclude every earlier point. On layer $T$ the last group is inconsistent because the $b_j$ sum to one. The system is minimal. Deleting an old comparison admits its witness, deleting the positive cost condition admits zero, and deleting the $j$th new comparison admits $w_j$. This proves the claim. ∎

If a root never wins, rational density gives infeasibility of the strict gain inequalities on the whole frequency simplex. Ordinary Helly in dimension $d-1$ gives a subfamily of at most $d$ rivals, which must be the whole minimal family by the deletion witnesses. Thus for $d\ge2$ we always have $m\le2^d-2$. The [earlier proof](NEAR-PARITY.md) gives finer information on *which* parities are used. The [matching construction](FRONTIER.md) is a separate lower bound.

The same numeral occurs in [Averkov, González Merino, Henze, Paschke and Weltge, Theorem 5](https://arxiv.org/pdf/1602.07839#page=3) for $c(\mathbb Z^{d-1},1)$. That counts the constraints needed to preserve a unique feasible lattice point. Here the original problem uses homogeneous comparisons on a bounded set of rational directions. In fact at $d=3$ the two extrema differ, five versus six.

## 2. A theorem about pyramids

Consider full-dimensional pyramids $P\subset\mathbb R^d$ maximal among convex sets with no interior lattice point. Require the apex to be a lattice point. The base vertices can be real. Write $B$ for the base and
$$
              r=1+\dim\operatorname{aff}(\operatorname{relint}B\cap\mathbb Z^d).
$$
Each facet of a maximal lattice-free polytope has a lattice point in its relative interior, and conversely this condition suffices for maximality of a lattice-free polytope. See [Lovász's characterization, proved by Averkov, Theorem 1 and the following paragraph](https://arxiv.org/pdf/1110.1014#page=1).

**Theorem.** For $d\ge4$ and $1\le r\le d$ the largest number of facets including the base is
$$
                         \boxed{2^d-r}.
$$
There are rational examples with exactly $r$ relative-interior lattice points on the base at every prescribed primitive lattice height $T\ge9d+21$. That is, after translating the apex to zero, the base lies on $c(p)=T$ with $c$ an integer linear form whose coefficients have gcd one.

In dimension three the maxima for $r=1,2,3$ are $6,6,5$ respectively. In dimension two only $r=1$ occurs, with three facets.

**Upper bound.** Translate the apex to zero. In the relative interior of each side facet choose a primitive lattice point $v_i$. This is possible by dividing a lattice witness by the gcd of its coordinates, since the segment toward the apex stays in the same relative interior until it reaches zero. For the base choose $r$ affinely independent lattice points in its relative interior of minimum positive simplex volume in their affine span. For $r=1$ take any one. Their parities are distinct, since otherwise replacing one by the midpoint of two of the same parity halves the volume. None has the parity of zero, since its half would be interior to the pyramid. The side witnesses are also nonzero modulo two. Two witnesses on different facets cannot have the same parity because their midpoint is interior. Thus the number of sides plus $r$ is at most $2^d-1$.

For $d=2$ the triangle already has three facets. For $d=3$ at most five side facets are possible. In fact $\operatorname{conv}(0,v_1,\ldots,v_m)$ is an empty lattice polytope. A combination using two different side witnesses with positive weights is interior to $P$, and the segments $[0,v_i]$ are primitive. Each ray through $v_i$ is extreme in the cone generated by the chosen vectors, since its side inequality is tight only there among them. If there are at least three rays this cone is three-dimensional. By [Howe's theorem, stated in Treutlein, Theorem 1.2](https://arxiv.org/pdf/0809.1787#page=2), the vertices are in two consecutive lattice planes. The plane of zero contributes at most two rays, and the other contributes at most four by parity in its own lattice. Four there form an empty lattice parallelogram, whose inward corner cones cover the plane of directions. Any lower ray would therefore express an upper vertex as another point of the parallelogram plus a positive multiple of the lower ray, contradicting extremality. The [three-probe proof](FINITE-STABILIZATION.md#3-why-three-probes-never-need-six-rivals) includes the details.

**Attainment.** Use the integer gains of [the rank construction](FRONTIER.md) **before** the perturbation that removes ties. The exact properties needed from that proof are these.

* There are $m=2^d-1-r$ side comparisons for $d\ge4$. In dimension three use $m=5,5,4$ from Sections 5 and 6 of that construction.
* Each comparison has a lattice witness of cost strictly between zero and $T$, tight there and strict on every other comparison.
* In the entire **signed** lattice the strict solutions of cost at most $T$ consist of exactly $r$ linearly independent points of cost $T$. Here $c(p)=\sum_jp_j$.

Take
$$
 K=\{p\in\mathbb R^d:g_i(p)\ge0\text{ for all }i\},\qquad
 P=K\cap\{p:c(p)\le T\}.
$$
A nonzero direction in $K$ of nonpositive cost would give an integral one by rational polyhedrality. Adding multiples of it to one strict solution would produce infinitely many, impossible. Hence the section is a bounded pyramid at zero. It is full-dimensional by moving one strict solution toward zero. Each private witness lies on precisely one defining hyperplane and is therefore in the relative interior of a side facet. The strict solutions are exactly the relative-interior lattice points on the base, which has affine dimension $d-1$. Their own affine dimension is $r-1$ because they are independent with the same nonzero cost. No lattice point lies in the interior of $P$. The facet criterion proves maximality. In dimension two use $\operatorname{conv}(0,2e_1,2e_2)$. ∎

## 3. Where earlier pyramid results already give examples

[Averkov, Wagner and Weismantel, Theorem 2.2](https://arxiv.org/pdf/1010.1077#page=3) classify integral examples in low dimension. Their three-dimensional $M_9$ has apex $(1,1,3)$ and base $\operatorname{conv}(-e_1,-e_2,2e_1,2e_2)$. The affine unimodular change
$$
       (a,b,c)=(1-x,1-y,1+x+y-z)
$$
takes the apex to zero, the base to $a+b+c=3$, and the four side forms to
$$
             c,\quad a+b,\quad 2a-b+c,\quad 2b-a+c.
$$
Their private contacts are $(1,1,0),(0,0,1),(0,1,1),(1,0,1)$. The first strict solutions are $(1,1,1),(0,1,2),(1,0,2)$. Thus an earlier example already gives the three-dimensional full-rank equality at $T=3$.

[Averkov and Basu, Corollary 5.6 and Theorem 6.3](https://arxiv.org/pdf/1404.7421#page=23) study pyramids with the additional unique-lifting property. In that class one relative-interior base lattice point forces a simplex. Our rank-one extremizers in dimensions at least three necessarily lack that additional property. The general facet bound for maximal lattice-free sets is classical. The question isolated here fixes an integral apex, the affine dimension of the interior base lattice points and, for the construction, the height.
