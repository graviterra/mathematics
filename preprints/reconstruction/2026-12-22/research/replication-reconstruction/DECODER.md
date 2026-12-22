# Decoding without a catalogue when the number of profiles is bounded

**Graviterra** · Independent composition

[Research guide](CONVEXITY.md) · [Short certificates](CERTIFICATES.md) · [Measurement counts](MEASUREMENTS.md) · [Classification](THEOREM.md)

Work with $d$ real additive scores and all words in them. Write $D_N=\{c\in\mathbb Z_{\ge0}^d:1\le |c|_1\le N\}$ and $H(c)=\max_{a\in A}c\cdot a$ for a finite nonempty family. There is no list of possible profiles. Competitors can use any points in $\mathbb R^d$. Assume an upper bound $m$ on the size of the competing irredundant basis. This is equivalent for recovery of all observations to allowing competing lists of length at most $m$, since every finite list can first be reduced to its basis.

The basis is the vertex set of $\operatorname{conv}(A)-\mathbb R_{\ge0}^d$, by the [finite maximum theorem](BOUNDS.md). The problem is to recover that basis, including its numerical coordinates. There is no way to decode the presence of redundant labels from maxima alone.

## 1. Exactly which profiles are forced by a given prefix?

Given $H$ through $N\ge1$, set
$$
 P_N=\{x:c\cdot x\le H(c)\text{ for all }c\in D_N\},\qquad
 F_c=\{x\in P_N:c\cdot x=H(c)\},\qquad V=\operatorname{vert}P_N.
$$
A hitting set meets all the $F_c$. For a finite pool $U$ let $\tau(U)$ be the minimum size of a hitting subset of $U$, with value $\infty$ if there is none.

**Finite decoder.** A realization of size at most $m$ exists exactly when $\tau(V)\le m$. Assuming existence, the profiles forced to appear in every competing basis are precisely
$$
 Z=\left\{v\in V:
 \tau\big((V\setminus\{v\})\cup\{v-e_j:1\le j\le d\}\big)>m\right\}. \tag{1}
$$
The prefix determines all future observations among these competitors exactly when
$$
 |Z|=m\quad\text{or}\quad Z=V.
$$
When this holds, $Z$ is the answer. Without a size bound, replace the condition $\tau>m$ in (1) by $\tau=\infty$, so $v$ is forced exactly when some prefix face is the singleton $\{v\}$.

**Proof.** Matching lists are exactly the finite hitting sets in $P_N$. Its recession cone is the negative orthant, by the coordinate probes. Every nonempty face has a vertex. Each point of a hitting set can be replaced by a vertex in the intersection of all faces it hits. This proves the minimum-size assertion and shows that no nonvertex is forced.

To avoid a given $v$, compress each point $x\ne v$ to a different vertex if possible. If the common face of all its hits has $v$ as its only vertex, then it consists of $v$ plus its recession cone. That cone contains only negative coordinate directions omitted by every hit. Since $x\ne v$, at least one such coordinate $j$ exists and $v-e_j$ preserves all its hits. Conversely every point of the displayed pool is in $P_N$ and avoids $v$. A point forced in every matching list must also occur in each basis, since reduction preserves the data.

If $|Z|=m$, there is no room for other basis members. If $Z=V$, every matching list spans the whole downward polyhedron $P_N$. Conversely, suppose there is a unique basis $S$. Then $S=Z\subseteq V$ by compression. If $|S|<m$ and $v\in V\setminus S$, add $v$ to $S$. This preserves every observed maximum and changes the full basis, because a vertex of $P_N$ is outside the downward hull of the other vertices. ∎

This test also applies without a supplied size bound if the desired answer is a **smallest** matching list. In that case set $m=\tau(V)$. The test does not assert that a smallest explanation of the prefix is the actual all-degree basis. Section 3 shows eventual agreement.

## 2. One extra possible profile changes the answer

Now fix the true irredundant basis $A$, of size $k$. Denote the least prefix determining its entire observation among lists of size at most $m\ge k$ by $N_m(A)$. Let $F_*$ be the largest sum of the coordinates of a primitive integer facet normal of $P=\operatorname{conv}(A)-\mathbb R_{\ge0}^d$, with $\infty$ for any irrational normal ray. For $1\le s\le d$ define
$$
 G_s=\max_{\substack{a\in A,\ J\subseteq[d]\\ |J|=s}}
 \min\{|c|_1:c\in\mathbb Z_{\ge0}^d,\ J\subseteq\operatorname{supp}c,\
 c\cdot a>c\cdot b\ \forall b\in A\setminus\{a\}\}.
$$
All $G_s$ are finite by strict positive exposure of each vertex.

**Exact formula with slack.** If $m\ge k+1$, then
$$
 \boxed{N_m(A)=\max(F_*,G_{\min(d,m-k+1)}).} \tag{2}
$$
The obstruction from $G_s$ applies even for $m=k$ with $s=1$. Whenever $P_N=P$, the same sufficiency proof works also for $m=k$.

**Proof.** If $P_N\ne P$, add one point from $P_N\setminus P$ to $A$. This is where the extra slot is used. By the [facet argument](BOUNDS.md), $P_N=P$ holds exactly at $N\ge F_*$. If the support requirement fails for $a,J$, replace $a$ by the points $a-e_j$ for $j\in J$. Every word uniquely won by $a$ through $N$ omits at least one such coordinate. All other words are covered by the unchanged vertices. The replacement loses a future full-support word uniquely won by $a$, and its size is at most $k-1+s\le m$.

Conversely assume $P_N=P$ and $N\ge G_s$. Let a list $B\subseteq P$ of size at most $m$ match the data. For each $a$, collect all points of $B$ attaining some prefix maximum uniquely won by $a$ among $A$. Each pool is nonempty. Any point attaining such a word $c$ in $P$ has the form $a-y$, where $y\ge0$ and $c\cdot y=0$, by decomposing into a convex combination minus a nonnegative vector. The pools are disjoint, since a point below one vertex cannot attain a word strictly favoring a different one. Thus each pool has size at most $m-k+1$. If $a\notin B$, select one coordinate with $y_j>0$ from each point of its pool. Enlarge the resulting coordinate set to size $s$. A word uniquely won by $a$ using all selected coordinates now has no maximizer in its pool, a contradiction. Therefore $A\subseteq B\subseteq P$. ∎

For a singleton, (2) and the $m=k=1$ case give $N_m=\min(m,d)$. For an irrational facet, even a single spare profile makes finite determination impossible. For example, the two profiles $(1,0)$ and $(0,\sqrt2)$ have a joint facet with normal ray $(\sqrt2,1)$. They are finitely determined among two-profile competitors, as shown next, and no finite prefix suffices among three-profile competitors. In fact in this example $N_2=3$. At cost three the word $(1,2)$ shares the winner of $(0,1)$, and $(2,1)$ and $(1,0)$ both win on the other profile. To see the claim precisely, the strict inequality $H(1,1)<H(1,0)+H(0,1)$ separates the two axis winners. Of these, only the second can reach $H(1,2)=2\sqrt2$ given $H(1,1)=\sqrt2$, and only the first can reach $H(2,1)=2$ once the second has been identified. At cost two reducing the second coordinate of $(1,0)$ leaves all the data unchanged.

## 3. No spare profiles. A sharp doubling theorem

For each $a\in A$, let $\alpha_a$ be its cheapest strict win and let $\ell_a$ be the least budget at which its **winning** count vectors span $\mathbb R^d$, including ties. Set $\alpha=\max_a\alpha_a$, $L=\max_a\ell_a$, and $R=\max(\alpha,L)$. All are finite, since each vertex has an open cone of strict positive exposing directions. Then
$$
 \boxed{\max(G_1,L)\le N_k(A)\le 2R.} \tag{3}
$$
In particular $R\le N_k(A)\le2R$. The upper factor two is attained with four probes, six profiles and arbitrarily large $R$. The theorem uses neither a known catalogue nor a score grid or a separation margin.

**Necessity.** Section 2 gives $G_1\ge\alpha$ as a lower bound. If $a$'s active words through $N$ lack full rank, perturb $a$ in a nonzero direction perpendicular to their span. A small change preserves all the other finitely many strict losses, so the prefix remains fixed. The new list has at most $k$ members and omits the indispensable $a$, hence changes the full observation.

**Decoding.** For $p,q\in D_R$ test whether
$$
 H(p+q)=H(p)+H(q). \tag{4}
$$
This means precisely that some profile maximizes both words. Call two words incompatible if the inequality is strict. There are $k$ pairwise incompatible words $p_1,\dots,p_k$, by choosing one strict exposure for each true basis member. No larger set exists. The words can therefore be found intrinsically by searching this finite graph. Every list of size at most $k$ matching the prefix must have exactly one distinct maximizer for each $p_i$.

For each $i$, collect all $q\in D_R$ satisfying (4) with $p=p_i$. This is precisely the set of cheap words won by its unique maximizer, in every competing list. By the definition of $L$ it spans $\mathbb R^d$. Solve $q\cdot a_i=H(q)$ on any $d$ independent rows of that set. This recovers the same $k$ profiles from every such list. ∎

**A refinement.** For $k\ge2$ the proof only needs
$$
 N_k(A)\le\max\left\{\max_{i<j}(\alpha_i+\alpha_j),\
                            \max_i(\alpha_i+\ell_i)\right\}.
$$
Indeed use the shortest strict word for each profile to certify the pairwise incompatibilities, and compare that word only with a spanning set of winning words for the same profile. If the rank is reached before a particularly expensive strict exposure, this can improve the factor-two estimate.

In particular, even without knowing $k$, for all sufficiently large budgets the **unique smallest explanation** is exactly the full basis. Indeed the incompatible words rule out smaller lists. This need not certify that no further profile would appear at a later budget against unrestricted competitors.

An intrinsic sufficient test at any budget $2n$ is to find $m$ pairwise incompatible words through $n$ and check the rank condition separately at each. For general additive finite-valued experiments, the same proof works if the common winning tests at each of the $m$ words determine that profile uniquely within the allowed universe. Linear independence is the specialization to real primitive score vectors.

## 4. An exact factor-two example

Fix any integer $n\ge12$. Write
$$
 b=c_1+c_2+c_3+c_4,\qquad x=c_1-c_3,\qquad y=c_2-c_3.
$$
Each displayed linear form in $c$ is a profile. Use the same four profiles
$$
 2n(\sigma x+\tau y)-2b,\qquad \sigma,\tau\in\{-1,1\},
$$
in both lists. In list $A$ adjoin $x+y,-x-y$. In list $B$ adjoin $x-y,-x+y$. The common four have envelope $2n(|x|+|y|)-2b$. When $|x|+|y|\le1$ the two extra envelopes $|x+y|,|x-y|$ agree. When $|x|+|y|\ge2$ and $b\le2n-1$, the common envelope dominates both, since
$$
 (2n-1)(|x|+|y|)\ge 2b.
$$
At $(1,1,0,2n-2)$ of cost $2n$ the values are $2$ and $0$. Thus the lists first disagree at $2n$.

Each of the four common profiles wins strictly on the vector $(2+2\sigma,2+2\tau,2,0)$ and its four translates by coordinate units. These cost at most eleven, preserve the signs of $x,y$, and span $\mathbb R^4$. For each additional profile there is no strict win before $n$. At cost $n$, choose $(x,y)$ equal to either of the two signed coordinate units on which its value is one. Such counts can even be taken positive by using $c_3=2$ and filling out the total with $c_4$. At these points the common envelope is zero. In addition both extra profiles tie for the maximum on $e_4$ and $(1,1,1,0)$. These latter directions span the kernel of $(x,y)$, while the two axis choices span the quotient. Hence $L\le n$, $\alpha=n$, and the lists are irredundant. Formula (3) proves $N_6(A)=N_6(B)=2n$.

If nonnegative entries are desired, shift all profiles in both lists by the same sufficiently large vector. No comparison or equality test changes.
