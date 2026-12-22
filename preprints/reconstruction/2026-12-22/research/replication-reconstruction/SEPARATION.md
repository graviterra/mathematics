# Separating the two hulls costs at most one point and one dimension

**Graviterra** · Independent composition

[Prior work audit](PRIORITY.md) · [Fixed-dimensional recognition](SHELLINGS.md) · [Auxiliary point counts](AUXILIARY.md) · [Factorizations](FACTORIZATION.md) · [Guide](CONVEXITY.md)

A generalized convex shelling has distinct labelled points $p_i$ and a finite set $Q$ of auxiliary points. Each $p_i$ is outside $\operatorname{conv}Q$. The closure adds exactly the labels whose points lie in the convex hull of the input points together with $Q$. A realization is **separable** if the hull of all labelled points is disjoint from the auxiliary hull.

The [affine representation theorem of Kashiwabara, Nakamura and Okamoto](https://doi.org/10.1016/j.comgeo.2004.05.001) gives a realization of every finite convex geometry. [Okamoto, §2.6](https://people.inf.ethz.ch/emo/DoctThesisFiles/okamoto05.pdf#page=95) explicitly notes that the construction is separable. Here the starting resources of an **arbitrary** realization are prescribed.

**Theorem.** A realization in $\mathbb R^d$ with $k$ auxiliary points gives a separable realization in $\mathbb R^{d+1}$ with at most $k+1$ auxiliary points. Rational data can be kept rational. There is one eight-label convex geometry with all singletons closed for which both increases are necessary, even when the other resource is unrestricted.

Thus if $a$ denotes the minimum number of auxiliary points and $s$ the minimum ambient dimension, and the subscript denotes requiring separability, then
$$
                 a\le a_{\rm sep}\le a+1,\qquad
                 s\le s_{\rm sep}\le s+1.
$$
The minima are taken separately. The example below realizes $(s,a)=(2,1)$ and $(s_{\rm sep},a_{\rm sep})=(3,2)$ simultaneously. It works whether or not empty $Q$ is allowed.

## 1. Lifting an arbitrary realization

Suppose $K=\operatorname{conv}Q$ is nonempty. Take a convex function $h$ that is zero on $K$ and positive on every labelled point. The distance to $K$ in any norm works. For rational data one can instead take the maximum of zero and finitely many rational affine functions, one per label, each positive on its label and nonpositive on $K$. These exist by strict separation and rational approximation.

Write $h_i=h(p_i)$, choose $\epsilon>0$ small enough that $c_i=1-\epsilon h_i>0$ for all labels, and set
$$
 p'_i=\frac{(p_i,\epsilon h_i)}{c_i},\qquad
 q'=(q,0)\quad(q\in Q),\qquad q_*=(0,-1).
$$
The last coordinate strictly separates the hulls. Take any old convex certificate
$$
 p_z=\sum_i\lambda_i p_i+\sum_{q\in Q}\mu_q q,\qquad
 \lambda,\mu\ge0,\qquad \sum_i\lambda_i+\sum_q\mu_q=1.
$$
The new coefficients on $p'_i,q',q_*$, respectively, are
$$
 \frac{\lambda_i c_i}{c_z},\qquad
 \frac{\mu_q}{c_z},\qquad
 \frac{\epsilon(\sum_i\lambda_i h_i-h_z)}{c_z}.
$$
The last is nonnegative by convexity. The coefficients sum to one and give $p'_z$ by direct substitution.

Conversely apply the affine map $(u,t)\mapsto(u,1+t)$ to any new certificate. The extra point maps to zero. The labels map to $(p_i,1)/c_i$ and the other auxiliary points to $(q,1)$. The last coordinate normalizes the remaining coefficients to an old convex combination. Thus no new dependency is introduced. The same map recovers each original label by division by its last coordinate, so distinctness is preserved. For empty $Q$ the original hulls are already disjoint. If a nonempty auxiliary set is desired, put the labels in a common parallel hyperplane one level above a single auxiliary point. ∎

## 2. Eight labels force both increases

Use the origin as sole auxiliary point. Take the following **integer** points in the plane, with the five outer indices read modulo five.
$$
 \begin{array}{c|rrrrr}
 i&0&1&2&3&4\\ \hline
 a_i&(10,0)&(10,20)&(-20,10)&(-20,-10)&(10,-20)
 \end{array}
 \qquad
 b_0=(2,2),\quad b_1=(-1,3),\quad b_2=(-4,0).
$$
Let $C$ be the closure of this configuration. No two labels lie on the same ray from zero, so every singleton is closed. For $i=0,1,2$ we have
$$
 b_i\in C(\{a_i,a_{i+1}\})
     \cap C(\{a_{i-1},a_{i+1}\})
     \cap C(\{a_i,a_{i+2}\}). \tag{1}
$$
For each ordered pair $(a_j,a_k)$ in (1), a table entry $(u,v)$ means $60b_i=u a_j+v a_k$. The remaining weight $60-u-v$ goes on the origin.

| $i$ | $(i,i+1)$ | $(i-1,i+1)$ | $(i,i+2)$ |
|---|---|---|---|
| 0 | $(6,6)$ | $(3,9)$ | $(36,12)$ |
| 1 | $(6,6)$ | $(30,18)$ | $(14,10)$ |
| 2 | $(6,6)$ | $(8,16)$ | $(16,8)$ |

Other implications need not be listed. These nine and the closed singletons suffice for both lower bounds.

**The obstruction.** There cannot be distinct points in any affine space with $b_i$ strictly between the two endpoints of each of its three pairs. For each $i$ the first two lines share $b_i$ and $a_{i+1}$, and the first and third share $b_i$ and $a_i$. Thus the four outer labels involved are collinear. These lines agree for successive $i$, putting all five outer labels on one line.

In the order on this line, $a_{i-1},a_i$ must both be on one side of $b_i$ and $a_{i+1},a_{i+2}$ on the other. The choices of which side comes first agree for successive $i$, because both compare $a_i$ with $a_{i+2}$. But $i=0$ and $i=2$ give opposite comparisons of $a_4$ and $a_2$. This is impossible.

**One auxiliary point fails under separability in every dimension.** With no auxiliary point, (1) gives precisely the impossible betweennesses. With a single separated auxiliary point, translate it to zero and choose a linear functional positive on all labels. Divide every label by its value under this functional. The projected labels are distinct by closed singletons. Each pair implication in (1) becomes strict betweenness, since projecting a convex combination with zero gives a convex combination of the two projected labels. This is again impossible.

**The plane fails under separability with any number of auxiliary points.** In any planar realization with nonempty $Q$, closed singletons imply that every stem has size two by the [stem bound and common-point lemma](SHELLINGS.md#when-a-minimal-implication-holds-at-every-auxiliary-point). Keeping any one point of $\operatorname{conv}Q$ preserves every implication. If the realization were separable it would remain so, contradicting the preceding paragraph.

Finally the original closure cannot be realized on a line. With no auxiliaries we have the same betweenness obstruction. With auxiliaries each label is outside an interval and at most one label can lie on either side without a singleton implication. The planar realization and Section 1 now give the claimed exact minima. For an explicit separated realization in three dimensions take $h(u)=\|u\|_\infty$ and $\epsilon=1/40$ in that construction. ∎

## 3. Both increases are necessary in every dimension

**Theorem.** For every $d\ge2$ a rational geometry on $2d+4$ labels with closed singletons attains
$$
          (s,a)=(d,1),\qquad (s_{\rm sep},a_{\rm sep})=(d+1,2).
$$
Here rational means that the indicated realizations can have rational coordinates. We first prescribe size-$d$ stems. In a separated realization with one auxiliary point in any dimension, or any nonempty auxiliary set in dimension $d$, their overlapping premises would force a positive dependence among vectors all lying strictly on one side of the origin. This gives the contradiction.

### The configuration

Use the sole auxiliary point zero. The first $d+3$ labels are
$$
 a_0=-\sum_{j=1}^d e_j,\quad a_j=e_j\ (1\le j\le d),\quad
 X=\sum_{j=0}^d j a_j,\quad Y=a_1-a_d .
$$
Put $A=\{a_0,\ldots,a_d\}$. The all-ones relation $\sum a_j=0$ spans the space of dependencies on $A$. Define sets of $d$ labels
$$
 \begin{aligned}
 J_i&=A\setminus\{a_i\} &&(0\le i\le d),\\
 K_i&=(A\setminus\{a_i,a_{i+1}\})\cup\{X\} &&(0\le i<d),\\
 L&=(A\setminus\{a_d,a_0\})\cup\{Y\},&
 M&=(A\setminus\{a_0,a_1\})\cup\{Y\}.
 \end{aligned}
$$
These are bases. In particular the coefficients of $X$ or $Y$ on the two omitted indices differ, a condition unaffected by adding a multiple of the all-ones relation.

For $D=2d+5$ and $R=2dD+1$ add the remaining $d+1$ labels as follows.
$$
 \begin{aligned}
 R B_i &=\sum_{j=0}^d \beta^{(i)}_j a_j\quad (0\le i<d),&
 \beta^{(i)}_j&=
 \begin{cases}
 0& j=i,\\
 1& j=i+1,\\
 3& j=i+2,\\
 D&\text{otherwise},
 \end{cases}\\
 R C&=a_0+3a_1+D\sum_{j=2}^{d-1}a_j .
 \end{aligned}
$$
All rays are distinct. Subtracting the minimum from each coefficient list gives a canonical nonnegative list up to scale. The $a_j$ have a single positive entry. Among the others, each $B_i$ has its unique zero at $i$, and $C$ has its zero at $d$. The only extra comparisons are $X$ with $B_0$ (initial entries $0,1,2$ versus $0,1,3$), and $Y$ with $C$ (initial entries $1,2$ versus $1,3$). Thus singletons are closed.

The following table lists stems used in the proof.

| Root | Stems |
|---|---|
| $B_i$, $0\le i<d$ | $J_i,K_i$ |
| $B_i$, $0\le i\le d-2$ | also $K_{i+1}$ |
| $B_0$ | also $M$ |
| $C$ | $J_d,L,M$ |

For $K_i$ subtract $X$ from $RB_i$ and add $i\sum a_j$. The remaining coefficients are $\beta^{(i)}_j-j+i$, zero exactly at $i,i+1$ and positive elsewhere. For $K_{i+1}$ subtract $2X$ and add $(2i+1)\sum a_j$. The coefficients $\beta^{(i)}_j-2j+2i+1$ vanish exactly at $i+1,i+2$ and are positive elsewhere. For $M$ at $B_0$ substitute $a_1=Y+a_d$. Finally
$$
 RC=Y+a_1+(D-1)\sum_{j=2}^{d-1}a_j
    =2Y+a_d+(D-1)\sum_{j=2}^{d-1}a_j .
$$
In each expression the coefficients on the indicated basis are strictly positive and below $2D$. After division by $R$ their sum is less than one, so the origin supplies the remaining weight. Independence makes the premise minimal.

### What the stems force

Consider a separated realization with a single auxiliary point in any dimension, or a separated realization with any nonempty auxiliary set in dimension $d$. In the second case use the [common-point lemma](SHELLINGS.md#when-a-minimal-implication-holds-at-every-auxiliary-point) to retain all displayed stems with just one point. Shrinking the auxiliary hull preserves their minimality. Translate that point to zero.

Two displayed bases sharing $d-1$ labels and having a common root in the table have the same linear span. The positive expressions for that root solve for either exchanged vector in terms of the other basis. For $0\le i\le d-2$ the sequences
$$
 J_i,\ K_i,\ K_{i+1},\ J_{i+1}
       \qquad\text{and}\qquad J_d,\ L,\ M,\ J_0
$$
have this property at each successive step. Together they connect all displayed bases. Their common span has dimension $d$ or $d-1$, since a smaller span would contradict Carathéodory and stem minimality.

If the span has dimension $d$, all displayed bases are independent and a common linear functional is strictly positive on the labels by separation. If it has dimension $d-1$, Carathéodory gives every displayed certificate using at most $d$ points, and all $d$ labelled premises must be used. Thus no auxiliary point is needed in these certificates. In this case, and also if the auxiliary set was empty to begin with, replace each label vector $v$ by $(v,1)$. Minimality makes every displayed basis affinely independent before this replacement, so linearly independent afterwards. The same connected sequences give a common $d$-dimensional span, with the last coordinate a strictly positive functional.

We have reduced all cases to positive expressions on independent bases of one $d$-space, with a functional positive on every label. The $d+1$ vectors of $A$ have a unique dependence up to scale. We now show all its coefficients have the same sign.

Fix $0\le i\le d-2$ and quotient by the span of the $d-2$ common vectors of $A$ outside $u=a_i,v=a_{i+1},w=a_{i+2}$. This leaves a plane. In the first sequence the pairs remaining after quotient are
$$
                    (v,w),\quad(X,w),\quad(X,u),\quad(w,u).
$$
All four determinants have the same nonzero sign. Indeed, at each change the common root is a strictly positive combination of each pair. Taking its determinant with the unchanged vector proves equality of the signs. In the quotient the dependence of $u,v,w$ has coefficients proportional to
$$
                   \det(v,w),\qquad\det(w,u),\qquad\det(u,v).
$$
Hence the coefficients at $a_i,a_{i+1}$ in the original dependence have the same sign. The second sequence with $(u,v,w)=(a_d,a_0,a_1)$ and $Y$ in place of $X$ gives the remaining comparison between $a_d$ and $a_0$.

This positive dependence contradicts the strictly positive functional. Thus neither separated realization is possible, and the same proof has excluded empty auxiliaries. In smaller dimensions the size-$d$ stems are already impossible for a nonempty auxiliary set. Section 1 supplies the matching upper bounds. ∎

## 4. Why several roots matter

**Proposition.** Suppose only one label $z$ can be generated from other labels. If a realization exists in dimension $d\ge2$ with $k\ge1$ auxiliary points, there is a separable realization in the **same** dimension with at most $k$ auxiliary points. The simultaneous obstruction in Section 3 therefore needs more than one dependent label.

**Proof.** Translate $z$ to zero, denote the other label vectors by $v_i$, and let $D$ be the cone generated by $Q$. No two leaves lie on the same positive ray, since the nearer would be generated by the farther and the root. A set generates the root exactly when its vectors together with $Q$ admit a nonzero nonnegative combination equal to zero. No such relation uses auxiliary points alone.

A leaf in $D$ belongs to no minimal stem at zero. Its coefficient in any dependence can be replaced by auxiliary terms. Move all such leaves to distinct new rays just outside $D$, close to a fixed nonzero boundary vector of $D$. Such a vector exists because $D$ is nonzero and strictly positive under some functional, and $d\ge2$. Every rejected set has a functional strictly positive on its vectors and on $Q$, hence strictly positive on that nonzero boundary vector. Finiteness preserves all rejections for sufficiently small moves. The old minimal stems are untouched, so the entire root rule persists.

For each remaining leaf choose $u_i$ with $u_i\cdot v_i>0$ and $u_i\cdot q<0$ on $Q$. This follows by separation from the closed cone $D$, followed by a small perturbation to make the inequalities at $Q$ strict. Set
$$
       H(v)=\max_i u_i\cdot v+\delta\|v\|_2,\qquad
       w_i=v_i/H(v_i).
$$
Take $\delta>0$ small enough that $u_j\cdot q+\delta\|q\|_2<0$ for every $j,q$. If $u_j$ attains the maximum at $v_i$, the functional $u_j+\delta v_i/\|v_i\|_2$ takes value one at $w_i$, strictly less than one on all other $w$ by distinctness of rays, and is negative on $Q$. Thus every leaf is exposed. Shrink all $w_i$ toward zero by the same sufficiently small positive factor. Exposure persists, and the hull of labels now misses $\operatorname{conv}Q$, which excludes zero. All positive rescalings preserved the dependences through zero. If there are no leaves, separability is automatic. ∎

## 5. Comparison and checks

* [Hachimori, p. 193](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1349-15.pdf#page=7) gives the empty-kernel construction in one higher dimension at a specified root. The distance lift treats arbitrary nonempty auxiliary hulls and all roots at once.
* [Okamoto, Lemma 6 and the remark after it](https://dopal.cs.uec.ac.jp/okamotoy/PDF/2003/eurocombfinal.pdf#page=4) already distinguishes separable and nonseparable planar cases. [His subsequent paper](https://dopal.cs.uec.ac.jp/okamotoy/PDF/2008/pERconj2.pdf#page=1) explicitly considers minimum separable dimension. The dimension and point costs together are the question here.
* The determinant sign rule in Section 3 is standard. Compare [Richter-Gebert and Ziegler, §6.2](https://www.csun.edu/~ctoth/Handbook/chap6.pdf#page=9). The construction forces those signs from the stems of a single geometry.
* [The exact integer check](checks/shellings.py) verifies the nine certificates, excludes all 120 orders of the five designated labels, and compares all 256 subsets of the explicit planar and lifted configurations in Section 2 by independent convex hull tests. For Section 3 the script checks distinct rays and 4,200 full-size stem certificates in 39 dimensions ranging from 2 to 256. See [the recorded counts](checks/shellings.log). The general results are written proofs.
