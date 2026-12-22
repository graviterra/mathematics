# How few maxima can force a numerical profile?

**Graviterra** · Independent composition

[Research guide](CONVEXITY.md) · [Whole-family decoder](DECODER.md) · [Measurement counts](MEASUREMENTS.md) · [Classification](THEOREM.md)

Suppose the list of possible profiles is unknown. A hidden finite nonempty family $A\subset\mathbb R^d$ reports $H(c)=\max_{a\in A}c\cdot a$ on a nonempty finite panel $E$ of nonzero nonnegative integer vectors. The length of a word is the sum of its counts. A profile $v$ is **forced** if every finite family giving these observed numbers contains $v$. Here there is no bound on the size of the competing family. A certificate is a subset of measurements that already forces $v$.

**Theorem.** Let $d\ge2$. Every forced profile admits a certificate of at most $2d-1$ entries of the given panel. One can always reduce this to **exactly $d+1$** if some disjoint pairs of entries may be replaced by their concatenations. No shorter certificate exists, even using arbitrary new words. Both bounds are sharp. If the given words cost at most $N$, the new ones cost at most $2N$. No constant below two works uniformly for this reduction, even for full prefixes and fixed $d\ge3$.

This counts the numbers that a verifier needs after the directions have been selected. Finding the directions can require more data. In dimension one a single observed maximum determines the largest score.

## 1. A singleton face is necessary and sufficient

Write
$$
 P_E=\{x\in\mathbb R^d:a\cdot x\le H(a)\ \forall a\in E\},\qquad
 F_c=\{x\in P_E:c\cdot x=H(c)\}.
$$
A matching family is exactly a finite subset of $P_E$ meeting every $F_c$. If no $F_c$ is the singleton $\{v\}$, select one point different from $v$ on each face. Conversely a singleton face forces its point. Thus
$$
 \boxed{v\text{ forced}\quad\Longleftrightarrow\quad
             F_c=\{v\}\ \text{for some } c\in E.}
$$
A forced profile must be in the irredundant basis of every matching family, since basis reduction preserves the observations.

Fix such a $c$. Project all other directions tight at $v$ orthogonally onto $c^\perp$, a space of dimension $n=d-1$. They positively span that space, meaning their nonnegative linear combinations fill it. Otherwise there is a nonzero $y\perp c$ with $a\cdot y\le0$ for every tight $a$. For sufficiently small $\varepsilon>0$ all finitely many slack inequalities persist at $v+\varepsilon y$, giving another point on $F_c$. The reverse implication follows by taking the difference of two face points. In particular one needs at least $n+1$ projected vectors, plus the measurement at $c$.

## 2. A lemma on disjoint pair sums

**Lemma.** An inclusion-minimal positive spanning set of $p$ vectors in $\mathbb R^n$, $n\ge1$, has $n+1\le p\le2n$. One may replace $p-n-1$ disjoint pairs by their sums to obtain $n+1$ vectors still positively spanning $\mathbb R^n$.

The size bound is the classical [Steinitz theorem](https://arxiv.org/abs/2212.04308) in this setting. The following proof gives the disjoint pairs as well.

Let $U$ have the given columns, $L=\ker U$, $K=L\cap\mathbb R_{\ge0}^p$. The rank is $n$. Writing the negative of each column as a nonnegative combination and summing the relations gives a strictly positive vector in $K$. Conversely full rank and a strictly positive relation imply positive spanning. Hence $K$ is pointed, has dimension $k=p-n\ge1$ in $L$ and has at least $k$ facets. Indeed their normals must span the dual or the cone would contain a line.

Every facet of $K$ lies on **at least two** coordinate hyperplanes. If only coordinate $i$ vanished on a facet, a relative interior point would give a positive relation on all the remaining columns. They still have rank $n$ since a strictly positive relation on the original set expresses column $i$ in their span. This contradicts minimality. Two different facets cannot share such an index, since the coordinate cuts a proper face. Thus $p\ge2k$, or $p\le2n$.

Initially mark all indices unused. Maintain the property that every facet has at least two unused coordinates vanishing on it. As long as the current dimension exceeds one, choose unused indices $i,j$ on different facets. On the relative interiors of these two facets $\lambda_i-\lambda_j$ has opposite strict signs. A slight move toward a positive point preserves the signs and makes both points positive. Cut $L$ and $K$ by
$$
 \lambda_i=\lambda_j,
$$
and mark the two indices used. The dimension drops by one and the new cone still contains a strictly positive vector.

Every facet of the section is contained in an old facet, by restricting a facet description. A facet inherited from an unselected facet retains its two unused coordinates. A facet inherited from either selected facet lies in **both**, since one chosen zero forces the other. It therefore inherits one unused index from each. This proves the invariant.

After $k-1$ cuts, the remaining kernel has dimension one and a positive generator. Identifying each paired set of coefficients turns it into the kernel of the matrix with those column sums. This matrix has $p-(k-1)=n+1$ columns and rank $n$. Its columns positively span the space. ∎

## 3. Reading the numbers

Take a minimal positive spanning subset of the projections in Section 1. Keeping these directions and $c$ proves the $2d-1$ bound. Apply the lemma. Let $b_1,\ldots,b_d$ be the resulting unprojected directions. For a pair $a,a'$ the concatenation has
$$
 H(a+a')=H(a)+H(a'),
$$
because $v$ maximizes both terms. So all $b_j$ are tight at $v$.

The positive dependence on the projections lifts to a nonzero positive multiple of $c$, since the original count vectors are nonzero and nonnegative. The $b_j$ consequently span $\mathbb R^d$. Let $B$ have these rows. The certificate can be checked using only
$$
 \det B\ne0,\qquad B^\top\lambda=c,\qquad
 \lambda>0,\qquad H(c)=\sum_{j=1}^d\lambda_j H(b_j).
$$
Every maximizer of $c$ must attain **all** $d$ separate upper bounds. Its coordinates are
$$
 \boxed{v=B^{-1}(H(b_1),\ldots,H(b_d))^\top.}
$$
These are exactly $d+1$ entries, attaining the lower bound. Verifying them does not require the original list, the initial certificate or any equality involving unreported values.

Every member of the full irredundant basis eventually has such a certificate. Choose $d$ independent integer directions in its open cone of strict positive wins and use their sum for $c$. Enumerating the certificates eventually recovers the entire basis of any fixed finite family. Deciding that nothing remains to be found is a separate question answered in [the decoder](DECODER.md).

**A quantitative version.** Suppose reported values $\widehat H$ are within $\varepsilon$ of the true ones. Let $\widehat z=B^{-1}\widehat H_B$ and $\widehat\Delta=\lambda^\top\widehat H_B-\widehat H(c)$. For any true maximizer $x$ of $c$, the nonnegative slacks $H(b_j)-b_j\cdot x$ have weighted sum $\Delta=\lambda^\top H_B-H(c)$. Thus
$$
 \|x-\widehat z\|_\infty\le
 \|B^{-1}\|_\infty\left(\varepsilon+
 \frac{\widehat\Delta+\varepsilon(1+\|\lambda\|_1)}
 {\min_j\lambda_j}\right).
$$
The numerator of the fraction must be nonnegative for consistent data. The norm on matrices is the maximum absolute row sum. Poorly conditioned directions or small positive weights can greatly amplify errors.

## 4. Sharpness even with every word available

Fix an integer $L\ge3$, put $c=(L,\ldots,L,1)$, $T=|c|_1$ and $N=T+1$. Use the zero profile and the $2^{d-1}$ profiles
$$
 (s,-1-L\textstyle\sum_i s_i),\qquad s\in\{-1,1\}^{d-1}.
$$
At $p=(z,m)$ their joint maximum, including zero, is
$$
 H(p)=\max(0,\|z-mL\mathbf1\|_1-m).
$$
For a nonzero word tight at zero one must have $m\ge1$. If $m\ge2$, its cost is at least $m(T-1)\ge2(T-1)>N$. For $m=1$ the tight words are exactly
$$
 c,\qquad c+e_i,\ c-e_i\quad(1\le i<d).
$$
Only $c$ has zero as its unique true winner. The other directions each tie with a sign profile, so none can have a singleton face at zero, even if extra data are given. Their projections onto $c^\perp$ are the opposite pairs of a basis. Removing any member destroys positive spanning. All $2d-1$ entries are therefore necessary and sufficient.

The same argument persists through budget $2(T-1)-1=2N-5$. For $d\ge3$ we have $2d-1>d+1$. The first possible $d+1$ certificate thus requires budget at least $2N-4$. Taking $L$ to infinity proves sharpness of the multiplicative factor. ∎
