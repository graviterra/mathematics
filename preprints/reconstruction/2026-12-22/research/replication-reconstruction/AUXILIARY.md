# Sharing auxiliary points in a generalized convex shelling

**Graviterra** · Independent composition

[Prior work audit](PRIORITY.md) · [Separation cost](SEPARATION.md) · [Recognition in fixed dimension](SHELLINGS.md) · [Factorizations](FACTORIZATION.md) · [One possible dependent label](ONE-ROOT.md) · [Research guide](CONVEXITY.md)

This written argument arose during the prior-work audit. It asks a question purely about representations of finite convex geometries. There is a cost in ambient dimension.

## 1. How many extra points?

Let $C$ be a convex geometry with $n$ labels $X$. A representation uses distinct points $p_i$ and a finite auxiliary set $Q$ with
$$
       x\in C(A)\quad\Longleftrightarrow\quad
       p_x\in\operatorname{conv}\big(\{p_i:i\in A\}\cup Q\big).
$$
It is separable if the two full hulls of labels and auxiliary points are disjoint. A stem at $x$ is an inclusion-minimal $T$ with $x\in C(T)\setminus T$. A rooted circuit records the stem and the root together.

[Kashiwabara, Nakamura and Okamoto](https://doi.org/10.1016/j.comgeo.2004.05.001) give a construction in dimension $n-1$ with a point per rooted circuit. See also [Okamoto, equation (2.1)](https://people.inf.ethz.ch/emo/DoctThesisFiles/okamoto05.pdf#page=78). [Chalopin, Chepoi and Knauer, Corollary 34](https://arxiv.org/pdf/2405.12660#page=16) give a bound by the number of critical rooted circuits. A geometry can already have exponentially many indispensable rules when only one label can be generated. In that case removing a minimal rule loses its conclusion on its own premise, since no intermediate labels can be added.

**Precedent for the method.** [Hrubeš and Talebanfard, Lemma 5 and Theorem 6](https://arxiv.org/pdf/2105.11996#page=4) split a Boolean input into two parts and use graph neighborhoods to build separating polytopes. [Their Theorem 1](https://arxiv.org/pdf/2105.11996#page=3) already gives the exponents $1/2$ and $1/3$ for a related extremal problem. The use here has to enforce every root's membership and nonmembership in a single configuration. The proof below uses the closed prefixes of the geometry to prevent unwanted consequences across roots. The [factorization comparison](FACTORIZATION.md) makes the overlap with Boolean separation precise for one root.

**Theorem.** Every convex geometry on $n\ge2$ labels has a separable generalized convex shelling with
$$
 |Q|\le 1+3\sqrt{2n}\,2^{n/2},\qquad
 d\le n+\sqrt{n/2}\,2^{n/2}.
$$
All points have integer coordinates using $O(n)$ bits per coordinate. With only one possible dependent label the auxiliary point count improves to $O(2^{(n-1)/2})$.

Write $q(n)$ for the worst minimum $|Q|$ over geometries on $n$ labels with no restriction on dimension. Let $B=\binom{n-1}{\lfloor(n-1)/2\rfloor}$. Even permitting nonseparable representations and arbitrary real coordinates,
$$
        q(n)=\Omega(B^{1/3}).
$$
If instead dimension is capped at $D=O(n)$, some geometries need $\Omega(2^n/n^{7/2})$ auxiliary points. One may take the cap $D=n-1$ so every geometry admits a representation. These lower bounds hold already with one possible dependent label. Under any fixed polynomial bit bound per coordinate, the worst-case exponent of $|Q|$ is $1/2$ up to polynomial factors provided the bound allows the construction above.

Thus restricting to linear dimension and allowing arbitrary dimension give exponentially different worst-case costs. The exact unrestricted real-coordinate exponent is open in this analysis, between $1/3$ and $1/2$.

## 2. A construction using the two parts of a stem

Partition $X=L\sqcup R$, with $|L|=\ell$. Each stem $T$ at $x$ records a pair
$$
              U=T\cap L,\qquad j=(x,V),\quad V=T\cap R.
$$
Let $J$ be the set of distinct right-hand records, $M=|J|$. For $j\in J$ denote its components by $x_j,V_j$. For each $U\subseteq L$ let $N(U)$ be the set of records paired with it. In particular $U\cup V_j$ is a genuine stem at $x_j$ whenever $j\in N(U)$.

Use independent coordinate vectors $e_i$ for labels and $b_j$ for right-hand records. In $\mathbb R^{n+M}$ take $p_i=e_i$, put $c=n+M+1$, and take the following auxiliary points, including the origin.
$$
 \begin{aligned}
  q_U&=-\sum_{i\in U}e_i+\sum_{j\in N(U)}b_j
                    &&(U\subseteq L),\\
  r_j&=c e_{x_j}-\sum_{i\in V_j}e_i-b_j
                    &&(j\in J),\\
  s_j&=-b_j          &&(j\in J).
 \end{aligned}
$$
Unused $q_U$ may be omitted. The construction uses at most $1+2^\ell+2M$ auxiliary points. The incidences of the two parts are carried in the coordinates of $q_U$.

**Every required implication holds.** For a stem $T=U\cup V_j$ with $j\in N(U)$ we have
$$
 q_U+r_j+\sum_{h\in N(U)\setminus\{j\}}s_h+\sum_{i\in T}p_i
                           =c\,p_{x_j}.
$$
There are $1+|N(U)|+|T|\le c$ terms on the left. Pad with the origin and divide by $c$ to get a convex combination. All implications follow by enlargement.

**No other implication holds.** Fix any closed set $A$ and choose a maximal chain of closed sets through $A$. Consecutive sets differ by one label. Indeed if there are two new labels in a cover, either one added to the smaller closed set generates both, contradicting anti-exchange. Thus the chain orders the labels with $A$ a prefix. Write $\rho$ for rank in that order. In each stem some member ranks above its root, since the prefix just before the root is closed.

Choose $B_0>\max(1,cM)$ and prescribe a linear functional $g$ by
$$
  g(e_i)=B_0^{\rho(i)},\qquad
  g(b_j)=
  \begin{cases}
      0&\text{if some member of }V_j\text{ ranks above }x_j,\\
      c\,g(e_{x_j})&\text{otherwise}.
  \end{cases}
$$
Then $g(r_j)\le0$ in either case and $g(s_j)\le0$. For every positive term $g(b_j)$ in $g(q_U)$ a higher-ranked member must lie in $U$, so the term is at most $(c/B_0)\sum_{i\in U}g(e_i)$. There are at most $M$ such terms. Hence $g(q_U)\le0$, also for empty $U$.

Every label has positive value and every auxiliary point has nonpositive value, proving separability. Every label outside $A$ has value strictly larger than all labels in $A$ as well. Applying this to $A=C(S)$ proves all required nonmemberships for $S$. The large coefficients of $g$ are proof witnesses only. They are absent from the point coordinates.

**Balancing the two parts.** We have $M\le n2^{n-\ell}$. Take $\ell=\lceil(n+\log_2(2n))/2\rceil$, which is at most $n$ for $n\ge2$. Then $2^\ell\le2\sqrt{2n}\,2^{n/2}$ and $M\le\sqrt{n/2}\,2^{n/2}$. All coordinate magnitudes are at most $c$. For one possible root partition just the other $n-1$ labels as evenly as possible. The factor $n$ disappears from the bound on $M$ because the root is fixed. This proves the upper bounds. ∎

The construction trades the number of points against the dimension. The number of entries in the full coordinate array can still be exponential. For a sparse rule list the original constructions may be smaller.

## 3. Lower bounds by counting

On $n-1$ free labels choose an arbitrary subfamily of the $\lfloor(n-1)/2\rfloor$-subsets to generate one extra root. For $n\ge5$ these $2^B$ geometries have closed singletons. The prescription is a closure by monotonicity and anti-exchange is automatic since only the root can enter.

Suppose there are at most $q$ auxiliary points and put $k=n+q$. First take a positive number of auxiliary points and pad by repetition. Empty $Q$ can be counted separately with $k=n$. In dimension at most $D$ use $h=\min(D,k-1)$ coordinates, since a configuration of $k$ points lies in an affine space of dimension at most $k-1$. Append a row of ones to the coordinate matrix. The signs, including zero, of all square minors determine the closure. Indeed a convex certificate can be reduced to linearly independent augmented columns. A nonzero minor gives pivot rows, larger minors check membership of the target in their span and signed replacements in the pivot minor give the signs of the coefficients by Cramer's rule. The row of ones enforces their sum.

The number of minor polynomials is
$$
       R=\sum_{j\ge1}\binom{h+1}j\binom kj
         =\binom{k+h+1}{h+1}-1.
$$
There are $kh$ variables and degrees at most $h+1$. Here $R\ge kh$. By the [Alon–Scheinerman form of Warren's bound, Theorem 2](https://www.tau.ac.il/~nogaa/PDFS/warren4.pdf#page=3), the base-two logarithm of the number of sign patterns is at most
$$
            kh\log_2\!\left(\frac{8e(h+1)R}{kh}\right).
$$
For unrestricted dimension this is $O(k^3)$, since $R\le 4^k$. Counting the possible empty auxiliary set changes only constants. The comparison with $2^B$ forces $k=\Omega(B^{1/3})$, and $n=o(B^{1/3})$.

For $D=O(n)$ the logarithm is $O(kn^2\log k)$ by $R\le (2k)^{h+1}$. We may suppose $q\le 2^n$ when proving the lower bound. Hence $k=\Omega(B/n^3)=\Omega(2^n/n^{7/2})$. If the cap is $n-1$, the classical construction guarantees existence in that cap. For smaller caps the same counting statement is that not every geometry can be represented with both resources bounded as above.

For a bit bound of $b(n)$ per coordinate one can instead count arrays directly. Even in larger dimension one may retain at most $k-1$ **original** coordinate rows, choosing independent rows together with the appended row of ones to preserve the row space. All affine dependencies are unchanged. Thus $O(k^2 b(n))$ bits suffice and $k=\Omega(\sqrt{B/b(n)})$. For polynomial $b(n)$ this is $2^{n/2}/n^{O(1)}$. ∎

## 4. How this relates to the score model

[One-root geometries](ONE-ROOT.md) used a minor count for the minimum number of probes, where the auxiliary hull is a simplex facet. Here the auxiliary points are unrestricted, so that count must allow all minors of the whole configuration. The lower bound measures a different resource from the minimum number of primitive tests. Both arguments are existence proofs. They do not identify an explicit worst geometry. The two-part construction above gives explicit coordinates for any supplied geometry.

## 5. Reproducible checks

The [integer check](checks/shellings.py) verifies the convex certificates and separation inequalities in every one of the 16 ordered partitions of the labels of all 485 four-label convex geometries. It also tests [the planar replacement lemma](SHELLINGS.md) on every disjoint choice of auxiliary and labelled points on a four-by-three grid with at least three labels, nonempty auxiliary set, exclusion of the labels from the auxiliary hull and closed singletons. See [the replay instructions](checks/README.md) and [the recorded counts](checks/shellings.log). These are finite checks.
