# A division ring of invisible difference operators

**Graviterra · Gaussian flags and reconstruction · Written proof**

The shear $U$ and the change of basis $L$ that cubes it generate considerably more than the commuting rational functions of $U$. Allow sums, products and inverses of nonzero expressions in **both** operators. The resulting rational operators form the division ring
$$
 \boxed{\quad
   \mathscr Q=\operatorname{Frac}\!\left(
    \bigcup_{j\ge0}\mathbb Q(t^{1/3^j})[\,z;\alpha\,]\right),
       \qquad z a=\alpha(a)z,\quad \alpha(t)=t^3 .
 \quad}                                                        \tag{1}
$$
Here the increasing union refers to the coefficient fields. Use the skew polynomial ring over their union. Every nonzero element fixes all the old distinguished subspaces. More sharply, **each element outside $\mathbb Q$ gives exactly the same ranks as $U$ in every finite test of a single extra operator over the old diagram**. Thus its difference from every old observable operator is bijective of normalized rank one. This includes expressions that mix $U$ and $L$ in either order.

The assertion about one extra operator holds even if the other operators exist in the ambient model. Naming two at once can distinguish them, for instance by testing commutation. No such noncommutative division ring of invisible operators is possible in [the other realization of the same seven-reading diagram](RIGIDIFICATION.md). The argument here starts from the actual extra action in the exterior model, or from an extension with the indicated hypotheses.

## 1. Hypotheses

Let $D$ be a mass-one rational linear structure. Work in a rank-preserving extension with distinguished graphs of a field $K$, acting by $a\mapsto M_a$, and of a bijection $L$. Each $M_a$ for $a\ne0$ and $L$ preserves every old distinguished subspace setwise in every arity. Suppose
$$
                L M_a L^{-1}=M_{\sigma(a)}
$$
for a unital field endomorphism $\sigma$ of $K$, with an element $u$ having infinitely many distinct forward iterates. We identify field elements with their operators. The [original realization](SPECIALIZATION.md#5-what-this-proves-about-the-seven-reading-shear) has $K=\mathbb Q(U)$, $u=U$, $\sigma(U)=U^3$.

Let $K_\infty=\bigcup_{i\ge0}L^{-i}KL^i$. The fields are nested by the hypothesis. Conjugation by $L$ is an automorphism $\alpha$ of this union. For the original one-variable action the identifications $t^{1/3^i}\mapsto L^{-i}UL^i$ respect cubing and identify it with the union in (1).

## 2. Turning the conjugator into a shift with one exceptional column

Use $w$ copies of the vector space $V$, with ranks divided by $w$. Repeat each old relation on the copies. For $0\le i<w$ define a column and a map by
$$
       c_i=\big((\sigma^{w-1-i}u)^j\big)_{0\le j<w},
       \qquad B_i(v)=c_i L^{-i}v .
$$
The matrix $B$ whose columns are the $B_i$ is invertible. It is a Vandermonde matrix over $K$ composed with an invertible block diagonal operator. It has distinguished graph and preserves each repeated old relation in both directions. In particular changing coordinates by $B$ preserves all the relevant ranks. With diagonal actions denoted by a superscript $(w)$,
$$
    B^{-1}a^{(w)}B=\operatorname{diag}(\alpha^i(a))_{0\le i<w}
             \quad(a\in K_\infty),\qquad
    L^{(w)}B_i=B_{i-1}\quad(i\ge1).
$$
Indeed the field elements commute with the entries of $c_i$, and $\alpha(c_i)=c_{i-1}$ for $i\ge1$. Thus $B^{-1}L^{(w)}B$ agrees with the backward cyclic shift except possibly on column zero. Their normalized rank difference is at most $1/w$ and their graph distance at most $2/w$.

## 3. Every nonzero difference polynomial is a bijection

Consider $\sum_{j=0}^h a_j L^j$ with $a_j\in K_\infty$ and $a_h\ne0$. In the coordinates above, keep only input columns $h,\ldots,w-1$ for $w>h$. No iterate up to $h$ from these columns uses the exceptional step. On output rows $0,\ldots,w-h-1$ we obtain a triangular matrix with diagonal entries $\alpha^i(a_h)$, all invertible. Its rank is $(w-h)/w$ in the normalized scale. The full rank of the original operator is thus at least $1-h/w$ for every $w>h$. It is one. Strict rank and rank-nullity give a genuine bijection.

This proves injectivity of the skew polynomial representation with $z\mapsto L$. Each polynomial maps the old predicates into themselves. Nonzero polynomials preserve them setwise by equality of ranks. Inverses are given by reversing graphs.

Here are details that justify the fraction notation. Degrees add under multiplication of nonzero skew polynomials since $\alpha$ is an automorphism. Coefficients can be put on either side. Two nonzero polynomials $P,Q$ of degrees $p,q$ have a common nonzero right multiple. In the right vector space of polynomials of degree at most $p+q$, the subspaces $P\mathcal P_{\le q}$ and $Q\mathcal P_{\le p}$ have dimensions $q+1$ and $p+1$, respectively. They must intersect nontrivially. Consequently the operators $A B^{-1}$ for nonzero $B$ form a division ring. Use common right multiples to put sums over a common denominator and to rewrite $B^{-1}C$ as a right fraction in products. Inversion exchanges numerator and denominator. No nonzero fraction acts as zero. All these operators have distinguished graphs, and the nonzero ones preserve every old relation setwise.

The ring is noncommutative because $LuL^{-1}=\alpha(u)\ne u$. These algebraic constructions use the usual skew polynomial framework, for which see [Lam and Leroy on Ore extensions](https://leroy.perso.math.cnrs.fr/Articles/homomorphismsOre.pdf). The rank estimate is what permits actual inverses in the given representation.

## 4. Conjugates with invertible evaluation matrices

From here specialize to $K=\mathbb Q(t)$ and $\sigma(t)=t^3$. Write $z=L$. Each nonzero $x\in\mathscr Q$ has a lowest term $c z^d$ with $c\in K_\infty^\times$ and $d\in\mathbb Z$. For clarity, work in the formal skew Laurent series with coefficients on the left, exponents bounded below, and multiplication
$$
               (a z^i)(b z^j)=a\alpha^i(b)z^{i+j}.
$$
Each coefficient of a product is a finite sum. A nonzero series factors as an invertible monomial times $1+y$ of higher-order error, inverted by the formal geometric series. The skew polynomial embedding extends to our fractions by these inverses. Common right denominators show well-definedness, since a fraction is zero as an operator exactly when its polynomial numerator is zero. The lowest exponent is an additive valuation on products. Series of nonnegative valuation have residue their coefficient of $z^0$, in $K_\infty$.

A square matrix over $\mathscr Q$ with entries of nonnegative valuation is invertible if its residue matrix is. Otherwise a nonzero right kernel vector exists by division ring elimination. Multiply that vector on the right by a power of $z$ so its smallest entry valuation is zero. Reduction gives a nonzero kernel vector of the residue matrix, impossible.

**Claim.** For each $x\in\mathscr Q\setminus\mathbb Q$ and every $n\ge1$ there are $n$ conjugates $x_i$ by invisible units for which the matrix
$$
                     E=(x_i^j)_{0\le i,j<n}                    \tag{2}
$$
is invertible. No general rule that distinct noncommuting nodes suffice is used. For the general problem see [Lam and Leroy, *Vandermonde and Wronskian matrices over division rings*](https://doi.org/10.1016/0021-8693(88)90063-4).

If $d=0$ and $c\notin\mathbb Q$, take $x_i=z^i x z^{-i}$. Their residues $\alpha^i(c)$ are distinct. Indeed some forward iterate of $c$ is a nonconstant rational function of $t$, after which its degree triples at each step. An earlier repetition would persist under forward iteration. The residue of (2) is an ordinary invertible Vandermonde matrix.

If $d=0$ and $c\in\mathbb Q$, replace $x$ by $x-c$. This is nonzero and has positive valuation. A family working for $x-c$ works for $x$ too, by an invertible triangular change of columns using the ordinary binomial formula for the central constant $c$.

If $d\ne0$, take $x_i=t^i x t^{-i}$. Write $c_j z^{jd}$ for the lowest term of $x^j$, including $c_0=1$. Multiply column $j$ of (2) on the right by $z^{-jd}$. The resulting entries have valuation zero with residues
$$
                 c_j\left(t/\alpha^{jd}(t)\right)^i .
$$
The nodes indexed by $j$ are distinct, including for $d<0$, since $\alpha$ is an automorphism and $t$ has no period. This is the transpose of an ordinary Vandermonde matrix up to nonzero column factors. It is invertible. This proves the claim in all cases.

## 5. The rank of every single-operator test

Consider a pencil $P(y)=P_0+yP_1$ as in [the specialization proof](SPECIALIZATION.md#2-the-interpolation-bound), with old domain $X$ and rational coefficient maps. Its block convolution rank $R_n$ is defined using only $D$. Use (2) to evaluate the input coefficient list at the $n$ conjugates of $x$. Even though the conjugates need not commute with one another, evaluation is an isomorphism on $X^n$. The matrix and its inverse have entries in $\mathscr Q$, preserving the old relation by inclusion. Rational coefficient maps commute with each entry. Evaluation of the output in row $i$ gives precisely $P(x_i)$ applied to the evaluated input, since left multiplication by $x_i$ advances the powers in that row.

The kernel of evaluation on output lists injects into the last coefficient by (2), and for convolution outputs this coefficient lies in $\operatorname{im}P_1$. All conjugates give the same rank, since their conjugating operators fix all old domains. Therefore
$$
               n\,r(P(x))\le R_n\le n\,r(P(x))+r(P_1).
$$
By rational interpolation $R_n/n$ tends to the generic rank. Thus $P(x)$ attains it. The [two-pencil reduction](SPECIALIZATION.md#3-every-finite-construction-reduces-to-two-pencils) applies without any other new coefficient. It gives
$$
 \boxed{\quad r(A(x))=r_{\rm gen}(A)=r(A(U))
             \quad\text{for every }x\in\mathscr Q\setminus\mathbb Q .\quad}
$$
In particular every such $x$ has bijective difference from every operator with old distinguished graph, by the graph-intersection test of [Section 5](SPECIALIZATION.md#5-what-this-proves-about-the-seven-reading-shear). Every nonzero rational polynomial in $x$ acts bijectively by the same test on polynomial images, so $x$ is transcendental over $\mathbb Q$. Also the center of $\mathscr Q$ is precisely $\mathbb Q$. A nonrational central element cannot have the invertible evaluation matrix (2) for $n=2$, since both rows would coincide.

These statements use one unknown operator and any number of old parameters. The [joint structure with the conjugator](SHIFT.md) can also be recovered under the stated field-action hypotheses. This is a written argument. The accompanying Lean replay handles the commuting orbit and projected-kernel estimates, without asserting a formalization of the skew field or its valuation.

## 6. General form and scope

Let $\Delta$ be any division ring of operators with distinguished graphs in an extension whose units preserve all old labels. If $x\in\Delta$ is transcendental over the center of $\Delta$, the conclusion of Section 5 holds. More generally, for any elements $u_1,\ldots,u_n$ independent over the center, there are units $g_i$ such that
$$
                   (g_i u_j g_i^{-1})_{1\le i,j\le n}
$$
is invertible. To prove this, suppose the rows for all conjugators fail to span the left row space. A common nonzero right column in their kernel would give a relation
$$
                         \sum_j u_j z a_j=0
                         \qquad(z\in\Delta)
$$
by left multiplying by the inverse conjugator. Choose a relation with the fewest nonzero coefficients. By right scaling, make one of these coefficients one. Substitute $zb$ and subtract the original relation multiplied on the right by $b$. The new coefficients $ba_j-a_jb$ have smaller support and so are all zero. As $b$ was arbitrary all the $a_j$ are central. Now take $z=1$, contradicting independence. Apply the result to the powers of $x$ to obtain (2). See also the [general theory of conjugacy classes over division rings](https://leroy.perso.math.cnrs.fr/Articles/algebraicconjugacyclasses.pdf).

There is a useful multivariable consequence. Let $Z$ be the center of $\Delta$, and take any **commutative** subfield containing $Z$. Every rank test of elements of this subfield over $D$ is determined by its abstract field structure over $Z$ and the ranked diagram $D[Z]$. Indeed the coefficient-space proof in [the joint reconstruction theorem](SHIFT.md#1-determining-the-scalar-ranks) works with these conjugation matrices replacing the successive field embeddings. All $g_i$ fix $D[Z]$ since they commute with the center. For a coefficient $a$ acting by left multiplication, evaluation in row $i$ sends the product $au_j$ to $(g_i a g_i^{-1})(g_i u_j g_i^{-1})$, in precisely that order. Polynomial growth of the coefficient spaces uses only commutativity of the chosen subfield.

**What is classical.** For the skew Laurent algebra over $K_\infty$, uniqueness of its Sylvester rank in the infinite-order field case already follows from [Jaikin-Zapirain and López-Álvarez, Corollary 5.2](https://arxiv.org/pdf/2012.15844#page=20). A field has only trivial inner automorphisms, so their infinite-inner-order hypothesis holds here. Section 3 gives a direct estimate inside a ranked linear structure. Sections 4–6 concern tests with arbitrary old distinguished relations, which are extra parameters beyond the skew Laurent algebra.

**Why the graph hypothesis matters.** Take $V=K_\infty$ of (1), the old predicates the $K_\infty$-spans of rational subspaces in each arity, and as extension all $K_\infty$-linear subspaces with their usual dimension. Multiplication by $t$ has distinguished graph. The automorphism $\alpha$ is an external rank-preserving rational bijection fixing all old predicates and conjugating this multiplication to its cube. But $\alpha-I$ kills $1$. Its graph cannot be included together with these scalar graphs in any faithful ranked extension on the same vectors satisfying the hypotheses of Section 1, by Section 3. A transport of ranks alone suffices for [single-scalar specialization](SPECIALIZATION.md), while the difference-operator theorem uses the distinguished graph of the conjugator.
