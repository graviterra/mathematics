# The maximum number of conjugacy classes with identical finite observations

**Graviterra · Gaussian flags and reconstruction · Written proofs**

Use the original complete old model $W$, its graph algebra $A$ and shear $U$. Let $R=A[t]$ with central variable, acting through $T$ on $W_T$, and $\mathfrak c=2^{\aleph_0}$. The [conjugacy criterion](INJECTIVE.md) consists of three requirements.

* **Injectivity.** The left $R$-module $W_T$ is injective.
* **Positive growth.** Every $x\ne0$ has $h_T(x)=\lim_n s_n(T,x)/n>0$, where $s_n(T,x)$ is the old support rank of its first $n$ iterates.
* **Multiplicity.** There are $\mathfrak c$ independent free $R$-cyclic submodules.

**Theorem.** Even assuming all the matrix resolvents $T^{(m)}-a$ for $a\in M_m(A)$ are bijective, each one of these three requirements can fail alone. In each of the first two cases the number of conjugacy classes is exactly $2^{\mathfrak c}$, the maximum possible.

| Sole requirement omitted | Additional facts for the counterexamples |
|---|---|
| Injectivity | Every family of finite tests with a finite-test infimum has literal intersection. A decreasing sequence of cosets of finite tests can have empty intersection. |
| Positive growth | Every consistent family of cosets of finite tests has a solution. A decreasing sequence of finite tests of ranks tending to zero can have nonzero intersection. |
| Multiplicity | Both intersection and coset properties hold. The possibilities are classified by [old complete models](ENVELOPES.md). |

Here a finite test uses arbitrary completed old labels and finitely many rational constructions with the named graph. All examples have **exactly the shear's finite ranks, operations and inclusions** by [the finite resolvent theorem](FINITE-RESOLVENT.md). The third row follows from [the injective-envelope calculation](INJECTIVE.md), for example using the envelope of one free copy of $R$. We prove the first two rows, including a general characterization of the missing coset solutions.

## 1. A family of pairwise incomparable growth rates

Use the [sublinear construction](RESOLVENT-ORBIT.md), which accepts any nondecreasing unbounded $g$ with $g(1)=1$ and $g(n)/n$ nonincreasing to zero. There are $\mathfrak c$ such functions $g_\alpha$, no two comparable up to a constant factor.

Indeed index them by infinite binary sequences. Write $g_\alpha(2^j)=2^{a_\alpha(j)}$ with $a_\alpha(0)=0$ and successive increments in $\{0,1\}$. Enumerate positions of a sequence in a list $i(1),i(2),\ldots$ visiting each position infinitely often. At stage $k$ use four blocks of $k$ increments each. If bit $i(k)$ is zero the values on the four blocks are $1,0,0,1$, otherwise $0,1,1,0$. Thus the exponents agree at the ends of stages. At a differing stage the ratios after the first and third blocks are $2^k$ and $2^{-k}$ in some order. Interpolate between successive powers of two by a constant or by a function proportional to $n$, according to the increment. Both the number of ones and the number of zeros tend to infinity, giving the required growth and decay.

For every nonempty subset $F$ of the index set form the old metric completion of the direct sum of the systems $X_\alpha$ from Section 3 of the sublinear construction for $\alpha\in F$. Each coordinate projection is contractive. Each finite sum has (2) of that note, namely zero limiting growth for every vector, and the property passes to the completion by closedness. No nonzero finitely generated invariant submodule can occur. Its projection to each coordinate would be such a submodule or zero, and the projections separate points. For the last fact, every vector is approximated by finite sums and projections to finite sets of coordinates are contractive.

Now take the injective essential extension $S_F$ in Section 5 of that note. Its old module is separated, faithful and complete, its size is at most continuum, all matrix resolvents are bijective, and every vector has zero limiting growth. Moreover
$$
  \boxed{\quad
     \exists\,0\ne y\in S_F,\quad s_n(t,y)=O(g_\beta(n))
           \qquad\Longleftrightarrow\qquad \beta\in F .
        \quad}                                                     \tag{1}
$$
For $\beta\in F$ use the witness in the corresponding summand. Conversely take a nonzero polynomial multiple $x$ of $y$ belonging to the completed sum, by essentiality. Some projection $x_\alpha$ is nonzero. If the polynomial degree is $d$, then
$$
           c_{x_\alpha}g_\alpha(n)\le s_n(t,x_\alpha)
                 \le s_n(t,x)\le s_{n+d}(t,y).
$$
The last quantity is $O(g_\beta(n))$ under the proposed bound since $g_\beta(n+d)\le (1+d/n)g_\beta(n)$. Incomparability proves (1).

## 2. Failure of positive growth alone

Take $W_U\oplus S_F$. This is injective over $R$, contains the required free family from $W_U$ and has all matrix resolvents. It is old-isomorphic to $W$ by [the resolvent criterion](RESOLVENT.md). Its submodule of vectors of zero limiting growth equals the second summand, by projecting to the first. Hence (1) separates these conjugacy classes.

For clarity, every injective $R$-module solves arbitrary consistent families of cosets of finite tests. Present the tests by polynomial equations using auxiliary witnesses, allowing separate witnesses for each coset. Such a system asks for a homomorphism from a free left $R$-module on the unknowns with prescribed values on the relation rows. Finite consistency makes these prescriptions a well-defined homomorphism on their span, since every relation among rows uses only finitely many. Extend by injectivity.

On the other hand a nonzero vector $x$ in the second summand is in each of the finite tests $Y_n(t)$ requiring its first $n$ iterates to lie in the old support of that list for $x$. These are decreasing by projection of supports. Their ranks are at most $s_n(t,x)/n\to0$ by [the finite rank formula](FINITE-RESOLVENT.md). Thus the zero meet fails to be a literal intersection.

## 3. The obstruction to coset solutions at positive growth

Here is a general description. Let $H$ be any faithful complete old system of size at most continuum with all matrix resolvents bijective and with positive growth for every nonzero vector. Form its injective envelope $E$ over $R$. The construction of [RESOLVENT-ORBIT.md §5](RESOLVENT-ORBIT.md) applies without the zero-growth assumption on the initial system. It gives an essential extension of size at most continuum, still separated and complete over $A$ and with every matrix resolvent bijective. Positive growth passes to $E$. For $0\ne y\in E$ some nonzero polynomial multiple $x$ lies in $H$, so $s_{n+d}(t,y)\ge s_n(t,x)$ for a fixed degree $d$.

The quotient
$$
                                Q=E/H                              \tag{2}
$$
is a separated complete old module by old closed splitting. It has all the matrix resolvents, since they are bijective on both the source and the submodule. Every vector of $Q$ has zero limiting growth. Indeed the annihilator of $y+H$ is essential in $R$. For any nonzero left ideal $J$, either $Jy=0$ or $Jy$ meets $H$ nontrivially. Use the [leading-coefficient test](ENVELOPES.md) for essential annihilators. This direction of that test needs no faithfulness of $Q$, since positive growth yields an embedding $Rp\hookrightarrow R(y+H)$ with annihilator disjoint from the corresponding nonzero old polynomial summand.

Conversely, let $E$ be an injective positive-growth system with all matrix resolvents and let $E\to Q$ be an $R$-linear surjection onto a complete old module with all matrix resolvents and zero limiting growth for every vector. The kernel is closed over $A$ and inherits all matrix resolvents by bijectivity on the other two modules. The kernel is essential. Otherwise a nonzero submodule of $E$ would embed in $Q$, preserving its old orbit dimensions, impossible. Thus $E$ is the injective envelope of the kernel. In particular isomorphic kernels yield isomorphic quotients. An isomorphism on essential submodules extends to an isomorphism of injective envelopes by the kernel and splitting argument of [INJECTIVE.md §3](INJECTIVE.md).

We give an explicit coset obstruction whenever (2) is nonzero. Both $E$ and $H$ have the finite diagram of the shear, and every finite test on $H$ is the restriction of the corresponding one on $E$. Indeed use the rational projections in [FINITE-RESOLVENT.md §3](FINITE-RESOLVENT.md). Inverses of full pencils restrict to the given inverses since they are bijective on both spaces. Every idempotent image on $H$ thus agrees with the intersection of its image on $E$ with the corresponding power of $H$. In particular all the intersection assertions in the first row of the table pass from $E$ to $H$, since $E$ satisfies them by [the classification of injective nonsingular systems](ENVELOPES.md).

Choose $0\ne x\in Q$, lift it to $w\in E$ and put $Y_n(t)$ equal to the test that the first $n$ iterates lie in the old support of that list for $x$ in $Q$. The cosets on $H$ given by
$$
                      w-z\in Y_n(t)(E),\qquad z\in H               \tag{3}
$$
are decreasing and nonempty. To see nonemptiness let $p_n$ be the rational projection onto this test. The quotient map intertwines all the rational expressions as well. Indeed the full pencil inverses act on the quotient, since the pencils and their inverses preserve $H$ and the induced maps are mutual inverses. The polynomial, inverse and projection identities therefore descend, so the induced projection has image exactly the indicated test also on $Q$. Thus $w-p_n w\in H$ is a solution. Its translates by $Y_n(t)(H)$ are exactly the solutions in $H$.

A common solution would give $w-z\ne0$ in $E$ with $s_n(t,w-z)\le s_n(t,x)$ for all $n$. This contradicts positive growth in $E$. Hence, in the positive-growth class with full matrix resolvents, (2) vanishes exactly when every decreasing sequence of nonempty cosets of finite tests has nonempty intersection. The reverse implication uses the explicit obstruction, and a zero quotient gives even arbitrary coset solvability by Section 2.

## 4. Failure of injectivity alone

For every $S_F$ in Section 1 choose a surjection of $R$-modules
$$
                      f_F:W_U\longrightarrow S_F
$$
as follows. Split the independent family of $\mathfrak c$ free $R$-generators inside $W_U$ into two parts of that cardinal. Send the first list onto the entire underlying set of $S_F$ and the second to zero. Extend from their free sum by injectivity of $S_F$.

The kernel $H_F$ contains $\mathfrak c$ independent free cyclics, so is faithful. Section 3 gives old completeness, all matrix resolvents and essentiality inside $W_U$. Hence $H_F$ is old-isomorphic to $W$ by [the resolvent theorem](RESOLVENT.md), and growth is positive there. It lacks the coset solutions (3), so cannot be injective. The quotient of its injective envelope by $H_F$ is $S_F$. Isomorphic kernels would therefore contradict (1) for distinct $F$.

There are $2^{\mathfrak c}$ nonempty choices of $F$, and at most $\mathfrak c^{\mathfrak c}=2^{\mathfrak c}$ operators on the original set. This proves the exact cardinality in both rows and the theorem.
