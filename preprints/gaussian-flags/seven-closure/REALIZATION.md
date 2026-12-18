# A rational space from functions of small image

**Written theorem.** Let $E_n$ be finite free modules of ranks $d_n>0$ over $R_n=\mathbb Z/2^{N_n}\mathbb Z$, where $N_n\to\infty$. Put $L_n=N_n d_n$. Normalize the length of a submodule of $E_n^a$ by dividing its base-two log cardinality by $L_n$. The metric limit below admits a representation by actual subspaces of one $\mathbb Q$-vector space, in all finite arities, with the specified normalized ranks. No external arithmetic existence theorem is used.

## 1. The issue with linear test maps

The submodule $2E_n$ has codimension $1/N_n$ in normalized length. Thus $2E_n$ must represent the entire limiting space. Yet for every linear map $A:E_n\to E_n$, the difference $I-2A$ is invertible by a finite geometric series. Taking linear test maps and merely discarding maps of small image would make the class of the identity indivisible by two.

Instead take **all functions** from a large finite set, and charge the log of the number of values they actually take. This allows a section of multiplication by two on its image, even though no suitable linear section exists.

## 2. The vector space

Fix a free ultrafilter $\mathcal U$ on the positive integers throughout. Take $\Omega_n=E_n^n$ as a set. For a sequence of functions $f_n:\Omega_n\to E_n^a$ put
$$
 c(f)=\lim_{\mathcal U}\frac{\log_2|\operatorname{im} f_n|}{L_n}.
$$
This is between zero and $a$. It is unchanged by negation, and $c(f+g)\le c(f)+c(g)$ since the image size of a sum is at most the product of the two image sizes. In arity one let $W$ be the additive group of all sequences modulo the subgroup $c=0$. In each fixed finite arity the same quotient is $W^a$. The joint image size dominates every marginal image size and is bounded by their product.

For $k\in\mathbb Z\setminus\{0\}$ write $v=v_2(k)$. In any quotient $B$ of $E_n^a$ the kernel and cokernel of multiplication by $k$ have equal cardinality at most $2^{va d_n}$. Indeed $B/kB$ is a quotient of $(R_n/kR_n)^{ad_n}$. Thus if $c(kf)=0$, then $c(f)=0$ by the bound on fibre sizes. Conversely choose one representative of each coset of $kE_n$ in $E_n$, subtract the representative from each value of $f_n$, and choose any preimage of the result under multiplication by $k$. The subtracted function has cost at most $v/N_n$ at that stage. This gives a preimage in $W$. Every nonzero integer therefore acts bijectively. The abelian group $W$ has its unique rational vector space structure.

## 3. Membership and separation

For $U=(U_n\le E_n^a)$ define
$$
 \widehat U=\left\{[f]:\lim_{\mathcal U}
 \frac{\log_2|\operatorname{im}(f_n\bmod U_n)|}{L_n}=0\right\}.
$$
Here the image consists of attained cosets. This is well-defined because changing a representative by a negligible function can multiply the number of cosets by at most its image size, in either direction. It is a subgroup and a rational subspace by the same fibre bound applied to $B=E_n^a/U_n$. Equivalently a member has a representative with values in $U_n$ at every stage. Subtract one representative per attained coset.

With $r_n(U)=\log_2|U_n|/L_n$ put
$$
 e(U,V)=\lim_{\mathcal U}\big(r_n(U)-r_n(U\cap V)\big).
$$
Then $\widehat U\subseteq\widehat V$ exactly when $e(U,V)=0$. The upper bound follows by counting the cosets of $V_n$ met by all of $U_n$. For necessity take a function enumerating $U_n$ at each $n\ge a$, which is possible because $|\Omega_n|\ge|E_n^a|$. Its attained cosets have exactly the required cardinality. In particular the dimension $\dim\widehat U=\lim_{\mathcal U}r_n(U)$ and the relative dimension $e$ depend only on the represented subspaces, and proper inclusion strictly increases dimension.

## 4. All matrix operations

* For intersections, the coset modulo $U_n\cap V_n$ is determined by the two individual cosets. For sums, choose pointwise decompositions of a representative valued in $U_n+V_n$.
* For an integer matrix $A$ the image of $\widehat U$ equals the hat of the stage images, by choosing pointwise lifts of functions with values there. The preimage of $\widehat V$ equals the hat of the stage preimages, since $A$ induces an injection from the quotient by $A^{-1}V_n$ to the quotient by $V_n$.
* To use a rational matrix clear a common denominator. Its image and preimage on rational subspaces are unchanged by this nonzero scalar multiplication. Products, rational column spans and the box product are finite expressions in these operations.

Length additivity gives modularity and rank-nullity at every stage. In particular $e(AU+V,V)=e(U,A^{-1}V)$ in the limit. The full space in arity one has mass one. All four operations are nonexpanding in each subspace argument for the symmetric rank distance $\rho=e(U,V)+e(V,U)$. For example, the quotient of $U\cap C$ by $U\cap V\cap C$ injects into $U/(U\cap V)$, and the image of $U$ modulo $V+C$ is a quotient of that same space. For images and preimages use the matrix identity and monotonicity. Thus every fixed finite expression is continuous.

## 5. Completeness

In each arity take all hats as the distinguished spaces. If a sequence is Cauchy, pass to a subsequence $U^j$ with consecutive limit distances below $2^{-j}$. For each $k$ the indices $n\ge k$ where every consecutive stage distance for $1\le j<k$ is below $2^{-j}$ form an ultrafilter-large decreasing family $B_k$. At stage $n$ use the representative of $U^{k(n)}$, where $k(n)$ is the largest $k\le n$ with $n\in B_k$. For fixed $j$ the resulting distance to $U^j$ is bounded in the limit by $\sum_{i\ge j}2^{-i}$. This proves completeness. Bounded monotone families indexed by the natural numbers are Cauchy by dimension subtraction. Their limits are the required suprema or infima by closedness of inclusion. All countable joins or meets used here are in the distinguished lattice.

This verifies the finite-mass rank axioms of [Shtukas over Spec Z, Definition 2.1](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=4). A stagewise permutation of module summands acts on function values, preserves image counts and carries hats to hats. It acts rationally on $W$ and preserves ranks in every arity.
