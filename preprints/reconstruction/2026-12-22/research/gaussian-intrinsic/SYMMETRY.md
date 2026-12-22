# A symmetric family of ordinary 2-adic fields on the same Gaussian space

**Graviterra · Gaussian flags and reconstruction · Written theorem**

For the prescription of all the block shears within the original arithmetic table see [the extension by matrix units](FULL-BLOCK-LIFT.md).

Write $D$ for the completed Gaussian observations, $W$ for the original function model, $G_D$ for its rational linear automorphisms fixing every label on tuples, and $K=\mathbb Q_2$. Let $B\subset K$ be the recovered countable field and $k$ its relative algebraic closure in $K$. Put $\mathfrak c=2^{\aleph_0}$.

**Theorem.** Fix an index set $J$ with $2\le|J|\le\mathfrak c$ and a distinguished $0\in J$. On the given vectors one can choose actions $\iota_j:K\to\operatorname{End}_{\mathbb Q}(W)$ and an injective group homomorphism
$$
              \rho:\operatorname{Sym}(J)\longrightarrow G_D
$$
with the following properties.

* $\iota_0(a)=M_a$ is ordinary arithmetic multiplication. Every $\iota_j$ agrees with it on $k$. Every nonzero scalar preserves every label setwise, and all these operators commute.
* The actions together embed $\bigotimes_{j\in J,k}K$ in the operator algebra by multiplication. Each nonzero element acts invertibly. Thus any two fields meet exactly in $M_k$, and their joint fraction field acts faithfully.
* For all $a,j,\pi$ one has
  $$
               \rho(\pi)\,\iota_j(a)\,\rho(\pi)^{-1}=\iota_{\pi(j)}(a).
  $$
  All the actions and permutations commute with all 168 original frame permutations.
* Fix a transcendence basis $(c_i)_{i\in I}$ of $K/B$. Assign the [original shear and its independent block shears](../gaussian-shear-rank/README.md#6-simultaneous-extension-to-many-independent-scalars) bijectively to the pairs $(j,i)$ with $j\ne 0$, writing $U_{j,i}$ for the assigned operators. One can require $\iota_j(c_i)=U_{j,i}$ for every such pair.

The number $\mathfrak c$ of copies is sharp under the stated joint injectivity and invertibility conditions. Indeed evaluation on any one nonzero vector embeds the resulting field as a set into $W$, of size $\mathfrak c$. Distinct copies have distinct images of a given $a\in K\setminus k$. For $|J|=\mathfrak c$ the permutations alone give $2^{\mathfrak c}$ different Gaussian symmetries, by independently exchanging disjoint pairs. This is the largest possible cardinality of a group of permutations of $W$.

## 1. Lifting a group, including its relations

In [the lifting lemma](LIFTING.md#1-a-universal-representation-of-a-complete-ranked-diagram) one may simultaneously implement **every** automorphism of the ranked diagram $R$ preserving the sorts and the rational operations. The implementation can respect all products of automorphisms. In particular the order of the automorphism group need not be bounded by the number of labels.

Here are details to avoid choosing incompatible lifts one by one. Index each initial tuple by the label it represents and a repetition index. Permute the label indices, fixing the repetition indices and the positions within each tuple. The initial product types transform by the given action. At a successor stage add a separate fresh tuple for **each formal request** over the previous stage, retaining distinct requests even if they would give equivalent witnesses. An image request specifies the rational expressions for the old parameters, the matrix and the label. A coset request specifies a sequence of rational expressions and labels as in [the countable witness construction](FIELD-SIZES.md#4-building-the-extension-at-the-permitted-densities). Eligibility of a request is invariant under automorphisms. Its full syntactic index, including all parameters, transforms without making any choice of representatives.

We describe joint types for several fresh tuples in the same stage. Take a finite list of old symbols and a finite list of the new requests. At cutoff $m$, include all old parameters needed for the image requests and the first $m$ conditions of each coset request. Intersect the old joint type times the free witness tuples with all these constraints. Project to the desired list. The following facts justify this prescription.

1. Each set of constraints for one request projects onto the **full** old type of the enlarged parameter list. For image requests this is the image identity. For the cosets, include also the finitely many old symbols from a solution of that finite list, then project them out. The claim is preserved on adjoining extra old symbols by pulling back over their common parameter list.
2. Distinct requests have separate witness variables. Thus their simultaneous intersection over the old coordinates still projects onto the entire old type. Dropping a request gives just the type computed without that request, by the same fiber product identity. Projecting some positions of a witness tuple uses that tuple in full before projection.
3. The finite-cutoff labels decrease as $m$ grows. Pass to their metric limits. Projection commutes with these limits, so all the rules for sublists, including the unchanged old types, survive. The constraints are imposed on the limit by closedness of inclusion.

Every operation used on the finite lists commutes with diagram automorphisms. Consequently permuting the indices of the requests transforms **all** joint types by the prescribed action. At limit stages use the union on finite lists. The size estimate and the $\omega_1$ rounds of the lifting lemma are unchanged. On quotienting the rational span by expressions of zero type, the actions descend to rational bijections with the group law, carrying each label to its indicated image. Faithful interpretation of labels ensures injectivity for the group of diagram automorphisms. Transport along one isomorphism of representations from the lifting lemma gives the assertion on any representation satisfying its three conditions.

## 2. The field and its action

Let $T$ be the tensor product in the theorem, interpreted as the directed union of the finite tensor products under insertion of units. It is a domain. Indeed the [two-field argument](LIFTING.md#3-two-commuting-copies-of-the-2-adic-field) proves that $K\otimes_k E$ is a domain for **every** field $E$ over $k$, since the specialization on the right uses only a finitely generated $k$-subalgebra. Induct on the number of factors by embedding the previous tensor product into its fraction field before adjoining the next $K$. Tensoring over a field preserves injectivity by expansion in a basis. In particular all the finite subproducts embed. The basis also shows that the intersection of any two factor fields is $k$.

Set $L=\operatorname{Frac}(T)$, and denote the natural embeddings by $\epsilon_j$. This field has size $\mathfrak c$. In it the family $\epsilon_j(c_i)$ for $j\ne0$ is algebraically independent over $\epsilon_0(K)$. Indeed the $c_i$ remain a transcendence basis over the algebraic extension $k/B$, and products of finite lists of independent monomials in separate factors are independent in their tensor product. Thus
$$
             F=\epsilon_0(K)\big(\epsilon_j(c_i):j\ne0,\ i\in I\big)
$$
has the given arithmetic interpretation on $W$ by $\epsilon_0(a)\mapsto M_a$ and $\epsilon_j(c_i)\mapsto U_{j,i}$. Both index sets have cardinality $\mathfrak c$, as required for the prescribed bijection.

By [field extension over the given base](LIFTING.md#2-a-field-extension-at-the-level-of-ranks) and the [coefficient rank formula](VARIABLE.md#2-a-coefficient-calculation-without-conjugators), extend $D[F]$ to $D[L]$. Every permutation of $J$ acts on $T$ and $L$ by permuting the factors. The resulting relabeling of $D[L]$ fixes $D$ and is well defined because the ranks of all finite terms agree under the relabeling. Rational operations and rank completion preserve the group law. Apply Section 1 with $R=D[L]$. Its restriction to $D[F]$ identifies with the given arithmetic interpretation by the uniqueness in the lifting lemma. **One** such identification carries the whole action over to the original vectors.

To keep frame equivariance perform this construction on one summand and repeat identically on all summands, as in [the two-field construction](LIFTING.md#3-two-commuting-copies-of-the-2-adic-field). The coefficient rank formula extends the old relabelings to $D[L]$ fixing its field graphs. Each action on a summand fixes every relabeled old test, and the repeated actions commute with permutations of the summands. This proves the theorem.

## 3. What this says about the realization

For any $\pi$ with $\pi(0)=j$, the transported full arithmetic table $\rho(\pi)\mathcal H$ has $\iota_j(K)$ as its ordinary scalar field. If a specified table for each $j$ is wanted one can choose the transposition $(0\,j)$, and the identity for $0$. The embedded Gaussian observations and original frame maps remain fixed throughout. The theorem gives a common ranked enlargement for the **field graphs** over $D$. It makes no assertion that all the full transported arithmetic tables have a common ranked enlargement, or that a permutation stabilizing $0$ preserves the original full table.

The original shear is a coordinate of one of the new scalar fields. It is central in the corresponding transported table and is conjugated to its cube in the original table. The distinction between those two descriptions therefore requires information beyond the completed observations.
