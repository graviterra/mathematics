# The same observer must work across independent draws

**Graviterra** · Michael J Reale, Ph.D. and ChatGPT Astra (AI)

Suppose a third cut is always contained in the sum of two others. The third observer can depend on both. It can even switch between being a copy of the first and a copy of the second. What happens if we repeat the experiment independently and ask for the same rank identity?

## Quantitative theorem

Work over any field $K$. Let $V$ be finite dimensional. On the single-draw space write $A_u,B_u,C_u\subset V$ for three subspaces. On two independent draws $u,v$ write $P_{uv},Q_{uv},R_{uv}\subset V\otimes_K V$ for the three replicated cuts. For subspaces $X,Y$, the notation $X\otimes Y$ means the span of their pure tensors.

Take measurable sets $S,U$ of single draws on which, respectively,
$$
C_u\not\subseteq A_u\quad(u\in S),\qquad
C_v\not\subseteq B_v\quad(v\in U).
$$
Require just the following inclusions on $S\times U$,
$$
P_{uv}\subseteq A_u\otimes V,\qquad
Q_{uv}\subseteq V\otimes B_v,\qquad
C_u\otimes C_v\subseteq R_{uv}.
$$
With integrable ranks, the expected **unnormalized** rank increment satisfies
$$
\boxed{\displaystyle
\Delta=\mathbb E\dim(P+Q+R)-\mathbb E\dim(P+Q)
\ \ge\ \Pr(S)\Pr(U).}
$$

Choose $x\in C_u\setminus A_u$ and $y\in C_v\setminus B_v$. Choose linear forms $f,g$ vanishing respectively on $A_u,B_v$ with $f(x),g(y)$ nonzero. The linear form corresponding to $(a,b)\mapsto f(a)g(b)$ annihilates $P+Q$ and is nonzero on $x\otimes y\in R$. The rank gain is at least one there and nonnegative elsewhere. Integration proves the bound. This argument needs no measurable selection of the vectors or functionals.

[TensorWindow.escape](TetraStereo/Gaussian/TensorWindow.lean) proves the separation. [TensorCost.cross_cost](TetraStereo/Gaussian/TensorCost.lean) proves the expectation bound. If the ambient dimension on replication is $D$ and the normalized defect is at most $\delta$, one of the two event probabilities is at most $\sqrt{D\delta}$.

## Exact consequence

Suppose the three inclusions hold throughout $T\times T$ and the two replicated expected ranks agree. On the **whole** window $T$, either
$$
C_u\subseteq A_u\ \text{almost everywhere},\quad\text{or}\quad
C_u\subseteq B_u\ \text{almost everywhere}.
$$
The same choice works across draws. This is stronger than allowing the choice to depend on $u$. The direct proof in [common_side](TetraStereo/Gaussian/TensorWindow.lean) uses the product measure of the two failure sets. Its statement only needs measurability and integrability at the rank level.

The equality of replicated expectations follows from (O7) if the two single-copy joins have equal ranks in the proposed realization and the specified replicated joins are its images. The tensor inclusions are separate. This restriction matters because normalized addition of filtered spaces can admit mixed grades. The theorem does not exclude abstract couplings that lack these inclusions.

## A switch invisible on every individual draw

Fix independent basis vectors $e_1,e_2$. Put $A=Ke_1$, $B=Ke_2$. Let $C=A$ or $B$ by a fair independent switch in each copy. Use exact tensor products for each doubled subspace. In every individual draw the third cut repeats a previous cut.

On two draws the first two cuts span $e_1\otimes e_1,e_2\otimes e_2$. When the switches differ, the third produces $e_1\otimes e_2$ or $e_2\otimes e_1$. The gain is one with probability $1/2$, hence $1/8$ after normalizing in dimension four. The two disjoint orders each contribute $1/4$ of raw rank in expectation. The example uses coordinate subspaces throughout. Its obstruction comes from independent composition, without any noncommuting measurement.

This is a linear-algebra illustration of the theorem. It has no asserted realization as paths of a full field object. In the [two-qubit design](EXPERIMENT.md) the distinct lines have the stronger property that the third escapes either of the first two on every eligible top-line product.

