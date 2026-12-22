# What tensor sums of integer lattices recover

**Graviterra** · Independent composition

[Overview](README.md) · [Comparison with filtrations](FILTRATIONS.md)

This is a written result for full-rank sublattices of $\mathbb Z^d$, with $d\ge1$. It supplies an arithmetic model in which the same argument as for filtrations gives an exact answer. It makes no identification with the geometric counts of a simplex.

Let $A_1,\ldots,A_m,C$ be such lattices, with $m\ge1$. Tensor over $\mathbb Z$ in the fixed ambient tensor power, and write $R_n=\sum_i A_i^{\otimes n}$. For a prime $\ell$ and a nonzero rational multilinear form $T$ in $n$ slots set
$$
 b_{A,\ell}(T)=-\min_{x_j\in A,\ T(x_1,\ldots,x_n)\ne0}
                 v_\ell\big(T(x_1,\ldots,x_n)\big),
 \qquad v_\ell(\ell)=1.
$$
The minimum is attained on tuples from any chosen lattice basis. Indeed all evaluations are integral combinations of these, and at least one basis value is nonzero. The minus sign makes the score increase with the lattice under inclusion.

## One convex combination per prime

**Theorem.** The containments $C^{\otimes n}\subseteq R_n$ hold for all $n\ge1$ exactly when, for each prime $\ell$, there is one probability vector $p^{(\ell)}$ on the alternatives satisfying
$$
 b_{C,\ell}(T)\le\sum_i p_i^{(\ell)} b_{A_i,\ell}(T)
$$
for every degree and every nonzero rational multilinear form $T$. Only primes dividing at least one of the indices $[\mathbb Z^d:A_i]$ need be considered.

**Proof.** In a fixed degree, the image of a sum of lattices under the corresponding linear functional is the sum of their images. Its minimum valuation is the smallest of their minimum valuations. Thus containment implies
$$
 b_{C,\ell}(T)\le\max_i b_{A_i,\ell}(T).
$$
Conversely, if containment fails, write an offending element in a $\mathbb Z$-basis of $R_n$, which has full rank. Some rational coordinate is nonintegral. The corresponding dual coordinate is integral on $R_n$ and has negative valuation on that element at some prime. Its associated multilinear form violates the displayed inequality, since pure tensors generate $C^{\otimes n}$. At primes where all the $A_i$ have index a unit their localizations are the full ambient lattice, so the comparison is automatic.

Now $b_{A,\ell}(T\otimes U)=b_{A,\ell}(T)+b_{A,\ell}(U)$ by the basis formula. At fixed $\ell$, form all vectors $(b_{A_i,\ell}(T)-b_{C,\ell}(T))_i$. Their positive cone misses the open negative orthant. Otherwise a finite rational combination would enter that orthant by strictness, and clearing denominators and concatenating tests would contradict the maximum inequality. A separating functional has nonnegative coordinates and is nonzero. Normalize it to obtain $p^{(\ell)}$. Conversely each weighted average is at most the maximum. This proves the theorem.

In particular the data recover exactly the functions $T\mapsto\max_i b_{A_i,\ell}(T)$ at every prime. Equivalently, in the space of functions on all tests, they recover the downward closed convex hull of the score functions separately at each prime. Indeed equality of observations places each generator of either family in the other hull by the theorem. Equality of the hulls gives both containments.

## A finite description when the local bases agree

Suppose at each relevant prime all alternatives can be made diagonal in a single basis of the ambient module over $\mathbb Z_{(\ell)}$, the rationals with denominators prime to $\ell$. The basis can depend on $\ell$. Let $\alpha_i\in\mathbb Z_{\ge0}^d$ be the exponents of the diagonal generators $\ell^{\alpha_{ij}}e_j$. For a word with letter counts $c$ the local coefficient ideal has exponent $\min_i c\cdot\alpha_i$. Hence the observation at this prime recovers exactly
$$
 \operatorname{conv}\{\alpha_i\}+\mathbb R_{\ge0}^d.
$$
A candidate diagonal in the same basis is hidden precisely when its exponent vector belongs to this set. One direction follows by applying the theorem to the individual coordinate forms. For the other direction compare each word. The set is polyhedral and rational, so finitely many nonnegative integer normal vectors suffice to test membership of a candidate in this basis.

## Two losses, and a delay

* **Different primes can use different labels.** In dimension one the data of $a_i\mathbb Z$ are just $\gcd(a_1,\ldots,a_m)^n\mathbb Z$ at degree $n$. The pair $2\mathbb Z,3\mathbb Z$ therefore hides $\mathbb Z$ in every degree.
* **Even a single prime allows intermediate lattices.** The exponents $(0,2)$ and $(2,0)$ hide $(1,1)$ at every degree although neither lattice contains the candidate. This is the same convexity seen with the opposite sign in the split filtration model.
* **The required degree can grow at fixed rank and family size.** Fix a prime $\ell$ and any $N\ge2$. In dimension two take the exponents $(0,2N-2)$ and $(2,0)$ and the candidate $(1,N-2)$, using no other primes in the diagonal entries. A word with counts $(k,l)$ exposes the candidate exactly when

$$
 k+(N-2)l<\min\{(2N-2)l,2k\}
 \quad\Longleftrightarrow\quad
 (N-2)l<k<Nl.
$$
The least possible $k+l$ is $N$, attained by $(N-1,1)$. Here the pair varies with $N$. For a stronger phenomenon with the original family held fixed see the [nodal cubic construction](DELAY.md).

## An exact passage from filtrations to modules

Let $K$ be a field and put $B=K[z]$. Take finitely many filtrations on $V$ with integral weights, all at most an integer $H$, and attach the following $B$-submodule of $V[z]$ to each,
$$
 L_F=\bigoplus_{r\ge0} z^r F^{H-r}.
$$
It is closed under multiplication by $z$ since cuts increase as the threshold decreases. In an adapted basis it is free with generators $z^{H-w_j}e_j$. Over $B$, its $n$th tensor power embeds in $(V^{\otimes n})[z]$. The coefficient space in degree $r$ is exactly
$$
 \big(L_F^{\otimes_B n}\big)_r
 =z^r F^{[n],\,nH-r}.
$$
Indeed a basis word enters at exponent $nH$ minus its total weight and remains present thereafter. Taking sums commutes with reading each graded piece. Thus the whole filtration comparison is equivalent to containment of these tensor powers of modules. This is the Rees module construction in this indexing convention. It gives an explicit algebraic connection to the total-level model. The separate-prime result above uses integer lattices and needs no choice of a grading.
