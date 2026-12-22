# The rational transfer algebra has exactly rational center

**Graviterra · Gaussian flags · Written proof**

Let $\mathcal T_K$ be the unital algebra of noncommuting **polynomial** expressions in the raw transfer letters of [the linked-word calculation](LINKED.md), with scalar coefficients in a subfield $K\subseteq\mathbb Q_2$. We identify operators whose difference has zero limiting rank. Matrix inverses, projections to solution spaces, and rank completion are not included in this algebra.

**Theorem.** Its center and its arithmetic scalars are exactly
$$
                 Z(\mathcal T_K)=\mathcal T_K\cap\mathbb Q_2=K.
$$
There is a stronger commutant statement. The six letters for $1+x,1+y,1+z$, taking the two relevant node indices for each, generate a dense algebra for the uniform $2$-adic matrix norm in the completed union of the dyadic matrix algebras over $\mathbb Q_2$. Within that completion their commutant is precisely $\mathbb Q_2$. The subalgebra of this completion having sufficiently accurate approximants at the prescribed sizes embeds faithfully in the arithmetic rank algebra.

The key is an explicit one-variable calculation. The lower and upper Pascal transfer matrices generate, in the uniform norm, all matrix units on every finite set of leading binary digits. We recover the digits from two weighted cyclic shifts using compatible roots of $2$ and of $6$.

## 1. The uniform matrix completion and its rank representation

For one axis use the union of $M_{2^n}(\mathbb Q_2)$ under $A\mapsto A\otimes I_2$, with row and column indices in increasing binary order. Give matrices the entrywise maximum $2$-adic norm. This norm is submultiplicative by the ultrametric inequality and preserved by the embeddings. Write $\mathcal U_1$ for its completion. In $d$ axes use the analogous simultaneous inclusions adding a low digit on every axis and write $\mathcal U_d$ for the completion.

Each integer transfer letter, formed at sizes $2^n$, converges in $\mathcal U_d$ by the [parity congruence](TRANSFERS.md#2-why-the-ranks-exist). The difference from the repeated letter of the preceding size has all entries divisible by $2^n$. This gives a representation of the polynomial algebra in $\mathcal U_3$.

Define $\mathcal U_d^{\mathrm{fast}}$ to consist of the elements admitting approximants at side $2^N$ accurate to valuation $N-o(N)$. This is a unital subalgebra by submultiplicativity and boundedness. It contains every finite matrix and every transfer letter. It has a unital homomorphism to the [full arithmetic operator algebra](ARITHMETIC.md) on the $d$-axis cubes of side $2^N$ at depth $N$. Choose such approximants, clearing any fixed scalar denominator. Differences of choices cost $o(1)$ rank, and finite sums and products are respected.

Faithfulness is stronger than needed and does not require any rank convergence rate in this direction. If a norm-integral element is nonzero, choose a fixed depth $k$ where it has nonzero reduction, represented at some finite side $2^m$. At every sufficiently large stage an approximant agrees with that repeated matrix modulo $2^k$. Pick a nonzero entry modulo $2^k$, of valuation $v<k$, and take the rows and columns of all its repeated copies. The resulting square submatrix is that scalar times the identity modulo $2^k$. After division by $2^v$ it is invertible modulo two. Its image has normalized length at least $2^{-dm}(1-v/N)$. This precludes zero limiting rank. Fixed scalar clearing proves faithfulness in general.

In particular an identity among polynomial expressions in the raw letters holds in limiting rank exactly when it holds in the uniform norm completion. At fixed depth $k$ this is the exact identity after reducing the corresponding size-$2^k$ matrices, by the parity congruence. This last statement uses integral coefficients or a fixed common scalar clearing.

## 2. The two one-axis letters

Let $S_L$ be the ordinary shift $e_i\mapsto e_{i+1}$ for $0\le i<L-1$, killing the last vector. For $L=2^n$ the two transfer letters for $1+x$ are
$$
                       U_L=(I+S_L)^L,\qquad V_L=(I+S_L^{\mathsf T})^L .
$$
Indeed the upper node uses the complementary binomial indices. Write $U,V$ for their uniform limits. Let $S_{\lambda,L}$ be the cyclic shift with $e_{L-1}\mapsto\lambda e_0$. Then
$$
                U_L+\lambda V_L=(I+S_{\lambda,L})^L .              \tag{1}
$$
For each shift power $1\le j\le L$ the part wrapping past the endpoint is exactly $\lambda(S_L^{\mathsf T})^{L-j}$.

Fix $\lambda\in\{2,6\}$. Choose compatible roots $\pi_L^L=\lambda$ with $\pi_{2L}^2=\pi_L$. Use valuation $v(2)=1$ in a completed algebraic closure of $\mathbb Q_2$. The field $\mathbb Q_2(\pi_L)$ acts by multiplication in the basis $1,\pi_L,\ldots,\pi_L^{L-1}$, with $\pi_L$ acting by $S_{\lambda,L}$. Indeed $v(\pi_L)=1/L$, so the valuations of the nonzero terms of any linear combination in this basis have different fractional parts. This gives independence and
$$
        v\left(\sum_{j<L}a_j\pi_L^j\right)
                          =\min_{j<L}\big(v(a_j)+j/L\big).
$$
The minimum entry valuation of its multiplication matrix is $\min_j v(a_j)$, by the first column and the wrap factor. These valuations differ by less than one. The embeddings agree with $A\mapsto A\otimes I_2$ since multiplication by $\pi_{2L}^2$ preserves the two parity classes. The completion of this field tower thus embeds with equivalent norms in $\mathcal U_1$.

Under this embedding (1) is the multiplication matrix of $\beta_L=(1+\pi_L)^L$. Let $\beta=\lim_L\beta_L$, with existence also following from the next calculation.

## 3. Recovering every root from one element

We claim that the closed $\mathbb Q_2$-algebra generated by $\beta$ in this completed field contains every $\pi_L$. First it is a field. A nonzero element $a$ in this algebra can be approximated in the tower to valuation strictly higher than its own. Its valuation is therefore dyadic, and after taking a suitable positive power $m$ and scaling by $2^{-j}$ the resulting unit has reduction one. Indeed each finite tower field has residue field $\mathbb F_2$ by the displayed basis valuation. Thus $v(1-2^{-j}a^m)>0$, and a geometric series in the closed algebra supplies $a^{-1}$.

Here are explicit approximation bounds. For $L=2^n$ one has
$$
               v(\beta-\beta_L)=n+1+\frac1{2L}.                   \tag{2}
$$
In fact $(1+\pi_{2L})^2/(1+\pi_L)=1+2\pi_{2L}/(1+\pi_L)$. The increment has valuation $1+1/(2L)>1$. Squaring a unit of the form $1+u$ with $v(u)>1$ adds one to the valuation of the increment. This gives (2) for $\beta_{2L}-\beta_L$. The successive valuations strictly increase, proving both convergence and (2).

Consider the $L$ roots $\rho=\zeta\pi_L$ with $\zeta^L=1$, and write $\beta_\rho=(1+\rho)^L$. If $\zeta$ has exact order $2^r$, its difference from one has valuation $2^{1-r}$. Indeed all primitive roots of that order have equal such valuation by the odd-power factorization and reduction to one in characteristic two. The product of their differences from one has valuation one by evaluating $X^{2^{r-1}}+1$ at one. Consequently
$$
   v(\beta_\rho-\beta_L)=
       \begin{cases}
            n+1+1/L,&r=1,\\
            n-r+2+2^{r-1}/L,&2\le r\le n.
       \end{cases}                                                 \tag{3}
$$
For the second row the initial increment $\pi_L(\zeta-1)/(1+\pi_L)$ has valuation $2^{1-r}+1/L$. The first $r-1$ squarings double this valuation, the last of them passing strictly above one. The remaining squarings add one each.

For $L\ge4$ the second row in (3) is at most $n+2/L$, strictly below (2). Put $d_\rho=\beta-\beta_\rho$. Precisely the pair $\rho=\pm\pi_L$ has maximal $v(d_\rho)$, and $d_{\pi_L}/d_{-\pi_L}$ is congruent to one in the residue field. Therefore
$$
             \lim_{k\to\infty}
        \frac{\sum_{\rho^L=\lambda}\rho^2 d_\rho^{-2^k}}
             {\sum_{\rho^L=\lambda}       d_\rho^{-2^k}}
                        =\pi_L^2.                                 \tag{4}
$$
To see this, multiply numerator and denominator by $d_{\pi_L}^{2^k}$. The other roots outside the pair disappear, and the ratio for the second member tends to one by repeated squaring. The denominator tends to two, so is nonzero for large $k$.

Each quotient in (4) is a rational function of $\beta$ over $\mathbb Q_2$ since both sums are symmetric expressions in the roots of $X^L-\lambda$. The closed algebra therefore contains $\pi_L^2=\pi_{L/2}$ for all these sizes. This proves the claim.

## 4. Density and commutants

By Sections 2 and 3 the closed algebra over $\mathbb Q$ generated by $U,V$ contains $S_{2,L}$ and $S_{6,L}$ at every fixed finite size. Here closure already includes all $\mathbb Q_2$ scalars by rational density. Their difference gives $4$ times the wrap matrix up to sign, so the ordinary shift and the wrap matrix belong to the closed algebra. Left and right multiplication of the wrap matrix by powers of the ordinary shift gives every matrix unit. Hence $U,V$ generate a norm-dense algebra in $\mathcal U_1$. The corresponding pairs independently on $d$ axes generate a norm-dense algebra in $\mathcal U_d$ by taking products of the matrix units.

A member of $\mathcal U_d$ commuting with these pairs commutes with every finite matrix unit by continuity. It is a scalar. Indeed after scalar clearing, reduce modulo any $2^k$ and represent the element there by a fixed finite matrix. Commutation with the matrix units at that very size forces a scalar matrix modulo $2^k$. Compatibility in $k$ gives an ordinary integral $2$-adic scalar. This proves the asserted commutant in the uniform completion.

## 5. Rationality of the polynomial center

If $P\in\mathcal T_K$ commutes in rank with the six letters, Section 1 makes the commutations exact in $\mathcal U_3$, so $P$ is an ordinary scalar $c\in\mathbb Q_2$ by Section 4. Split a polynomial expression for $P-cI$ by the weights of [the linked-word theorem](LINKED.md#1-the-weights-and-the-old-graphs). Each weight component must vanish separately. Indeed the block rank inequality there has upper bound zero, while each component occurs as a block.

An ordinary word of identity weight uses only monomial factors. Every other basic factor has a strictly positive exponent of its own irreducible in the weight, since denominators of letters are monomials and the word has no inverses. Each monomial letter is zero or the identity. Thus the identity component of $P$ is $aI$ for some $a\in K$. Its equality with $cI$ gives $c=a$. Conversely all scalars in $K$ are central. This proves the theorem. $\square$

**Scope.** The argument uses the uniform norm to turn polynomial commutation into a literal algebra identity. Uniform density cannot be replaced by rank density in this argument. Already in one variable the polynomial rank algebra has integer matrix ranks while its uniform norm closure contains projections of rank $1/2$. The full coefficient-field question allows kernels and projections of solutions of matrices over the raw letters, and it remains open here whether such operations can introduce an irrational scalar.

## 6. A rank-decreasing specialization and an obstruction for inverse formulas

There is a larger class of formulas for which no irrational scalar can be seen even on a positive-rank subspace. We give a criterion that can be applied directly to a presentation with matrix inverses.

For any subset of the nonmonomial basic factors erase the corresponding letters, setting them equal to zero and leaving the others unchanged. Write $\epsilon$ for this operation. For every polynomial matrix $P$ one has
$$
                             r(P)\ge r(\epsilon P).                 \tag{5}
$$
In particular the operation is well defined on the rank algebra, regardless of the presentation.

Indeed give $H$ the additive integer grading counting the total exponent of the erased irreducibles. It is nonnegative on all the letters. Form the square block convolution
$$
                     C_D(P)=(P_{\delta^{-1}\sigma})_{\delta,\sigma\in D}
$$
on a growing box of weights. Its rank divided by $|D|$ tends to $r(P)$ by [the block bounds](LINKED.md#2-the-independence-estimate-needed-for-linked-words), since deleting the outer columns costs a vanishing relative boundary. Order the indices by the new integer grading. This gives a block triangular matrix whose diagonal blocks together are exactly $C_D(\epsilon P)$. Rank is at least the sum of the diagonal ranks, also for rectangular blocks by projection onto successive rows. Passing to the limit gives (5). This works over arbitrary arithmetic coefficients.

For any one axis $t=x,y,z$ let $\epsilon_t$ retain only the nonmonomial factor $1+t$. Its surviving letters are repetitions of the two one-variable Pascal letters or scalar zero and identity matrices. By [the division calculation](DIVISION-CHARTS.md) this rank algebra embeds in a division ring with integer matrix ranks and the rational scalar laws. To see the direct identification, the single-chart letter for $1+z$ at $\alpha=\beta=0$ is the ordinary one-variable pair repeated on classes of exponents modulo $L^2$ at size $L$, and the three original axes are equivalent by permutation. The raw size-independence theorem applies to polynomial matrices on those axes.

**Corollary.** Let $P,Q,R$ be rational polynomial matrices over the raw letters of respective sizes $1\times m,m\times m,m\times1$. Suppose $\epsilon_t Q$ is invertible on at least one axis. Then $Q$ is invertible in the full rank algebra, and for every $c\in\mathbb Q_2\setminus\mathbb Q$,
$$
                             r(PQ^{-1}R-cI)=1 .
$$
Indeed (5) gives full rank of $Q$. Apply (5) also to
$$
                            \begin{pmatrix}Q&R\\P&cI\end{pmatrix}.
$$
Its one-axis specialization is invertible. The scalar Schur complement there is nonzero in the division ring over $\mathbb Q_2$, since an irrational arithmetic constant cannot equal a rational division expression. The full block matrix is therefore invertible as well. This proves the corollary. It applies to any rational expression evaluable on a single-axis specialization, by recording the intermediate values of sums, products and inverse equations as a square system with unique solution. Thus every inverse formula agreeing with an irrational scalar on positive rank must become singular on all three axes.

There is also a quantitative version without inverse hypotheses. Present a binary relation $P$ on one cube by
$$
                 (x,y)\in P\ \Longleftrightarrow\
                          \exists w,\quad A x+D y+C w=0
$$
with rational polynomial matrices. Suppose $c$ is irrational and $h=r(P\cap G_c)>0$. For each axis $t$, either the specialized relation is unrestricted on its two outputs or
$$
                          r(C)-r(\epsilon_t C)\ge h .               \tag{6}
$$
To prove this let $K_c=[A+cD,\ C]$. Rank-nullity gives $h=1-r(K_c)+r(C)$. In the one-axis calculation, eliminate $\epsilon_t C$ over the rational division ring. If the resulting pair of columns is nonzero, some row of the specialized first column of $K_c$ below these pivots is nonzero. Otherwise a nontrivial rational division expression would equal $c$. Thus $r(\epsilon_t K_c)=r(\epsilon_t C)+1$ in this case. Equation (5) gives (6). If both columns vanish after elimination, both outputs are unrestricted. This proves the claim.

Conditions (5) and (6) allow arbitrary linked words and auxiliary equations. They do not exclude a presentation where erasing the other factors destroys an entire auxiliary dimension on every axis.

## 7. Twelve stronger one-axis tests by taking faces

The same assertions hold for the following twelve substitutions, now retaining some contributions from the coupled factors. Choose one free axis $t$ and, for the other two axes, select independently the low or the high face. For a polynomial $f$ write $m_j(f),M_j(f)$ for the lowest and highest exponents in axis $j$. For each selected axis let $e_j(f)$ be the chosen extreme. On a letter $T_{f,\eta}$ do the following.

1. If $\eta_j\ne e_j(f)$ on either selected axis, set the letter to zero.
2. Otherwise take from $f$ the coefficient of the two chosen extreme powers, leaving a polynomial $g(t)$. Use the corresponding one-variable letter $T_{g,\eta_t}$. An empty face gives zero.

This is again a rank-decreasing algebra homomorphism. First, on $H$ use the integer grading
$$
                      \sum_{j\ {\rm low}} -m_j(h)
                          +\sum_{j\ {\rm high}} M_j(h).
$$
The extreme exponents are additive on products of Laurent polynomials and extend by subtraction to the group. On each nonzero letter of weight $h=f/t^\eta$ this grading is nonnegative. Indeed each $\eta_j$ lies between $m_j(f)$ and $M_j(f)$ by the cube bounds. Erasing the positive grades thus decreases rank by the proof of (5).

All surviving letters are block triangular in the two selected coordinates, in increasing order for low faces and decreasing order for high faces, with the same triangular orientation. This follows directly from the signs of the displacements after subtracting $L\eta_j$. A diagonal entry requires an extreme monomial in both axes in **every** factor of $f^L$. Hence all diagonal blocks are the same one-variable letter prescribed above. The same assertion holds for products and sums. The diagonal rank lower bound gives the claimed specialization.

Each $g$ here reduces modulo two to zero, a monomial, or $1+t$. At the prescribed size $L=2^N$ its $L$th power is unchanged modulo $2^N$ on replacing the lift by that binary polynomial, by the parity congruence. Therefore the inverse obstruction and inequality (6) apply simultaneously to all twelve face tests. This strengthens the conclusion for a putative scalar formula with an invertible presentation matrix. That matrix must fail to be invertible after every one of these explicit substitutions.
