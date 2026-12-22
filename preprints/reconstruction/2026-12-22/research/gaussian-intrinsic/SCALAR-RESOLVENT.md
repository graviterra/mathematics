# A matrix criterion for finite observations of a division ring

**Graviterra · Gaussian flags and reconstruction · Written proofs**

Use the setting of [SCALAR-MODULES.md](SCALAR-MODULES.md). Let $A$ be the old graph algebra, $B$ its prescribed field of constants, $K$ a right amenable division ring over central $B$ of cardinality at most continuum and $S=A\otimes_B K$. Work on a faithful complete old realization $H$ of size at most continuum with any specified action of $K$ commuting with $A$ and agreeing on $B$. Write $W_K$ for the ranked reference action. For every finite expression $P$ with old labels and named operators, $P_*$ means its reference value and $P_H$ its concrete value. Initially we do **not** require two expressions with equal reference value to agree on $H$.

Call a square matrix $M$ over $S$ **full** if it acts bijectively in the reference. This is determined by old ranks using [the coefficient formula](VARIABLE.md). Consider the test
$$
           M_H\text{ is bijective for every full square }M.        \tag{M}
$$
For commuting variables this permits arbitrary old coefficient matrices in several variables. Rational functions in the named field are allowed.

**Theorem.** The following are equivalent.

1. The finite observations on $H$ have exactly the reference inclusions, and intersections of families whose reference meet is a finite observation are literal.
2. Test (M) holds and the $S$-module $H$ is nonsingular.
3. Test (M) holds and every nonzero vector has positive normalized orbit growth as defined in Section 1.

No coset hypothesis is needed. This removes injectivity of the module from the [classification with cosets](SCALAR-MODULES.md) at the cost of testing full matrices. For arbitrary right amenable $K$, (M) alone gives the finite identities on the quotient by the submodule of zero growth.

If every finite subset of $K$ is contained in a division subring of finite degree over $B$ or over a central $B(t)$ for some transcendental $t$ in that subring, there is a further conclusion.
$$
 \boxed{\quad
     \text{(M)}\quad\Longleftrightarrow\quad
           \text{exactly the reference inclusions of finite tests.}
        \quad}                                                     \tag{4}
$$
In (4) neither literal intersections nor nonsingularity are assumed. This includes commutative fields of transcendence degree at most one over $B$, with arbitrary algebraic extensions. For single-variable refinements see [the pencil criterion](FINITE-RESOLVENT.md) and [the size hierarchy](RESOLVENT-HIERARCHY.md). We leave open whether (4) holds without the extra field hypothesis in the presence of nonzero vectors of zero growth.

## 1. Orbit growth before any new ranks are assumed

For a tuple $x\in H^b$ and a nonzero finite-dimensional $B$-space $L\subset K$ with basis $w_1,\ldots,w_s$, write $x_L=(w_jx)_{j=1}^s$. Set
$$
      \tau(x)=\bigcap_{a x=0}\ker a_*
             \quad(a\in S^{1\times b}),\qquad
      h(x)=r(\tau(x)).
$$
These are computed in the completed reference. Then
$$
  \tau(x)=\bigcap_{x\in P_H}P_* ,\qquad
  h(x)=\inf_{x\in P_H} r(P_*)
      =\inf_L \frac{r_D(\sigma_D(x_L))}{\dim_B L}.                 \tag{5}
$$
The last ratios converge to the infimum along any right Følner net, meaning that $\dim_B(L+\sum_{c\in J}Lc)/\dim_B L\to1$ for each finite $J\subset K$. This extends the orbit formula to arbitrary specified actions, even when finite expressions have different inclusions from the reference.

Indeed write $P=F(\ker M)$ with matrices over $S$. The [reference row identity](NONAMBIENT.md#5-all-finite-predicates-are-intersections-of-row-kernels) says that $P_*$ is the intersection of $\ker a_*$ for formal rows with $uM+aF=0$ for some $u$. If $x\in P_H$, each such row kills $x$ by the formal relation. The reverse inclusion of the two intersections follows since row kernels are finite tests. Infima of ranks give the rank of the meet by taking finite intersections.

For any $L$ let $P_L$ be the old support of $x_L$. The finite test $y_L\in P_L$ contains $x$ on $H$ and in the reference has rank at most $r_D(P_L)/s$ by [the independent-list inequality](VARIABLE.md#1-independent-coefficient-lists). In the other direction take a finite column $M$ of rows killing $x$, with reference kernel rank at most $h(x)+\epsilon$. Enlarge $L$ to $L'$ containing the finitely many right translates required by $M$ and write $s'=\dim_B L'$. For the old coefficient matrix $\widehat M$,
$$
       x_{L'}\in\ker\widehat M,\qquad
       r(\widehat M)\ge s\,r(M_*).
$$
The containment is a formal identity for the given action and the rank bound is computed in the reference. Projection to the smaller list gives
$$
       r_D(P_L)\le b s'-s r(M_*)
                    \le s(h(x)+\epsilon)+ b(s'-s).
$$
Let $s'/s\to1$ and then $\epsilon\to0$. This proves (5).

For unary $x$ we have
$$
              h(x)=0\quad\Longleftrightarrow\quad
                  \operatorname{ann}_S(x)\text{ is essential}.     \tag{6}
$$
The common reference kernel of an essential ideal is zero by [the essential ideal proof](SCALAR-MODULES.md#3-recovering-the-multiplicities-without-a-degree-function). Conversely, if the annihilator misses a nonzero left ideal, that ideal contains $g$ with reference image $pW$ for a nonzero old idempotent $p$ and $pg=g$, by old transversality applied to any nonzero element of the ideal. Hence $Sg\to H$, $a\mapsto ax$, is injective. In particular $p(gx)=gx$ and $s(gx)=0$ implies $sp=0$, since $sg$ must vanish. Thus $\tau(gx)=pW$. By finite images in (5), $h(gx)\le h(x)$, proving positivity.

## 2. Full matrices and rational expressions

Use expressions $X M^{-1}Y$ where $M$ is full and $X,Y$ are matrices over $S$. Block sums, upper triangular block inversion and the Schur complement give sums, products and inverses of expressions invertible in the reference, exactly as in [the one-variable proof](FINITE-RESOLVENT.md#3-rational-matrices-and-finite-labels). These constructions work at $H$ under (M). In particular the inverse of a square expression $XM^{-1}Y$ invertible in the reference is the negative bottom right block of the inverse of the full matrix
$$
                    \begin{pmatrix} M&Y\\X&0\end{pmatrix}.
$$

Suppose either that $H$ is nonsingular or, more generally, that kernel inclusions between matrices over $S$ in the reference pass to $H$. In the former case the latter assertion follows from (5) and (6). If $M_H x=0$ and $\ker M_*\subseteq\ker N_*$, the finite expression $N(\ker M)$ has reference rank zero and contains $N_H x$ on $H$. Each coordinate of this output has zero growth, so it vanishes.

It follows that all equalities of rational expressions pass to $H$. Indeed vanishing of $X M^{-1}Y$ is the implication $Mv=Yw\Rightarrow Xv=0$, a kernel inclusion. For an expression $P$ use old complements $C$ of its reference kernel and $E$ of its reference image by [old transversality](NONAMBIENT.md#3-exact-transversality-by-old-maps). In output arity $n$ take an old isomorphism $J:W^n\to C\oplus E$ by profile comparison. Then $[P,1]J$ is an expression invertible in the reference and
$$
                      G=\pi_C J([P,1]J)^{-1}
$$
is an expression, with values in $C$, satisfying $PGP=P$ and $GP|_C=1_C$ there. These identities pass to $H$ by the preceding argument. Old faithfulness reflects nonvanishing using $C$, so equalities of expressions are reflected too. Every finite test is an idempotent image by using $1-GP$ and $PG$ for kernels and images, followed by the projected-kernel description. This proves exact agreement on all finite inclusions.

For a nonsingular $H$ this already gives the intersection property. If $x$ satisfies a family of tests whose reference meet is the finite test $Q_*$, take a finite projection $q$ onto that test. The tuple $(1-q_H)x$ belongs to the images under $1-q$ of all finite intersections of the given tests. After including $Q$ as the common sublabel, their reference image ranks approach zero, since the kernel of $1-q$ is $Q_*$. Thus all coordinates have zero growth and vanish. The converse inclusion is finite. Conversely, assumption 1 of the theorem gives (M) by kernel and image tests. By (5) a vector of zero growth lies in tests with meet zero, hence is zero. This proves all three equivalences.

## 3. Removing the zero-growth submodule

For arbitrary $H$ the submodule $Z=\{x:h(x)=0\}$ is closed in the old metric. Indeed (5) gives subadditivity, $h(x)\le |x|_D$ and contraction by matrices over $S$ via finite images. A tuple has zero growth precisely when all its entries do, by projections and products.

The quotient $H/Z$ is a separated complete old module by closed splitting, and is nonsingular over $S$. To see this take $x\notin Z$ and a nonzero left ideal $J$ missing its annihilator by (6). For nonzero $a\in J$ the annihilator of $ax$ equals that of $a$ in $S$, since $J\to H$ is injective by evaluation on $x$. The latter annihilator is nonessential, since $S$ acts faithfully on a nonsingular reference module. Indeed some reference vector $v$ has $av\ne0$ and $\operatorname{ann}(a)\subseteq\operatorname{ann}(av)$. Hence $J(x+Z)$ still records an injection of $J$, proving nonsingularity of the quotient.

Under (M) every full matrix preserves growth exactly, by applying (5) to both images and inverse images. Thus its inverse also preserves the powers of $Z$ and the quotient satisfies (M). The proof in Section 2 now gives all the reference identities and implications on the quotient. Reflection of failures is asserted only when this quotient is old-faithful, or after restricting to its central carrier.

## 4. A bounded dimension difference in the coefficient spaces

To prove (4), it is enough by Section 2 to transfer all kernel inclusions. Suppose $\ker M_*\subseteq\ker N_*$ and $M_H x=0$, with $b$ inputs. Choose a common division subring as in (4) containing the finitely many coefficients from $K$ needed by $M,N$. If it has finite degree over $B$, take $L=L'$ equal to that subring. Coefficient transfer of the two matrices and of their stack gives
$$
      r(\widehat N(\ker\widehat M))=0
$$
because $M_*$ and the stack have the same rank. Thus $N_H x=0$.

Otherwise let the subring be finite-dimensional over central $B(t)$. Take a basis $e_1=1,\ldots,e_s$ over $B(t)$. In these coordinates all required right multiplication maps are matrices of rational functions in $t$. Take a common polynomial denominator $p(t)\ne0$ and a degree bound $d$ for $p$ and the cleared entries. Let
$$
      L_n=\sum_{i=1}^s e_i B[t]_{<n},\qquad
      L'_n=p^{-1}\sum_{i=1}^s e_i B[t]_{<n+d}.
$$
They have dimensions $sn,s(n+d)$ over $B$, and $L'_n$ contains $L_n$ and all needed right translates. By coefficient transfer on each old central event the local rank of $\widehat N(\ker\widehat M)$ is at most $bsd$, uniformly in $n$. Indeed subtract the lower bound $sn\,r(M_*)$ for $\widehat M$ from the upper bound $s(n+d)r(M_*)$ for the stack, in each event's normalization. This image contains the list of translates of $N_Hx$ by a basis of $L_n$ and in particular projects onto a label containing the first $n$ iterates by $t$. As in [the kernel argument](FINITE-RESOLVENT.md#1-kernel-inclusions-need-just-injectivity), the module generated by those iterates has local dimension at most $bsd$. Its closure over all $n$ is a finitely generated invariant old submodule.

For $t$ transcendental over $B$, every $tI-a$ with an old matrix $a$ is full. This follows by the independent-list calculation with powers of $t$ or by generic specialization for this one variable. Condition (M) therefore precludes a nonzero finitely generated invariant old submodule for that operator. This proves $N_Hx=0$ and finishes (4).
