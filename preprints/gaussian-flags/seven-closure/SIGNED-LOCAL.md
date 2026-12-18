# Signed tensor flips force the exterior answer at a simple bottom

**Written theorem.** Consider finite seeds in [the gluing test](previous/GLUING.md) with a tensor product $V^{\otimes3}$ of the same rational superspace, graded by score as well as parity. Assume the lowest grade is one-dimensional and even, with a generator denoted by $1$. Shift its score to zero. The remaining scores and multiplicities are arbitrary. Take $S,T$ to be the usual signed tensor flips, $X=X_{12}\otimes I$ an even local operator, and the braid and involution identities as equalities of maps.

Then $V$ admits a graded exterior algebra structure. In suitable algebra coordinates the linear part of the substitution $X$ on the generators is $p\mapsto-p-q$, $q\mapsto q$. Higher-order terms need not be determined. Even with them, $G$ and $TG$ have a product splitting of their scores. Thus the normalized defect is **exactly one** for every nonconstant seed of this form. The same conclusion holds after additive tensor replication and the Gaussian limit with second moments.

## 1. Recovering the coefficient algebra

Use the two-factor operators $S,X$ as in [the ordinary-flip obstruction](RIGIDITY.md). For homogeneous vectors and operators we use
$$
 S(v\otimes w)=(-1)^{|v||w|}w\otimes v,\qquad
 (A\otimes B)(v\otimes w)=(-1)^{|B||v|}Av\otimes Bw.
$$
Here bars mean parity. The axis flags have homogeneous cuts. The signed cycle sending the first two legs to the last two takes $D$ to the same two-factor flag on those legs, since moving a homogeneous spectator past a homogeneous pair contributes just a sign.

Let $\mathcal A$ be the direct sum, over homogeneous parities and nonnegative score increases, of the spaces of operators $c$ on $V$ such that $c\otimes I$ preserves every cut of $D=XP$. This is a unital graded algebra, and $I\otimes c$ preserves $D$ too since $SD=D$ by the braid. The invariance $XF=F$ gives membership in $\mathcal A$ for every second-leg entry of $X$. In detail, for a homogeneous basis of leg one expand $X$ in its matrix units using the displayed tensor convention. On each input basis vector the sign depending on the first degree of parity is constant for each output matrix entry. Thus applying $X$ on three legs to that input tensored with a vector in a cut of $D$ on legs two and three gives the required invariance entry by entry. The entries have nonnegative score increase because $X$ preserves both signs of the total and fixes $Q$.

Let $H$ be the first-score block diagonal part of $X$ and $U=XH$. Then $H^2=I$, $UP=D$, and $U$ has identity diagonal. For $c\in\mathcal A$ homogeneous of score increase $d$, the operator $U^{-1}(I\otimes c)U$ preserves all upper first cuts, increases the second score by at least $d$, and increases the total by exactly $d$. Hence it preserves each first degree, and its diagonal blocks agree with $I\otimes c$. This proves that $U$ commutes with $I\otimes c$. As $U$ is even, each homogeneous second-leg entry $z$ of $U$ therefore satisfies $zc=(-1)^{|z||c|}cz$.

Now evaluation $a\mapsto a1$ identifies $\mathcal A$ with $V$ as a graded superspace.

* For injectivity, suppose $a1=0$ for homogeneous $a$ of score increase $d$. On the shell of total $k$, the cut $D^k$ projects bijectively to $V_k\otimes V_0$ by triangularity and invertibility of $X$. Its image under $a\otimes I$ lies in $D^k\cap P^{>d}$ on shell $k+d$, since the only terms with first score zero are killed. That intersection vanishes by the common $P,D$ splitting with sum equal to the shell. Thus $a$ vanishes on $V_k$ for every $k$.
* For surjectivity, $U$ maps $V_k\otimes V_0$ onto $D^k$ on shell $k$. This projects injectively to $V_0\otimes V_k$ by the same $P,D$ splitting, hence bijectively by dimension. Thus second-leg entries of $U$ applied to $1$ span every $V_k$.

In particular these entries span $\mathcal A$, so the algebra is supercommutative. Identify $V$ with $\mathcal A$ by evaluation, so its action is left multiplication. Degree-zero elements are scalars, and $X(1\otimes1)=1\otimes1$ follows from the braid on the bottom grade.

## 2. The shear acts by algebra substitution

For $a\in\mathcal A$, $I\otimes a$ commutes with $X$ by supercommutativity of the second entries and evenness of $X$. The operator $J=X(a\otimes I)X$ lies in $\operatorname{End}(V)\otimes\mathcal A$ and is symmetric. Indeed
$$
 SJS=XSX(I\otimes a)XSX=J .
$$
Thus $J$ also lies in $\mathcal A\otimes\operatorname{End}(V)$, hence in $\mathcal A\otimes\mathcal A$ by choosing a homogeneous vector-space complement. It is left multiplication by $\Delta(a)=X(a\otimes1)$ since $X$ fixes the unit. Together with the unchanged second leg this proves that $X$ conjugates left multiplication by every $z$ to left multiplication by $Xz$. In particular $X$ is a unital graded algebra automorphism, and $\Delta$ is a symmetric algebra homomorphism.

Let $\mathfrak m$ be the ideal of positive scores and $W=\mathfrak m/\mathfrak m^2$. On indecomposables of the pair algebra, identified with $W\oplus W$, symmetry gives $X(x,0)=(h x,h x)$ and $X(0,y)=(0,y)$. Applying $X^2$ gives $h^2=I$ and $h^2+h=0$, so $h=-I$.

## 3. Why there can be no extra relations

Choose homogeneous lifts of a homogeneous basis of $W$. They generate $\mathcal A$ because $\mathfrak m$ is nilpotent by positivity and finite dimension. Filter by powers of this ideal. The associated graded algebra is a quotient of the free supercommutative algebra on $W$ by a homogeneous ideal of relations, with degree now counting generator length. The map $\Delta$ induces on this associated graded the substitution $x\mapsto -x\otimes1-1\otimes x$ on degree-one generators. Here the ideal in the pair is generated by the two individual ideals, so its associated graded is the tensor product of the associated gradeds, as seen by choosing bases adapted to the individual powers.

If there is a relation, take a nonzero free polynomial of least length $n$ among homogeneous relations. Then $n\ge2$. In the substitution above its component of bidegree $(1,n-1)$ is zero even in the free algebra tensor square, since neither factor has relations in those degrees. Yet multiplying the two factors of that component gives $(-1)^n n$ times the original polynomial. Each selection of one generator for the first factor restores its original sign when multiplied back, by supercommutativity. This contradicts characteristic zero.

The associated graded is therefore free supercommutative. Finite dimension excludes every even generator. Consequently it is an exterior algebra, and the surjection from the exterior algebra on the chosen lifts to $\mathcal A$ is an isomorphism by dimension.

## 4. Two different last readings

Write $p,q,r$ for copies of any lifted generator. In the triple exterior algebra, modulo the square of the augmentation ideal, the substitutions give
$$
 XTX(p)=p+q-r,\qquad TXTX(p)=p-q+r .
$$
Together with $q$ these are independent since their determinant is nonzero over the rationals. This holds for all generators simultaneously. The corresponding actual homogeneous images, including all higher-order corrections, therefore give another set of exterior generators. Indeed their images span the indecomposables, so nilpotence gives generation, and dimensions agree.

The monomials in the first, second and third new groups of generators split $G,TG,Q$, respectively. To see this for $G$, the image of the first factor under $XTX$ supplies the first group. The other groups may contain first-group terms, but the cut is the ideal generated by the first-group monomials whose first score reaches the threshold. This follows before substitution from nonnegative scores and remains true after the algebra automorphism. In the new monomial basis the ideal is exactly spanned by monomials reaching that threshold on the first group. The same argument applies to $TG$ and $Q$.

Uniform counting of this basis gives independent scores with their original laws. In particular $\langle G,TG\rangle=0$ for centered scores. Thus the last equality cannot be approached in this class even with growing numbers of levels and arbitrary nonlinear homogeneous corrections.
