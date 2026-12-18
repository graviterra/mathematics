# A literal tensor cube is forced to be classical

**Written theorem for a restricted architecture.** Exact independence allows each division to have its own tensor coordinates. Consider the stronger proposal of using the *same* three tensor factors for the complete binary symmetry group, with ordinary factor swaps and an update touching just its two active factors. This fixes the entire form of the update. After extending scalars to the complex numbers and changing basis it must be controlled addition in a finite elementary abelian two-group. The worst covariance defect is **exactly 6**, regardless of the number of score levels. Even before imposing the complete group law, the two commuting squares force elementary cost 2.

## Hypotheses

Let the root space be $W^{\otimes 3}$ with W nonzero and finite dimensional over the rationals. Each initial reading acts in its corresponding factor. Let $R_{ij}$ apply the same invertible operator R in ordered factors i,j, with identity on the remaining factor. This operator acts on positive labels by replacing the j-th binary point with its sum with the i-th point, leaving the others unchanged. It acts dually on negative labels. Assume independent centered variance-one frame laws. All marks, including each score cut, are equivariant. Permutations of axes are ordinary tensor swaps.

The required operator identities for the first step are

$$
R^2=I,\qquad R_{12}R_{13}=R_{13}R_{12},\qquad
R_{13}R_{23}=R_{23}R_{13}.
$$

For the full conclusion we also use the two binary identities

$$
R_{12}R_{23}=R_{13}R_{23}R_{12},\qquad
R_{12}R_{21}R_{12}=\mathrm{swap}_{12}.
$$

Products act from the left. These are exact relations in an ordinary representation of binary changes of basis. Projective relations require their own analysis.

## The two commuting squares

Extend scalars to the complex numbers. Ranks and dimensions of intersections are unchanged. Write a minimal tensor expansion

$$
R=\sum_{i=1}^r A_i\otimes B_i,
$$

so each family is linearly independent. The first commutation gives

$$
\sum_{i,j}[A_i,A_j]\otimes B_i\otimes B_j=0.
$$

The second gives the analogous equation with $A_i\otimes A_j\otimes[B_i,B_j]$. Hence each family separately consists of commuting operators. They need not commute across families.

Decompose each factor into simultaneous generalized eigenspaces of its own family. Such a decomposition follows by successively taking generalized eigenspaces of commuting operators. On each product of two such spaces R is a scalar plus a nilpotent operator. Every nonscalar term is a product involving at least one of finitely many commuting nilpotents, so a high enough power of their sum vanishes. Since the polynomial $t^2-1$ has distinct roots, R is diagonalizable. On each block it must therefore be a scalar, necessarily 1 or −1.

It follows that

$$
W=\bigoplus_{a\in K} E_a,\qquad R=\sum_{a\in K} P_a\otimes U_a,
$$

where $P_a$ projects onto $E_a$ and the $U_a$ are distinct commuting involutions, allowing the identity. Here K initially just indexes the different second-factor operators. Equal operators have been merged by summing their source spaces.

Every source reading cut Y is preserved by all $A_i$. Indeed the invariance of $Y\otimes W$ under R gives this by projecting the first output onto $W/Y$ and using independence of the $B_i$. Consequently Y splits across the $E_a$, since their projections are polynomials in the commuting operators.

This already gives elementary cost 2. Take a basis of each $E_a$ adapted to the source reading. For each such basis vector, take a common splitting of the target reading Z and $U_a Z$. In the resulting basis the score difference between the two successive frame totals equals the difference between the target reading and its translate. The latter two belong to distinct binary points. Their scores are independent, centered and of variance one because the points extend to a frame. Their mean squared difference is 2.

## The remaining identities remove all multiplicity

Take $x\in E_a$ nonzero, $y\in E_b$ and $z\in W$. Apply the first of the two remaining identities to $x\otimes y\otimes z$. Project the second output to $E_c$. This gives

$$
x\otimes P_c U_a y\otimes U_b z
=
x\otimes P_c U_a y\otimes U_a U_c z.
$$

Thus $P_c U_a P_b\ne 0$ implies $U_c=U_a U_b$. For each a,b there is at least one such c because $U_a$ is invertible and $E_b$ is nonzero. There is at most one by distinctness. The operators therefore form a finite abelian group K of exponent dividing two. Write its law additively. We have $U_a E_b=E_{a+b}$, with equality by applying $U_a$ twice.

Set $M=E_0$. Identify $W$ with $\mathbb C[K]\otimes M$ by sending $e_a\otimes m$ to $U_a m$. In these coordinates R sends the pair of group labels $(a,b)$ to $(a,a+b)$ and leaves both copies of M untouched. Now $R_{12}R_{21}R_{12}$ swaps the group labels only. The actual tensor swap also exchanges the copies of M. Their equality forces the swap on $M\otimes M$ to be the identity. Two linearly independent vectors of M would contradict this, so $\dim M=1$. This proves the classification.

## Exact score consequence

All positive coordinate cuts now split in the group basis, because every $E_a$ has dimension one. Every other positive reading does too, since the group action permutes this tensor basis. A target negative cut is preserved by every translation $U_a$, because the target dual label stays fixed. The characters of K are simultaneous eigenvectors of the translations with distinct joint eigenvalues. Thus all negative coordinate cuts split in the character basis, and the full binary action permutes the tensor character basis.

For either sign, all seven scores therefore coexist in one basis. Every two distinct readings have covariance zero by the independent frame laws. For frames B and C, the mean squared total difference is consequently $6-2|B\cap C|$. Disjoint frames exist, for example $\{1,2,4\}$ and $\{3,5,7\}$ in three-bit notation. This proves $D=6$.

The class is inhabited. Take $K=\mathbb F_2$ and use the two group basis vectors as a coordinate basis. Give score +1 to the first basis vector and −1 to the second. In the character basis give +1 to the constant character and −1 to the nonconstant character. The two upper lines in a factor are distinct, so they split with opposite scores in a common basis. Controlled addition transports all readings, and each division splits into tensor factors. Replication with normalized sums makes the singleton laws converge to standard normals while leaving the defect unchanged.

This proof places no bound on separate chart splittings with genuinely different tensor coordinates, nor on group actions that also use the spectator or a shared auxiliary space.

## Mathematical context

Multiplying the first of the two remaining identities on the left by $R_{13}$ and using commutation gives the pentagon equation $R_{12}R_{13}R_{23}=R_{23}R_{12}$. Its relationship to finite-dimensional Hopf algebras is classical. See [G. Militaru, *Journal of the London Mathematical Society* 69 (2004), 44–64](https://doi.org/10.1112/S0024610703004897). The argument here uses the extra binary relations to derive a score obstruction directly. It makes no historical priority claim.
