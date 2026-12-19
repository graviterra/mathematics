# A rank obstruction on eight outcomes

On eight equiprobable outcomes, consider two perfect matchings that agree on one half and differ on the other. In any linear representation satisfying the uniform incidence and frame assumptions below, the **average normalized intersection** on these pairs is at most

$$
\frac32-\frac1{72}=\frac{107}{72}.
$$

This applies to every positive integer rank and every mixture of such representations. A conditional-half calculation requiring $3/2$ for every pair therefore excludes the entire class. The estimate leaves its sharpness open.

## The model and the tests

A bit is a balanced partition of the eight outcomes into two halves. We write it as a Boolean function up to addition of a constant. Two bits are independent when each of their four joint values occurs twice. A frame is a triple of bits taking all eight joint values once each.

Let $k>0$ and let $V$ be a $3k$-dimensional vector space over a field $F$. Suppose each bit $h$ has a $k$-dimensional subspace $U_h$ with the following properties.

1. For every frame $(p,q,r)$ we have $V=U_p\oplus U_q\oplus U_r$.
2. For every independent pair $p,q$ we have $U_{p+q}\subset U_p+U_q$, where $+$ on bits means XOR.

Any independent pair extends to a frame by splitting each of its two-point cells. Thus $U_p,U_q$ are disjoint. The four cells form a perfect matching $M$ of the outcomes. Its three balanced coarsenings are $p,q,p+q$, and any two of them span the same $2k$-space $W_M$.

Call two distinct matchings **neighbors** if they agree on two edges. Their other two edges are different pairings of the remaining four outcomes. Equivalently they are different entries in the same row or column of the $3\times3$ grid obtained by pairing each half of a balanced bit. Define

$$
\delta(M,N)=\frac32-\frac{\dim(W_M\cap W_N)}{k}.
$$

There are $105\cdot 6\cdot 2/2=630$ unordered neighbor pairs, since a matching can change two of its four edges in two ways. Relabeling the eight outcomes acts transitively on the pairs. We will exhibit a fixed list of 72 neighbor pairs (distinct in the [replay](check_grid.py)), on which the sum of $\delta$ is at least one. Relabeling the list and averaging will give the claim.

## One frame fixes seven coordinates

For a frame $(p,q,r)$, the seven nonzero binary linear combinations are balanced bits. Every two different ones are independent. Choose a common $k$-dimensional domain $L$ and isomorphisms $L\to U_p,U_q,U_r$ to identify $V$ with $L^3$. The isomorphism to $U_p$ can be chosen freely. Choose the other two so that

$$
U_{p+q}=\{(v,v,0):v\in L\},\qquad
U_{p+r}=\{(v,0,v):v\in L\}.
$$

Indeed each mixed subspace projects isomorphically to each relevant axis, by pairwise disjointness and dimension. Incidence places $U_{p+q+r}$ both in $U_{p+q}+U_r$ and in $U_{p+r}+U_q$. Their intersection is the diagonal $(v,v,v)$, so this is exactly $U_{p+q+r}$. Incidence with $U_p+U_{q+r}$ gives $U_{q+r}=\{(0,v,v)\}$. Finally $U_{p+q}\subset U_{p+r}+U_{q+r}$ forces $v+v=0$ for every $v\in L$. Thus $F$ has characteristic two.

Consequently the seven maps obtained by adding the three axis maps give isomorphisms onto their respective subspaces. These additive maps are unique up to common precomposition by an automorphism of $L$. Indeed, on any two axes their relative choice is forced by the graph of the sum, and the third axis follows in the same way. We call such a choice a frame chart.

## Two transverse charts give a global additive map

Identify the outcomes with $\mathbf F_2^3$ by a frame $x,y,z$. Let $E$ be the space of even-weight Boolean functions modulo constants. It has dimension six. The classes of $x,y,z,yz,xz,xy$ form a basis, as can be checked by evaluation at zero, at the unit vectors and at their pairwise sums. All products below use the displayed Boolean functions before passing to classes.

Take the complementary three-dimensional subspaces

$$
X=\langle x,y,z\rangle,\qquad
Y=\langle yz+x,\ xz+x+y,\ xy+x+y+z\rangle.
$$

They are complementary by their quadratic coefficients. Write $x_a$ for the combination of the first basis with coefficients $a$ and $y_b$ for the combination of the second with coefficients $b$. To check all seven nonzero elements of $Y$, translate an input $v$ by the coefficient vector $b$. Direct expansion gives

$$
y_b(v+b)+y_b(v)
=b_1b_2b_3+\sum_{i<j} b_i b_j+\sum_i b_i
=1+\prod_i(1+b_i).
$$

This is one for every nonzero $b$, so $y_b$ is balanced. The three basis functions of $Y$ form a frame. In fact, whenever all seven nonzero combinations of three functions are balanced, their joint counts are uniform. For any target triple, expand the product of the three equality indicators $(1+(-1)^{f_i+t_i})/2$ and sum over the eight outcomes. Only the constant term contributes, giving one occurrence.

For $a,b\ne0$ the parity of the overlap of $x_a,y_b$ equals $a\cdot b$. To see this, sum $x_a y_b$ over the cube modulo two. Only the monomial $xyz$ contributes, and its coefficient is $a\cdot b$. The balanced classes are distinct because $X\cap Y=0$, so the overlap is neither zero nor four. It is two precisely when $a\cdot b=0$. Equivalently $x_a+y_b$ is balanced precisely in this case. This accounts for all $7+7+7\cdot3=35$ bits.

Choose frame charts $B_a:L\to U_{x_a}$ and $C_b:L\to U_{y_b}$, giving the zero index the zero map. For a nonzero orthogonal pair $a,b$, the subspace $U_{x_a+y_b}$ is the image of

$$
B_a+C_b R_{a,b}
$$

for a unique $R_{a,b}\in\operatorname{GL}(L)$, by projection to the two independent summands. We check that all of these relative choices coincide.

Fix $a\ne0$ and take a basis $b,b'$ of $a^\perp$. The three functions $x_a,y_b,y_{b'}$ form a frame, since the seven combinations are balanced by the overlap test. Normalize its chart to agree with $B_a$ on the first axis. The maps on $y_b,y_{b'}$ must then be $C_b R_{a,b}$ and $C_{b'} R_{a,b'}$. Their sum lies in $U_{y_{b+b'}}$, the image of $C_b+C_{b'}$. Directness of the two summands forces $R_{a,b}=R_{a,b'}$, and additivity gives the same value at $b+b'$. For fixed $b$ the same argument with the charts interchanged makes the inverses $R_{a,b}^{-1}$ equal as $a$ varies. Any two nonzero $a,a'$ have a common nonzero orthogonal $b$ in dimension three. Thus the relative choice is a single $R_0$.

We have proved the existence of an additive map

$$
D:E\longrightarrow \operatorname{Hom}_F(L,V),\qquad
D_{x_a+y_b}=B_a+C_bR_0
$$

such that $D_h$ is an isomorphism onto $U_h$ for every balanced $h$. For unbalanced classes this formula only defines maps. It imposes no subspace or rank requirement on them.

## A quadratic term and twelve neighbor tests

Choose any ordered basis $p,q,r$ of $X$. Use $D_p,D_q,D_r$ to identify $V$ with $L^3$. For $c=c_1p+c_2q$ put $f=r+pq$. Each $f+c$ is transversal to the four cells of $(p,q)$, so $(p,q,f+c)$ is a frame. In particular the last component $T$ of $D_f$ is invertible. With $P,Q\in\operatorname{End}_F(L)$ and $R=T^{-1}$, additivity gives

$$
D_f=\begin{pmatrix}P\\Q\\I\end{pmatrix}T,
\qquad
D_{f+c}=\begin{pmatrix}P+c_1R\\Q+c_2R\\I\end{pmatrix}T.
$$

We shall bound the rank of the last component of $D_{pq}$, namely $T+I$.

Let $\alpha=(\alpha_1,\alpha_2)$ be one of the three nonzero binary covectors on $\langle p,q\rangle$. Let $s$ be the nonzero element of its kernel and choose $m$ with $\alpha(m)=1$. For $c,\ell\in\{0,m\}$ compare the matchings

$$
M_c=(s,f+c),\qquad N_\ell=(s,r+\ell),
$$

where a pair denotes its four joint cells. They are neighbors. Indeed, on the four possible $(p,q)$ values the difference $pq+c+\ell$ has odd weight, hence is a singleton indicator or its complement. On one half of $s$ the difference is constant. On the other it changes between the two $(p,q)$ values, switching the pairing of the four outcomes there.

Quotient by $U_s$ using the map $(u,v,w)\mapsto(\alpha_1u+\alpha_2v,w)$. The images of the matching planes are graphs over the last coordinate of

$$
A_c=\alpha_1P+\alpha_2Q+\alpha(c)R,\qquad
\alpha(\ell)I,
$$

respectively. Both planes contain the kernel, so

$$
\dim(W_{M_c}\cap W_{N_\ell})=2k-\operatorname{rank}(A_c+\alpha(\ell)I).
$$

Write $d(A)=A^2+A$. The kernels of $A$ and $A+I$ are disjoint and both lie in $\ker d(A)$. It follows that

$$
\begin{aligned}
\operatorname{rank}d(A_c)
&\le \operatorname{rank}A_c+\operatorname{rank}(A_c+I)-k\\
&=k\bigl(\delta(M_c,N_0)+\delta(M_c,N_m)\bigr).
\end{aligned}
$$

For each $\alpha$, put $A=\alpha_1P+\alpha_2Q$. The two choices of $c$ give $A$ and $A+R$. In characteristic two,

$$
d(A)+d(A+R)=AR+RA+d(R).
$$

Summing over $A=P,Q,P+Q$ cancels both mixed terms and leaves $d(R)$. This uses no commutation of matrices. As $R$ is invertible, $d(R)=R^2(I+T)$ has the same rank as $T+I$. Subadditivity of rank now gives

$$
\frac{\operatorname{rank}\bigl((D_{pq})_r\bigr)}{k}
\le \sum_{\alpha\ne0}\ \sum_{c,\ell\in\{0,m\}}\delta(M_c,N_\ell).
$$

Here $(D_{pq})_r$ denotes the projection along $U_p+U_q$ to the $r$ coordinate. The right side has twelve terms. In particular intersections of dimension $3k/2$ throughout would force $D_{pq}$ into $U_p+U_q$ for every such pair $p,q$.

## Six projections add to an invertible map

Return to the fixed coordinates $D_x,D_y,D_z$. Put $B=D_{xy}$, $C=D_{xz}$ and $J=D_{yz}$. Use subscripts to denote sums of the indicated coordinate projections, for example $B_{y+z}=B_y+B_z$. In each row below the last column is the projection of $D_{pq}$ to the $r$ coordinate in the basis $p,q,r$. Its covector vanishes on $p,q$ and equals one on $r$.

| $p$ | $q$ | $r$ | Projected map |
|---|---|---|---|
| $x$ | $y$ | $z$ | $B_z$ |
| $x$ | $z$ | $y$ | $C_y$ |
| $y$ | $z$ | $x$ | $J_x$ |
| $x$ | $y+z$ | $y$ | $(B+C)_{y+z}$ |
| $y$ | $x+z$ | $x$ | $(B+J)_{x+z}$ |
| $z$ | $x+y$ | $x$ | $(C+J)_{x+y}$ |

For each of $B,C,J$, one coordinate appears three times in this sum and each of the other two appears once. In characteristic two the six maps therefore add to

$$
(B+C+J)_{x+y+z}=(D_{xy+xz+yz})_{x+y+z}.
$$

The bit $xy+xz+yz$ is the majority of the three inputs. It changes under simultaneous complementation of $x,y,z$. These complementary pairs are exactly the four cells of $(x+y,x+z)$, so $(x+y,x+z,xy+xz+yz)$ is a frame. The projection $(u,v,w)\mapsto u+v+w$ has kernel $U_{x+y}+U_{x+z}$ by the global chart. Its composite with $D_{xy+xz+yz}$ is therefore invertible.

The sum of the six ranks is at least $k$. Applying the twelve-test bound to each row gives the promised list of 72 tests with total deficit at least one. This list can be fixed independently of the representation by fixing all choices of $m$ in advance. Averaging over all outcome relabelings shows that the mean deficit over the 630 neighbor pairs is at least $1/72$.

The inequality is linear in normalized intersection dimensions. Any probability mixture of such assignments, with the same weights for every test, satisfies the same bound regardless of the ranks or fields in the mixture. In particular at least one neighbor pair has mean normalized intersection at most $107/72$. The argument uses actual finite-dimensional subspaces realizing all incidences and frame decompositions simultaneously. It does not by itself identify an unrestricted flag pairing with an intersection in that model.
