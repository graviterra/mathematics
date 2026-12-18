# A four-comparison inequality for arbitrary binary scores

Take any finite signed three-bit model over the rationals, with the same two-level
positive score at every point, mean zero and variance one. We require only the
signed frame splittings and pair independence in each frame. Write $q$ for the
high probability. No assumption about exterior powers or a tensor model enters.
Then **four elementary squared frame distances sum to at least two**. In
particular $D\ge 1/2$. This is a lower bound for binary scores even at
arbitrary bias. The known five-level exterior example with $D=1/2$ does not by
itself give a binary equality example.

Here and below dimensions and ranks use units of the ambient dimension.
Set $m=q(1-q)$. Write $U_p$ for the positive high cut and $K_u$ for the
negative high cut. For $u(p)=1$ they are complements. Write $E(p,u)$ for the
projection onto $U_p$ along $K_u$. If $v(r)=1$, $u(r)=v(p)=0$, the two
projections $E(p,u)$ and $E(r,v)$ commute. Indeed $p,r$ extend to a frame by
the nonzero vector in $\ker u\cap\ker v$, with $u,v$ in the dual frame.

## The square

Fix $r,u$ with $u(r)=0$. Choose $p_0,p_1$ such that $(r,p_0,p_1)$ is a basis
and $u(p_i)=1$. Choose $v_j$ by its values $(1,0,j)$ on that basis. Put

$$
Y_i^e=E(p_i+er,u),\qquad X_j^f=E(r,v_j+fu),
\qquad i,j,e,f\in\{0,1\}.
$$

All $Y$ projections have common kernel $K=K_u$, all $X$ projections common
image $X=U_r$. In cell $(i,j)$ the two projections commute whenever
$e+f=ij$ over the binary field. Put

$$
Y_i=Y_i^0+Y_i^1,\quad A_i=Y_i^0-Y_i^1,\quad
X_j=X_j^0+X_j^1,\quad B_j=X_j^0-X_j^1.
$$

Subtracting the two commuting relations in each cell gives
$[X_j,A_i]=(-1)^{ij}[Y_i,B_j]$ for $[S,T]=ST-TS$.
Add these identities with coefficients $+,+,-,+$ in row-major order.
This leaves

$$
[X_0+X_1,A_0]+[X_1-X_0,A_1]=[Y_0-Y_1,B_0+B_1].
$$

For an operator $A$ and a subspace $W$ write
$e(A,W)=\operatorname{rk}(A|_W)+\operatorname{rk}(\pi_W A)$ where
$\pi_W$ is the quotient by $W$. If $T$ maps into $W$ and acts by $c$ on
$W$, then $\operatorname{rk}([T,A]-cA)\le e(A,W)$ by writing the expression
as $(T-cI)A-AT$. If $T$ kills $W$ and has image in $W$ the bound applies
with $c=0$. Use $W=X$ on the left with $c=4,0$, and $W=K$ on the right with
$c=0$. Rank subadditivity gives

$$
\operatorname{rk} A_0 \le e(A_0,X)+e(A_1,X)+e(B_0,K)+e(B_1,K).       \tag{1}
$$

Only here is it essential that four be nonzero in the scalar field.

## Reading the four ranks

For a line $L=\{r,p,p+r\}$ define

$$
\alpha_L=q^2-\dim(U_r\cap U_p\cap U_{p+r}),\qquad
\beta_L=\dim(U_r+U_p+U_{p+r})-(2q-q^2).
$$

Fix row $i$ and put $U=U_{p_i},V=U_{p_i+r}$. The projections onto $U,V$
along $K$ both preserve $X$ by the commuting relations. Their difference
$A_i$ has image $(U+V)\cap K$, since the difference vanishes on $K$ and
on $U$ it is the projection along $V$ into $K$. Thus its rank is $m$ by
pair independence. Restricted to $X$, the two projections have the same
kernel $X\cap K$ and images $U\cap X,V\cap X$, each of dimension $q^2$.
The rank of their difference is $q^2-\dim(X\cap U\cap V)=\alpha_L$.
In the quotient by $X$ they again have a common kernel $(K+X)/X$ and
their images are $(U+X)/X,(V+X)/X$. The rank of their difference there
is $\dim(X+U+V)-\dim(X+U)=\beta_L$. Hence $e(A_i,X)=\alpha_L+\beta_L$.

For the columns take the complementary projections $I-X_j^f$, onto
$K_{v_j+fu}$ along $X$. These preserve $K$ by the same commuting relations.
Their difference is $-B_j$. The preceding calculation with high probability
$1-q$ gives $e(B_j,K)=\alpha_{L'}+\beta_{L'}$ for the negative line
$L'=\{u,v_j,v_j+u\}$, using negative high cuts throughout.

## Converting ranks to mean squares

Compare the pair totals on $r,p$ and $r,p+r$. In high-count units their
top cuts are the two intersections with $X$ and their middle cuts are
the two sums with $X$. Each top cut lies inside both middle cuts. Hence
the two counts never differ by two in a simultaneous splitting. They
cross the top threshold on mass $2\alpha_L$ and the middle threshold
on mass $2\beta_L$. The score gap squared is $1/m$, so the distance
squared is $2(\alpha_L+\beta_L)/m$. The negative calculation has the same
normalization. Each distance is an actual frame distance by adding the same
outside point. Its opposite cut gives a common spectator decomposition
preserving both pair totals, and the spectator score cancels in each block.
Equation (1) proves the assertion.

The rank inequality also works for arbitrary finite laws after taking
any one positive high cut and its opposite negative cut. More generally
use a cut of mass $q$ for the $Y$ projections and one of mass $t$ for the
$X$ projections. Then the row terms use intersections of expected dimension
$qt$ and pair sums of dimension $q+t-qt$. The column terms replace
$(q,t)$ by $(1-t,1-q)$. The left side remains $q(1-q)$, and interchanging
the roles gives $t(1-t)$ as well. These cut inequalities alone do not
identify the original multilevel squared distances.

## Averaging and equality at two levels

There are 21 incident choices of $r,u$. Each positive line $L$ occurs six
times in the sum of the four costs over these choices, once
for each of the three possible anchor points on $L$ and either of the other
two lines through the anchor. Duality gives the same count for negative
lines. Thus even the uniform mean over both signs and all elementary line
comparisons is at least $1/2$. Equality in the worst-case bound requires
every elementary comparison to have squared distance exactly $1/2$. In
ambient dimension $n$ every line then has raw loss $nq(1-q)/4$, an integer.
In particular four must divide the integer $nq(1-q)$.

## Proof scope

[PolarSquare.lean](lean/TetraStereo/Combinatorics/PolarSquare.lean) proves the operator identity and rank
bound, computes the two losses on each line using intersections and sums,
and proves the normalized comparison inequality in
`Graviterra.PolarSquare.Cuts.two`. It computes each count pairing by summing
the dimensions of all four cut intersections. The inputs are the projection
relations, positive raw mass and equal count dimensions.

[PolarFrames.lean](lean/TetraStereo/Combinatorics/PolarFrames.lean) goes one step further.
`Graviterra.PolarSquare.Binary.Data.frameSum` takes fourteen rational cuts
in the cyclic ordering of the seven points and their dual lines. It assumes
complementarity off incidence, the distributive identities supplied by the
signed splittings on two matched axes, the common dimensions and the
pairwise independence identities. It constructs the projections, derives
all eight commutations, verifies the binary incidence pattern, computes
the exact normalization and concludes the sum bound directly on the
original cuts. Relabeling a chosen incident pair to the displayed one
uses the basis chosen in the square argument above.

The hypotheses have concrete examples. In $\mathbb Q^7$ choose the
coordinate line $A_p$ at each point. Take the covector $b_u$ with entries
zero on line $u$ and one off it, and put $W_u=\ker b_u$. On the full
128-dimensional exterior algebra take $U_p=A_p\wedge\Lambda(\mathbb Q^7)$
and $K_u=\Lambda W_u$. For a basis of three binary points the matrix of
their three dual covectors on the three coordinate vectors is the identity.
Complete the coordinate vectors by a basis of the common kernel. The
corresponding exterior monomials read the positive cuts by presence of
the respective factor and the paired negative cuts by absence. Thus the
three binary scores are independent and fair, with $n=128$, $k=64$ and
raw mass $32$. For each division into a point and its complementary
plane, the split $A_p\oplus W_u$ separates the marked systems on the
two exterior factors, giving exact matrix independence as in the
four-direction construction. This nonemptiness check is a written argument.

## From one square to every anchored comparison

[PolarAll.lean](lean/TetraStereo/Combinatorics/PolarAll.lean) carries the reference square to every incident point and line. In cyclic coordinates write $\delta=(0,1,3)$, $r=u+\delta_j$. The point and line maps are $a\mapsto r+2^j a$ and $b\mapsto u+2^j b$ modulo seven. The proof checks the incidence equivalence and all eight slots, applies the four-comparison result, and invokes [double counting](lean/TetraStereo/Combinatorics/PolarMean.lean). This gives a mean of at least $1/2$ on the 42 anchored rank costs. The rigidity and divisibility conditions above follow in the same module.

For independent blocks a product of simultaneous comparison bases makes the centered differences independent. [PolarMean.independent](lean/TetraStereo/Combinatorics/PolarMean.lean#L189) gives the weighted cost identity. [PolarMean.blocks](lean/TetraStereo/Combinatorics/PolarMean.lean#L100) adds the square inequalities with the squared coefficients as weights. The four choices are the same for every block, regardless of its bias.

[The reverse bound](RARE.md) uses increasingly rare high scores. Together these results give the exact two-level infimum with variable bias. The passage from binary signed displays to distributive cut identities, the interpretation of count cuts and the extension to the dual frame by spectator cancellation are mathematical applications of the formal results.
