# A coupled rank obstruction for the seven readings

**Theorem.** In the setting of the [seven-point calculation](previous/GAP.md), a rational arithmetic object on three fair bits satisfies at the median
$$
  \alpha+\beta\ \ge\ \frac1{19}.
$$
In particular no model can keep the gain $1/28$ while correcting the two outside independence tests and satisfying independence on all line constructions. The proof uses relabelling, a modular dimension on subspaces and (A2). It works in any characteristic other than two and at every common threshold. We do not claim sharpness.

Write $q$ for the common step dimension, $r=1-q$, and $U_i$ for the step of a nonzero binary form on three fair bits. A line $l$ is a triple of distinct forms adding to zero. Put
$$
 B_l=\bigcap_{i\in l}U_i,\quad D_l=\sum_{i\in l}U_i,\quad
 b=\dim B_l=q^2-\alpha,\quad b^*=1-\dim D_l=r^2-\beta.
$$
Every displayed dimension associated with one point, one line, or an ordered pair of distinct points is constant on that type by binary basis changes.

## Retain both sides of a pencil

For each point $z$ the three lines through $z$ are called its pencil. Define
$$
 H_z=\sum_{l\ni z}B_l,\qquad K_z=\bigcap_{l\ni z}D_l,\qquad
 h=\dim H_z,\qquad h^*=1-\dim K_z.
$$
Thus $H_z\subseteq U_z\subseteq K_z$. For every line $l$ outside $z$, meaning $z\notin l$, we have
$$
 H_z\subseteq D_l\cap U_z,\qquad K_z\supseteq B_l+U_z
$$
since any two lines meet. Define the two nonnegative deficits
$$
 u=q(1-b^*)-h,\qquad v=r(1-b)-h^* .
$$
The first term in each difference is exact by the independence of $U_z$ from the constructions on $l$.

For any distinct $x,z$ put
$$
 e=q^2-\dim(H_z\cap U_x),\qquad
 e^*=\dim(K_x+U_z)-(1-r^2).
$$
Both are nonnegative since a pair has intersection dimension $q^2$ and sum dimension $1-r^2$. The crucial incidence is
$$
 H_z+U_x\ \subseteq\ K_x\cap(U_z+U_x).
$$
Indeed every $B$ is in every $D$. The left side has dimension $h+q-q^2+e$ and the right side has dimension $1-h^*-e^*$ by modularity. Hence
$$
 e+e^*\le 1-q+q^2-h-h^*=u+v-r\alpha-q\beta.\tag{1}
$$
The two errors draw from the same bound.

## Why full independence matters

For a fixed point $z$ outside a line $l$, intersection with $U_z$ carries sums of line constructions to sums. For $A,B$ constructed on $l$, the inclusion
$$
 (A\cap U_z)+(B\cap U_z)\subseteq (A+B)\cap U_z
$$
is an equality. Both sides have dimension $q\dim(A+B)$ by modularity and (A2) for $A,B,A\cap B,A+B$. The line constructions are on the first two bits and $U_z$ on the third after a binary basis change. The dimension is strictly increasing under proper inclusion. In particular
$$
 D_l\cap U_z=\sum_{x\in l}(U_x\cap U_z).
$$
Shrinking each term of this sum to $U_x\cap H_z$ loses $e$ per term. The resulting sum is contained in $H_z$. Thus $u\le3e$.

The same argument applied to annihilators gives $v\le3e^*$. Here we transport the dimension by $\dim S^\perp=1-\dim S$. Finite sums and intersections swap under taking algebraic annihilators. For every line construction $A$ the formula $\dim(A+U_z)=\dim A+q-q\dim A$ gives precisely the required independence identity on the dual side. Relabelling exchanges the order of $x,z$ in the expression for $e^*$. This requires no additional arithmetic object.

Combining with (1) gives
$$
 u+v\ \ge\ \tfrac32(r\alpha+q\beta).\tag{2}
$$

## Subspace calculation

For any pencil of three $B$ spaces the dimension gained by adding the third to the sum of the first two is at most
$$
 \delta=h-2b+qb=(2-q)\alpha+q\beta-u.
$$
Indeed the intersection of the first two has dimension at most $qb$ by choosing a point on the second line outside the first. Here we keep the actual dimension $h$ of the pencil sum.

Use binary normals $100,010,001,110,101,011,111$ for the lines and name their $B$ spaces $X,Y,Z,D,E,F,G$. Define
$$
 S=U_{111},\quad T=U_{100}\cap U_{010}\cap U_{001},\quad
 J=G\cap(D+Z)\cap(E+Y)\cap(F+X),\qquad c=\dim(T\cap S).
$$
The three pairs of summands each complete a pencil with $G$. Also $D\cap Z\subseteq T\cap S$ by inspection of the normals. For this particular pair the loss on intersecting $G$ with its sum is thus at most $\delta+c-qb$. Intersecting a smaller space can only decrease the loss. Therefore
$$
 \dim J\ge b-3\delta-c+qb.
$$
For $g\in J$ write $g=d+z=e'+y=f+x$ in the three sums. Then $a=g-x-y-z$ lies in $T$, by expressing it successively as $d-x-y$, $e'-x-z$, $f-y-z$. Moreover $2g=d+e'+f-a\in S+T$. Since 2 is invertible we obtain $J\subseteq G\cap(S+T)$. As $\dim(G\cap S)=qb$ and $\dim T=q^3$, modularity gives
$$
 \dim J\le qb+q^3-c.
$$
This is the same cancellation as in the seven-point calculation. Comparing and applying the dual argument yields
$$
 (7-3q)\alpha+3q\beta\ge q^2r+3u,\qquad
 3r\alpha+(7-3r)\beta\ge qr^2+3v.\tag{3}
$$
Add (3) and apply (2). This proves
$$
 \boxed{(11-3q)\alpha+(8+3q)\beta\ \ge\ 2qr}.
$$
At $q=1/2$ the coefficients both equal $19/2$, giving $\alpha+\beta\ge1/19$. If only the outside point tests on the overall line sum and intersection are available in addition to the basic pair and independent triple data, nonnegativity in (1) still gives $u+v\ge r\alpha+q\beta$. Substituting this in (3) gives the weaker median bound $1/22$ even without any use of distributivity.
