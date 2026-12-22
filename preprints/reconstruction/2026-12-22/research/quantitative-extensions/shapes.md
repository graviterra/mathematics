# Two priced probes and the exact cost of one common mixture

**Graviterra** · Michael J Reale, Ph.D. and ChatGPT Astra (AI)

Consider two probes with positive integer costs $u,v$ and a budget $N\ge\max(u,v)$. Each rival has gains $(f_i,g_i)$, the target score minus the rival score on each probe. Assume $f_i,g_i\le1$. Negative entries can be arbitrarily large in absolute value. For each nonnegative integer word $(m,n)$ of cost $um+vn\le N$, some rival blocks it, meaning $mf_i+ng_i\le0$. The blocking rival can vary with the word.

How much slack do we need for **one probability mixture of the rivals** to block both probes? Set

$$
M=1+\left\lfloor\frac{N-u}{v}\right\rfloor,\qquad
L=1+\left\lfloor\frac{N-v}{u}\right\rfloor.
$$

Choose nonnegative allowances $\alpha,\beta$. We seek a guarantee that **every** finite nonempty table satisfying the hypotheses admits a probability vector $p$ with

$$
\sum_i p_i f_i\le\alpha,\qquad \sum_i p_i g_i\le\beta
$$

This guarantee holds **if and only if**

$$
\boxed{\alpha+M\beta\ge1,\qquad L\alpha+\beta\ge1.}
$$

Two-rival examples force both inequalities even under the stronger restriction $(f_i)_++(g_i)_+=1$ on each row. Putting $(\alpha,\beta)=(u\varepsilon,v\varepsilon)$ gives an exact common allowance per unit cost of

$$
\varepsilon=\frac{1}{T},\qquad T=\min(u+vM,v+uL).
$$

Thus the decisive cost is the cheapest unaffordable word with one coordinate equal to one. A cheaper unaffordable word can exist. For instance at $(u,v,N)=(3,5,15)$, the word $(2,2)$ costs $16$ but $T=17$. The earlier finite-budget mixture theorem under the sum-of-positive-gains bound gives $1/(N+1)$ in all dimensions and identifies when equality can occur. The two-probe formula determines the sharp value even when equality there is impossible, allows unequal slacks and requires only separate entry caps.

## Exact directional losses

Write $(a,b),(c,d)$ for adjacent affordable rays, with $ad-bc=1$, $a,d>0$. Put $P=ua+vb$ and $Q=uc+vd$. The rays are adjacent at this budget when $P,Q\le N<P+Q$. Every nonnegative real direction $(x,y)$ belongs to at least one such cell

$$
bx\le ay,\qquad cy\le dx.
$$

Start with $(1,0),(0,1)$. If their sum is affordable, insert it and take the side containing the direction. The determinant stays one and the sum of costs grows at each step, proving termination. No affordable word lies strictly inside the resulting cell. Inverting the determinant-one matrix would express it as a positive integer combination of the endpoints.

On this cell the largest possible $\min_i(x f_i+y g_i)$ over all blocked tables is

$$
z(x,y)=\min\left(y-\frac ba x,\ x-\frac cd y\right).
$$

Indeed the blocker at $(a,b)$ gives at most the first quantity, by decomposing the direction as $(x/a)(a,b)+(0,y-bx/a)$ and bounding its second gain by one. The other blocker gives the second quantity. The two rows $(-b/a,1)$ and $(1,-c/d)$ attain this entire function simultaneously. They block every affordable word because all such words are outside the open cell.

The sharp ratio of loss to cost in this cell is $1/D$, where

$$
X=a(c+d),\qquad Y=d(a+b),\qquad D=dP+aQ=uX+vY.
$$

Both linear forms giving $z$ equal one at $(X,Y)$. For any proposed gain $w\le z$ the extra cost satisfies the identity

$$
ux+vy-Dw=dP\left(x-\frac cd y-w\right)+aQ\left(y-\frac ba x-w\right).
$$

The terms on the right are nonnegative. Equality forces $(x,y)=w(X,Y)$, so the maximizing direction is unique up to scale. At unit prices $D=PQ+1$. This gives all the local maxima, including those missed by the global allowance.

## Why only the two end cells matter for mixtures

The cells next to the axes have apex words $(1,M)$ and $(L,1)$. At either word both attaining rows gain exactly one, so their mixtures force the displayed inequalities.

For sufficiency, let $(X,Y)$ be any apex. Both entries are at least one. When $a=d=1$, the determinant gives $bc=0$, so we are in an end cell. Otherwise $b,c$ are positive. Then $P,Q\ge u+v$, and at least one has multiplicity at least two in $D$. It follows that $D>N+u+v$, larger than either end cost.

For such an interior cell, if $\alpha v\ge\beta u$, expand

$$
v(X\alpha+Y\beta-\alpha-M\beta)
=(X-1)(\alpha v-\beta u)+\beta(D-u-vM)\ge0.
$$

In the opposite case use $(L,1)$ and swap probes. Thus every apex satisfies $X\alpha+Y\beta\ge1$. Inverting the two linear forms shows $x\ge Xz$ and $y\ge Yz$. Hence $x\alpha+y\beta\ge z$ in every nonnegative direction. The earlier support theorem now gives a single probability vector satisfying the two bounds.

## Formal scope

The Lean namespace is `Replication.Shape`. The five modules separate the arithmetic of affordable directions from the supporting-mixture argument.

* [ShapeCells](TetraStereo/Replication/ShapeCells.lean) proves coverage and exclusion of affordable interior words.
* [ShapeTent](TetraStereo/Replication/ShapeTent.lean) bounds every table, constructs the two rows, and proves the cost identity, attainment and rigidity.
* [ShapeThreshold](TetraStereo/Replication/ShapeThreshold.lean) proves the least cost characterization, the universal bound and a matching two-rival table.
* [ShapeAllowance](TetraStereo/Replication/ShapeAllowance.lean) proves sufficiency in every direction.
* [ShapeMixture](TetraStereo/Replication/ShapeMixture.lean) uses [FiberDual](TetraStereo/Replication/FiberDual.lean) to prove `joint` for arbitrary finite nonempty rival sets. The converse in `criterion` needs only the two-rival subclass with unit summed positive gain. The specialization `scalar` and numerical example `price_example` give the common allowance and the cost gap.

The formula concerns two probes, known prices, and a budget admitting both singletons. The mixture can depend on the table. It must work for both probes simultaneously.
