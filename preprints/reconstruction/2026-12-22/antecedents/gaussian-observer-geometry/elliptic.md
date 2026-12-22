# When two maps on an elliptic curve share less than mutual information

**Graviterra** · Michael J Reale, Ph.D. and ChatGPT Astra (AI)

On the four points of order dividing two, a map of degree three can ask whether **both** bits are one. A map of degree two can read the first bit. The [strictness theorem](strictness.md) then gives a strict gap for the positive flags of their fiber partitions. The example works even when both maps are unramified at all four sampled points.

For two isogenies, the choice of sample matters. Uniform sampling on a finite subgroup always gives equality. On a four-point subset, two everywhere unramified isogenies of degree four attain the strict example. These degrees are minimal for the indicated partitions among isogenies.

We work over $\mathbb C$ and use bits. A map reports its value on the sampled point, so only its fibers on the sample count. The pairing $[P,Q]$ is the rank pairing of **partition flags** under the hypotheses of the [strictness theorem](strictness.md) and the [information bound](information.md). The curve supplies the partitions. Nothing here constructs the ambient Gaussian geometry.

## 1. Two small maps on the entire two-torsion subgroup

Take $E:y^2=x^3+1$ with origin $O$ at infinity. Write $\zeta$ for a primitive cube root of unity. The inverse of $(x,y)$ is $(x,-y)$, so $E[2]$ consists of $O$ and the three points with $y=0$. Sample these four points uniformly. The first column defines independent fair bits $Z,W$.

| $ZW$ | Point $U$ | $y(U)$ | $f(U)=y/(y+x+2)$ | $g(U)=y/(x+1)$ |
|---|---|---|---|---|
| $11$ | $O$ | $\infty$ | $1$ | $\infty$ |
| $10$ | $A=(-1,0)$ | $0$ | $0$ | $\infty$ |
| $01$ | $B=(-\zeta,0)$ | $0$ | $0$ | $0$ |
| $00$ | $C=(-\zeta^2,0)$ | $0$ | $0$ | $0$ |

Thus $f$ and $y$ both report $X=Z\land W$, while $g$ reports $Z$. Put $h=h_2(1/4)=2-\tfrac34\log_2 3$. Given $Z=0$ the answer $X$ is fixed, and given $Z=1$ it is fair. Consequently

$$
[X,Z]\le \frac h2-\frac18
< h-\frac12=I(X;Z).
$$

The gap is at least $h/2-3/8=(5-3\log_2 3)/8>0$ because $27<32$. The exact pairing remains undetermined by this argument.

**Degrees and ramification.** At $O$, the pole orders of $x,y$ are $2,3$. Indeed in the projective chart with coordinates $u=x/y$, $v=1/y$ we have $v=u^3+v^3$, so $u$ is a local parameter and $v$ vanishes to order three. At each finite point $(a,0)$ in the table, $y$ is a local parameter and $x-a$ vanishes to order two since $a$ is a simple root of $x^3+1$. For the general degree calculation see [Milne, *Elliptic Curves*, II §1](https://www.jmilne.org/math/Books/EC2.pdf#page=52).

* The map $g$ has simple poles at $O,A$ and simple zeros at $B,C$. Its degree is two.
* The map $f$ has exactly three simple zeros, at $A,B,C$. At $O$, $f-1=-(x+2)/(y+x+2)$ vanishes to order one. Its degree is three.

Both maps are therefore unramified at all four points. The two degrees are as small as possible for nonconstant maps with these observed fiber sizes. The same construction works on any smooth cubic $y^2=(x-a)(x-b)(x-c)$ with distinct roots. Use $y/(x-a)$ and $y/(y+x-\lambda)$ with $\lambda$ outside the three roots.

**A symmetry explanation.** On the displayed curve, $y$ is the quotient by the rotation $(x,y)\mapsto(\zeta x,y)$. The three finite sampled points form one orbit, with $O$ fixed. This version ramifies at $O$. The two-point fibers of $g$ come from the involution $U\mapsto A-U$, since a line of fixed slope through $A$ meets the cubic in two further points summing to $-A=A$. On $E[2]$ the involution acts as translation by $A$. The two symmetries do not commute, since the rotation sends $A$ to $B$. In particular, the observed partitions are also orbit partitions on a sample preserved by both symmetries.

## 2. All fifteen partitions on the same four points

Write $g_a=y/(x-a)$ for a root $a$ of $x^3+1$. Every partition of $E[2]$ is the restriction of a meromorphic map to the projective line of degree at most three, allowing a constant map.

| Block sizes | Count | Map |
|---|---:|---|
| $4$ | 1 | A constant |
| $1+1+1+1$ | 1 | $x$, which takes four distinct values |
| $3+1$ | 4 | $U\mapsto f(U-D)$ to single out $D\in E[2]$ |
| $2+2$ | 3 | $g_a$ for each of the three roots |
| $2+1+1$ | 6 | Translates of $g_a+x$ |

In the last row the poles are $O$ of order two and $(a,0)$ of order one. The two remaining values are the two other roots, which are distinct. To merge any pair $D,D'$, first translate by $-D$, then take $a=x(D'-D)$. This verifies the entire table. In particular the degree bound three for representing all partitions is sharp.

## 3. What changes for isogenies

Let $U$ be uniform on a finite subgroup $H$ of a complex elliptic curve. Suppose two isogenies have kernels meeting $H$ in $K,L$. Their reports $P,Q$ are the cosets of $K,L$ in $H$. The coset $G=U+(K+L)$ is determined by either report. Inside it, every $K$-coset meets every $L$-coset in exactly $|K\cap L|$ points. Indeed their representatives differ by an element of $K+L$, and a nonempty intersection is a coset of $K\cap L$.

The conditional table is uniform on a rectangle. The [conditional independence result](information.md) gives

$$
[P,Q]=I(P;Q)=H(G)=\log_2\frac{|H|}{|K+L|}.
$$

The argument also works on any translate of $H$. Thus a strict example with two isogenies requires a different sampling law.

**Four points and two everywhere unramified maps.** Choose a point $T$ of order four, put $A=2T$, and take $B\in E[2]\setminus\{O,A\}$. For instance, on $\mathbb C/(\mathbb Z+\tau\mathbb Z)$ with $\operatorname{Im}\tau>0$ one can use $T=1/4$ and $B=\tau/2$. For this description of an elliptic curve see [Milne, III Proposition 3.7 and Corollary 3.9](https://www.jmilne.org/math/Books/EC2.pdf#page=100). Sample uniformly from the following four points.

| $ZW$ | $U$ | $[2]U$ | $U\bmod\langle T\rangle$ |
|---|---|---|---|
| $00$ | $O$ | $O$ | $0$ |
| $01$ | $A$ | $O$ | $0$ |
| $10$ | $B$ | $O$ | $\bar B$ |
| $11$ | $B+T$ | $A$ | $\bar B$ |

Here $\bar B\ne0$ since the only two-torsion points in $\langle T\rangle$ are $O,A$. The first map reports $X$, the second $Z$. The kernels $E[2]$ and $\langle T\rangle$ have order four. Over $\mathbb C$, quotienting by a finite translation group gives an unramified isogeny whose degree equals the group order. See [Sutherland, Theorem 5.11 and its proof](https://math.mit.edu/classes/18.783/2022/LectureNotes5.pdf#page=5). The sample contains $O$ but omits $(B+T)-B=T$, so it is neither a subgroup nor a translate.

For minimality, call the four distinct sample points $U_{ij}$, and write $K_X,K_Z$ for the full kernels of any two isogenies with this table. The nonzero difference $U_{01}-U_{00}$ belongs to both kernels. The difference $U_{10}-U_{00}$ belongs only to $K_X$, and $U_{11}-U_{10}$ belongs only to $K_Z$. Each kernel therefore contains their intersection, of size at least two, with index at least two. Both degrees are at least four.

## 4. Arbitrary finite families on a selected subset

In fact, a single fixed complex torus $E=\mathbb C/(\mathbb Z+\tau\mathbb Z)$ suffices to encode **any finite family of reports** on a finite uniform sample $\Omega$. Number the outcomes and each report's values by integers starting at zero. For reports $P_1,\ldots,P_m$, choose distinct primes $q_0,\ldots,q_m>|\Omega|$ and let $M=\prod_{i=0}^m q_i$. Assign to outcome $\omega$ the point

$$
z_\omega=\frac{\omega}{q_0}+\sum_{i=1}^m\frac{P_i(\omega)}{q_i}\pmod{\mathbb Z+\tau\mathbb Z}.
$$

Multiplication by $M/q_0$ kills every report term and separates the outcomes. For $i\ge1$, multiplication by $M/q_i$ kills every term except the one containing $P_i$. Its remaining coefficient modulo $q_i$ is invertible. Thus the points are distinct and the $i$th multiplication map has exactly the fibers of $P_i$ on this sample.

All these points lie in the cyclic group generated by $1/M$. Sampling the selected points uniformly transports the original partitions by a bijection, preserving their pairings under relabeling. Sampling the entire cyclic group would instead give the equality in §3. This explains precisely why the unrestricted choice of a subset retains the whole partition problem.
