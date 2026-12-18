# Prescribing the local binary readings can encode any polynomial system

[Stabilization problem](README.md) · [A twelve-label obstruction](rigid.md)

## Statement

Let $\mathcal F$ be a finite system of polynomial equations with integer coefficients. We can construct a finite list of rational projected labels $P$, together with one prescribed binary affine reading on each maximal active support, such that the following are equivalent for any field $k$ of characteristic zero and for all sufficiently large prime fields $k$.

1. $\mathcal F$ has a solution in $k$.
2. The projected labels can be lifted by **two further coordinates** over $k$ so that every prescribed reading is affine on its stated support.

The active supports in this statement are calculated on the rational projection in characteristic zero. Every such lift is admissible over $\overline{\mathbb Q}$ when constructed there, hollow over $\mathbb Q$ when constructed there, and $p$-hollow over $\mathbb F_p$ at the indicated primes. If $\mathcal F$ has an algebraic solution, a lift over $\overline{\mathbb Q}$ can be chosen whose full rational projection is precisely the prescribed row space. The dimension of the projection grows with the system.

**Dropping the prescribed readings, the very same projected labels always have a rational hollow lift with just one further coordinate.** Consequently even a complete understanding of which fixed systems can be transferred would leave the extremal question. In particular the prime spectra here concern a prescribed set of witnesses. They do not exhibit a nonconstant spectrum of the maximum in [Kryeziu's question, §6.1](https://arxiv.org/pdf/2612.26343#page=28).

The first part of the construction is a rank-three matrix completion encoding, related to [Shitov's reduction](https://arxiv.org/abs/1611.01559). We give the equations because the restrictions on entries, on the fixed coordinate and on the rows matter for the geometric part.

## Step 1. Encode arithmetic by partially known evaluations

Use columns $v_j=(u_j,z_j)$ with $u_j\in k^2$ variable and $z_j$ fixed in $\{0,1\}$. On selected columns specify evaluations of linear forms $L_i$ in the three coordinates. All specified numbers are $0,1,-1$ and every row will have a nonzero coefficient on one of the first two coordinates.

Use three frame columns with last coordinates $0,0,1$. Prescribe two rows $X,Y$ on them as $(1,0,0)$ and $(0,1,0)$ respectively, writing one row of three values at a time. The first two columns are now a basis of the last-coordinate-zero plane. Using the three frame columns as basis preserves the last coordinate and turns $X,Y$ into the first two coordinate functionals. Thus any desired coefficient $0,1,-1$ of a further row can be fixed by its evaluation on a frame column. A coefficient left unknown means that entry is omitted. In the same way $X,Y$ fix selected coordinates of columns. All additional columns have last coordinate one.

Introduce symbols for the values in an arithmetic circuit built from $0,1$ and equations $x+y=w$ and $xy=w$. Additive inverses are expressed by $x+y=0$ and equality by addition of zero. These suffice to encode every finite integer polynomial system, with constants built by additions and, if desired, doublings. Give each symbol $x$ a column $D_x$ with its two coordinates equal by prescribing zero on the row $(1,-1,0)$. Its form is $(x,x,1)$. Fix constants by $X$. The two rows

$$
A_x=(1,0,*),\qquad B_x=(0,1,*)
$$

are required to vanish on $D_x$. This sets both stars to $-x$. We can now ask for a column $(x,y,1)$ by making $A_x,B_y$ vanish on it.

* For addition use a row $(1,1,*)$ vanishing on $(w,0,1)$ and $(x,y,1)$. This is equivalent to $w=x+y$.
* For multiplication use a row $(*,-1,0)$ vanishing on $(1,x,1)$ and $(y,w,1)$. This is equivalent to $w=xy$.

Repeated symbols can share their value columns. Each auxiliary column can be created afresh. These prescriptions work in both directions, since the equalities force the indicated entries after the change of basis and a circuit solution supplies all entries. Finally include two more columns $(a,0,1),(0,b,1)$, fixing just the indicated zeros by $Y,X$ respectively. They do not affect solvability. They will allow us to control the full rational projection.

Let $S_i$ denote the column indices tested by row $i$. Every index occurs somewhere and every row has a specified nonzero entry on one of the first two frame columns.

## Step 2. Separate the supports in a simplex

Give each column $j$ a vertex of a simplex. For each row $i$ add a disjoint set $R_i$ of private vertices, of size $|S_i|+1$. Write
$$
F_i=S_i\cup R_i,\qquad m_i=|F_i|,\qquad
q_i=m_i^{-1}\sum_{v\in F_i} e_v .
$$
Here $e_v$ are the standard basis vectors, so the simplex lies in the hyperplane where the coordinate sum is one. Denote the number of its vertices by $M$. Its part of the projection uses only $M-1$ affine coordinates.

The only points in the simplex in the additive group generated by the $e_v$ and $q_i$ are those generators themselves. Indeed, reduce the coefficient of each $q_i$ modulo $m_i$, to $0\le r_i<m_i$. Each of its private coordinates is at least $r_i/m_i$ at a nonnegative point of the group. Since $|R_i|>m_i/2$, two nonzero residues or a single residue greater than one cost more than the entire mass. If all vanish we have a vertex. For a single residue one the coordinates on $F_i$ must all be at least $1/m_i$, forcing $q_i$.

## Step 3. Project the labels and prescribe the tests

The fixed projection consists of these simplex coordinates and one coordinate $z$.

* At every original vertex $e_j$ put two labels with $z$ equal to $0,z_j$, in that order.
* At every private vertex put one label with $z=0$.
* At $q_i$ put one label. Give it the mean of the per-vertex $z$ averages over $F_i$.

Let $J_i$ contain the vertex labels over $F_i$ and the label at $q_i$. The mean defining the central $z$ uses **equal weight on each vertex, split equally among its labels**. Explicitly it is
$$
z(q_i)=\frac{1}{2m_i}\sum_{j\in S_i}z_j .
$$
This convention gives a strictly positive representation of the central projection using all the vertex labels. Mixing with the central label itself gives a positive representation on $J_i$, and the central label alone gives the signed representation. In particular a binary affine row of the projection must be constant on each $J_i$. Each support shares a frame vertex with the support for $X$, so such a row is globally constant.

Every active support lies in some $J_i$. Indeed its simplex average belongs to the group of Step 2 by the signed representation. At a vertex the support is confined to that vertex. At $q_i$ the private coordinates of each other center exclude it, so the support is contained in $J_i$. Every vertex belongs to some $F_i$, and the private vertices make the $J_i$ incomparable. Thus they are exactly the maximal active supports.

For a specified entry $b_{ij}$ assign the following two values on the ordered pair over $e_j$.
$$
1\mapsto(0,1),\qquad -1\mapsto(1,0),\qquad 0\mapsto(0,0).
$$
Prescribe zero on all private labels of $J_i$ and one at its central label. This is one binary row on each $J_i$.

In a lift let $u_j$ be the difference of the two free height vectors over $e_j$, second minus first. The difference of any assigned affine reading on this pair is necessarily $L_i(u_j,z_j)$, because the simplex part cancels. The prescriptions thus imply exactly the partial evaluations in Step 1.

Conversely take a solution from Step 1. Give the first label of each pair height zero, the second $u_j$, and private vertices height zero. On each $J_i$ add to $L_i$ a function of the simplex coordinates assigning the requested first values and zero on private vertices. This is possible by affine independence of vertices. It then gives the second values too. At $q_i$ the two free heights can enforce the remaining value one, since $L_i$ is nonzero on the first two coordinates. Each center occurs in just its own support. This proves the equivalence.

In an algebraic realization choose the frame in standard form and choose $a,b$ irrational algebraic in the two extra columns. A globally rational-valued affine row has coefficients on the two free coordinates and on $z$ all rational, by the three frame pair differences. The last two pairs force both free coefficients to vanish. The remaining row is in the rational span of the projected rows by rational Gaussian elimination. Hence the projection can indeed be the full rational one.

## Step 4. Verify hollowness

In characteristic zero a forbidden comparison projects to a vertex or to some $q_i$ by Step 2. At a vertex either there is only one label, the two $z$ values separate the labels, or the first two frame pairs are distinguished by $X$ or $Y$ through the prescribed binary rows. A binary reading cannot take both values on a positive support in such a comparison.

At $q_i$ any signed representation on the support must use the central label since integer combinations of vertices have integral simplex coordinates. A mixed positive representation using it must also give positive weight to a label at every vertex of $F_i$, by subtracting the center's weight. Now the binary reading takes one at the center and zero at a private vertex, a contradiction. This reasoning uses rational-valued readings on the support only.

For primes $p$ larger than $2\max_i m_i$, all prescribed coordinates reduce and all denominators are prime to $p$. A zero sum of length $p$ has ordinary simplex average in the same group as in Step 2. To see this put $D=\operatorname{lcm}_i m_i$. The sum lies in $D^{-1}\mathbb Z^M$ and reduces to zero, so the average belongs to $D^{-1}\mathbb Z^M$ too. Modulo $\mathbb Z^M$, multiplication by $p$ is invertible with inverse given by multiplication by an integer. The sum belongs to the subgroup generated by the centers, so its average does as well. At a vertex the binary argument applies. At $q_i$ a list using vertices alone would require $m_i\mid p$, impossible. A mixed list therefore uses the center and private vertices, so its binary sum lies strictly between zero and $p$, again impossible.

Finally, forget the assigned rows. Set a single additional rational coordinate to $0,1$ on each ordered pair, to zero on private vertices and to one on every center. This coordinate gives all the separations in the preceding paragraph and in the characteristic-zero argument. Thus there is always a rational hollow lift in dimension $M+1$, one less than the dimension allowed for the prescribed tests. $\square$

## Even an explicit algebraic lift does not remove the arithmetic difficulty

Rational realization with these prescribed readings is equivalent, under effective reductions, to rational solvability of integer polynomial systems. The reverse reduction simply introduces variables for the two missing coordinates of each label and for the affine coefficients of each reading. Clear denominators in the resulting bilinear equations.

For the forward reduction one may even promise an explicit algebraic solution over $\mathbb Q(i)$. Replace the input equations $f_j(x)=0$ by

$$
b(b-1)=0,\qquad b f_j(x)=0\quad\text{for all }j,\qquad
(1-b)(v^2+1)=0 .
$$

Over $\mathbb Q$ this forces $b=1$ and leaves exactly the original solvability problem. Over $\mathbb Q(i)$ take $b=0$, $v=i$ and $x=0$, then use $i$ for both extra irrational entries of Step 1. This constructs an explicit admissible lift with full rational projection equal to the given one. Thus an algorithm deciding whether its listed readings can all be preserved over $\mathbb Q$ would decide Hilbert's tenth problem over $\mathbb Q$. The argument makes no undecidability claim. The extra flag is only for this characteristic-zero consequence and can change the prime spectrum.
