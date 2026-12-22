# Binary corners force rational directions in a mixed transfer column

**Graviterra · Gaussian flags · Written proof**

Consider a single [transfer column](TRANSFERS.md), allowing arbitrary mixing of the polynomial variables. Three elementary one-variable flags on each axis give a common coordinate system identifying the $2^d$ nodes with copies of one box. In these coordinates the column can intersect a line of constant coefficients on positive rank only if the line is rational. In fact the binary zeros of the polynomial determine at most one candidate line.

**Exact classification, Section 8.** Factor the binary multihomogeneous form into irreducibles. A factor involving at least three axes excludes every coefficient line. Otherwise exactly one rational line has positive overlap. The rank is $4^{-b}$ in node units for $b$ bilinear factors.

The theorem applies in every number of variables, and in particular to the coupled factors $x+y$, $1+x+y$, $y+xz$ and $1+y+xz+z$ from the seven readings. It rules out irrational coefficients obtained by matching the transfers around one such column. It does not address arbitrary systems involving several columns or the introduction of further free witnesses.

## 1. The statement

Use $R_N=\mathbb Z/2^N$, $L=2^N$, and write $U_L$ for polynomials with every variable exponent below $L$. We put $U_L$ inside $U_{2L}$ and use as nodes $t^{L\epsilon}U_L$ for $\epsilon\in\{0,1\}^d$. Let $F$ be an integral polynomial of individual degrees at most one, nonzero modulo two. Regard it as a section of multidegree $(1,\ldots,1)$, i.e. homogenize separately in each variable up to degree one. Put $E_F=F^L U_L\subset U_{2L}$.

On the $j$th axis use the three subspaces
$$
                       U_L,\qquad t_j^L U_L,\qquad (1-t_j)^L U_L .
$$
In the sum of the first two, the third is the graph of an invertible transfer $A_j$ from the first to the second. Invertibility follows by reduction modulo two since $(1-t_j)^L=1+t_j^L$ there. It acts only on the $j$th polynomial factor. When other variables already have larger bounds we use the identical map on this factor. The operations in different variables commute.

Write $A^\epsilon=\prod_{j:\epsilon_j=1}A_j$, including the identity if the set is empty. These are isomorphisms onto the different nodes. For $c=(c_\epsilon)\in\mathbb Q_2^{2^d}\setminus\{0\}$, normalize so that every entry is integral and one is a unit. The line in these coordinates is
$$
                   J_c=\left\{\sum_\epsilon c_\epsilon A^\epsilon q:
                                                q\in U_L\right\}.
$$
It is a split copy of $U_L$. Rational lines in this convention use just ordinary generated graphs. Indeed the graphs of the $A_j$ are specified by the indicated complementary subspaces and the third subspace, also after translating the other coordinates by whole nodes.

For a binary projective point use the following **rational rows**:
$$
              v(0)=(1,0),\quad v(1)=(1,-1),\quad v(\infty)=(0,1).
$$
For a tuple $a\in\{0,1,\infty\}^d$ put $v(a)=\bigotimes_j v(a_j)$. Use homogeneous binary evaluation to define the zero set of $\bar F$ on this grid.

**Theorem.** If
$$
              \limsup_{N\to\infty}\frac{\ell(J_c\cap E_F)}{NL^d}>0,
                \qquad \ell(P)=\log_2|P|,
$$
then
$$
                \boxed{\qquad v(a)c=0\quad
                    \text{whenever }\bar F(a)=0 .\qquad}                \tag{1}
$$
The rational matrix of the rows in (1) has kernel of dimension at most one. Thus, if the intersection has positive limiting rank, the projective point $[c]$ is rational and uniquely determined by $\bar F$.

We first prove the forced vanishing and then the rank assertion.

## 2. A corner in affine coordinates

Fix $a\in\{0,1\}^d$ with $\bar F(a)=0$. Use local variables $u_j=t_j-a_j$. Changing $F$ by an even polynomial of the same multidegree does not change $F^L$ modulo $2^N$, since each squaring increases the precision of two congruent lifts by at least one bit. Thus we may lift its binary expansion in these local variables using just coefficients zero and one. In particular it has zero constant term, and its lowest nonzero homogeneous part $H$ has degree $m\ge1$ and is nonzero modulo two.

For $q\in U_L$ let $Tq=\sum c_\epsilon A^\epsilon q$. Fix $0<\delta<1$, $h=\lceil\delta L\rceil$, and restrict the input to $U_{L-h}$. This costs at most $N(L^d-(L-h)^d)$ in binary length. In local coordinates we have
$$
                 Tq=\lambda q+Rq,\qquad \lambda=v(a)c,               \tag{2}
$$
where $R$ raises every input monomial's total degree by at least $h$. Indeed if $a_j=0$, $A_j$ maps the input into a multiple of $t_j^L$. If $a_j=1$, $I+A_j$ maps it into a multiple of $(1-t_j)^L$. In either case write $A_j$ as its prescribed scalar $0$ or $-1$ plus that raising operation. Each acts on just one variable, so every nonconstant product of raising operations has the required property. Translation does not alter the box of inputs.

Here is an elementary separation fact for every total degree bound $b$ and every precision $k\le N$. If
$$
                   p-F^L w=0\pmod{2^k}
                     \quad\text{through total degree }b,
             \qquad p,w\in U_L ,
$$
then $p=0$ modulo $2^k$ through that degree, and $w=0$ through degree $b-mL$. To see it, proceed in increasing total degree $s$. At that degree the remaining two contributions are $p_s$ and $H^L w_{s-mL}$, by the preceding steps, with subscripts for homogeneous parts. Modulo two the first lies in the zero node. The second is a sum of distinct nonzero node translates of the *same* homogeneous polynomial, since $H$ has positive degree and each exponent is at most one. The simultaneous map is therefore injective modulo two, hence split injective at every precision by a unit minor. This proves the separation fact by induction.

If $\lambda\ne0$ put $e=v_2(\lambda)$. Suppose $Tq=F^L w$ for $q\in U_{L-h}$, $w\in U_L$. Through degree $h-1$ the raising term vanishes. Separation applied to $\lambda q$ gives $q=0$ there modulo $2^{N-e}$. Through degree $2h-1$ the raising term now vanishes modulo $2^{N-e}$, so separation gives $q=0$ through that degree modulo $2^{N-2e}$. Repeating for at most $1+\lceil d/\delta\rceil$ batches bounds the entire input by that many final blocks of $e$ bits. In particular the normalized kernel length on the restricted input tends to zero. The cost of the removed strips tends to zero as $\delta\downarrow0$. Since $q\mapsto Tq$ is split injective, this proves (1) for affine corners.

## 3. Corners at infinity

On an axis whose chosen coordinate is infinity, use the reversal
$$
                    Jp(t)=t^{2L-1}p(1/t)
$$
on that polynomial factor of $U_{2L}$. It exchanges the first two axis subspaces and preserves the third. It takes $E_F$ to the column of the correspondingly reversed multihomogeneous form, since on the multiplier it uses degree $L$ and on the arbitrary input the remaining degree $L-1$.

More explicitly, on one axis write $D=JA_j$ from the low node to itself. This is invertible. Because $J(q+A_jq)$ must again lie in the third subspace, one has $Jq=A_jDq$. Hence on the coordinates used for $J_c$, reversal simply switches the coefficient entries on that axis and applies $D$ to the common input. The latter is immaterial because the input ranges over its whole box. Reverse all necessary axes and apply Section 2 at the resulting affine corner. This gives (1) with precisely the row $v(\infty)$ claimed.

## 4. Why at most one line survives

Modulo two, the rows $v(a)$ perform ordinary multihomogeneous evaluation at the binary grid. Two nonzero sections of multidegree $(1,\ldots,1)$ over $\mathbb F_2$ have overlapping supports on this grid. In one variable each nonzero form is supported on exactly two of the three points. In several variables at least two first-coordinate slices of each form are nonzero sections in the remaining variables, since their three slices are $f_0,f_1,f_0+f_1$. Take a common nonzero slice and use induction.

Consequently the only binary forms supported inside the support of $\bar F$ are zero and $\bar F$. Otherwise such a form and its sum with $\bar F$ would be nonzero forms with disjoint supports. This proves that the row matrix has nullity one modulo two. A nonzero minor modulo two is nonzero over $\mathbb Q$ and over $\mathbb Q_2$. Its nullity there is at most one as asserted. $\square$

## 5. The two-variable triangle

For $F=x-y$ the zero corners are $(0,0),(1,1),(\infty,\infty)$. In coefficient notation $(c_{00},c_{10},c_{01},c_{11})$ the only candidate is the rational line $(0,1,-1,0)$. Thus for any ordinary $2$-adic $a,b,c,d$, not all zero,
$$
     (aI+bA_x+cA_y+dA_x A_y)q\in(x-y)^L U_L
$$
can hold on positive limiting rank only if $a=d=0$ and $b+c=0$. The conclusion is about a genuinely mixed factor and allows denominators by a common scalar normalization. The same proof treats the three-variable factor $y+xz$ without a further dimension argument.

**Boundary.** The general theorem gives a necessary condition. The next two sections decide the surviving direction for the mixed factors of the seven readings. Arbitrary coefficient subspaces of dimension at least two are a further question. In particular, eliminating a network of several columns can introduce free witnesses not of the displayed form.

## 6. Exact overlap and three independent corner defects for the triangle

In two variables the surviving direction in Section 5 actually has **exactly one quarter of a node** of intersection. More generally, a rank-two binary bilinear form (matrix rank two) has exactly one rational direction of positive overlap and the overlap is $1/4$ in node normalization. We prove a simultaneous statement which keeps the three bad corners separate.

Take $F=x-y$ and write a vector of $E_F$ in node coordinates as
$$
         p=(x-y)^L w=\sum_{i,j=0,1} A_x^i A_y^j q_{ij},
                       \qquad q_{ij}\in U_L .
$$
Define maps from $U_L$ to itself by
$$
           P_0 w=q_{00},\qquad P_\infty w=q_{11},\qquad
                      P_1 w=q_{00}-q_{10}-q_{01}+q_{11}.
$$
For every subset $S$ of the three corners, in the rank limit one has
$$
 \begin{aligned}
          r\big(w\mapsto(P_a w)_{a\in S}\big)&=|S|/4,\\
          r\big((w_a)_{a\in S}\mapsto\sum_{a\in S}P_a w_a\big)&=|S|/4 .
 \end{aligned}                                                        \tag{3}
$$
Thus their three images are independent, and the map from $E_F$ onto the product of these images has full rank there. The common kernel of the three maps is precisely the intersection with the line of Section 5.

**Upper bound.** The map $P_0$ is multiplication by $(x-y)^L$ followed by projection onto the low-low node. In total degree $j$ of the input its free rank contribution is at most
$$
                       \min(j+1,(L-1-j)_+).
$$
Indeed the output degree is $L+j$, and both exponents must be less than $L$. The sum of these bounds is $L^2/4$ for even $L$. The corresponding length bound is $NL^2/4$.

The other two maps have the same bound by coordinate changes. Simultaneous reversal in both variables preserves $E_F$, reversing the input at degree $L-1$ in each variable and possibly changing a global sign. In node coordinates it exchanges low and high entries on each axis and applies the invertible $D$ of Section 3, hence carries $P_\infty$ to $P_0$ up to invertible changes. The substitution $t\mapsto1-t$ preserves the low space and exchanges the other two axis subspaces, preserving $E_F$ when used on both axes. In one axis put $D'q(t)=q(1-t)$ on the low space. In the two node coordinates it sends
$$
                       (u,v)\longmapsto
                             (D'(u-v),-D'v).
$$
In fact the image of the graph consists of high vectors and the high space goes to the graph. The formula follows by also checking the first axis. This change carries $P_1$ to $P_0$ up to invertible changes. Subadditivity now proves both upper bounds in (3).

**Lower bound.** Work first with lifts over $\mathbb Z_2$. All three maps are divisible by two. Set $h=L/2$ and write the basis of $U_L$ as the four blocks $x^{hi}y^{hj}U_h$, $i,j\in\{0,1\}$. Modulo two,
$$
        P_0/2:\quad w_{00}\longmapsto x^h y^h w_{00},
$$
with the other three input blocks killed. Indeed the two endpoints of the binomial expansion do not reach the low-low node, and the only interior coefficient of valuation one is the middle one, since $v_2\binom{L}{i}=v_2(L)-v_2(i)$ for $0<i<L$. This last identity follows by writing the binomial as $(L/i)\binom{L-1}{i-1}$ and noting that $(1+t)^{L-1}$ has all coefficients odd.

It follows by reversal that $P_\infty/2$ modulo two has image block $00$ and row space the coordinate rows on block $11$. In fact the one-axis reversal $D$ in the gauge reduces to ordinary degree-$(L-1)$ reversal since $A_j$ reduces to the monomial shift. For $P_1/2$, apply the other substitution above. It sends a high half-vector $t^h u(t)$ to $(1+t^h)u(1+t)$ modulo two. The low half of $q(1-t)$ is obtained from the sum of the two half-inputs by the same substitution on the smaller space. Thus the image of $P_1/2$ is the four-block diagonal, and its row space consists of the corresponding four-block sum rows.

The three image spaces just obtained are independent over $\mathbb F_2$, and so are the three row spaces. Each has dimension $h^2$. Hence the divided maps in both formulas in (3) have a unit minor of size $|S|h^2$. Multiplying back by two costs at most one digit on each of these positions. This proves (3).

In particular, if a coefficient subspace $W\le\mathbb Q_2^4$ contains the candidate line, its equations are combinations of the three corner rows. Mark a corner as active if its row has nonzero coefficient in at least one such equation. The independence of the images implies that the intersection of $E_F$ with the coefficient subspace has rank exactly
$$
                                 1-\#\{\text{active corners}\}/4 .
$$
A nonzero ordinary scalar multiplying one of the maps is a unit in the rank limit. This formula does not require the equations defining $W$ to have rational coefficients.

Finally every rank-two binary bilinear form is carried to $x-y$ modulo two by invertible changes in the two projective coordinates. The reversals and substitutions above lift all permutations of the three binary points, and in node coordinates they act by rational matrices together with a common change in the input. Therefore the positive-overlap calculation transports to all such forms.

## 7. The three-variable factor has no surviving direction

There is a different answer for a product involving three or more axes. Suppose $d\ge3$ and
$$
                              F=1+t_1\cdots t_d .
$$
Then **every** coefficient line $J_c$ meets $E_F$ in limiting rank zero, including the candidate from (1). This covers the genuine three-variable factors of the seven readings. For $y+xz$, reverse the $y$ axis. For $y+xz+bz+a$ over the binary field, first translate $x$ by $b$ and $y$ by $a$. Independent axis changes of the kind in Sections 3 and 6 preserve the assertion.

Indeed the grid points with each coordinate zero or infinity force all coefficient entries except those at $\mathbf0,\mathbf1$ to vanish, and $(1,\ldots,1)$ forces the candidate to be
$$
                      q+(-1)^{d+1} A_1\cdots A_d q .
$$
For this last candidate a computation modulo four suffices. Lift all matrices to $\mathbb Z_2$ and write $h=L/2$. The map from $w$ to the node $\mathbf0$ of $F^L w$ is invertible by reduction modulo two. It determines $q$. All remaining equations on $w$ are divisible by two as maps since their reductions are identities of the two candidate descriptions. We show that after division by two they are jointly injective modulo two.

As in Section 6, the only interior binomial coefficient surviving modulo four is the middle one. Hence
$$
          F^L \equiv 1+(t_1\cdots t_d)^L+2(t_1\cdots t_d)^h
                                                          \pmod4 .
$$
Split $U_L$ as $2^d$ blocks $t^{h\epsilon} U_h$. In the divided equations for the mixed nodes $\epsilon\notin\{\mathbf0,\mathbf1\}$, the last term reads off *exactly* the input block $\epsilon$ modulo two, and no other block. Thus a kernel element modulo two must have the form $e_{\mathbf0}u+e_{\mathbf1}v$, where $e_\epsilon$ inserts into the indicated block.

For a single axis remove the factor $t_j^L$ from the output of $A_j$. The resulting operator on $U_L$ is
$$
                        I+2S_j\pmod4 ,
$$
where $S_j$ exchanges the two $h$-blocks in that coordinate. Indeed $(1-t_j)^L$ is $1+t_j^L+2t_j^h$ modulo four for $N\ge2$. Its low and high components after removing the translation are the identity plus twice the two opposite half-shifts. Multiplying the high component by the inverse of the low one gives the formula.

Now compare the node $\mathbf1$ of $F^L w$ with the required signed product of the transfers applied to its node $\mathbf0$. After dividing the difference by two and reducing modulo two, the middle term in the polynomial expansion contributes only in the two extreme blocks, and the possible minus sign also contributes only there. The single exchanges $\sum_j S_j$ put $u$ in every block of Hamming weight one and $v$ in every block of Hamming weight $d-1$. Since $d\ge3$, these sets are disjoint and avoid both extremes. Thus $u=v=0$.

The divided system has a unit maximal minor. Before division the solution length is at most $L^d$ bits, negligible compared with $NL^d$. Together with (1) this proves the assertion. For $d=2$ the two sets of exchanged blocks coincide, exactly where this proof must fail in light of Section 6.

## 8. Classification in all dimensions

In fact the one-column question has an exact answer for every binary multiaffine form.

**Classification.** Factor the nonzero binary multihomogeneous form $\bar F$ into irreducibles, keeping the homogeneous coordinates on each axis. Each axis belongs to exactly one factor since its total degree is one.

* If any factor uses at least three axes, $E_F$ has zero limiting intersection with **every** constant coefficient line.
* Otherwise there is exactly one line of positive intersection, it is rational, and its intersection rank is $4^{-b}$ in node units, where $b$ is the number of two-axis factors.

The proof needs only binary projective evaluations, the preceding rank estimates and one check modulo four on eight positions.

### Restriction to a nonzero binary slice

Suppose there is a line of positive overlap. Its primitive coefficient vector reduces to the coefficient vector of $\bar F$ by Sections 2–4. Fix one axis and specialize at any of the three binary projective points where the resulting form $G$ on the other axes is nonzero. The resulting problem on $G$ also has a line of positive overlap.

By Sections 3 and 6 we may change that point to zero, using the rational change of the coefficient vector and an invertible common input change. Write $F=G+tH$ in the chosen axis and write $c'$ for the low-axis coefficient entries of $c$. They include a unit. For a pair of inputs $(q,w)$ solving the equality of the two expressions in $J_c$ and $E_F$, filter by simultaneous divisibility of both inputs by $t^j$. If both are divisible by $t^j$, $0\le j<L$, the coefficient of $t^j$ gives
$$
                           J_{c'}(q_j)=G^L w_j ,
$$
where $J_{c'}(q_j)$ denotes the indicated line parametrization in the remaining variables. The high-axis part starts at $t^L$. The kernel of taking these two coefficients is the next step of the filtration. Both parametrizations are injective, including after reduction. Summing over the $L$ coefficients proves the rank bound by the lower-dimensional problem with its own node normalization.

### Reducing an irreducible factor to three axes

For a multihomogeneous form $P$ let $D_{ij}(P)$ be the determinant of its $2\times2$ coefficient matrix on axes $i,j$, over the polynomial ring in the other homogeneous coordinates. This polynomial has degree two on every remaining axis. For an irreducible $P$ on at least two axes it is nonzero for every pair. Indeed a zero determinant factors the bilinear form over the fraction field of the remaining variables, contradicting irreducibility by clearing denominators and unique factorization. Conversely, for a product of factors on disjoint axes the determinant vanishes for a pair in different factors. If those two axes form a bilinear factor and the remaining form is $H$, the determinant is $H^2$ over the binary field.

Suppose an irreducible $P$ on $d\ge4$ axes had the property that every nonzero one-axis slice at a binary projective point were a product of one- and two-axis factors. Then every slice in an axis $k\ne i,j$ of $D_{ij}(P)$ would be a square or zero. For a remaining axis $l$ distinct from $i,j,k$, this says the coefficient of its mixed quadratic monomial vanishes on all three slices in $k$. A homogeneous quadratic on the binary projective line is determined by its three evaluations, so this coefficient vanishes identically. For each $l$ choose such a $k$. Therefore $D_{ij}(P)$ itself is the square of a nonzero multiaffine form.

Now fix one axis $k$. For each pair $i,j$ of the other axes, the square root of $D_{ij}(P)$ is nonzero on at least two of the three slices in $k$. Thus at least two of those slices have a bilinear factor on the pair $i,j$. But on each individual slice these pairs form a matching. This would imply
$$
                        2\binom{d-1}{2}\le3\lfloor(d-1)/2\rfloor,
$$
which is false for $d\ge4$. There is consequently a slice with an irreducible factor on at least three axes. Fix the variables in all the other factors at nonzero evaluations and repeat. This reduces to an irreducible form on exactly three axes. The same argument starts from one such factor of a larger product by first specializing away the other factors.

### The three irreducible types

View the three binary slices along one axis as matrices $A,B,A+B$ on the other two. None is zero under irreducibility. Three singular slices are impossible: two rank-one matrices whose sum has rank one share a row or column direction and give a separate linear factor. The remaining cases are as follows.

1. Two singular slices give two rank-one matrices independent in both factors. Use them as the two coordinate slices. This is $1+xyz$ after axis changes, already excluded in Section 7.
2. With one singular slice normalize an invertible slice to $I$ and write the singular one as $uv^{\mathsf T}$. The third matrix is invertible precisely when $v^{\mathsf T}u=0$. Conjugation takes this rank-one matrix to a single off-diagonal unit. This gives the same type as $x+y+z$, which has exactly one singular slice. The coordinate corners in (1) force only the three singleton coefficients to survive. The three affine zeros with two entries equal to one then force their pairwise sums to vanish, impossible for a nonzero vector in characteristic zero.
3. With no singular slice normalize $A=I$. The other matrix and its sum with $I$ are invertible, so its characteristic polynomial is $t^2+t+1$. Such matrices are conjugate by taking a vector and its image as basis. A representative in lexicographic coefficient order $000,001,\ldots,111$ is
$$
                         f=(0,1,1,0,1,0,1,1).
$$
Each of its three slices is invertible. The rational line equations (1) leave only the candidate
$$
                         c=(0,-1,1,0,1,0,1,1).
$$
Indeed it vanishes on the nine binary zero corners after applying the prescribed signs, by direct substitution, and Section 4 gives uniqueness.

Here is the calculation modulo four excluding that last candidate. Compute $F^L w$ in node coordinates, applying the inverse transfers on the high axes, and write the eight results as $M_e w$. The node $001$ is invertible and has $c_{001}=-1$. Thus the required equations on $w$ are
$$
                        (M_e+c_e M_{001})w=0 .
$$
They are divisible by two as matrices. Split $w$ into its eight half-blocks as in Section 7. The following eight rows of the divided system modulo two, acting identically on every $U_h$ position, already suffice. Node and block labels are the integers represented by the corresponding three bits.

| Node $e$ | Output half-block | Row on the eight input half-blocks |
|---|---|---|
| 0 | 3 | 10000000 |
| 3 | 0 | 00010000 |
| 5 | 0 | 00000100 |
| 2 | 0 | 11100000 |
| 0 | 7 | 11101000 |
| 4 | 0 | 11001000 |
| 6 | 0 | 11000010 |
| 3 | 4 | 01110001 |

For verification write $s_j=t_j^h$. Modulo four the multiplier is
$$
         \sum_{a:f_a=1}s^{2a}
             + 2\sum_{\{a,b\}:a\ne b,\ f_a=f_b=1}s^{a+b} .
$$
This follows by repeated squaring, since the last square only sees the preceding reduction modulo two. For an input half-block $u$ add its three bits to each exponent vector in this formula. The quotient by two in each exponent gives the output node and the remainder gives its half-block. To remove the transfer on each high axis add twice the row with that bit exchanged, by Section 7. This gives $M_e$ modulo four and the table by the displayed division rule. The eight rows are independent: the first three kill entries $0,3,5$, the next two kill the sum of entries $1,2$ and entry $4$, and the last three then kill entries $1,6,7$. Thus again the divided system has a unit maximal minor and the limiting overlap vanishes.

This finishes the exclusion for every irreducible factor on three or more axes.

### Products of one- and two-axis factors

Choose product lifts respecting the disjoint variable sets. For a single axis the column is exactly one of the three rational directions. For two axes use Section 6. In fact its common input kernel has a split free subspace of rank $L^2/4$, and all remaining solutions lie in a complementary space multiplied by $2^{N-1}$. To check this, the three-corner stack has ordinary rank at most $3L^2/4$ over $\mathbb Q_2$ by the total-degree bound, while its division by two has a unit minor of exactly that size. Hence these are all the nonzero Smith entries and they have valuation one.

The product of the candidate lines is itself a rational coefficient line. The tensor product of the split input subspaces just described gives a lower bound $4^{-b}$ for its limiting intersection rank. For the upper bound each block of variables separately requires the input to be in its solution subspace tensored with all other input variables. Indeed apply the quotient by its column on that block and left inverses of the other line parametrizations on the remaining blocks. Choose the indicated Smith bases independently in the factors. Every position outside the product of their free parts must be divisible by $2^{N-1}$, contributing at most a single bit. This proves the matching upper bound. Section 4 rules out every other coefficient direction. $\square$

**Scope after the classification.** This answers the one-column problem completely, including columns beyond the finite list needed for the seven readings. The open network problem allows multiple columns, arbitrary coefficient subspaces in place of lines and extra free variables. The classification does not identify the field obtained from all those operations.
