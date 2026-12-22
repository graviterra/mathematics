# Pascal transfers realize the supremum of ranks over all matrix substitutions

**Graviterra · Gaussian flags · Written proof**

There is a universal rank law for the two one-variable transfer operators. It also applies on oblique lines in the three-dimensional cube. In particular the power in the Pascal matrix can exceed the length of the interval by any fixed factor.

Let $R_N=\mathbb Z/2^N$, let $S_n e_j=e_{j+1}$ on $n$ positions with the last vector sent to zero, and write
$$
            U_{n,L}=(1+S_n)^L,\qquad
            V_{n,L}=(1+S_n^{\mathsf T})^L.
$$
Suppose $1\le n\le L$, $n\to\infty$, $L/n$ stays bounded and $\log(L+2)=o(N)$. For **every** fixed rectangular noncommutative polynomial matrix $P$ in two letters over $\mathbb Q_2$,
$$
 \boxed{\quad
     \lim\frac{\ell(\operatorname{im} P(U_{n,L},V_{n,L}))}{Nn}
       =\sup_{d\ge1,\ A,B\in M_d(\mathbb Q_2)}
                   \frac{\operatorname{rank} P(A,B)}{d}.
       \quad}                                                     \tag{1}
$$
Use a fixed common scalar clearing on the left, and write $\ell$ for binary length. For rational $P$ one can use rational substitutions alone. Indeed, in any fixed size, a nonzero minor remains nonzero somewhere over any infinite subfield containing the coefficients.

The right hand side of (1) is the matrix-substitution definition of noncommutative rank. No equality with another definition is needed. The proof uses the [one-variable Wronskian bound](WRONSKIAN.md) and a comparison with a matrix polynomial $A+t^L B$. It identifies the two-generator division ring in this problem by all of its matrix ranks. In particular the two transfers satisfy no nonzero polynomial identity in two noncommuting variables.

## 1. The homogeneous test

Give the two letters degrees $(1,0),(0,1)$ in $\mathbb Z^2$, respectively. A polynomial matrix $P$ is homogeneous here if, for some fixed degrees $a_i,b_j$, all words of entry $ij$ have degree $b_j-a_i$. Zero entries are allowed. We prove for each such matrix and each fixed pair of invertible $d$ by $d$ matrices $A,B$ that
$$
             \liminf\frac{\ell(\operatorname{im}P(U_{n,L},V_{n,L}))}{Nn}
                     \ge \frac{\operatorname{rank}P(A,B)}{d}.       \tag{2}
$$
The supremum is unchanged on restricting to invertible pairs, by simultaneous nonvanishing of a chosen minor and the two determinants.

Put $F=1+t$. On polynomials of degree below $n$, the two operators give the endpoint intervals of $F^L u$,
$$
          F^L u=v_0+t^L v_1+t^n w,\qquad
             \deg v_i<n,\quad \deg w<L-n.                          \tag{3}
$$
A bound of zero on the length means a zero slot. For the upper interval use $\binom{L}{L-j}=\binom{L}{j}$. Write a system for the kernel of $P$ by assigning slots to its inputs and intermediate word evaluations, using (3) for each step, retaining the appropriate $v_i$, and imposing the constant row equations. All auxiliary slots are uniquely determined from the input. Clear the fixed row denominators. This does not affect the claimed limit or the comparison in characteristic zero.

We describe how to replace (3) by **constant linear equations** with individual slot restrictions. Associate to degree $(p,q)$ the weight $F^{p+q}t^{-q}$. Assign the input slots the degrees $b_j$, the slots in a row equation the degree $a_i$, and decrease the degree by the corresponding letter at each step. Thus if $v_\eta$ has weight $g$, $u$ has weight $gF/t^\eta$. For a weight $t^a F^b$ multiply the slot by $t^{aL}F^{bL}$. In (3) use the common multiplier for the equation given by the weight $g/t^\eta$. The unused endpoint slot is assigned the weight of that common multiplier times $t^{1-\eta}$. The gap slot uses the common multiplier and an extra factor $t^n$. Translate all the weights by a common monomial in $t,F$ to make the exponents nonnegative. The resulting equations are constant, and the individual slots have the form
$$
               t^{aL+\epsilon n} F^{bL}\, R_N[t]_{<m},
       \qquad
       (\epsilon,m)=(0,n)\ \text{or}\ (1,L-n),                    \tag{4}
$$
for fixed nonnegative $a,b$. This transformation preserves the kernel length, since all multipliers used are injective on polynomials. Constant equations testing the same slot in several words use exactly the same multiplier.

Index the slots by $j$ and put
$$
        l_j=a_jL+\epsilon_j n,\qquad
        k_j=b_j L,\qquad
        c_j=l_j+k_j+m_j .
$$
Here $a_j,b_j$ denote the two nonnegative exponents in (4). Let $E$ be the kernel of the constant slot equations over $\mathbb Q_2$. For $W\subseteq E$ and an integer list $v$ put
$$
          H_W(v)=\max_I\sum_{j\in I}v_j ,
$$
where the restrictions of the coordinate rows in $I$ form a basis of $W^*$. Put
$$
             D(W)=-H_W(l)-H_W(k)-H_W(-c).
$$
The kernel length of the original system, divided by $N$, is
$$
                           \max_{W\subseteq E} D(W)+o(n).           \tag{5}
$$
Indeed (4) amounts to the two orders at $0,-1$ and the degree ceiling $c_j-1$. The [Wronskian formula](WRONSKIAN.md#1-a-formula-on-the-line) on the constant coefficient kernel gives (5), since the fixed row equations cost bounded Smith denominators. To track moving ratios, pass along any subsequence on which $n/L$ converges. Replacing $n$ in the lists by this limiting proportion times $L$ and rounding costs $o(n)$ scalar conditions since the number of slots is fixed. It changes the maximum by $o(n)$ by the same estimate on the sums of weights. Thus (5) follows along every sequence. Bounded changes in degree ceilings, including a length-zero slot, are harmless. Equivalently one may apply [the uniform integer-weight calculation](TWISTS.md#6-the-one-variable-estimate-with-a-growing-number-of-places).

## 2. Any matrix pair supplies the opposite inequality on kernels

Work over $\mathbb Q_2$ with polynomial vectors in $d$ coordinates. Replace $F^L$ throughout by the matrix polynomial
$$
                              G(t)=A+t^L B.
$$
All powers of this one matrix commute with $t$, and its leading and constant matrices are invertible. Thus (3) on vector polynomials reads $v_0=Au$, $v_1=Bu$, $w=0$. The new kernel of the whole system has dimension exactly
$$
                      n\,\dim_{\mathbb Q_2}\ker P(A,B),             \tag{6}
$$
since the $n$ input coefficients are independent and the completed system has unique auxiliary slots. The same multiplication by weights as above transforms it to constant equations with slot conditions
$$
                  t^{l_j}G(t)^{b_j}\mathbb Q_2[t]^d_{<m_j}.
$$
These are precisely the intersection of three conditions on the $j$th slot $z_j$,
$$
    \deg z_j<c_j,\qquad t^{l_j}\mid z_j,\qquad
                          z_j\in G(t)^{b_j}\mathbb Q_2[t]^d .
$$
For the intersection at zero, $G^{b_j}$ is invertible modulo $t^{l_j}$ by its constant matrix. For degrees, multiplication by $G^{b_j}$ increases the degree of every nonzero polynomial vector by exactly $b_jL$. Its image has codimension $db_jL$ on the whole polynomial module by division with invertible leading matrix. These image subspaces are nested in the exponent $b_j$.

For each $W\subseteq E$ take vectors of slot polynomials with coefficient columns in $W$ for every internal coordinate. The degree ceilings leave dimension $-dH_W(-c)$. Indeed at degree $j'$ one kills the coordinate rows whose ceiling is at most $j'$, and summing the remaining dimensions is the greedy minimum sum of the ceilings on a restriction basis, times $d$.

The conditions at zero cost at most $dH_W(l)$ more dimensions. Choose a restriction basis greedily in decreasing $l_j$. Each omitted row is a combination of earlier chosen rows with at least its required order, so the conditions on the basis suffice. The very same argument in decreasing $k_j$ works for the nested image conditions on powers of $G$, since the row coefficients are ordinary scalars and the image codimensions are $dk_j$. Their cost is at most $dH_W(k)$. Consequently (6) is at least $d D(W)$ for every $W$. Comparison with (5) proves (2).

## 3. Removing the homogeneity restriction

Here are details of the [linked-word argument](LINKED.md) for the shorter intervals. Write $P=\sum_{g\in E_0}P_g$ with a fixed finite nonempty set of bidegrees $E_0$. For a finite nonempty box $D\subset\mathbb Z^2$, form
$$
            C_D=(P_{\sigma-\delta})_{\delta\in D,\ \sigma\in D+E_0}.
$$
Use zero for missing degrees. This matrix is homogeneous. On evaluating all entries at $U_{n,L},V_{n,L}$, write $r_{n,L}$ for image length normalized by $Nn$. We claim for each fixed box
$$
                r_{n,L}(C_D)\le |D+E_0|\,r_{n,L}(P)+o(1).          \tag{7}
$$
Use the same common scalar clearing on the two sides. All omitted errors below have normalized rank tending to zero.

Let $T$ multiply by $t$ on the interval with truncation, and let $\partial$ be ordinary differentiation. Fixed rational functions of $T$ with primitive integral polynomial denominators are defined up to zero rank error. Indeed each such denominator has a unit minor of size $n-O(1)$ by restricting multiplication away from the top endpoint and reducing modulo two. These functions commute with the two transfer letters up to zero rank error by comparing full polynomial multiplication to interval extraction. For a polynomial of bounded degree only bounded strips at the endpoints can interfere. Inversion preserves this commutation in the rank quotient.

For a word $Z$ of nonnegative bidegree $(p,q)$ and weight $h=F^{p+q}t^{-q}$,
$$
                     [\partial,Z]=L(h'/h)(T)Z                     \tag{8}
$$
in that quotient. Differentiate multiplication by $F^L$, clear the denominator $F$, and extract the corresponding interval. Differentiating an interval shift $t^{L\eta}$ contributes $L\eta/t$, and all endpoint errors have bounded rank. This gives (8) for a letter, hence for words by the product rule. Also $[\partial,T]=1$ in the quotient since the discrepancy is on the last position. Thus differentiation of rational symbols in this argument obeys the usual quotient rule. The two letters are triangular with unit diagonal, so all words have exact inverses.

Choose positive pivot words $Z_\tau$ of degrees $h_0+\tau$ for $\tau\in D\cup(D+E_0)$ with a sufficiently large common translation $h_0$. Then
$$
   R=(Z_\delta P_{\sigma-\delta} Z_\sigma^{-1})_{\delta,\sigma}
$$
commutes with simultaneous $\partial$ by (8). For $v\in\ker P$ the list $(Z_\sigma v)_\sigma$ is in $\ker R$. Hence applying derivatives of orders $0,\ldots,s-1$, where $s=|D+E_0|$, sends $s$ copies of that kernel into $\ker R$ up to zero rank error. This follows by applying $R$ to those lists and using the commutator bound.

The intervening matrix $(\partial^j Z_\sigma)_{\sigma,\,0\le j<s}$ has full limiting rank $s$ per input coordinate. In fact by (8) and the product rule it factors, up to zero rank error, into the diagonal $Z_\sigma$, the symbol matrix
$$
          \left(\frac{(h_\sigma^L)^{(j)}}{h_\sigma^L}\right)_{\sigma,j},
$$
and an upper unitriangular derivative matrix with entries $\binom jk\partial^{j-k}$ in row $k$, column $j$ for $k\le j$. The $h_\sigma$ are the weights of the pivot words. The displayed symbol determinant is a nonzero polynomial in $L$ over $\mathbb Q(t)$ because its leading coefficient is a Vandermonde determinant on the pairwise distinct functions $h_\sigma'/h_\sigma$. Distinct bidegrees give distinct functions by the two poles at $0,-1$. Clearing a fixed primitive denominator leaves a numerator of bounded $t$-degree with one coefficient a nonzero integer polynomial in $L$. Its content valuation is $O(\log(L+2))=o(N)$ for all large $L$, by bounding the absolute value of that coefficient. Thus the determinant has full limiting image rank by the same endpoint minor argument after removing the content. The adjugate identity proves the assertion on the whole matrix. Rank-nullity now gives (7).

For every invertible pair $A,B$ and $h=\operatorname{rank}P(A,B)$,
$$
                         \operatorname{rank} C_D(A,B)\ge |D|h .
$$
Choose $h$ rows and columns giving a nonzero minor of $P(A,B)$. The corresponding minor of $\sum_g z^g P_g(A,B)$ in two commuting Laurent variables is nonzero by evaluation at $(1,1)$. Its chosen rows are therefore independent over the rational function field. Their translates by $z^\delta$, $\delta\in D$, are independent over the constant field, as seen by collecting the coefficient of each row. They appear as rows in $C_D(A,B)$ when written in the coefficient basis of the Laurent polynomials.

Apply (2) to $C_D$ and then (7). Letting boxes grow gives the lower bound of (1). The upper bound holds at every size, since normalized length of an integral matrix modulo $2^N$ is at most its ordinary characteristic-zero rank with the same dimension normalization. This proves (1). $\square$

In particular a nonzero polynomial in two noncommuting variables has positive rank on some substitution, by applying the two left shifts on the space of words through its degree to the empty word. Its rank in (1) must then be one by the [one-axis division theorem](DIVISION-CHARTS.md#4-every-nonzero-graded-sum-is-a-unit) at $n=L$. For this use the $1+z$ letters of one chart with $\alpha=\beta=0$, which act on each residue class modulo $L^2$ as the two operators at $n=L$. All matrix ranks of (1) are integers by that same theorem.

## 4. Oblique binomials in the actual cube

Let $f=t^a+t^b$ be any binomial from the raw transfer list, ignoring binary signs by choosing its positive lift. Here $t=(x,y,z)$ and $a,b\in\{0,1\}^3$ are distinct. The two supported transfers $T_{f,a},T_{f,b}$ preserve every lattice line parallel to $\nu=b-a$. On a line containing $n$ cube positions they act as $U_{n,L},V_{n,L}$ in order of increasing $\nu$, by the binomial expansion. The positions are consecutive since the cube is convex. The number of lines meeting the cube is at most $3L^2$, by counting initial positions where subtraction of $\nu$ exits a face. Hence lines shorter than $\epsilon L$ carry at most $3\epsilon$ of the volume.

Use first the polynomial dyadic sizes $L=2^{\lceil\log_2 N^2\rceil}$. Formula (1) applies uniformly on the remaining lines by its assertion for arbitrary sequences. Summing and then letting $\epsilon$ tend to zero proves (1) for the two supported transfers on the whole cube. The same conclusion holds at the original size $L=2^N$ by [size independence](LINKED.md#6-uniform-comparison-of-dyadic-sizes). At that size all lifts with equal binary reduction give identical letters modulo $2^N$ by the parity congruence. For the new positive lifts at polynomial sizes the size comparison has exactly the same proof, using those lifts throughout. Thus the original signs require no extra assumption.

For example the supported pairs of $x+y$ and of $-y-xz$ have the universal ranks of (1), although both polynomials couple several coordinates. The additional node indices outside their supports are excluded in this assertion.

## 5. Oblique face tests for arbitrary linked formulas

Choose an integer vector $p\in\mathbb Z^3$. Consider a polynomial matrix presentation using any raw letters $T_{f,\eta}$ subject to the following condition on the letters that occur,
$$
                     p\cdot\eta\le \min_{a\in\operatorname{supp} f}p\cdot a .
                                                                    \tag{9}
$$
Assume that all nonzero differences $a-\eta$ achieving equality, over the whole presentation, lie on one common line. This last condition holds for a generic $p$ orthogonal to a prescribed direction, since only finitely many exponent differences occur. In particular all the letters of any other factors can first be erased by [the factor specialization](NORM-CENTER.md#6-a-rank-decreasing-specialization-and-an-obstruction-for-inverse-formulas) if desired.

Order the cube by increasing $p\cdot i$. Every remaining letter is block triangular. Its diagonal blocks come from just the minimizing face of $f$ when equality holds, and vanish under strict inequality. For a fixed coordinate exponent $\eta$, all relevant exponents lie in $\{0,1\}^3$. Three distinct vertices of this cube cannot be collinear. Thus the diagonal block is zero, identity, or one of the two supported transfers for a binomial, with the same line direction throughout. This description uses positive binary lifts, which are exact at size $2^N$. If applying (1) to diagonal blocks there, one uses the **aggregate** diagonal rank on all lines, already calculated at that size in Section 4. Multiple binomials of the same direction give identical diagonal letters after choosing an orientation. The same argument works when no nonzero difference occurs, giving just constant blocks.

It follows from triangularity that
$$
                r(P)\ \ge\
                 \sup_{d,A,B}\frac{\operatorname{rank}P_{\rm face}(A,B)}d
                                                                    \tag{10}
$$
for every polynomial matrix presentation satisfying (9), with the indicated substitutions of $0,1,A,B$ for the letters. An extra nonzero rational rescaling of each letter by any character of the free weight group is allowed before this test. Such a change preserves the original matrix rank since in the [weight convolution](LINKED.md#2-the-independence-estimate-needed-for-linked-words) it is implemented by scalar row and column rescalings and the two normalized block bounds converge to the same rank.

In particular let $P Q^{-1}R$ be a scalar expression in rational polynomial matrices. Suppose one of the face tests has **a single** pair of finite rational matrix substitutions on which the square denominator $Q$ becomes invertible. Then $Q$ has full rank, and
$$
                        r(PQ^{-1}R-cI)=1
                        \qquad(c\in\mathbb Q_2\setminus\mathbb Q).
$$
Indeed (10) gives full rank for $Q$. The specialized denominator is invertible in the one-axis division ring by (1). There the scalar Schur complement is nonzero because the [rational division expressions cannot equal an irrational arithmetic scalar](DIVISION-CHARTS.md#4-every-nonzero-graded-sum-is-a-unit). It is therefore invertible. Apply (10) to the bordered matrix with rows $(Q,R)$ and $(P,cI)$ and subtract the denominator rank. This tests more than the axis faces. For instance take $p=(1,1,3)$ on the supported pair of $x+y$ alone. The commutator of the two supported letters is a full-rank denominator by this test, whereas a restriction to either coordinate face in $x,y$ discards at least one of the letters.

The obstruction still leaves arbitrary linked kernels with singular or incompatible face reductions. In particular the universal property for one supported pair does not determine the joint ranks of two pairs pointing in different directions.
