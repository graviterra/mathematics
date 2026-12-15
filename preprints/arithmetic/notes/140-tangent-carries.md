# An explicit bound from differentiating the factorization

Research derivation • 14 December 2026

In [note 137](137-two-free-carries.md) two growing carries were allowed by an argument using invertible functions on an algebraic variety, with an unspecified height exponent. Here there is an **explicit exponent and an elementary way to eliminate the three variables**. The key is that the derivative of a constant integer product forces divisibility by its coprime factors. The derivative only has to be taken at one point.

## 1. Statement

Choose integers $t\ge0$, $\ell\ge208+33t$. Put
$$
  T=2^t,\quad L=2^\ell,\quad U=L^2,\quad P=L^3,\quad
  H=UT,\quad i=4\ell,\quad V=2^i=L^4 .
$$
Let $M=pq$ for distinct odd primes $p<q$ with
$$
          |p-P|,\ |q-P|\le H,\qquad |M-P^2|\le H^2.                 \tag{1}
$$
There is a deterministic polynomial-time algorithm from $M,\ell,t$ that splits $M$ or proves that the parities of $\lfloor V/p\rfloor$ and $\lfloor V/q\rfloor$ are different, under (1). In particular it decides
$$
           M\mid C_i^2,\qquad M^2\mid C_iC_j\quad
                    \text{when }2^j<(P-H)^2                         \tag{2}
$$
at legal indices. If the parities differ, one factor does not occur at $i$ and the other index supplies at most one copy. For a split the [digit formula](01-signatures.md) decides every index. One can take the largest allowed $t$ given $\ell$. The exponent for the displacement $H$ is then $67/198$ in the scale of $M$, compared with $1/3$ at $T=1$. Indeed $M\asymp L^6$ and $H\asymp L^{2+1/33}$. The large fixed constant in this comparison is important at finite bit lengths.

This is a promise theorem. It does not presume that the individual bounds in (1) are testable from the modulus. Its proof requires no prior choice of a successful reduced basis vector, no heuristic independence of auxiliary polynomials and no algebraic sampling.

## 2. Keep a space of short relations

By sections 2 and 3 of note 137, equal parities force
$$
 p=P-mU+r,\qquad q=P+mU+s,\qquad
                0\le m\le2T,\quad |r|,|s|\le4LT^2 .
$$
If $m=0$ the half-gap is at most $4LT^2$. The half-sum exceeds $\sqrt M$ by at most $16L^2 T^4/\sqrt M<1$ since $\sqrt M>P/2$ and $L\ge2^{208}T^{33}$. Test the ceiling by a square check. Assume $m>0$ from here on.

As before use $M=P^2+P S_0+U t_0+w$ with $0\le w<U$, $0\le t_0<L$. Define
$$
 x=m^2,\qquad y=(rs-w)/U,\qquad z=(m(r-s)+y-t_0)/L.
$$
These are integers with $|x|\le4T^2$, $|y|\le17T^4$, $|z|\le34T^3$. Write $v$ as a column and $c$ as a row.
$$
 \begin{aligned}
 v^\top={}&(x^3-4xy-z^2,\ x^2,\ x,\ 1,\ yz-x^2z,\ xz,\ xz^2-y^2,\ z,\ y),\\
 c={}&(L^2,\ 2S_0L,\ S_0^2-4w,\ -t_0^2,\ 2L,\ -2S_0,\ 1,\ -2t_0L,\ 2t_0),\\
 f=cv={}&x((S_0+Lx-z)^2-4w-4Uy)-(t_0+Lz-y)^2.
 \end{aligned}                                                     \tag{3}
$$
The true point satisfies $f=0$. Give the nine coordinates weights $w_i=(6,4,2,0,7,5,8,3,4)_i$, of sum 39. The input weights of $x,y,z$ are $2,4,3$ respectively. Write $J$ for the nine by three Jacobian of $v$.

The integer kernel of $c$ has a basis $e_j-c_j e_7$ for $j\ne7$, since $c_7=1$. Scale each coordinate by $T^{8-w_i}$ and reduce this basis by [LLL with parameter 3/4](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1982f/art.pdf). Keep all reduced vectors of norm at most $2^{20}T^8$, undo the scaling and take their rational span $W$. The true $v$ belongs to $W$. To check constants, each entry has magnitude at most $4913T^{w_i}$ by the displayed bounds on $x,y,z$. The scaled norm is below $2^{14}T^8$. In rank eight, the last nonzero coefficient argument of [note 136, section 2](136-small-coordinates.md) places all basis vectors needed to span it within $2^4$ times this norm. Each retained column before scaling has magnitude at most $2^{20} T^{w_i}$ in row $i$.

Form all equations $b^\top v=0$ for a basis $b$ of $W^\perp$. We show that their Jacobian has rank three at the true point. Equivalently,
$$
                          J\delta\in W\ \Longrightarrow\ \delta=0. \tag{4}
$$

## 3. A short integer tangent if rank fails

Let $R$ be the matrix of retained columns. Since $W\subseteq\ker c$, the $y$ column $J_y$ is outside $W$. In fact at the true point
$$
     f_y=-4Ux+2(t_0+Lz-y)=-2m(q-p)\ne0 .
$$
Suppose (4) fails. Set $K=2^{200}$. There are two cases.

**If $J_y,J_z$ are independent modulo $W$**, then $J_x$ is in their span modulo $W$. Choose a square nonsingular row minor of $[R,J_y,J_z]$ of full column order. Express $J_x$ in these columns and clear this determinant. The result is a nonzero integral direction $\delta$ with
$$
             0<|\delta_x|\le K T^{32},\qquad |\delta_z|\le K T^{33}.       \tag{5}
$$
Indeed the first bound concerns the determinant using $J_y,J_z$, and the second the determinant replacing $J_z$ by $J_x$. Each entry of $J_j$ is bounded by $2^{20}T^{w_i-d_j}$ for input weight $d_j$, using (3) and the size bounds. Entries of negative weight vanish. The chosen rows have total weight at most 39. The exponents are at most $39-4-3=32$ and $39-4-2=33$. Any determinant constant is at most $9!(2^{20})^9<K$. The expression agrees on the remaining rows by the assumed dependence.

**If $J_y,J_z$ are dependent modulo $W$**, express $J_z$ in $[R,J_y]$ and clear a full column minor. We now have
$$
                    \delta_x=0,\qquad 0<|\delta_z|\le K T^{35},             \tag{6}
$$
since $39-4=35$. We will not need a bound on $\delta_y$.

## 4. Why neither direction can exist

Near the true point take $m=\sqrt x>0$ as a differentiable function and use
$$
       S=2P+S_0+Lx-z,\qquad D=2mU-(t_0+Lz-y)/m .
$$
These specialize to $p+q$ and $q-p$. An identity of functions is
$$
                        f=x(S^2-D^2-4M).
$$
For the direction of section 3, $df=cJ\delta=0$. At the true point $x\ne0$ and the parenthesis vanishes, hence $S\,dS=D\,dD$. Here
$$
        dS=L\delta_x-\delta_z,\qquad
        2m^2dD=(2mU+r-s)\delta_x-2m(L\delta_z-\delta_y).
$$
The latter expression is integral because $t_0+Lz-y=m(r-s)$ at this point. Since the original odd factors are coprime, $\gcd(S,D)=2$. Consequently
$$
                               D/2\mid 2m^2dS.                     \tag{7}
$$
This is a divisibility statement about the derivative of the equations at a point. It does not assume a curve of nearby integer factorizations.

By (2) of note 137, $D\ge2mL^2-8LT^2\ge mL^2$. Under (5), $|dS|\le 2KLT^{32}$. Then $2m^2|dS|<D/2$ since $8mKT^{32}<L$. Under (6), $|dS|\le KT^{35}$, and again $2m^2|dS|<D/2$ since $4mKT^{35}<L^2$. Both strict bounds follow from $m\le2T$ and $L\ge2^{208}T^{33}$.

Equation (7) forces $dS=0$. Under (6) this contradicts $\delta_z\ne0$. Under (5) it gives $\delta_z=L\delta_x$ with $|\delta_z|<L$ and nonzero integer $\delta_x$, also impossible. This proves (4). In particular the retained space has dimension at most six whenever such a true point exists.

## 5. Explicit elimination even in the presence of other components

Try all triples $g_1,g_2,g_3$ among the equations from $W^\perp$. One triple has nonsingular Jacobian at the true point. Each equation has degree at most three. Here is a direct way to list candidates even if the triple has additional nonisolated zeros elsewhere.

Write $X_1,X_2,X_3$ for the variables and deform each equation to $g_j+\lambda X_j^4=0$ over the field $\mathbb Q(\lambda)$. For the 64 monomials with each exponent below four, form a multiplication table for each $X_i$ by replacing occurrences of $X_j^4$ with $-g_j/\lambda$ in a fixed order. Each replacement decreases total degree. We only need the resulting evaluations at common zeros, so uniqueness of the reductions is unnecessary. At any common zero the vector of monomial values, including one, is a nonzero eigenvector for each table with eigenvalue the corresponding coordinate, using rows for the reduced expressions.

At a nonsingular original zero, there is a solution in formal power series in $\lambda$ starting with that zero. At each new order the coefficient to solve for is multiplied by the same invertible original Jacobian, with all other terms already determined. Thus the characteristic polynomial of each table vanishes on the corresponding series in the Laurent series field. Take the coefficient of the lowest occurring power of $\lambda$ in that characteristic polynomial. This gives a nonzero univariate polynomial of degree at most 64 annihilating the original coordinate. The characteristic polynomial cannot be identically zero because it is monic in the eigenvalue variable.

Find the integer roots by polynomial factorization over the rationals. Try their Cartesian products and test the implied sum $S$ by the square discriminant and multiplication. All sizes, degrees and numbers of equations are bounded by constants apart from the coefficient bit lengths, which are polynomial in the public bit length. This finishes the deterministic algorithm and the negative implication in (2).

## 6. Experiments and distinction between the tests

The [threshold table](carry-threshold.csv) has five constructed products at $\ell=208+33t$ with $t=1,3,6,9,12$. All met (1) and all split. The largest was 3,624 bits. All five already had the target in the first reduced row. They test the arithmetic of the construction, without exercising the need to combine relations. The generator uses probable primes. The coprimality used in the tangent calculation is directly checkable for every saved pair.

The [stress table](carry-jacobian.csv) has 112 separate constructed products, all outside the explicit guarantee. The generator supplies the factors for checks, while the numerical recovery uses just $M,\ell,t$. Trying all individual reduced rows split 86. Solving the polynomial equations for successive prefixes of the reduced basis through dimension six also split 86, with five additional inputs and five misses relative to the individual row test. Their union split 91. All 86 rows whose target prefix had Jacobian rank three in this table were recovered by the prefix procedure.

On the remaining 21 cases, translating a [six-dimensional span](carry-six.csv) by bounded combinations of the remaining rows gave no additional split. A [five-dimensional span](carry-slices.csv) with the last three coefficients in $\{0,1,-1\}$ recovered six additional cases. The union therefore split **97 of 112**, leaving 15 misses. These experiments use a Gröbner basis shortcut on zero-dimensional systems. They do not implement the formal perturbation in section 5. The samples are deliberately constructed and separate from the [blind products](138-blind-trials.md).

The method does not give arbitrary prime pairs small coordinates in (3). The cost statistic of [note 139](139-gap-cost.md) measures a broader feature than the hypotheses of this proof. No conclusion about the original decision follows from a failed test outside the indicated range.
