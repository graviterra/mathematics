# Arithmetic freeness before cutting up a transfer

**Graviterra · Gaussian flags · Written proof**

In the [transfer description](TRANSFERS.md), all input columns come from multiplication by powers $f^L$, possibly with a spatial translate, followed by reading the coefficients in boxes. The powers themselves obey a strong arithmetic independence law. It applies to *every* finite list of polynomials over the binary field, in any number of variables.

The distinction between entire columns and their separate pieces is important. The result below excludes any irrational coefficient obtained by a polynomial identity among entire multiplication operators, even with input multipliers in a small box of positive relative volume. It also gives a coefficient extension theorem for a translation-invariant version of the transfer problem. It leaves open tests that use the boundaries of the boxes.

## 1. A uniform content bound

Let $f_1,\ldots,f_s\in\mathbb Z_2[t_1,\ldots,t_d]$ have pairwise distinct, nonzero reductions modulo two. Put $L=2^n$ and let $v(F)$ denote the minimum $2$-adic valuation of the coefficients of a polynomial $F$, with $v(0)=+\infty$.

**Theorem.** There is an integer $C\ge0$, depending only on the reductions, such that for every $n>C$ and $c_i\in\mathbb Q_2$,
$$
  \min_i v_2(c_i)\ \le\ v\left(\sum_i c_i f_i^L\right)
                 \ \le\ \min_i v_2(c_i)+C.                           \tag{1}
$$
The same assertion holds with $c_i$ replaced by polynomials $u_i$ whose individual variable degrees are strictly less than $L/2^C$, using $v(u_i)$ in place of $v_2(c_i)$.

**Cyclotomic observation.** In a fixed algebraic closure of $\mathbb Q_2$ choose the roots of unity of odd order, and identify their reductions with $\overline{\mathbb F}_2^\times$. Write $[b]$ for the unique lift of $b$ in this group, with $[0]=0$. Existence and uniqueness follow from the simple roots of $x^{2^m-1}-1$ modulo two and lifting one digit at a time in the corresponding unramified ring.

The row vectors
$$
       \left([\bar f_1(a)],\ldots,[\bar f_s(a)]\right),
              \qquad a\in\overline{\mathbb F}_2^d
$$
have rank $s$ in characteristic zero. Indeed, if they did not, a nonzero common annihilator vector would exist over a cyclotomic field $\mathbb Q(\zeta_D)$ of some finite conductor $D$. To see this, take a maximal independent finite collection of rows and solve its linear equations in the number field of their entries.

Take a large prime $p$ and set $m=2^p-1$. Every prime factor $q$ of $m$ satisfies $q\ge p+1$ because the order of $2$ modulo $q$ is $p$. In particular $m$ is coprime to $D$, and $s$ is less than every prime divisor of $m$. Choose $a\in\mathbb F_{2^p}^d$ on which all the reductions are nonzero and pairwise distinct. This is possible because the nonzero product of all the reductions and their pairwise differences has bounded degree in each variable and cannot vanish on the whole grid.

Any $s$ distinct $m$th roots of unity are linearly independent over $\mathbb Q(\zeta_D)$. Here is the elementary argument. Write $m$ as a product of its prime powers. Over the conductor $D$ field, the fields for the various prime powers combine with dimensions multiplying, by the cyclotomic degree formula and coprimality. For one prime power $q^e$, monomials in a primitive root with exponents $i+jq^{e-1}$, $0\le i<q^{e-1}$, $0\le j<q$, have as their only relations the sums over each fixed $i$. Indeed omitting the last $j$ for each $i$ leaves the ordinary power basis. Fewer than $q$ distinct monomials are therefore independent, and the distinct entries occurring in that prime-power coordinate extend to a basis. Taking products of these bases proves the assertion for the original $m$. Applying it to the chosen row contradicts a nontrivial annihilator. This proves the row-rank claim.

Choose $s$ rows giving a nonsingular matrix $M$ and let $C=v_2(\det M)$, an integer since the entries lie in a common finite unramified extension. For each row $a$ and each $n$, evaluate the polynomials at the lifts of the unique coordinatewise $2^n$th roots of $a$ in the residue field. Then $f_i^L$ at this point is congruent to $[\bar f_i(a)]$ modulo $2^{n+1}$. In fact two integral lifts of the same residue become congruent modulo $2^{n+1}$ on raising to $2^n$, by repeated squaring. If the $c_i$ are integral and one is a unit, valuation above $C$ in (1) would give $Mc\equiv0\pmod {2^{C+1}}$. Multiplication by the adjugate contradicts that unit. Scaling gives (1).

For the polynomial version, again normalize the smallest content to zero. Modulo $2^{C+1}$ each $f_i^L$ is a polynomial in $t_j^{2^{n-C}}$, using the Frobenius identity modulo two followed by $C$ squarings. Thus every coefficient position of the small $u_i$ lands in its own residue class of exponents. Use (1) on a position having a unit entry. This proves the theorem. $\square$

## 2. A positive-width consequence for the actual transfer columns

Let $U_H$ denote the polynomials with each exponent in $[0,H)$, over $R_N=\mathbb Z/2^N$. Choose $n=N$, $H=L/2^C$. Then
$$
                (U_H)^s\longrightarrow R_N[t_1,\ldots,t_d],
                    \qquad (u_i)\longmapsto\sum_i f_i^L u_i            \tag{2}
$$
has kernel of binary length at most $CsH^d$. Indeed a kernel vector has every coefficient divisible by $2^{N-C}$ by (1) on integral lifts. Each of its $s$ image spaces consequently has positive limiting rank $2^{-Cd}$ after normalization by $NL^d$, and they are in direct sum in the limiting rank geometry. Translates are included by absorbing a monomial into $f_i$. Repeated reductions are first identified since their $L$th powers agree modulo $2^N$.

In particular a finite family of such thin columns alone, even with rational coefficient subspaces on their input copies, cannot define a graph of irrational slope on any portion of positive rank. They are simultaneous coordinate subspaces after discarding a zero-rank defect, and every rational relation on them is computed independently on each coordinate piece. A rational subspace in two coefficient coordinates meets an irrational line in at most half its dimension. Thus every such test $P$ has $2r(P\cap G_c)\le r(P)$ whenever $c\notin\mathbb Q$. The width constant can depend on the list. This statement does not allow whole additional nodes as distinguished coordinate subspaces which cut the thin columns into pieces.

## 3. A rational function field and the unrestricted multiplication test

Let $H$ be the multiplicative subgroup generated by any finite list of nonzero polynomials over $\mathbb F_2$ in the field $\mathbb F_2(t_1,\ldots,t_d)$. It is a free abelian group of finite rank by unique factorization. With coefficients in $\mathbb Q_2$, consider the group algebra $\mathbb Q_2[H]$ and its fraction field $K$, a purely transcendental extension of $\mathbb Q_2$.

Realize each polynomial symbol $[f]$ by multiplication by any integral lift to the $L$th power. Products are respected modulo $2^N$, because $L=2^N$. An element with rational-function symbols is interpreted after clearing a common monomial denominator. A fixed nonzero group-algebra element, after clearing scalar denominators as well, then acts by a polynomial of content bounded independently of $N$, by (1). In particular multiplication by that element is injective up to vanishing normalized rank on every polynomial box. This also follows directly from $v(FU)=v(F)+v(U)$ over $\mathbb Z_2$, proved by reducing primitive factors modulo two.

For a fixed matrix $A$ with entries in the group algebra, clear the denominators as above. Allow inputs in an entire box $U_{DL}$ per column, and take the *entire* polynomial as output in each row. Normalize by $N(DL)^d$. If the symbolic rank over $K$ is $r$, then
$$
       r\ \le\ \liminf_{N\to\infty}\operatorname{rk}_{D,N} A
         \ \le\ \limsup_{N\to\infty}\operatorname{rk}_{D,N} A
         \ \le\ r(1+E/D)^d,                                          \tag{3}
$$
where $E$ bounds the individual degrees of the cleared symbols. For the lower bound choose a nonzero $r$-minor and apply its adjugate. The kernel on these $r$ columns loses at most a constant number of digits per coordinate. For the upper bound project onto the $r$ rows of that same minor. Its determinant multiplies every other row into the span of those rows, by the vanishing of the larger minors. Hence the projection on the image has kernel of negligible rank, and its target occupies at most $r$ boxes of side $(D+E)L$. The zero-rank case is immediate. This proves (3).

Thus in the large-box limit all such matrix ranks are exactly the symbolic ones. With rational symbolic coefficients, transcendental arithmetic specialization is generic and algebraic arithmetic specialization is given by the normalized rational companion substitution, by ordinary scalar extension over a purely transcendental field. In particular the constant field recovered by polynomial or rational identities among the full symbols over $\mathbb Q$ is exactly $\mathbb Q$.

**Remaining issue.** At fixed box size the boundary allowance in (3) has positive mass. The transfer tests permit independent equations on distinct boxes and arbitrary projections to individual nodes. Even the three polynomials $1,t,1+t$ give three pairwise transverse whole columns in a space of two nodes, despite being independent on sufficiently thin columns. Thus one cannot sum the thin-column conclusion over a partition without controlling relations between the pieces. A nonrational scalar in the seven-reading diagram would have to use this bounded-domain interference.
