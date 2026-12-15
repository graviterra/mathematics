# Exact rational degree of the central-binomial valuation on a full grid

Research derivation • 14 December 2026

[Note 78](78-valuation-sum.md) realizes the normalized valuation of an integer with a short rational function, independently at all large primes of a composite. What would it cost to sum this expression by giving a rational formula for its running total? There is a sharp distinction between the degree of the summand and the degree required at arbitrary endpoints.

**Theorem.** Let $p$ be an odd prime, $1\le h<p$, $P=p^h$. On the integers $0\le y<P$ put
$$
                         V(y)=\nu_p\binom{2y}y.
$$
Among rational functions $A/B$ over $\mathbb Q$ defined and integral at $p$ on these integers and satisfying
$$
                  A(y)/B(y)\equiv V(y)\pmod p ,
$$
the least possible $\max(\deg A,\deg B)$ is **exactly $(P-1)/2$**. The coefficients may depend arbitrarily on $p,h$. They can have unbounded height. The result permits simultaneous vanishing of both numerator and denominator modulo $p$ at individual arguments, with cancellation performed before reduction.

The lower bound already holds for the uniform endpoint problem rather than just for polynomial antiderivatives of a prescribed summand. It does not apply to an algorithm required to return only the dyadic values $y=2^{k-1}$. Large degree can also be represented by a short arithmetic circuit.

## 1. How the valuation propagates down the digits

Write
$$
 \beta_j(y)=[2(y\bmod p^j)\ge p^j],\qquad
 V_j(y)=\sum_{k=1}^j\beta_k(y),\qquad \beta_0=V_0=0 .
$$
By the [carry calculation](01-signatures.md) applied to $2y$, $V=V_h$ on the grid. Use a tree of residue classes $y=r\bmod p^j$, with $0\le r<p^j$ and child representatives $r+i p^j$ for $0\le i<p$. Assign to a node the field element
$$
          C_j(r)=V_j(r)+(h-j)\beta_j(r)\bmod p .
$$
At the leaves these are exactly the desired residues. Put $m=(p-1)/2$. The child values are
$$
             V_j(r)+(h-j)\beta_{j+1}(r+i p^j).
$$
For $i<m$ the last bit is zero and for $i>m$ it is one. At $i=m$ it equals $\beta_j(r)$. The two child labels are distinct since $1\le h-j<p$. Exactly $m+1$ children have the parent label, and exactly $m$ have the other label. Thus the parent label is the majority of its children at every internal node.

## 2. A degree inequality that allows cancellation

Start with integer polynomials $A,B$ after clearing denominators. At a node substitute $X=r+p^j Z$ in the original pair and divide both by their maximum common power of $p$ in the coefficients. Reduce modulo $p$, obtaining a pair $(U,W)$ with at least one polynomial nonzero. Let $d$ denote the maximum of the two reduced degrees at this node, using degree $-\infty$ for a zero polynomial. Divide the pair by its monic polynomial gcd $G$ to get a coprime pair $(U_0,W_0)$ of maximum degree $s=d-\deg G$. Its ratio is interpreted projectively, so a zero denominator and nonzero numerator give infinity.

Let $\ell_i$ be the multiplicity of the root $i$ of $G$ and $d_i$ the reduced degree at child $i$. Then
$$
          d_i\le\ell_i,\qquad d\ge s+\sum_i\ell_i .
$$
For the first inequality, expand the normalized integral pair at $Z=i+pY$. Every coefficient at power $t$ is divisible by $p^t$. At power $\ell_i$ at least one coefficient is divisible by precisely $p^{\ell_i}$ since the coprime pair cannot vanish together at $i$. The power removed at the child is therefore at most $p^{\ell_i}$. This proves the bound. If $d_i=\ell_i$, the leading pair at the child is proportional to $(U_0(i),W_0(i))$. This follows from the same expansion, since the coefficient of $(Z-i)^{\ell_i}$ after reduction is that pair times a nonzero scalar.

In particular, when $d_i=\ell_i$ and the child's coprime ratio is constant, its value must equal the parent coprime ratio at $i$. This equality condition handles a complication with counting just the roots of $A-cB$. Large common factors modulo $p$ can hide values of the rational function.

## 3. Induction proving the exact lower bound

Write $D_j=(p^{h-j}-1)/2$, so $D_h=0$ and $D_j=pD_{j+1}+m$. We show that at every node the reduced degree is at least $D_j$ and, in case of equality, its coprime ratio is the constant $C_j(r)$.

At a leaf with reduced degree zero, evaluating the normalized pair at $Z=0$ gives a nonzero pair. Its denominator is nonzero modulo $p$ by integrality, so the stated equality condition holds.

Suppose the claim is true at the children. Consider a node with $d\le D_j$. Then all $\ell_i\ge d_i\ge D_{j+1}$. Mark the $k$ indices with $\ell_i>D_{j+1}$. By the inequalities of section 2,
$$
             s+k\le d-pD_{j+1}\le m.
$$
At each unmarked index, $d_i=\ell_i=D_{j+1}$, so the parent coprime ratio at $i$ must equal the child's label. This includes at least $m+1-k>s$ occurrences of $C_j(r)$. The polynomial $U_0-C_j(r)W_0$ vanishes at all of them and must be identically zero. The coprime ratio is therefore constant. All $m$ minority children must be marked, forcing $k\ge m$ and $d\ge pD_{j+1}+m=D_j$. This proves both parts of the induction. The reduced degree at the root is bounded above by the ordinary degree of the rational formula, giving the theorem's lower bound.

## 4. Matching upper bound, including arbitrary tables

Let $D=(P-1)/2$. In fact any table of integral labels $v_0,\ldots,v_{2D}$ has a rational representative modulo $p$ of degree at most $D$ on this finite grid. Permit the lifted integer targets
$$
                         y_x(t)=v_x+p t x^D.
$$
Solve the $2D+1$ homogeneous equations $A(x)-y_x(t) B(x)=0$ on the $2D+2$ coefficients of a degree-at-most-$D$ pair. For each grid point $u$ append $B(u)=0$ as a final equation. The resulting determinant is a polynomial in $t$ of degree at most $D$. Its coefficient of degree $D$ is nonzero. To see this, the last row uses one denominator column, so the highest-degree coefficient uses the $-p x^D$ term in every remaining denominator column. The corresponding system forces $A(X)=p X^D B(X)$ by equality at $2D+1$ points. Then $B$ must be constant and $B(u)=0$ forces the zero pair.

Choose a nonnegative integer $t$ avoiding the roots of all these determinants. One of $0,\ldots,PD$ works. The original homogeneous system has a nonzero solution, and every such solution has nonvanishing denominator at all grid points. Its rational values equal the lifted targets and reduce to the required labels. This proves the upper bound. The explicit system has size proportional to $P$, exponential in its bit length.

## 5. Consequences for telescoping

Take a residual prime $p^e\parallel M$ of [note 78](78-valuation-sum.md). Suppose $2(P-1)\le2^b$, $h<p$, and a rational $G(Y)$ integral at the grid points satisfies
$$
 G(y)-G(y-1)\equiv L_M(2y-1)-L_M(2y)\pmod p
                   \quad (1\le y<P).
$$
Then $e(G(y)-G(0))$ represents $V(y)$ on the full grid. Subtracting a constant and multiplying by $e$ cannot increase rational degree, so $G$ has degree at least $(P-1)/2$. Even $h=1$ rules out a uniform polynomial-degree telescoper for balanced growing semiprimes.

The result gives an exact cost in degree, not in time. A method for powers of two only, a high-degree formula with a short evaluation circuit, or a calculation over different variables could avoid the obstruction. The discrete step size and the requirement to be correct at every intermediate $y$ both matter.

## 6. Reproducible checks

The [interpolation table](endpoint-degree.csv) gives exact rational representatives on 19 grids through $P=125$. At each grid point the integer binomial valuation was compared to the carry count, then to the rational value after cancellation. All 655 positions agreed. In 485 cases the primitive pair had denominator divisible by $p$ at that position. All 730 nodes of the residue trees were checked for the degree inequalities, including the forced majority ratio at 54 internal nodes attaining the lower bound.

An initial interpolation implementation assumed that an integer denominator polynomial made all the ordinary numerator coefficients integers. The check at $p=5,h=2$ caught a nonintegral Newton coefficient. Multiplying the pair by $D!$ before conversion and removing joint content afterward fixes that issue. The [replay guide](REPLAY.md) describes the final computation. These finite checks support the proof and do not establish any time lower bound.
