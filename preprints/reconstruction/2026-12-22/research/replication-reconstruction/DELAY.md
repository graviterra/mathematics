# Nine fixed flags with arbitrarily late first disagreement

**Graviterra** · Independent composition

[Overview](README.md) · [General filtration results](FILTRATIONS.md)

**Written theorem.** Over $\mathbb Q$, fix nine two-step filtrations on a three-dimensional space. They can be chosen so that, for every $j\ge1$, adding a tenth filtration leaves every total-level observation unchanged for the first $3j$ copies and changes one at copy $3j+1$. Even the tenth line is fixed. Only its jump varies. At the limiting jump the tenth filtration stays invisible forever, although none of the nine contains it.

## What is observed

For a nonzero vector $p\in V=\mathbb Q^3$ and weight $h>0$, let $L(p,h)$ have cut $V$ at levels $t\le0$, line $\mathbb Q p$ at $0<t\le h$, and zero above $h$. A replicated cut $L(p,h)^{[n]}(t)$ is the span of tensors with at least $\lceil t/h\rceil$ slots on that line, and arbitrary remaining slots. This is the total-weight tensor filtration. It keeps all placements of the specified slots.

Put
$$
 v(u)=(u,u^2,1+u^3),\qquad p_i=v(i)\ (2\le i\le10),\qquad q=v(1).
$$
Use the nine alternatives $L(p_i,1)$. Their observation is the subspace
$$
 S_n(t)=\sum_{i=2}^{10} L(p_i,1)^{[n]}(t).
$$
Add the candidate $G=L(q,a)$ with $0<a\le1$. All ten lines are distinct. A single rescaling of all levels in any one comparison clears the denominators for rational $a$.

## Reducing the first disagreement to a polynomial

Agreement through degree $N$ is equivalent to
$$
 q^{\otimes n}\in S_n(na)\quad(1\le n\le N).
$$
Necessity follows by taking the top cut of $G$. For sufficiency, take any generator with $r$ specified $q$ slots. Use the degree-$r$ containment, insert the remaining arbitrary vectors at baseline weight zero, then permute slots. This gives containment at level $ra$ and all lower levels. Cuts at nonpositive levels are automatic. This step is why testing the top tensor works for a **prefix** of degrees.

Let $M(n)$ be the largest common order of vanishing at the nine projective points $[p_i]$ of a homogeneous degree-$n$ polynomial $P(X,Y,Z)$ with $P(q)\ne0$. We claim
$$
 q^{\otimes n}\notin S_n(na)
 \quad\Longleftrightarrow\quad M(n)>n(1-a).
 \tag{1}
$$
Write $b=\lceil na\rceil$. A separating multilinear functional evaluated on the diagonal gives a polynomial nonzero at $q$. In the expansion at each $p_i$, all terms involving at most $n-b$ variable slots vanish because at least $b$ slots are $p_i$. Conversely, polarize a polynomial vanishing to order at least $n-b+1$ at each point. Its symmetric multilinear form vanishes whenever at least $b$ slots are $p_i$. Indeed the coefficients with fewer than $n-b+1$ variable slots vanish, and polarization in those variables recovers the mixed coefficients over $\mathbb Q$. Finally $n-b+1=\lfloor n(1-a)\rfloor+1$.

## The interpolation calculation

For every $n\ge1$,
$$
 \boxed{M(n)=\left\lfloor\frac{n-1}{3}\right\rfloor.}
 \tag{2}
$$

Set $D(u)=\prod_{i=2}^{10}(u-i)$. The pullback $R(u)=P(v(u))$ has degree at most $3n$. Its constant coefficient equals its coefficient of $u^{3n}$, since only $Z^n$ can contribute either. Vanishing to order $k$ at all nine points implies $D^k\mid R$.

If $n<3k$, this forces $R=0$. At $n=3k$ with $k>0$ it forces $R=cD^k$. Since $D(0)^k\ne1$, the coefficient equality again forces $R=0$. In either case $P(q)=0$.

It remains to attain order $k$ at degree $n=3k+1$. Let $W_k$ be the vector space of forms of this degree vanishing to order at least $k$ at the nine points. The two local coordinates at a plane point give at most $\binom{k+1}{2}$ conditions there. Hence
$$
 \dim W_k\ge \binom{3k+3}{2}-9\binom{k+1}{2}=3k+3.
$$
The pullbacks of $W_k$ lie in the three-dimensional space
$$
 D^k Q,\qquad \deg Q\le3,\qquad D(0)^k Q(0)=[u^3]Q.
$$
The restriction kernel for $k\ge1$ is exactly
$$
 (XYZ-X^3-Y^3) W_{k-1}.
$$
To see this, on $X=1$ the parametrization has $Y=u$ and $Z=u^2+1/u$. The equation $YZ-1-Y^3$ is primitive and linear in $Z$ over $\mathbb Q[Y]$, so vanishing under substitution implies divisibility. Homogenizing gives the displayed cubic, which has no factor $X$. Its $Z$ derivative is $XY\ne0$ at every marked point. Multiplication therefore raises each vanishing order by exactly one.

Now $W_0$ has dimension three and zero restriction kernel. Induction gives $\dim W_k\le 3k+3$ and thus equality, with surjectivity onto the displayed restriction space. In particular $Q(u)=u$ occurs, giving a form taking the nonzero value $D(1)^k$ at $q$. Multiplication by powers of $X$ supplies all larger degrees without losing that value. This proves (2).

## Exact first copy and the limiting case

Since $M(n)/n<1/3$ and $M(3j+1)/(3j+1)\to1/3$, equations (1) and (2) give
$$
 G^{[n]}(t)\subseteq S_n(t)\ \text{for every }n,t
 \quad\Longleftrightarrow\quad a\le\tfrac23.
$$
For $j\ge1$ take
$$
 a_j=\frac{2j-1}{3j-2}.
$$
For $n\le3j$ the largest possible ratio $M(n)/n$ is $(j-1)/(3j-2)=1-a_j$. This follows by grouping the degrees starting at $3k+1$, where the ratio is $k/(3k+1)$, strictly increasing in $k$. At $3j+1$ the ratio is strictly larger. Thus the first changed cut occurs in degree $3j+1$.

| Added jump | First changed degree |
|---|---:|
| $1$ | 4 |
| $3/4$ | 7 |
| $5/7$ | 10 |
| $7/10$ | 13 |
| $2/3$ | Never |

More generally, for $2/3<a\le1$ the first changed degree is
$$
 3\left\lfloor\frac{1-a}{3a-2}\right\rfloor+4.
$$
Indeed the first possible hit in each block is $3k+1$, where (1) becomes $(3a-2)k>1-a$.

The nine inputs have identical jump lists. For $j\ge2$ the added flag has a different jump list. This explains how the result coexists with a uniform finite bound **within** a prescribed jump list. It also rules out finite determination of this particular nine-flag observation among families with at most ten members of unrestricted type.

## Relation to interpolation

For a finite point set $Z$ the ordinary Waldschmidt constant uses the infimum of degree divided by multiplicity over forms vanishing at $Z$. Here one must also demand $P(q)\ne0$. That single condition is decisive. The cubic itself would attain ratio $k/n=1/3$ in degree three, but it vanishes at $q$. The symmetry and vanishing-order correspondence is related to [Emsalem–Iarrobino duality as presented by Harbourne, Schenck and Seceleanu, Section 2](https://arxiv.org/pdf/1008.2377#page=2). The argument above proves the required version directly.
