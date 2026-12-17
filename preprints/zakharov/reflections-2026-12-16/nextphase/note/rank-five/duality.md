## Interpolation duality and interior separation for unit configurations

**Lemma.** Let $U$ be a rational unit configuration of affine dimension $r\ge1$. For $j\ge0$, let $P_j$ denote the evaluations on $U$ of polynomials of total degree at most $j$. Suppose $h\ne0$ is a rational relation of degree $r-1$, meaning $h\in P_{r-1}^\perp$. Then

$$
   P_j^\perp=hP_{r-1-j}\qquad (0\le j<r)
$$

with coordinatewise multiplication. Under this same nonzero relation hypothesis, for $r\ge3$ every point in the relative interior of $\operatorname{conv} U$ can be separated from $U$ by a polynomial of degree at most $r-1$.

**Proof.** Work in rational affine coordinates on the span. The relation has full support by Wu and Peng, [arbitrary rank](https://doi.org/10.5281/zenodo.25068162), Lemma 3.1. Inclusion from right to left follows by multiplying polynomials. For the other direction clear the rational coordinate denominators and reduce modulo a sufficiently large prime $p$ preserving the evaluation ranks, all entries of $h$ nonzero and the configuration $p$-hollow. Such primes exist by Zakharov, [Proposition 1.5](https://arxiv.org/pdf/2002.09892#page=4). The zero-sum indicator contracted against $p-2$ copies of $h$ gives a polynomial $B(u,v)$ of degree at most $r$ equal to $\delta_{uv}/h(v)$ on $U^2$, as in Wu and Peng, Section 2. For $z\perp P_j$, the vector $Bz$ belongs to $P_{r-1-j}$ since the surviving monomials have degree at least $j+1$ in $v$. Thus $z\in hP_{r-1-j}$ modulo $p$, proving the dimension equality and the identity over the rationals. It persists over the reals by scalar extension.

For $r\ge3$, suppose an interior point is not separable and translate that point to the origin. Write $f(0)=\sum_{v\in U}\beta_v f(v)$ for every polynomial of degree at most $r-1$. For every linear $\ell$ vanishing at zero, $\beta\ell\perp P_{r-2}$. Applying the duality to all coordinate functions gives an affine map $v\mapsto Av+b$ with
$$
   t_v v=Av+b,\qquad t_v=\beta_v/h_v .
$$

First $b$ is cyclic for $A$. To prove this, take the invariant subspace $W$ spanned by $A^j b$ for $j\ge0$. If $W$ is proper, every point outside $W$ projects to a nonzero eigenvector of the induced operator on the quotient. Pick one eigenvalue $t$ that occurs and a linear functional there vanishing on every other eigenspace and nonzero on some projected vertex of eigenvalue $t$. Pull it back and multiply $h$ by it. This gives a nonzero relation at degree $r-2$ on
$$
   U_t=\{v\in U:t_v=t\}\subseteq\{v:(tI-A)v=b\}.
$$
By Wu and Peng, Lemma 3.1(1), a unit configuration of dimension $s$ interpolates all functions at degree $s$. This applies to the untranslated rational subset, and polynomial degree is unchanged by real affine coordinate changes. Thus $U_t$ has dimension at least $r-1$, so $tI-A$ has rank at most one. If its rank is one, vertices outside this affine solution space exist by full dimension. They lie on one line, since $(t-t_v)v=(tI-A)v-b$ belongs to the rank-one image, which contains $b$. Multiplying $h$ by a defining affine form of the solution space gives a nonzero relation of degree $r-2\ge1$ on the line, impossible. If the rank is zero then $A=tI$ and $b=0$. All $v$ are nonzero so $t_v=t$ for all $v$, contradicting $\sum\beta_v=1$ and $\sum h_v=0$.

Cyclicity implies $D(t_v)=\det(t_v I-A)\ne0$, since the image of a singular $t_v I-A$ would be a proper invariant subspace containing $b$. Consequently
$$
  v=\frac{\operatorname{adj}(t_v I-A)b}{D(t_v)} .
$$
The parameters are distinct. The $r$ numerator components span all univariate polynomials of degree at most $r-1$, since any linear dependence would put all vertices in a hyperplane. In increasing parameter order, the signs of $D$ at the vertices must change at least $r$ times. Otherwise a polynomial of degree at most $r-1$ with the same signs, formed using one root in each sign-change gap, would produce a linear functional strictly positive on $U$, contrary to $0$ interior. There are exactly $r$ changes because $D$ has degree $r$.

No constant-sign run has length three or more. An affine form strictly negative at a middle vertex of such a run and strictly positive at all others exists by extremality. Yet its numerator of degree at most $r$ would have $r+2$ sign changes. The first and last runs have length one, since otherwise changing just the first or last sign would give $r+1$ sign changes by the same argument. Thus $|U|\le2r$.

Finally the affine forms on the vertices realize all numerators of degree at most $r$ divided by $D$, because the constant form adds the degree-$r$ numerator $D$. Products of $r-1$ affine forms span all numerators up to degree $r(r-1)$ divided by $D^{r-1}$, by factoring each monomial into factors of degree at most $r$. Since $r(r-1)\ge2r-1$, univariate interpolation then gives every function on $U$ at degree $r-1$. This contradicts the dependence and proves the lemma.
