# A nine-point prism fills three coordinates in exactly p − 1 additions

**Written theorem and finite checks.** Let $p$ be an odd prime. For a set $A$ in an affine three-space over $\mathbb F_p$, write $mA$ for all sums of $m$ entries of $A$, with repetitions allowed. We can choose any origin, since changing it translates the sumset. Consider the nine points below in coordinates $(x,y,z;w)$ with $x+y+z=2$.

| First three coordinates | Height $w$ |
|---|---|
| $(2,0,0),(0,2,0),(0,0,2)$ | $0$ |
| $(0,1,1)$ | $\pm h_x$ |
| $(1,0,1)$ | $\pm h_y$ |
| $(1,1,0)$ | $\pm h_z$ |

The three heights $h_x,h_y,h_z$ may be arbitrary nonzero elements. This is the finite-field form of a prismatic nine. The common direction of its three pairs is vertical, the corners span a transverse plane, and each pair has the same sum as its corresponding two corners. For the structural statement on rational unit configurations see [Peng and Wu, Lemma 2.1](https://doi.org/10.5281/zenodo.25066650). The sumset argument below starts directly from the displayed coordinates.

**Theorem.** For every such $A$,

$$
(p-1)A=\{(x,y,z;w):x+y+z=-2\}.
$$

All smaller positive numbers of additions miss points in the corresponding total plane. Indeed, if $m<p-1$, prescribing both $x$ and $y$ to be $-1$ requires their nonnegative integer coordinate totals to add to at least $2p-2$, exceeding $2m$.

The proof detects a hypothetical missing point in three directions. Each test gives a linear equation in the target coordinates. Their determinant vanishes only when two heights agree up to sign. In that case two midpoint entries immediately complete the missing sum.

## A coefficient test for absence

Use the ring $R=\mathbb F_p[Y,W]/(Y^p,W^p)$ and the truncated exponential $\exp(V)=\sum_{j=0}^{p-1}V^j/j!$. Encode a signed point $(u,v)$ of weight $d$ by $d\exp(uY)\exp(vW)$. For a list take the sum of its encodings. Multiplication encodes addition of points with the product of their weights, by the binomial identity in each variable separately.

If a target $(u_0,v_0)$ is absent, multiply the product by $\exp(-u_0Y)\exp(-v_0W)$ to move that target to zero. When the lowest total degree is at least $2p-3$, the coefficient of $Y^{p-1}W^{p-1}$ must vanish. Indeed the signed count at zero is the weighted sum of

$$
(1-u^{p-1})(1-v^{p-1})
$$

over shifted sums. Its first three terms contribute zero because $p-1<2p-3$. The last term contributes $((p-1)!)^2$ times the stated coefficient, with a nonzero multiplier.

## The three coordinate tests

Assume $(x,y,z;\omega)$ with $x+y+z=-2$ is absent. Let $t$ be the representative of $x$ in $[0,p-1]$, and let $r=p-1-t$. Restrict the $p-1$ entries to $r$ choices at first coordinate zero and $t$ at first coordinate one. The first coordinate is now correct, and $z$ follows from $x,y$. It suffices to test the pair $(y,\omega)$.

Center the $y$ coordinates at 1 in the zero slice and at $1/2$ in the one slice. Write $a=h_x^2$, $b=h_y^2$, $c=h_z^2$. Define the signed encodings

$$
\begin{aligned}
C_h &= \tfrac12\big(\exp(hW)+\exp(-hW)\big),\\
S_h &= \tfrac1{2h}\big(\exp(hW)-\exp(-hW)\big),\\
D &= \exp(Y)+\exp(-Y)-2C_{h_x},\\
E &= \exp(Y/2)S_{h_z}-\exp(-Y/2)S_{h_y}.
\end{aligned}
$$

Here $D$ is supported on the centered zero slice, and $E$ on the centered one slice. They start with $Y^2-aW^2$ and $YW$, respectively. The target shift is

$$
T=\exp((r+t/2-y)Y)\exp(-\omega W).
$$

If $t$ is even, so is $r$. The top coefficient of $TD^r E^t$ is

$$
\binom r{r/2}(-a)^{r/2}\ne0,
$$

since $r<p$. This contradicts absence. Thus $t$ is odd. By cyclic permutation all three target coordinates have odd representatives. They must sum as integers to $p-2$, since $2p-2$ is even and $3p-2>3(p-1)$. This already excludes $p=3$.

### One degree below the top

Now $p\ge5$ and both $r,t$ are odd. In the last one-slice slot we may use either of the signed encodings

$$
L=\exp(Y/2)C_{h_z}-\exp(-Y/2)C_{h_y},
\qquad
N=\exp(Y/2)S_{h_z}.
$$

With $O(d)$ denoting terms of total degree at least $d$, the required expansions are

$$
\begin{aligned}
D &=Y^2-aW^2+O(4),\\
E &=YW+(c-b)W^3/6+O(4),\\
L &=Y+(c-b)W^2/2+O(3),\\
N &=W+YW/2+O(3).
\end{aligned}
$$

Both $D^r E^{t-1}L$ and $D^r E^{t-1}N$ start in degree at least $2p-3$. Put

$$
k=(r-1)/2,\qquad B=\binom rk(-a)^k\ne0.
$$

The product with $N$ is odd in $W$. To get the top coefficient after the shift, only the linear term $-\omega W$ in $T$ can contribute. Taking $k$ copies of $-aW^2$ in the leading part of $D^r$ gives coefficient $-\omega B$. Thus $\omega=0$.

For $TD^r E^{t-1}L$ the linear shift in $Y$ contributes

$$
(r+t/2-y)\binom r{k+1}(-a)^{k+1}.
$$

The remaining contributions come from replacing the leading term of one $E$ or of $L$ by its next degree. Together they give

$$
B(c-b)\left(\frac{t-1}{6}+\frac12\right).
$$

Since $\binom r{k+1}=\binom rk$, vanishing after division by $B$ gives

$$
-a(r+t/2-y)+(c-b)(t+2)/6=0.
$$

In $\mathbb F_p$ we have $t=x$ and $r+t/2=(y+z)/2$. Therefore

$$
3a(y-z)=(x+2)(b-c).
$$

### The determinant and the missing sum

The equation and its two cyclic versions say that the following matrix kills $(x+2,y+2,z+2)^\mathsf{T}$.

$$
\begin{pmatrix}
c-b & 3a & -3a\\
-3b & a-c & 3b\\
3c & -3c & b-a
\end{pmatrix}
$$

The vector is nonzero because its entries sum to 4. Direct expansion gives determinant $-8(a-b)(a-c)(b-c)$. Two squared heights must agree. Relabel so $h_y=\pm h_z$.

Let $X,Y_0,Z_0$ be the three positive odd integer representatives of $x,y,z$ with sum $p-2$. Use one entry at $(1,0,1)$ and another at $(1,1,0)$, with opposite heights. To obtain the integer totals $(X+p,Y_0,Z_0)$, add the three corners with multiplicities

$$
(X+p-2)/2,\qquad (Y_0-1)/2,\qquad (Z_0-1)/2.
$$

These are nonnegative integers totaling $p-3$. The $p-1$ entries now give precisely the supposedly missing target, a contradiction.

## Three rigidity consequences

Use the [projection and lifting arguments](README.md) and the rational structure of a three-dimensional unit configuration of size nine cited above. Work modulo a sufficiently large odd prime, so all required differences, ranks and heights survive. A nonconstant zero sum of length $p$ would contradict the unit condition.

* **Nine parallel chords in dimension four exhaust the configuration.** Their nine projected labels form a unit set, hence a prism. Any further vertex must be on a different line by the line cap. Represent the negative of its projection by $p-1$ entries from the prism. Choosing endpoints of those chords independently gives $p-1$ nonzero switches in one dimension, enough to offset any residual sum. This would give a nonconstant zero sum. Thus there are exactly 18 vertices in this case.
* **Nine full parallel planes in dimension five force all remaining parallel planes to hold at most one vertex each.** The projected labels again form a unit prism. If another plane has two vertices, use one projected entry from that plane and $p-1$ from the prism, with projected sum zero. The planar sum theorem lifts the choice using the final two-point option.
* **Four translated copies of one prismatic nine in distinct parallel three-flats in dimension five exhaust the configuration.** For any projected zero sum of length $p$ from the four labels, the lifts can cancel the remaining three coordinates, since even $p-1$ translates of the fixed prism fill them. The projected labels are therefore unit. They form a planar quadruple with no three collinear. If there were a further vertex, it would lie on a different three-flat by the nine-point cap. Represent the negative of its projection by $p-1$ entries of the quadruple, using the equal-summand planar result. The prism theorem then cancels the residual sum with the $p-1$ corresponding translates, again impossible. Thus there are exactly 36 vertices in this case.

## Scope and replay

The theorem allows any one affine image with an invertible linear part, used repeatedly. It also allows an independent translation of each copy. It leaves open the mixed problem in which different copies have unrelated linear parts. In particular the proof alone gives no projection theorem for arbitrary nine-point fibers.

Run `python3 -B check_prism.py` in this directory with Python 3.11 or later. The [checker](check_prism.py) computes complete sumsets by direct modular addition, using height signs and coordinate permutations to reduce the list. Through prime 11 it also checks the coefficient predictions by direct signed counting at every target in each slice test, retaining the order of the three heights. At prime 3 only the even test is needed. The [log](check_prism.log) records these finite checks. The general proof is written mathematics and has no Lean verification.
