# A public family with hidden collisions, then collisions visible over the full input

This note gives two precisely specified maps. In the first, a common output at one hidden prime exposes a factor because equality is impossible at the other prime. In the second, ordinary equality modulo the whole semiprime suffices, and every collision in a guaranteed member carries both prime factors. Both families can be generated without knowing any factor.

Finding collisions in the second map remains an open search step in this work. Compression alone does not imply a fast collision algorithm.

## 1. A one-sided collision for any integer with two distinct prime factors

Use $r,t,A_N,g_c,\sigma_t$ of [note 35](35-cyclotomic-separation.md). For fixed positive $d,H$ define
$$
       \Psi_t(z)_c=\prod_{i=0}^d (\sigma_t^i g_c)^{z_i},
                 \qquad 0\le z_i<2^H.                           \tag{1}
$$
A block $z_i$ is presented as $H$ binary choices. The associated factors $(\sigma_t^i g_c)^{2^j}$ can be produced by squaring. The output is a tuple in $A_N$. Description size and evaluation time are polynomial in $b,d,H$ with the moduli used in note 35.

Fix distinct primes $p,q\mid N$. Unless trial division already split $N$, there is a member with the following properties.

* Modulo $p$, $\Psi_t(z)_c=g_c^{\sum z_i p^i}$. Thus there are at most $(d+1)2^H p^d$ distinct outputs there. Each exponent is a nonnegative integer strictly less than that quantity.
* Modulo $q$ the map is injective. Two distinct inputs giving equal outputs would make the polynomial with coefficients $z_i-z'_i$ pass (1) of note 35. The criterion forbids this. Here all $g_c$ are units in those two reductions, since both orders are greater than one.
* Consequently every local collision modulo $p$ gives a proper factor by taking a gcd with $N$ of the coefficient differences. This works even for a larger $N$ with repeated prime factors.

For instance take $d=4,H=4b$. Then $20b$ chosen input bits give at most $8b+3$ bits of logarithmic image size at $p$, and distinct outputs for all $2^{20b}$ choices at $q$. When $p\le\sqrt N$ the first bound improves to $6b+3$. The ratio of local image bits to input bits can approach zero with $d$ growing and $H=db$. No compression claim is made about the size of the literal written tuple. There are few possible **values** in one reduction.

[The size certificates](cyclotomic-sizes.csv) check the bounds at the seven input sizes of note 30. For the largest $N$, one member for $d=4$ has $r=15,288,137$. The $2^{15,640}$ inputs there have at most $2^{4,695}$ images modulo the smaller prime and remain distinct modulo the other. These are integer checks of the theorem's hypotheses. The vast input sets and ring arrays were not materialized. The correct branch was located using the known primes for the experiment.

## 2. Making a collision visible modulo $N$

Now let $N=pq$ for distinct primes. For a public $r,t$, put $v=N/t\bmod r$, using a modular inverse. On a $(d+1)$ by $(d+1)$ table $z$ of $H$-bit nonnegative integers define
$$
     \Omega_{t,v}(z)_c=\prod_{i,j=0}^{d}
                  (\sigma_t^i\sigma_v^j g_c)^{z_{ij}}.           \tag{2}
$$
For two such tables write
$$
                       F(X,Y)=\sum_{i,j}(z_{ij}-z'_{ij})X^iY^j.
$$
For a member with $t=p\bmod r$, $v=q\bmod r$ selected in the proof below,
$$
 \boxed{\displaystyle
 \Omega_{t,v}(z)=\Omega_{t,v}(z')\pmod N
            \ \Longleftrightarrow\
     (X-p)(Y-q)\ \text{divides }F(X,Y)\text{ in }\mathbb Z[X,Y].}
 \tag{3}
$$
Here the notation on the left means full equality in the public algebra, over all $c$.

**Proof.** Choose the good modulus of note 35 for degree $d$ and enlarged coefficient length
$$
                  H'=H+db+\operatorname{bitlength}(d).
$$
Indeed each coefficient of $F(p,Y)$ or $F(X,q)$ has magnitude less than $(d+1)2^H N^d\le2^{H'}$. Modulo $p$, the first operator is scalar exponentiation by $p$, and the second is $\sigma_v$. Equality in (2) is therefore equivalent to $F(p,Y)$ passing the test of note 35 at $p$ with candidate $v=q\bmod r$. The reversed separation property forces $F(p,Y)$ to be the zero polynomial. The converse follows immediately by evaluating the zero operator. Modulo $q$ the same argument gives $F(X,q)=0$ identically. Equality modulo $N$ is equivalent to both. By monic polynomial division, the first identity gives the factor $X-p$. After dividing out that factor, substitution of $Y=q$ still gives zero in the integral domain $\mathbb Z[X]$. This gives the other factor and proves (3).

The two conditions are identities along entire coordinate lines. Mere vanishing at the point $(p,q)$ would be weaker.

## 3. Extracting the answer and quantifying the compression

From any collision of distinct tables on the good member, take a nonzero column polynomial of $F$ in $X$ and factor it over the rationals. It has root $p$. Similarly a nonzero row polynomial has root $q$. Test candidates by division. For a deterministic family-wide reduction give a proposed search procedure a polynomial time cap on every member and accept only verified factors. It need only give a genuine collision on at least one guaranteed member. Other members may have additional collisions.

There are $(d+1)^2H$ input bits. Each output is determined by the pair of lists of integer coefficients of $z(p,Y)$ and $z(X,q)$, with $z$ regarded as a polynomial. Therefore the logarithmic image size is at most
$$
                            2(d+1)H'.                            \tag{4}
$$
With $d=b,H=b^2$ this is a vanishing fraction of the input length. The trivial collision represented by $(X-p)(Y-q)$ already exists at degree one with $H=b$.

At degree one the kernel description is exact even without a counting estimate. The difference vector, in the order $1,X,Y,XY$, must be an integer multiple of
$$
                            (N,-q,-p,1).
$$
For nonnegative coefficients below $2^H$, $2^H>N$, a fraction
$$
    \left(1-\frac{N}{2^H}\right)
    \left(1-\frac{q}{2^H}\right)
    \left(1-\frac{p}{2^H}\right)
    \left(1-\frac{1}{2^H}\right)
$$
of tables can be shifted by this **one particular vector** while staying in the box. This tends to one rapidly for $H=2b$. Given any collision, taking coefficient ratios recovers the hidden translation. A high fraction of inputs with a partner says little about the probability that two independently selected inputs are partners.

## 4. Turning the kernel into a public shift

For a unit $g$ in the ring set
$$
       A=\sigma_t g,\qquad B=\sigma_v g,\qquad
       T=g^N\,\sigma_{N\bmod r}g.
$$
All three are obtained by public arithmetic. On the correct member,
$$
                          \boxed{T=A^q B^p.}                     \tag{5}
$$
Modulo $p$, $A=g^p$, $B^p=\sigma_{tv}g$. Modulo $q$ the identities are reversed. This proves (5) for **any** good pair of residues, without the order bounds. The bounds guarantee something additional. For the tuple of $g_c$ the map
$$
                       (x,y)\longmapsto A^xB^y                   \tag{6}
$$
is injective throughout a prescribed $H$-bit box. The difference polynomial has only $X,Y$ terms, so (3) forces it to vanish. Equality at each hidden prime separately also forces zero by the line argument. Increasing $H$ by any fixed polynomial amount is allowed when constructing the family.

Equation (5) is useful because samples of (6) **with known exponents** require only $N,r,t$. Multiplying any such sample by the known $T$ adds the same hidden $(q,p)$. [Note 38](38-public-shift-readout.md) uses this property to turn a prediction on entirely public training data into a conditional algorithm. [Note 37](37-divisor-shift.md) constructs an analogous operation for arbitrary prime multiplicities.

## 5. Finite checks

[Thirty-six comparisons](cyclotomic-global.csv) on six semiprimes use degree one and $H=b$. In each sample we verified the separation inequalities at both primes with the larger height $H'$. Then we evaluated the difference between the positive and negative sides of each polynomial at $c=1$ by direct ring arithmetic. The tests were the planted kernel, $X-p$, $Y-q$, the kernel with the prime assignments interchanged, the kernel plus 1, and the kernel with an additional $-X+Y$. The gcds were $N,p,q,1,1,1$ respectively in every group.

Knowing the factors supplied the test polynomials and the intended branch. The individual failed comparisons at one $c$ refute equality for the whole tuple. The positive comparisons at one $c$ are checks of the identities, whose all-$c$ statements follow from the proof. No general collision-finding claim follows from this experiment.
