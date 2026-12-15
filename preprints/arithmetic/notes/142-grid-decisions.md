# A grid selected from the requested index

Research derivation • 14 December 2026

The [arbitrary spacing theorem](141-critical-sum.md) has a direct application to the original dyadic binomial question. The center of the product does not have to be near any power of two. A condition on a reciprocal phase replaces that requirement. There is still a bound on the unknown separation of the factors.

## 1. A direct decision

For a product of two distinct odd primes $N=pq$, $p<q$, put
$$
 P=\lfloor\sqrt N\rfloor,\qquad S=(p+q)/2,\qquad B=(q-p)/2.
$$
For a legal index $i$ let $V=2^i$, $U_*=N/V$, $U$ its nearest integer, and use an integer $T\ge1$ satisfying [note 141, (1)](141-critical-sum.md). Define the computable integer
$$
       R=\left\lfloor T^2 \min(\sqrt U,P/U)\right\rfloor .
$$
Assume the public condition and the factor-size promise
$$
 \boxed{\quad\operatorname{dist}(V/\sqrt N,\mathbb Z)\le R/(8U),\qquad
         2B\le UT,\qquad 4B^2\le P R.\quad}                       \tag{1}
$$
Only the first condition involves no hidden information about $B$. It can be tested by integer square comparisons at the two nearest possible integers. One may use the largest $T$ satisfying the public size requirements, found by integer roots. A polynomial scan over dyadic choices is also possible.

There is a deterministic polynomial-time algorithm that splits $N$ or certifies under (1) that $\lfloor V/p\rfloor$ and $\lfloor V/q\rfloor$ have different parities. Consequently it decides $N\mid C_i^2$ directly. It also decides $N^2\mid C_i C_j$ whenever $2^j<P^2/4$. In the latter problem recognize the square and use its root $N$. The proof uses neither a deficit nor a signature oracle.

**Proof.** The two arguments are $(S+B)/U_*$ and $(S-B)/U_*$. Let $L$ attain the public distance in (1). The error in their average is bounded by
$$
 \left|S/U_*-L\right|
 \le R/(8U)+\frac{B^2}{2P U_*}<3R/(8U),                          \tag{2}
$$
since $U_*>U/2$. This is less than one half. Write the average as $L+\epsilon$. Neither argument can be integral because the factors are odd primes. If both floors have the same parity, their sum is even. For $\epsilon>0$ the floors must sum to $2L$, and for $\epsilon<0$ the ceilings must sum to $2L$. At zero the two parities cannot agree. In the first case the two fractional remainders add to $2\epsilon$, and in the second the distances up to the ceilings add to $-2\epsilon$. Subtracting the arguments and halving therefore gives
$$
                    |B/U_*-m|\le|\epsilon|
$$
for some integer $m\ge0$. The first gap bound in (1), $U_*\ge U-1/2$ and $|\epsilon|<1/4$ give $m\le T$. Hence
$$
           |B-mU|\le U_*\,3R/(8U)+T/2\le R ,
$$
using $U_*\le U+1/2$ and $R\ge 2T$ from the public bounds. Agreement forces precisely the grid condition of note 141.

Finally $p=S-B>P/2$, since $UT/P$ is small by (1) of that note. Also $V=N/U_*<P^2/4$ by $N<(P+1)^2$ and the lower bound on $U$. Both first-level quotients thus account for the full valuations at $i$. In the square-modulus question the second index can supply at most one copy of either prime. A split gives the complete answer by [note 01](01-signatures.md). Exhaustion of the full search implies a negative answer under the hypotheses. This conclusion is unavailable after an unsuccessful short numerical search alone.

## 2. Size and limitation

When $U$ has order $P^{2/3}$, the admissible $T$ can have order $P^{1/225}$ with a sufficiently small fixed constant. Indeed $P/U$ has order $P^{1/3}$ and the exponent 75 in the public bound then limits the choice. Both upper bounds on $B$ allow a constant times $P^{2/3}T$. The center $P$ can be far from a power of two. The phase tolerance remains narrow, of order $P^{-1/3}T^2$. This theorem broadens the allowed centers compared with [note 140](140-tangent-carries.md), with a different size bound. It does not settle an arbitrary $i,j$ on an arbitrary product.

## 3. Tests on constructed probable primes

The solver tests rows of the exact 13-dimensional kernel of note 141 after weighted reduction, normalizing by a fifth coordinate equal to $\pm1$. It reads $x,z$ and checks $S=P+Dx+z$ by the square discriminant. A successful split is exact. These finite runs use a shorter routine than the full proof. They were generated for this research after the earlier [blinded comparison](138-blind-trials.md), and are distinct from those challenge products.

* **Index-selected grids.** In [68 products](grid-open.csv) the square root was always more than 12% of its own size from the nearest power of two. Half the selected spacings were odd. All met the phase and gap bounds of (1). Four also met the two large explicit scale inequalities of note 141. The first row search split 21, including all four. [Retrying smaller weights](grid-retry.csv) split another 25. Of the 46 recovered products, 26 had a positive diagonal answer and 20 had a negative one. The remaining 22 are abstentions. The largest covered example has 4,622 bits, with $i=3081$ and a negative answer. The generation deliberately aligns the phase. These results do not estimate performance on independent random primes.
* **Displaced centers.** In [26 other products](grid-displaced.csv) every spacing was odd and $\operatorname{dist}(P,U\mathbb Z)\ge U/4$. This tests the arbitrary spacing theorem separately because a grid selected by (1) can be close to a divisor of the center. The row procedure split 18. One input met all explicit scale bounds. The solver received $N,U,T$. This is a test of recovery under the grid condition, with no claim of satisfying a specified binary phase.
* **Singular points.** In [six further examples](grid-singular.csv) the spacing can be recomputed as $\lceil\sqrt{2P}\rceil$. Individual rows missed all six. At the first reduced prefix containing the true evaluation vector, the Jacobian of the resulting equations had rank two in three variables. In all six cases adjoining the derivative of $A=P+Dx+z$ did not increase that rank. Direct elimination of $x,y$ after substituting $z=A-P-Dx$ gave a degree-five condition on $A-P$, which yielded a verified split in every case. These six systems were zero-dimensional with singular solutions. They show that the rank-three condition can fail while the sum remains recoverable. They do not test positive-dimensional critical sets, and simpler methods may work on their deliberately small residuals.

A rank diagnostic in the tables uses the known factors after generating the products. It is never an input to the row search or the projection search.

## 4. A direct test on a curve of possible sums

In a [second calculation on the same six inputs](grid-critical.csv), keep only two of the three equations at prefix length eleven. Try the three pairs in order, retaining systems whose elimination ideal in $a=A-P$ is zero. This means the two equations alone permit infinitely many possible complex values of $a$. In all six cases the third pair gave the successful test. For that pair, call the equations $g,h$ after the substitution $z=a-Dx$. Introduce $\lambda,\mu$ and impose
$$
       g=h=0,\qquad
       \lambda\nabla g+\mu\nabla h=(0,0,1)
$$
in variable order $y,x,a$. Eliminate $\lambda,\mu,y,x$. Each calculation produced a cubic in $a$ with exactly one integer root. All six roots gave the correct factorization. These are repeat checks using weaker polynomial constraints with a differential condition added, so the number of independent products stays six.

For instance at $\ell=72,t=3$ the successful pair obtained from the public kernel is
$$
  g=(a+x-1)y+10(x-a+1),\qquad
  h=(y-10)^2-4x(a^2-4207a+108707).
$$
On the part where $x(a+x-1)\ne0$, eliminating $y$ leaves
$$
     100x=(a+x-1)^2(a^2-4207a+108707).
$$
At a critical point the derivative with respect to $x$ at fixed $a$ must vanish on the difference of the two sides. This gives $x=a-1$ and
$$
                    (a-1)(a^2-4207a+108707)=25.
$$
The integer root is 26. The full multiplier calculation works on the original equations without dividing by a potentially zero variable. The construction is special, including an offset of one in the half-gap. No claim of necessity for the critical method on these examples is implied.
