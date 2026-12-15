# A signed sum of consecutive integers gives the same prime readings

Research derivation and finite checks • 15 December 2026

Consider odd $N>1$, $H=(N-1)/2$, $R=\operatorname{rad}N$ and $s=N/R$. For every integer $x$,
$$
 \boxed{\quad
 \#\left\{\epsilon\in\{\pm1\}^{H}:
         \sum_{j=1}^H j\epsilon_j=x\bmod N\right\}
          \equiv [\gcd(x,N)=s]\pmod2 .\quad}                    \tag{1}
$$
When $N$ is squarefree these are the units. For $N=45$ the right side selects gcd 3 instead. **The change of gcd level is invisible to the prime decoder**, even when the level is unknown. This gives an alternative parity predicate with no primality, divisibility, gcd or divisor condition on any summand. The signs are independent choices and the weights are consecutive.

## 1. The finite Fourier calculation

In $\mathbb F_2[X]/(X^N-1)$ form
$$
        A(X)=\prod_{j=1}^H(X^j+X^{-j}).
$$
Each factor is $(1+X^j)(1+X^{-j})$ in characteristic two, so this is the full product $\prod_{j=1}^{N-1}(1+X^j)$. At a root of unity of order strictly below $N$ it vanishes. At a primitive root the factors multiply to $N=1$ in the binary field, by evaluating $(Z^N-1)/(Z-1)$ at 1. The roots are simple since $N$ is odd. Therefore $A$ is the unique idempotent selecting primitive roots.

The coefficient of $X^x$ in
$$
         \sum_{d\mid R}\sum_{j=0}^{N/(sd)-1} X^{sdj}
$$
is the parity of the number of $d\mid R$ with $sd\mid x$. It is one exactly when $\gcd(x,N)=s$. At an $N$-th root $\omega$ the inner sum is one precisely if $\omega^{sd}=1$, since the length is odd. The number of $d$ satisfying this condition is odd exactly when every prime dividing $N$ is needed in $d$, equivalently when $\omega$ has order $N$. The two polynomials coincide, proving (1).

This is related to a classical identity. Over the integers the coefficient at $x$ of $\prod_{j=1}^{N-1}(1-X^j)$ reduced modulo $X^N-1$ is the Ramanujan sum $c_N(x)$. Indeed evaluating on the complex $N$-th roots gives $N$ on primitive roots and zero elsewhere. Fourier inversion gives the claim, using closure of primitive roots under inversion. See [Tóth on the primitive-root definition](https://arxiv.org/pdf/1104.1906) and [Li and Wan on subset sums in finite abelian groups](https://www.math.uci.edu/~dwan/liwan4.pdf). The parity identity is an elementary specialization. The application investigated here is the cancellation of the unknown gcd level in the reconstruction.

There is a subset form using only positive summands. Write $\epsilon_j=2b_j-1$ and multiply the sum by 8. Since $8\sum j=N^2-1$, the result modulo $N$ is $1+16\sum j b_j$. Multiplication by 8 permutes the residues of each gcd level. Thus the parity at $x$ of the subsets with
$$
                          1+16\sum_{j\in S}j=x\bmod N
$$
also gives (1).

## 2. From one hidden gcd level to another

More generally let $c$ be **any** divisor of $s$. The level $[\gcd(x,N)=c]$ is invariant under negation and multiplication by units, vanishes at zero, and equals
$$
            \sum_{d\mid R} [cd\mid x]\pmod2 .
$$
The last identity uses $\operatorname{rad}(N/c)=R$. Hence the two-prefix shift in [note 279](279-dyadic-prefixes.md) works with that level replacing the unit indicator, without requiring the value of $c$. The affine inversion in [note 278](278-affine-cycle.md) now sums over $cd$ in place of $d$. Each $cd$ divides $N$ and has the required common low bits. What emerges at width $W$ is
$$
      D_c(T,V)=T^{v(c)}V^{h(c)}
               \prod_{p\mid N}(1+T^{v(p)}V^{h(p)}) .
$$
The prefactor is a unit even if an exponent is zero. The decision to discard a field is unchanged. At an accepted field
$$
    \frac{V\partial_V D_c}{D_c} =
               (h(c)\bmod2)+\frac{V\partial_V D_1}{D_1}.
$$
The unknown contribution is constant. None of the odd paired coefficients of [note 276](276-layer-derivative.md) can see it. This explains precisely how a weight that would be hard to evaluate pointwise on a nonsquarefree input can still give the same answer as the ordinary unit weight. [Note 282](282-reflection.md) describes all multiplicative changes invisible to this reading.

In particular one may ask only the following bits with $D=2,E$ and $M=qK$ as in note 279. Count sign choices in (1) for which the **least residue** $x$ of the sum satisfies $0<x<N/D$ and $x=u\bmod M$. These suffice in deterministic polynomial time outside the queries. Conversely a supplied factorization answers them by the reverse prefix algorithm using $sd$ instead of $d$ for each squarefree divisor. Multiplication by known $s$ preserves the bound on the number of occupied cells. The reduction holds for arbitrary multiplicities.

## 3. Tests and the size of the remaining sum

The [coefficient census](signed-coefficients.csv) includes all 4,095 odd integers from 3 through 8,191. Two binary polynomial products and the gcd-level formula agreed on 16,777,215 coefficients. There were 775 inputs with a repeated prime. For $N\le33$ a separate exhaustive pass visited 131,070 sign assignments. The coefficient at 1 detected all 3,320 squarefree inputs as predicted.

The [recovery run](signed-prefixes.csv) repeated the certified experiment of [note 280](280-empty-layer.md) on the same 1,758 inputs, now using the subset polynomial as the only prefix supplier. The intermediate distribution changed in 3,493 of the 37,294 fields. Every decision on singularity and every returned label list agreed with the unit version. The 54,498 masses agreed again. The implementation checked the exact shifted distributions separately using the reference factors after recovery.

The signs give an explicit expression in $N$ alone. The computation still maintains an $N$-bit cyclic polynomial and makes $(N-1)/2$ updates. Exponentially many sign assignments have been combined into a much shorter product, but its length is still exponential in the input bit length. Evaluating the product at a small auxiliary root and then reducing the exponents modulo $N$ does not commute with folding modulo $N$ first. A proposed shortcut needs to preserve the latter operation and the cut on least residues.
