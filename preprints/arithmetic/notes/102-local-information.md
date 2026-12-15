# How much of the input must a local predictor see?

Research derivation • 14 December 2026

The challenge in [note 101](101-weighted-prefix.md) is to predict a long-prefix parity on many short grids. A tempting approach is to let each grid use $N$ modulo its own prime, with a short common message computed once from $N$. There is a sharp leading-order obstruction to this plan.

**For fixed positive prediction advantage, even unlimited local computation needs essentially half the input bits in the common message on some balanced semiprimes.** This statement is for the specified model and batches. It is not a lower bound on the time required to factor or to generate the message. In particular the full product $N$ is already a message of $b$ bits.

## 1. Model and finite counting bound

Take primes $p<q$ in $[X,2X)$, $N=pq$ of bit length $b$, and a public batch of distinct primes $\ell$ in $[Y,Z]$ with $2H<Y\le Z<X$, where $H=512B^2$ and $R=3+2\lceil\log_2 H\rceil$. Use the weights $\pi_\ell=w_\ell/W$ of note 101. For fixed $b$ allow any family of functions
$$
       G_{\lambda,\ell,n}(j)\in[-1,1],\qquad n=N\bmod\ell .
$$
The common label $\lambda$ has at most $2^s$ possible values and may be selected by an arbitrary rule using $N$. The functions can depend on the public parameters and have arbitrary precomputed tables. They receive no other input-specific data. Success means that, at the actual $p,q$, the weighted mean of the absolute grid correlations is at least $1/B$.

For any integer $t\ge1$ satisfying
$$
                      Z^t\le X,\qquad t\max_\ell\pi_\ell\le1/(4B),
$$
the number of successful pairs at a fixed $b$ is at most
$$
               \boxed{\displaystyle
              2^s\,4X^2\left(\frac{8 B^2 R^4}{Y}\right)^t .}       \tag{1}
$$

**Proof.** Fix one label. For every local product $n\ne0$ form the clipped score $a_{\ell,n}(u)$ of note 101. Define $A_\ell(u,v)=a_{\ell,uv}(u)^2$ on nonzero residues and zero if either coordinate vanishes. For each $n$ the sum of these squares over $u$ is at most $2R^4$. Thus
$$
                    \sum_{u,v\bmod\ell}A_\ell(u,v)\le2\ell R^4.    \tag{2}
$$

For a successful pair the average of $\sqrt{A_\ell(p,q)}$ is at least $3/(4B)$. After excluding any fewer than $t$ primes, the remaining sum with the **original** weights is still at least $1/(2B)$. By Cauchy–Schwarz the corresponding weighted sum of $A_\ell$ is at least $1/(4B^2)$. Iterating the inequality gives
$$
         \sum_{\ell_1,\ldots,\ell_t\ \mathrm{distinct}}
                   \prod_{i=1}^t \pi_{\ell_i} A_{\ell_i}(p,q)
                  \ge (4B^2)^{-t}.
$$
The tuples are ordered. There is no independence assumption on the answers.

Conversely, fix such a tuple and let $M=\prod_i\ell_i\le X$. Each residue modulo $M$ occurs at most $2X/M$ times in $[X,2X)$ for integer $X$. Count all integer pairs there, dropping primality and the bit-length condition for an upper bound. Chinese remaindering and (2) give
$$
     \sum_{p,q\in[X,2X)}\prod_i A_{\ell_i}(p,q)
       \le (2X/M)^2\prod_i (2\ell_i R^4)
       \le 4X^2(2R^4/Y)^t.
$$
The sum of the tuple probability weights is at most one. Compare the two estimates and take the union over labels to obtain (1).

## 2. Consequences and matching construction

For example take $1\le B\le b^\beta$, $Y=b^A$ and $Z=\lceil b^A(\log_2 b)^2\rceil$ with fixed integer $A>1+2\beta$. Use all primes between these bounds. The elementary count of [note 95](95-gap-progressions.md) applied at a power of two between $Z/2$ and $Z$, followed by discarding at most $\lceil Y\rceil$ smaller primes, gives $\gg b^A\log b$ primes. The batch exceeds the weight requirement in note 101 for large enough $b$. Its largest individual probability is $O(1/(b^A\log b))$.

Choose $t=\lfloor\log X/\log Z\rfloor$. For balanced $b$-bit products in this interval $\log_2 X=b/2+O(1)$ and the two conditions hold for large $b$. By the prime-bucket argument in note 95 there are infinitely many dyadic $X$ for which one bit length $b$ contains $\gg X^2/(\log X)^4$ pairs. If every such pair succeeds, (1) implies, along these bit lengths,
$$
       s\ \ge\ \left(1-\frac{2\beta}{A}\right)\frac b2
                    -O_{A,\beta}\left(\frac{b\log\log b}{\log b}\right).
$$
For constant $B$, the coefficient of $b$ is $1/2$. This leading term is sharp. Encoding the smaller prime in $\lceil b/2\rceil$ bits lets each grid compute $u=p\bmod\ell$, then $v=nu^{-1}\bmod\ell$, and then every sign exactly. This proves an information bound only. Constructing that particular label would itself solve the factoring problem.

A short instruction such as “compute a modular power using $N$ as exponent” may use all the bits of $N$ separately at each prime. Its program length is not the size $s$ in this theorem. Such procedures, or local access to different pieces of $N$ at different primes, are not excluded by (1).

## 3. One-grid symmetries and finite checks

At an odd prime fix $n\ne0$. For a sign vector $G$ define the integer
$$
       T_u=\sum_j G(j)\psi_\ell(ju)\psi_\ell(jn/u).
$$
Over all sign vectors maximize $\sum_{u\ne0}|T_u|$ and $\sum_{u\ne0}T_u^2$ separately. These maxima are unchanged under $n\mapsto a^2 n$ for any unit $a$, by relabeling $u$ and permuting $j$. They are also unchanged under $n\mapsto -n$ because this flips the target at all $j\ne0$ simultaneously. There are at most two classes, and just one when $-1$ is a nonsquare.

For $\ell\ge7$ no vector attains $\ell(\ell-1)$ for the first maximum. Otherwise every target agrees with $G$ up to sign, and the sign is fixed by $j=0$. All targets must therefore be identical. At $j=1,2$ this forces $\psi_\ell(x)\psi_\ell(n/x)$ and $\psi_\ell(x)\psi_\ell(4n/x)$ each to be constant over nonzero $x$, by the substitution $x=ju$. Taking their ratio forces $\psi_\ell(4y)/\psi_\ell(y)$ to be constant. At $\ell=7$ compare $y=1,2$. At $\ell\ge11$ compare $y=1,\lceil\ell/8\rceil$. The signs differ.

[Exact small grids](prefix-local.csv) cover the odd primes 3 through 31. As targets agree at $j$ and $-j$ one may make the answers equal on each such pair by convexity of either objective in their sum. Negating the entire vector permits $G(0)=1$. Thus the $2^{(\ell-1)/2}$ reduced sign patterns suffice. All 1,501,316 product-pattern combinations were examined. The two maxima obeyed both symmetries. At $\ell=31$ the best mean absolute correlation without any other data, averaged uniformly over local candidates at fixed product, is $366/(31\cdot30)$. This small example illustrates the ambiguity. The large-grid information bound follows from (1), independently of the finite experiment.
