# The exact price of distinguishing a hidden operator from the generic shear

**Graviterra · Gaussian flags and quantitative reconstruction · Written proof**

Use [the one-operator classification](PRIMARY.md). Let $T$ be a distinguished total operator preserving every old label by inclusion in a complete strict ranked extension. For monic irreducible $p\in B[t]$ put $d_p=\deg p$ and let
$$
  w_{p,j}(x)=r_x(\ker p(T)^j),\qquad
  b_{p,j}=w_{p,j}-w_{p,j-1}=\sum_{i\ge j}\lambda_{p,i}/i\quad(j\ge1).
$$
Profiles on new labels are densities of ranks on old central events, with $w_{p,0}=0$. We compare ranks of the same finite term at $T$ and the generic shear $U$, with all completed old labels free. Count each occurrence of the new graph [as one use](DEGREE.md). These two evaluations can be in different extensions.

**Theorem.** Fix output arity $a\ge1$ and integer budget $h\ge0$. At each $x$ form the list
$$
        \frac{b_{p,j}(x)}{d_p}
          \quad\text{with multiplicity }a d_p
          \quad\text{for each }(p,j).
$$
Order its positive entries decreasingly as $s_1(x),s_2(x),\ldots$, padding with zeros if needed. Then
$$
  \boxed{\max_{\substack{P\text{ of arity }a\\
                    \mathrm{cost}(P)\le h}}
       |r(P(T))-r(P(U))|
        =\int_X\sum_{i=1}^h s_i(x)\,d\mu(x).}                     \tag{1}
$$
The maximum is attained by a term with $P(U)=0$. The list sums to $a(1-\lambda_\infty(x))$, so the ordering is well defined.

* With a single use the answer is the [best old total-map agreement](PRIMARY.md#7-exact-approximation-by-old-maps-and-relations) $\int\max_p w_{p,1}/d_p$. With $a\ge h$ it is $h$ times this quantity.
* For a pure companion type $p^j$ the answer is $\min(a,h/(j d_p))$. To get a unary test of rank one against generic rank zero costs exactly $j d_p$ uses.
* For a [chain-ring scalar](RESIDUE-TESTS.md) with algebraic residue of degree $d$ and valuation parameter $\gamma$, put $q=\lfloor1/\gamma\rfloor$. The first $adq$ scores equal $\gamma/d$. The next $ad$ scores are $(1-q\gamma)/d$, and all others vanish.
* **One use already determines the full ranked diagram** with arbitrary old parameters, via the countable family in Section 4.

## 1. Interpolation at all powers of all irreducibles

For an arity-$a$ term $P$ let $R_{p,j}$ be its normalized local rank on the companion of $p^j$ and $R_\infty$ its generic local rank. We claim that almost everywhere
$$
        \boxed{\sum_p\sup_{j\ge1}
                    d_p j\,|R_{p,j}-R_\infty|\le h.}              \tag{2}
$$
This extends [the rational specialization bound](SPECIALIZATION.md#4-a-sharp-bound-by-mixing-the-two-tests) to any choice of one power of each irreducible. Work at a fixed chamber point. All choices of polynomials and powers are countable, so for each fixed term the argument holds off one null set.

Use the [projected-kernel description](SPECIALIZATION.md#3-every-finite-construction-reduces-to-two-pencils) with old pencil $L(t)=L_0+tL_1$ on old domain $Y$, output readout $H$, and stacked pencil $L^+=(L,H)$. Here $r(L_1)\le h$ locally. For either pencil $M$, let $s(M)$ be its generic image rank and $r_f(M)$ its unnormalized image rank modulo a monic polynomial $f$ of degree $m\ge1$, on $m$ copies. Write $D_f(M)=m s(M)-r_f(M)$.

First $D_f(M)\ge0$. Multiplication modulo $f^l$ has rank at least $l r_f(M)$ by filtration by powers of $f$, with each diagonal action given by the same matrix modulo $f$. Before reduction the rank on polynomial inputs of degree below $lm$ is at most $lm\,s(M)+r(M_1)$ by evaluating at $lm$ distinct rationals. The only possible lost output is a multiple of their monic vanishing polynomial with top coefficient in $\operatorname{im} M_1$. Divide by $l$ and let it tend to infinity.

Take any finite list of distinct irreducibles $p$ and one power $f_p=p^{j_p}$ of each. Let $F=\prod f_p$ have degree $m$ and choose any subset $J$ of the indices. Put $k=\sum_{p\in J}\deg f_p$. On polynomial inputs $y$ of degree below $m$ use the unreduced coefficient map
$$
                   y\longmapsto
                \left(L(t)y,\ (Hy\bmod f_p)_{p\in J}\right).
$$
Reducing the first output modulo $F$ loses at most $r(L_1)$ by the top-coefficient argument. By the Chinese remainder theorem the reduced rank is
$$
            \sum_{p\notin J}r_{f_p}(L)+
            \sum_{p\in J}r_{f_p}(L^+).
$$
The unreduced rank is at least $(m-k)s(L)+k s(L^+)$. Indeed translate $t=b+u$ at any rational $b$. The additional outputs apply a scalar matrix of row rank $k$ to the $H$-images of the $m$ input coefficients in $u$, since the simultaneous reduction to the chosen factors is onto. Row reduce with pivots from the highest degree down. For inputs with the first $i$ coefficients zero the convolution row of degree $i$ is $L(b)y_i$. At a pivot of degree $i$ the corresponding extra output is exactly $Hy_i$. Both vanish when the next coefficient is also zero. Adding the filtration bounds gives $(m-k)r(L(b))+k r(L^+(b))$. Let $b$ run through distinct rationals and use convergence of the two ranks.

Consequently
$$
             \sum_{p\notin J}D_{f_p}(L)+
             \sum_{p\in J}D_{f_p}(L^+)\le r(L_1)\le h.
$$
Choose the larger loss for each $p$. Both are nonnegative, so their absolute difference is bounded by that maximum. Their difference computes the discrepancy of the projected kernel multiplied by $\deg f_p$. Taking finite suprema proves (2).

## 2. Optimizing the upper bound

At a given point let $D_p=\sup_j d_pj|R_{p,j}-R_\infty|$. By (2) these are nonnegative with sum at most $h$. The [mixture formula](PRIMARY.md#1-the-distribution-and-the-rank-formula) and the elementary arity bound give
$$
      |r_x(P(T))-R_\infty|
        \le\sum_p G_p(D_p),\qquad
      G_p(D)=\sum_{j\ge1}\lambda_{p,j}
                    \min\!\left(a,\frac{D}{d_p j}\right).          \tag{3}
$$
For $D$ between $a d_p(k-1)$ and $a d_p k$ the slope of $G_p$ is
$$
               \sum_{j\ge k}\frac{\lambda_{p,j}}{d_p j}
                      = b_{p,k}/d_p .
$$
These slopes are nonincreasing. Each interval has integral length $a d_p$, so the maximum in (3) comes by taking the $h$ largest unit segments across the lists, keeping earlier segments first for each polynomial in a tie. Any real allocation uses fractions of these same segments and cannot beat the largest $h$ values. The choices are measurable by countability, using a fixed enumeration to break remaining ties. Integrating proves the upper bound.

## 3. Attaining the bound with one linear system

First work on one old central piece where the chosen integral budgets $D_p$ are fixed. They have finite support and sum at most $h$. The case $h=0$ is immediate.

Let the output be $V^a$ on this event. For each positive $D_p$ put
$$
             k=\left\lfloor\frac{D_p}{a d_p}\right\rfloor,
             \qquad \eta=\frac{D_p}{a d_p}-k.
$$
Split the output space by [old profile comparison](COMPLEMENTS.md#5-passing-to-the-whole-chamber) into two old summands of local ranks $a(1-\eta)$ and $a\eta$. Give them lengths $k$ and $k+1$ respectively. The splitting can differ for each $p$. For a summand $E$ of positive rank and positive length $l$, reserve $l d_p$ copies of $E$ in the input space. The total local rank needed for this $p$ is
$$
                d_p\big(k a(1-\eta)+(k+1)a\eta\big)=D_p .
$$
Thus all reserved copies for all $p$ embed together as a direct summand in $V^h$ by old isomorphisms. Restrict the input to this summand.

On each list of $l d_p$ copies impose agreement of the coordinatewise action of $T$ with the transposed companion of $p^l$. The old identifications intertwine $T$ because it preserves old graphs. The entire system is one comparison of $T^{\oplus h}$ with a fixed old map on the reserved input. It uses $h$ graph occurrences in total. Read out the first coordinate of every list into its assigned output summand and add all readouts.

By the shift rows, the possible first coordinates on $E$ are exactly $E\cap\ker p(T)^l$ with $T$ acting diagonally in arity $a$. Each such coordinate supplies the other entries by successive powers. A length-zero summand contributes nothing. For the same polynomial the two output summands are disjoint, and for distinct polynomials the images are in primary spaces whose finite sum is direct by Bezout. By [restriction of old profiles](PRIMARY.md#2-old-ranks-restricted-to-a-new-invariant-space) the contribution for this $p$ is
$$
  a(1-\eta)w_{p,k}+a\eta w_{p,k+1}
   = \sum_{j\ge1}\lambda_{p,j}
       \min\!\left(a,\frac{D_p}{d_p j}\right)
   =G_p(D_p).
$$
Indeed $u\mapsto\min(1,u/j)$ is affine on every interval between consecutive integers. At the generic shear all these kernels vanish.

There are only countably many integral allocations of total size at most $h$. Paste their old input restrictions, comparison maps and readouts on the corresponding measurable old events by rank completion. Their arities are fixed, respectively $h$, $h$ to $h$, and $h$ to $a$. The resulting term uses the same $h$ graph occurrences on every event. This proves attainment in (1).

## 4. Countable reconstruction with one occurrence

For each $p,j$ choose once and for all an old operator $L_{p,j}$ acting as the transposed companion of $p^j$ on $j d_p$ isomorphic old summands of $V$. For every old central event $z$,
$$
             \boxed{r\big(z\ker(T-L_{p,j})\big)
                 =\frac1{j d_p}\int_z w_{p,j}\,d\mu.}             \tag{4}
$$
The first-coordinate recurrence from Section 3 proves this using the local rank $1/(j d_p)$ of the first summand. This is a unary term with one occurrence of the named graph. A countable generating algebra of old events suffices in (4). Thus all finite-arity ranks in the extension generated by one graph are determined by this countable list of one-use unary ranks.
