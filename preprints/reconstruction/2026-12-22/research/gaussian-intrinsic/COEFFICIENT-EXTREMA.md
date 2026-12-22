# Exact finite coefficient ranks and optimal polynomial witness lengths

**Graviterra · Gaussian flags and reconstruction · Written proof**

This sharpens the witness estimate of [POLYNOMIAL](POLYNOMIAL.md). Let $M(t),F(t)$ be matrices over $A[t]$ of degrees at most $d$ on the same $a$ input slots. Here $A$ is the completed old graph algebra. Write $U$ for the reference shear. Use unnormalized matrix image ranks
$$
     \rho=r(M(U)),\qquad
     \delta=r(F(U)|_{\ker M(U)}),\qquad 0\le \rho+\delta\le a.
$$
For $n\ge1$, let $C_n(L)$ be ordinary coefficient convolution by $L$ from $n$ layers to $n+d$ layers, and let
$$
                b_n=\ell(C_n(F)|_{\ker C_n(M)}).
$$

**Theorem.** For every $n\ge1$,
$$
    \boxed{\quad
         (n\delta-d\rho)_+\ \le\ b_n\
          \le \min\{(n+d)\delta,\ n(a-\rho)\}.
     \quad}                                                        \tag{1}
$$
Both bounds are exact. For every admissible real $\rho,\delta$ there is one pair $(M,F)$ attaining the lower bound for all $n$, and another attaining the upper bound for all $n$. One may prescribe any output arities at least $\rho,\delta$, respectively. The examples can even have constant local ranks throughout the chamber. Taking old direct sums in fixed proportions realizes every constant convex combination of the two extremal sequences.

When $\delta>0$ the **optimal universal upper bound on the least degree** of a polynomial column $z$ over $A$ satisfying $Mz=0,\ Fz\ne0$ is
$$
                \boxed{\ \left\lfloor\frac{d\rho}{\delta}\right\rfloor .\ }        \tag{2}
$$
With only $a,d,\delta$ prescribed use $\rho=a-\delta$ in this formula, provided the constraint output arity permits that rank. The finite coefficient length is the degree plus one.

## 1. The inequalities

For any polynomial matrix $L$ of degree at most $d$,
$$
            n\,r(L(U))\le\ell(C_n(L))\le(n+d)\,r(L(U)).            \tag{3}
$$
Evaluate inputs at $n$ distinct rationals. This is an isomorphism by Vandermonde interpolation. The image of the output evaluations is therefore the product of the corresponding images of $L(q)$, giving the lower bound after taking the rational specializations to the generic limit. For the upper bound evaluate the outputs at $n+d$ distinct rationals. This is now an isomorphism on outputs, and the resulting image is contained in the product of the specialized images. The same limit gives the upper bound. Here and below [SPECIALIZATION §1](SPECIALIZATION.md) allows any sequence of distinct arguments, taken in consecutive batches of the required finite size.

Apply (3) below to the stacked matrix and above to $M$ in the identity
$$
               b_n=\ell(C_n(\tbinom{M}{F}))-\ell(C_n(M)).
$$
This gives $b_n\ge n\delta-d\rho$. The kernel of $C_n(M)$ has rank at most $n(a-\rho)$ by (3). Finally, for a polynomial input in this kernel, evaluation of its readout at any rational $q$ belongs to $F(q)\ker M(q)$. Using $n+d$ output evaluations as before gives $b_n\le(n+d)\delta$. This proves (1).

Positivity of $b_n$ is equivalent to existence of the desired column of degree below $n$. In one direction use a column of an old projection onto $\ker C_n(M)$ surviving the readout. Such a column exists since the product of the readout and that projection is nonzero. In the other direction use the coefficient column as an old map of one slot into the kernel. The readout is nonzero by its coefficient list. Thus (2) follows once the lower extremum in (1) is realized.

## 2. A polynomial matrix with prescribed coefficient ranks at every length

Let $X$ be an old label of constant local rank $u+v$, with $u,v\ge0$. We construct a polynomial matrix $L$ on $X$ with generic image an old summand of rank $u$, such that for every $n\ge1$
$$
         \ell(\ker C_n(L)|_{X^n})=(nv-du)_+,\qquad
         \ell(C_n(L)|_{X^n})=\min\{n(u+v),(n+d)u\}.               \tag{4}
$$
In this notation the first expression means the rank of the kernel within $X^n$. Moreover projection of inputs onto a specified summand $Y$ of rank $v$ is an isomorphism from $\ker L(U)$ onto $Y$, and the same coefficient projection is injective on each convolution kernel.

All real-valued old splittings and isomorphisms of equal-profile summands used below exist by [COMPLEMENTS §5](COMPLEMENTS.md). Matrices between these summands are placed in the ambient slots by extending them by zero on complements. Since $U$ commutes with the old maps, the coefficient and evaluation calculations on isomorphic summands are ordinary scalar polynomial calculations.

If $d=0$, or $u=0$ or $v=0$, take projection onto the rank $u$ part and let $Y$ be its complement. Otherwise first suppose $k=du/v$ is a nonnegative integer. Split $X$ into $k+d$ isomorphic pieces of rank $v/d$ each, with inputs written
$$
                         (x_1,\ldots,x_k,y_1,\ldots,y_d).
$$
The last $d$ pieces constitute $Y$. Use $k$ equations
$$
       f_i(t)x_i+\sum_{j=1}^d N_{ij}(t)y_j=0,\qquad 1\le i\le k,
$$
where $f_i(t)=\prod_{j=1}^d(t-q_{ij})$ with all $kd$ rational numbers $q_{ij}$ distinct. Choose $N_{ij}$ of degree below $d$ by interpolation so that
$$
                  N_{ij}(q_{ih})=\begin{cases}1&j=h,\\0&j\ne h.\end{cases}
$$
The $f_i(U)$ are invertible. Thus the map has the full prescribed old image and the generic kernel projects isomorphically onto $Y$.

At coefficient length $n$ a choice of the $y_j(t)$ gives a solution precisely when $y_j(q_{ij})=0$ for every $i,j$. Necessity follows by evaluating the $i$-th equation at $q_{ij}$. For sufficiency the polynomial $\sum_j N_{ij} y_j$ is divisible by $f_i$, and division gives a unique $x_i$ of degree below $n$ since the numerator has degree below $n+d$. All these operations are rational linear maps on coefficient spaces. Each $y_j$ therefore has $(n-k)_+$ free coefficient slots by the $k$ distinct roots. Summing their ranks gives $v(n-k)_+=(nv-du)_+$, as claimed.

In the remaining case put $k=\lfloor du/v\rfloor$, $\theta=du/v-k$, and split the ranks into two pairs with
$$
            v_0=(1-\theta)v,\quad v_1=\theta v,\qquad
            u_0=k v_0/d,\quad u_1=(k+1)v_1/d .
$$
Apply the integer construction to each pair and take their direct sum. Their kernel ranks add to
$$
                  v_0(n-k)_+ +v_1(n-k-1)_+=(nv-du)_+,
$$
since $n$ is integral. This proves (4) simultaneously at all lengths.

## 3. Realizing the endpoints

For the lower endpoint apply (4) with $u=\rho,\ v=\delta$ on a summand of rank $\rho+\delta$. Take $M=L$, and take $F$ to be projection onto the summand $Y$ of that construction. Both vanish on the remaining input space. The generic readout on the kernel has rank $\delta$, and at every length the surviving rank is exactly the kernel rank in (4).

For the upper endpoint take $M$ to be projection onto an old summand of rank $\rho$. On its input complement of rank $a-\rho$ use (4) with $u=\delta,\ v=a-\rho-\delta$ as the readout $F$. The coefficient image rank in (4) is the desired upper endpoint.

Both constructions land in fixed old summands of ranks $\rho,\delta$. They can be moved by fixed old isomorphisms into the prescribed output arities. Scaling the local ranks in each construction by complementary proportions and taking direct sums gives the stated interpolations. In particular the lower example has no surviving column at any degree below the bound (2).

## 4. A complete sequence criterion for one matrix

The same construction gives a separate characterization of all possible rank sequences for a single matrix $L$ with $a$ inputs, $b$ outputs, degree at most $d$ and generic rank $u\le\min(a,b)$. Define $k_n=na-\ell(C_n(L))$ and $k_0=0$. Then the possible sequences are exactly
$$
      \boxed{\quad
          k_n=\sum_{j\ge0}\lambda_j(n-j)_+,\qquad
          \lambda_j\ge0,\quad
          \sum_j\lambda_j=a-u,\quad
          \sum_j j\lambda_j\le du .
      \quad}                                                      \tag{5}
$$
All allowed sequences are attained with constant local ranks, including those with infinitely many positive weights. The weights are unique.

For necessity, projection onto the top coefficient of a solution of length $n+1$ has kernel the solutions of length $n$. Thus the image rank is $s_n=k_{n+1}-k_n$. These images increase by shifting a solution one degree up. By (3), $k_n/n\to a-u$, so the increasing $s_n$ tend to $a-u$ as well. Put $\lambda_j=s_j-s_{j-1}$ with $s_{-1}=0$. This proves the representation, uniqueness and total mass. By (3) again
$$
                 \sum_j\lambda_j\min(n,j)=n(a-u)-k_n\le du.
$$
Letting $n$ increase gives the moment bound.

For sufficiency when $d>0$ use the integer construction of Section 2 separately for every positive $\lambda_j$, with $v_j=\lambda_j$ and $u_j=j\lambda_j/d$. The required rank is $u_j+v_j$ in the input, $u_j$ in the output. Include an ordinary isomorphism on an additional summand of rank $u-\sum_j u_j$ and leave unused output slots zero. All this fits by the two constraints in (5). Use successive splittings of constant local profiles into the indicated pieces, with the isomorphism summand chosen first. Their ranks exhaust the inputs. For countably many pieces sum each coefficient in old matrix rank. The tail rank is bounded by the tail input rank, which tends to zero. For fixed $n$ this changes the convolution rank by at most $n$ times the tail input rank. The same bound without $n$ holds for evaluation at $U$ since the old tail input projections commute with $U$. Hence rank additivity for finite sums passes to the limits, giving exactly (5). At $d=0$ the moment bound forces all mass onto $j=0$, attained by a fixed old map.

In particular the possible excesses $\ell(C_n(L))-nu$ are precisely the sequences $\sum_j\lambda_j\min(n,j)$ above. Their limiting value is the first moment. Arbitrarily slow approach to that finite limit is possible when $d>0$ and $0<u<a$, by placing small masses of the first moment at increasingly distant indices. Formula (5) concerns the individual matrix. In the two-matrix problem the two kernels are nested and their possible sequences cannot be chosen independently.
