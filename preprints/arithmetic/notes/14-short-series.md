# Computing a surviving parity without traversing the subcubes

Use the notation of [the cancellation theorem](13-cancellation.md). The computational issue is that an order calculation by itself need not give any nonzero coefficient. This note supplies an algorithm to read the answer when the remaining length $D=\max(0,2^{k-2}-w)$ is small, even if the input masks have exponentially many assignments and their first nonzero orders are huge.

**Bound.** The bit $P_k(X,Y,r;n)$ is computable in deterministic time polynomial in $k,D,\log_2 r$ for $r$ a power of two. Here and below the size parameter for $r=1$ can be taken as one. The cost includes all transformations. It yields polynomial time in $k$ for polynomial $D$ and $r\le k$. For large $D$ the bound can be exponential. No result here assumes a unit-cost operation on an exponentially long polynomial.

## 1. A short part of a long series

The basic task is to compute
$$
       U(a,c;d)=T^{-a}R_{a,c}\bmod T^d
$$
for a requested positive precision $d$. Take $P$ to be the least power of two at least $d$. Then
$$
       U(a,c;d)=U(a\bmod P,c\bmod P;d).
$$

To prove it, use the change of origin in note 13. Only submasks $j$ of $c$ with $j<d$ matter. Since $j$ and $a$ are disjoint, adding $j$ changes no bit of $a$ at or above $P$. Remove each high set bit $J$ from $a+j$ by (2) of note 13. The normalized error starts at least $J$ places later and so is irrelevant. This proves the equality.

For the reduced parameters enumerate at most $P$ assignments. Compute the exponents $\lambda$ modulo $2P$ by successive squarings and the bit test in section 2 of note 13. Expand $(1+T)^\lambda$ only through degree $(a\bmod P)+d-1<2P$ by its binary factors. Sum the polynomials, discard the initial $a\bmod P$ zero coefficients, and keep $d$ terms. This does not visit the original $a$ positions.

## 2. Keeping track of signs

For the $X$ cube, use $a,c,c',e,s,L$ from note 13. If $e=0$ write

$$
             \mu_X=T^a u_X(1+s\epsilon)
$$

with unit $u_X=T^{-a}R_{a,c}$ or $T^{-a}R_{a,c'}$ according to the fixed sign. For $e=1$ use

$$
             \mu_X=T^a u_X(S_X+\epsilon),\qquad
             u_X=T^{-a}R_{a,c'},\qquad S_X=T^L Z_X.
$$

The unit $Z_X$ is 1 modulo $T^L$. To compute it to precision $d$, use 1 immediately when $L\ge d$. Otherwise compute $U(a,c;d+L)$ and $U(a,c';d+L)$, add them, remove $L$ initial zeros and divide by $u_X$ to precision $d$. Inversion of a unit uses the ordinary coefficient recurrence with constant term 1. This costs polynomial time in $k,d$. The notation for $Y$ replaces $a,L,e$ by $b,K,f$.

## 3. Product after cancellation

The objective is the pair of polynomials $F,G$ of degrees below $D$ in
$$
          \mu_X\mu_Y^r=T^w(F+\epsilon G)\pmod{T^m},
          \qquad m=2^{k-2}.
$$
When $D=0$ return zero. Otherwise multiply the expressions in section 2, removing the $T^w$ shift **before allocating any series**.

* If $r>1$, after setting aside the unit multiplier $u_Xu_Y^r$, the $Y$ factor after its shift is 1 for $f=0$ or $Z_Y^r$ for $f=1$. Use the Frobenius map $T^j\mapsto T^{rj}$, discarding indices at least $D$. The $X$ factor just uses section 2 with terms at precision $D$, omitting its unit.
* For $r=1$ and at most one free sign, ordinary truncated multiplication suffices.
* For $r=1$, both signs free and $L\ne K$, let $l=\min(L,K)$. After the unit factors, the scalar is $T^{\max(L,K)}Z_X Z_Y$ and the second component is $T^{L-l}Z_X+T^{K-l}Z_Y$. Large shifts at least $D$ need no storage.
* For $r=1$, both signs free and $L=K$, the scalar after the units is $Z_XZ_Y$ and the second component is $(Z_X+Z_Y)/T^L$. For $L\le2D+2$ compute both units $Z$ to precision $D+L$ before adding. For larger $L$ use section 4.

In all cases restore the common unit multiplier $u_Xu_Y^r$ exactly once. A power of $T$ that has already been removed is recorded only as an integer.

## 4. A potentially expensive cancellation that costs just one bit

Suppose $L=K>2D+2$ and both sign bits are free. Define
$$
       d_X=[2L\text{ absent from }a]\ \mathbin{\mathrm{xor}}\
           [L\text{ present in }c']
$$
and define $d_Y$ in the same way. Then
$$
        Z_X Z_Y=1,\qquad (Z_X+Z_Y)/T^L=d_X+d_Y
                 \pmod{T^D},
$$
with addition in $\mathbb F_2$. This avoids calculating a possibly exponential intermediate precision.

**Proof.** In the origin expansion of $R_{a,c}+R_{a,c'}$ only shifts $L$ and $2L$ can survive below order $a+2L+D$. Every missing bit below $L$ is excluded by definition, so the available shifts are multiples of $L$. The shift $L$ occurs exactly once. The shift $2L$ occurs once if absent from $a$ and never otherwise. There is no shift zero after cancellation.

Use (1) from note 13 for $L$ and (2) for $2L$. With $E_L=(1+T)^{\lambda(L)}+1$ this gives
$$
  (R_{a,c}+R_{a,c'})/R_a
       = E_L+[2L\text{ absent from }a]T^{2L}
                   \pmod {T^{2L+D}} .
$$
Also $R_{a,c'}/R_a=1+[L\text{ present in }c']T^L\bmod T^{L+D}$. Division yields
$$
                S_X=E_L+d_XT^{2L}\pmod{T^{2L+D}}.
$$
The same $E_L$ occurs on both sides and cancels in the sum. Their product after removal of its first $2L$ powers is 1 to the requested precision. This proves the formulas.

## 5. Reading the target

Write $n=(-1)^s5^j\bmod2^k$. In the positive-sign sector the group polynomial is $F+G$ after the shift, in the negative sector it is $G$. Call the selected polynomial $Q$. The final bit is
$$
      \sum_{v=0}^{D-1} Q_v\, [j\text{ is a submask of }w+v]
                 \pmod2 .
$$
Indeed $T^{w+v}=([5]+1)^{w+v}$ and $w+v<m$. All exponents and shifts of length much larger than $D$ are handled by $O(k+\log r)$-bit integer arithmetic. The polynomials actually formed have length $O(D+1)$. This proves the claimed complexity.

## 6. A closed parity law and its boundary

Let $k\ge5$, $M=2^k$, $r=1$, and count solutions to $xy\equiv n\bmod M$ with odd $x<M/2$, odd $y<M/4$. Then
$$
       \boxed{\text{the count is odd exactly for }n\equiv1,7\pmod 8.}
$$

Here $m=M/4$, $a=m/2-1$, $b=m/4-1$, $L=m/2$, $K=m/4$, and $w=m-2$. The scalar vanishes to the remaining precision two. In the second component, after its shift, only $Z_Y=1\bmod T^2$ contributes. The two other units agree modulo $T^2$ by section 1 because $a$ and $b$ are odd and both complementary fixed masks have zero low bit. Their product is 1 modulo $T^2$. Thus the group element is precisely $\epsilon T^{m-2}$. Its two sign sectors both test whether $j$ is even. This is exactly the stated congruence.

For $N=143=11\cdot13$, $M=256$, this modular parity is one. The integer equation $xy=143$ in the very same rectangle has two solutions, $(11,13)$ and $(13,11)$, giving parity zero. The other modular products differ by multiples of $M$. Preserving the small remaining length while excluding those other products is an unresolved step. The disjoint intervals of note 12 exclude them but generally lose the small remaining length.

## 7. Measurements

* [Exhaustive small masks](parity-cubes.csv) cover every pair of odd subcubes for $2\le k\le6$ and $r\in\{1,2,4,8\}$. There were 265,716 comparisons of the entire vector. Both the zero criterion and the short-series output matched enumeration.
* [Selected long masks](parity-periods.csv) give exact predicted periods for 42 cases of lengths 64, 256 and 2048. The table stores only one period per target, starting with residue 1. The corresponding 42 smaller examples at 10, 11 and 12 bits were independently enumerated. The large cases were computed by the theorem and were not brute-forced.
* [The factorization experiments](parity-bridge.csv) include calls with large $D$ relative to $k$. The method is exact there too, but the short-series cost guarantee in terms of $k$ alone does not apply.

The proof isolates a quantitative obstacle. For an odd box with both arguments below about $2^{k/2}$, its free masks have size at most $O(2^{k/2})$ as integers. In the ordinary-product case so does $w$, even after the cancellation. The required precision is then $2^{k-2}-O(2^{k/2})$. A fast procedure for the first few surviving terms by itself cannot compute the general factorization queries.
