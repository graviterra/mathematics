# The second bit of a count in two translated halves

Let $B=2^h$ with $h\ge3$. All intervals are half open. For any integer $s$ let $I_s$ be the interval $[s,s+B)$ reduced cyclically modulo $2B$. For odd $n$ put
$$
 H_n(s,t)=\#\{x\in I_s:\ x\text{ odd},\quad n x^{-1}\bmod 2B\in I_t\}.
$$

Consider a machine that returns only
$$
                     \beta_n(s,t)=\left\lfloor H_n(s,t)/2\right\rfloor\bmod2 .
$$
Every call has exactly $B/2$ candidate odd inputs. No varying width, extra exponent or supplied factorization is part of the question.

**Result.** Four calls recover the parity of an ordinary modular product in arbitrary intervals modulo $B$. This remains true with wraparound. Together with [note 21](21-ordinary-products.md) it gives a sufficient one-bit computation for general classical factorization and hence for the dyadic binomial decision. The reduction is polynomial in the input bit length. The machine itself has not been constructed in polynomial time.

## 1. The bottom bit is elementary

For nonnegative integer starts, including starts beyond $2B$, one has
$$
  H_n(s,t)\equiv \lfloor s/2\rfloor+\lfloor t/2\rfloor\pmod2. \tag{1}
$$
In the unshifted square, exchanging the two factors cancels every pair of different entries. The remaining roots of $x^2=n\bmod2B$ in $[0,B)$ are either zero or two in number, by the square-root calculation in [note 16](16-deep-coefficients.md). Increasing the first start by one drops $s$ and adds $s+B$. If $s$ is even neither contributes. Otherwise their images differ by $B$ modulo $2B$, so exactly one image belongs to the second half interval. This flips the count parity. Exchanging the coordinates proves the other shift rule. There are $\lfloor s/2\rfloor$ odd integers below $s$.

At the origin even the second bit is known. For $h\ge3$, $H_n(0,0)\equiv 2[n\equiv1,7\bmod8]\bmod4$. The roots contribute two when $n\equiv1\bmod8$. All other solutions occur in pairs and the unordered parity at one extra bit is $[n\equiv7\bmod8]$ by [note 17](17-unordered-lifts.md).

## 2. Independent translations expose the rectangle

Take $0\le a\le b\le a+B$ and $0\le c\le d\le c+B$. Define
$$
 P=\#\{a\le x<b,\ c\le y<d: xy\equiv n\bmod B\}.
$$
Use the four-corner difference
$$
 \Delta H=H_n(b,d)-H_n(b,c)-H_n(a,d)+H_n(a,c).
$$
Then
$$
 \boxed{\Delta H\equiv 2P\pmod4.} \tag{2}
$$

**Proof.** In the ring of integer-valued functions on residues modulo $2B$,
$$
 1_{I_b}-1_{I_a}=1_{[a+B,b+B)}-1_{[a,b)}
$$
with intervals interpreted cyclically. The analogous identity holds in the second coordinate. Multiply the identities and sum over the modular hyperbola $xy\equiv n\bmod 2B$. For each pair of odd integers from the small rectangle, translating just one entry by $B$ adds $B$ to the product modulo $2B$. Translating both preserves it. Thus if the original product is $n\bmod2B$ the contribution is $+2$. If it is $n+B\bmod2B$ the contribution is $-2$. All other products give zero. The two signs coincide modulo four. This proves (2) even if the two lifts both occur in the small rectangle.

In particular one never needs the integer counts. For each of the four terms use (1) and twice the supplied bit $\beta$ to obtain its residue modulo four. Reduce the signed difference to 0 or 2 and divide by two. Direct division of four independently rounded counts could lose a carry from their bottom bits.

For a prefix starting at zero on both axes the carry term is particularly simple. Writing $u=\lfloor b/2\rfloor\bmod2$ and $v=\lfloor d/2\rfloor\bmod2$, the answer is
$$
 P\bmod2=\beta_n(b,d)\oplus\beta_n(b,0)\oplus
          \beta_n(0,d)\oplus\beta_n(0,0)\oplus uv.
$$

## 3. Exact product searches and arithmetic progressions

For an odd $K>1$ let $T=\lfloor\sqrt{K-1}\rfloor$. Let $m$ be any odd positive integer, and $0\le c<m$. We want the parity of the divisors $y$ of $K$ with $1\le y\le T$ and $y\equiv c\bmod m$. Choose any power of two $B>\max(KT,K,4)$, for instance $2^{2\operatorname{bitlength}(K)+1}$.

Write $y=c+mz$ with
$$
    z_0=\left\lceil(1-c)/m\right\rceil,\qquad
    z_1=\left\lfloor(T-c)/m\right\rfloor+1 .
$$
If $z_0\ge z_1$ return zero. Set $w=c m^{-1}\bmod B$ and $n=K m^{-1}\bmod B$. Apply (2) to
$$
      0\le x<K+1,\qquad w+z_0\le y'<w+z_1 .
$$
The congruence $xy'\equiv n\bmod B$ becomes $x(c+mz)\equiv K\bmod B$ on multiplying by $m$. The product lies between zero and $KT<B$. Hence it equals $K$ as an integer. In particular zero cannot contribute. Every eligible divisor has exactly one partner $x=K/y$. The progression step has disappeared entirely from the requested count. The bit lengths of all inputs are polynomial in those of $K,m$.

## 4. A finite example where cancellation matters

Take $K=45^2=2025$, $T=44$, $m=11$ and $c=9$. The possible $y$ values are $9,20,31,42$. Only 9 divides $K$. With $B=131072$ the reduction gives $n=35931$, $w=59579$ and the following four counts, calculated by enumerating the half intervals.

| $s$ | $t$ | $H_n(s,t)$ | Bottom bit | Second bit |
|---:|---:|---:|---:|---:|
| 0 | 59579 | 32689 | 1 | 0 |
| 0 | 59583 | 32689 | 1 | 0 |
| 2026 | 59579 | 32624 | 0 | 0 |
| 2026 | 59583 | 32626 | 0 | 1 |

The signed difference is 2. The isolated divisor has $\gcd(9,45)=9$. Each of the four original counts concerns 65,536 odd candidate inputs.

## 5. What a separated formula would cost

Fix any odd target $n$ in advance. Put $m=B/2$ and form the binary matrix $F_{ij}=\beta_n(2i,2j)$ for $0\le i,j\le m$. In this section sums of bits are in $\mathbb F_2$. Define its adjacent differences in both directions by
$$
 E_{ij}=F_{ij}+F_{i+1,j}+F_{i,j+1}+F_{i+1,j+1},\qquad 0\le i,j<m.
$$
Let $J$ be the $m$ by $m$ all-ones matrix and let $P$ be the permutation matrix with
$$
           P_{ij}=[(2i+1)(2j+1)\equiv n\bmod B].
$$
Then
$$
                       \boxed{E=J+P,\qquad E^2=I.}
$$

Indeed the corresponding rectangle in (2) has one odd possibility in each coordinate. Its parity is $P_{ij}$. The bottom bits of the four counts alternate in a checkerboard by (1). Their signed difference is $2$ or $-2$, both giving 1 after division by two and reduction modulo two. The other contribution is precisely $E_{ij}$. This proves the first equality. The inverse permutation is an involution, so $P^2=I$. We have $PJ=JP=J$ and $J^2=mJ=0$ because $m$ is even. Squaring proves the second equality.

It follows that the least $R$ for a formula on this grid of the form
$$
 F_{ij}=a(i)+b(j)+\sum_{\nu=1}^R f_\nu(i)g_\nu(j)
$$
is **exactly $B/2$**. Differencing kills the two one-variable terms and sends each product to a matrix of rank at most one. But $E$ has rank $m$. For the matching upper bound, recover $F$ from its first row, first column and the sums of $E$ over prefixes. Summing one row of $E$ at a time gives $m$ separated products.

This is an exponential requirement in the bit length for this particular kind of formula, even with unrestricted one-variable functions and a fixed odd target. It gives no general lower bound for algorithms that combine both endpoints. A permutation matrix itself can have full rank and still have an easy entry test.

## 6. Scope and checks

The algebra behind (2) only needs a map satisfying $f(x+B)=f(x)+B\bmod2B$ on the odd inputs. The bottom-bit formula additionally used the inverse permutation and its symmetry. For this permutation, $n/(x+B)\equiv n/x+B\bmod2B$ follows directly by expansion or multiplication. The high bit of the output is therefore paired across the two lifts of any input.

The counts resemble questions about where a modular inverse falls relative to a partition. For example [Pinner and coauthors on the parity of powers modulo a prime](https://math.k-state.edu/about/personal/pinner/lehmer11.pdf) discuss Lehmer's problem for opposite parities. Here the modulus is a power of two, the halves can move independently and the target is an exact bit of the cardinality. The proof above is elementary and uses no distributional estimate.

The [replay guide](REPLAY.md) gives 19,349,112 tests of (1) and (2) using prefix rectangles, 4,096 more with general starts and 248 direct checks of the matrix identity. There were no discrepancies. In particular the conclusion is an exact reduction, with no claim that sampling the halves yields enough precision.
