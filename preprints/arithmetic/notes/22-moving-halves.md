# Moving both ends of the inverse count

[Note 20](20-translated-halves.md) identifies a sufficient bit for the factorization reduction. This note evaluates it in polynomial time along certain full lines of starting positions and reduces the first unresolved grid correction in two target classes to one unshifted half test. [Note 23](23-interpolating-cuts.md) gives a different way to remove an output shift by changing the input and target together.

## 1. Notation and a simpler general test

Take $B=2^h\ge8$, an odd $n$, and $f(x)=n/x\bmod 2B$ for odd inputs. As before, $I_s$ is $[s,s+B)$ taken cyclically modulo $2B$. Define
$$
 H_n(s,t)=\#\{x\in I_s:x\text{ odd},\ f(x)\in I_t\},\qquad
 \beta_n(s,t)=\lfloor H_n(s,t)/2\rfloor\bmod2.
$$
All starts for these two quantities can be rounded down to even integers since the arguments are odd. We use $\oplus$ for XOR.

A **single** translated output half and an arbitrary input interval are enough if one only knows ordinary parity. Specifically write
$$
 U_n(X;t)=\sum_{x\in X,\ x\text{ odd}}[f(x)\in I_t]\bmod2 .
$$
For $a\le b\le a+B$ and $c\le d\le c+B$,
$$
 \#\{a\le x<b,\ c\le y<d:xy\equiv n\bmod B\}\bmod2
       = U_n([a,b);c)\oplus U_n([a,b);d). \tag{1}
$$
The two halves differ exactly at $[c,d)$ and its translate by $B$. These are the two lifts of the required output interval. This eliminates any need to compute counts modulo four if input lengths can vary. The general values of $U$ are still unknown here.

For comparison, changing just the numerator cannot realize every translated output test by a linear combination at the same precision. For any odd multiplier $m$, the bits $[my\in I_0]$ and $[-my\in I_0]$ are complementary at every odd $y$. Any XOR of such bits and a constant has constant XOR at $y,-y$. The bit $[y\in I_2]$ fails this test at $y=1$ versus $y=3$ for $B\ge8$. The later interpolation also moves the input.

## 2. When the two moving boundaries agree

For an offset $c\equiv0\bmod4$, suppose
$$
              B\mid c(x(x+c)-n)\qquad\text{for every odd }x . \tag{2}
$$
This condition needs only three checks. The constant, first difference and second difference of $c(x(x+c)-n)$ at $x=1$ with step 2 are $c(1+c-n)$, $c(8+2c)$ and $8c$. Each must be divisible by $B$, and the expansion in $1,j,\binom j2$ at $x=1+2j$ proves sufficiency. For $B\ge64$ the condition is precisely $B\mid8c$ and $B\mid c(n-1)$ since $B\mid 8c$ implies $8\mid c$.

**Theorem.** Under (2), $\beta_n(s,s+c)$ is computable in polynomial time in $h$ for every even $s$ reduced modulo $2B$. The same is true on the reflected lines $t=-s-c$ if (2) holds with $-n$ in place of $n$.

For example, for $B\ge64$ the direct offsets can be all multiples of $B/2$ for any odd target, of $B/4$ for $n\equiv1\bmod4$, and of $B/8$ for $n\equiv1\bmod8$. The starts need not be grid points.

**Proof.** Increase $s$ and $t=s+c$ by two. The departing odd entries are $x=s+1$ and $x+c$. First move the input interval and then the output interval. Translation of either coordinate by $B$ flips its membership, and the inverse map is its own inverse. Thus
$$
 H_n(s+2,t+2)-H_n(s,t)=2-2p-2q,
 \quad p=[f(x)\in I_{s+c}],\quad q=[f(x+c)\in I_{s+2}].
$$
Consequently the second bit changes by $1\oplus p\oplus q$. Under condition (2),
$$
 f(x+c)\equiv f(x)-c+B\,\sigma(x)\pmod{2B},\qquad
 \sigma(x)=\frac{c(x(x+c)-n)}B\bmod2.
$$
Indeed the exact difference before reduction has an additional odd denominator $x(x+c)$, which disappears after dividing by $B$ and reducing modulo two. It follows that $p$ and $q$ compare the same base value $f(x)-c$ with the two successive halves $I_s$ and $I_{s+2}$, up to the flip $\sigma(x)$. Those halves differ on odd inputs precisely at $x$ and $x+B$. This yields the step identity
$$
 \boxed{\displaystyle
 \beta_n(s+2,s+c+2)\oplus\beta_n(s,s+c)
   = 1\oplus\sigma(x)\oplus[x(x+c)\equiv n\bmod B].} \tag{3}
$$

**Summing without walking.** From an even start $u$ through $m$ steps put $a=u+1$. The integer sum of the numerators of $\sigma$ divided by $B$ is
$$
 \frac cB\left(
 m a(a+c)+(2a+c)m(m-1)
 +\frac{2m(m-1)(2m-1)}3-mn\right).
$$
Use the whole numerator before dividing by $B$. The last bit of this integer gives the XOR of the $\sigma$ terms. The remaining term is a count over $[u,u+2m)$ of roots of
$$
                  (x+c/2)^2\equiv n+(c/2)^2\bmod B.
$$
The right side is odd. Lift at most four square roots as in [note 16](16-deep-coefficients.md), translate them back by $-c/2$ and use two floor divisions per residue to count its representatives in the interval.

**Starting value.** First solve the diagonal $c=0$ from $\beta_n(0,0)=[n\equiv1,7\bmod8]$ by [note 20](20-translated-halves.md) and (3). The reflection $y\mapsto-y$ gives
$$
 H_n(s,t)=B/2-H_{-n}(s,-t).
$$
The reflected interval on odd entries is the complement of $I_{-t}$. Since $4\mid B/2$, reflection flips the second bit exactly when the count is odd, known from its starts by note 20. Take $u=-c/2$ so that $u+c=-u$. Here the count is even, giving $\beta_n(u,u+c)=\beta_{-n}(u,u)$. From this value apply the sum of (3) for $m=((s-u)\bmod 2B)/2$ steps. This also explains the reflected lines in the theorem.

A displacement of at most $r$ from one of these lines can be handled by moving a single endpoint one odd input at a time, using the known bottom bit to recover the count modulo four before the moves. This has polynomial cost for polynomial $r$.

## 3. One unshifted observation for the first correction

Take $B=16L$, $16\mid L$ a power of two, $n\equiv1\bmod8$. Let $R$ be the XOR of the root-only answers in cells $(0,0),(0,1),(0,2)$ of [note 16](16-deep-coefficients.md) at modulus $B$. Let $A$ be the one remaining correction bit there. Then
$$
 \boxed{\displaystyle
 A= R\oplus1\oplus\beta_n(L,3L)\oplus U_n([L,3L);0).} \tag{4}
$$

Indeed the three cells together contain exactly one of the four-label orbit entries in row 0, at column 1. Their true XOR is $R\oplus A$. The prefix formula of note 20 gives the same XOR as
$$
       \beta_n(L,3L)\oplus\beta_n(0,L)
       \oplus\beta_n(0,3L)\oplus1 .
$$
Moving the output start from $L$ to $3L$ changes the count by $L-2U$ with $U$ the integer count underlying $U_n([L,3L);0)$, by symmetry of inversion. Since $4\mid L$, the two middle bits XOR to $U\bmod2$. Finally $3L-L=B/8$, so (3) computes the other second bit efficiently. This proves (4). For $n\equiv7\bmod8$, negate the target and reflect the output grid. Both the product and the root-only count are reflected since the two low fixed conditions exchange.

The new observation uses a single interval of consecutive odd inputs and a fixed output half. The earlier correction used a progression modulo 16 and a specified two-bit pattern on the output. Either can now be computed from the other with polynomial overhead for these two target classes. Neither is evaluated in polynomial time here.

## 4. Can the moving lines by themselves solve the correction?

For an aligned $H$ by $H$ grid at modulus $B=HL$, suppose we know the second bits on the lines in the theorem. Write $z_i=\beta_n(iL,0)$. For even $iL,jL$ the prefix formula of note 20 gives linear equations in $z_i,z_j$ and the unknown correction coefficients of note 16. Each compatible pair $(i,j)$ supplies one equation. We computed the increase of the binary rank when the correction columns are appended to the $z$ columns.

| $H$ | $n\bmod8$ | Compatible ordered endpoints | Rank in the $z$ columns | Increase with corrections |
|---:|:---:|---:|---:|---:|
| 16 | 1,7 | 145 | 15 | 0 |
| 16 | 3,5 | 89 | 14 | 0 |
| 32 | 1,7 | 305 | 30 | 0 |
| 32 | 3,5 | 185 | 28 | 0 |
| 64 | 1,7 | 625 | 60 | 0 |
| 64 | 3,5 | 377 | 56 | 0 |

The constant terms are known from the roots, the origin value and the endpoint carry. The ranks mean that if the axis bits are otherwise left free, the displayed linear equations alone do not determine any additional correction. A simultaneous flip of all axis variables in a connected component leaves these equations unchanged, so fixing $z_0$ does not change that conclusion. This is a statement about these equations, not about arbitrary algorithms using $n$.

[Replay instructions](REPLAY.md) cover 5,590,528 evaluations along the lines and 4,064 tests of (4).
