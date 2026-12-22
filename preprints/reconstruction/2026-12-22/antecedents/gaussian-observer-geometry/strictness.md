# A geometric pairing strictly below mutual information

**Graviterra** · Michael J Reale, Ph.D. and ChatGPT Astra (AI)

**Local research note · 19 December 2026 · Written proof**

Let $Z,W$ be independent fair bits, $X=Z\land W$ and $Y=Z\lor W$. Write $[P,Q]$ for the rank pairing of the two positive unit-time indicator flags. Use bits for entropy and divide the natural-unit pairings and squared distances by $\log 2$. Put $h=h_2(1/4)=2-\tfrac34\log_2 3$.

**Theorem.** In every partition geometry with the hypotheses in §1,

$$
\boxed{\displaystyle
[X,Z]\le \frac h2-\frac18 = 0.2806390622\ldots
\quad<\quad I(X;Z)=h-\frac12=0.3112781244\ldots .}
$$

Thus the deficit is at least $(5-3\log_2 3)/8=0.0306390622\ldots$ bits. The upper bound is not claimed to be attained. The positive gap follows from $27<32$. The proof forces strictness for this particular pair in **every** such geometry. It does not construct a full arithmetic object. The existence result reported by [Ulam.ai, Theorem 5.6](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=15) is separate.

| $Z$ | $W$ | $X$ | $Y$ |
|---|---|---|---|
| 0 | 0 | 0 | 0 |
| 0 | 1 | 0 | 1 |
| 1 | 0 | 0 | 1 |
| 1 | 1 | 1 | 1 |

The two middle rows are distinguished by the **order** of the bits. Together $X,Y$ remember both values in sorted order. They lose half a bit per trial. The proof uses the ability to attach that lost information to either observer without changing a certain total flag.

## 1. Geometric assumptions and identities

Use the mixed-alphabet partition framework of [Ulam.ai, Definitions 2.6, 3.2 and 4.1](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=6). The following are the precise ingredients. Only binary supports of arbitrary finite sizes are needed.

* All partitions on the finite cubes are available. Relabeling the outcomes by any permutation preserves pairings and transports flags (O1). The positive indicator of a report ignores unused coordinates. A pair copied to fresh coordinates has the same pairing.
* Weighted chains have the entropy metric (O2). We use also the path of constant quantile $-1$ on the full entropy interval of a chosen support. For disjoint supports the two positive indicators add to the indicator of their joint report (O5). No arithmetic comparison or matrix replication axiom is used.
* We use the rank interpolation law for flags, including intermediate flags that need not be the images of reports. For flags $A,B$ write $A\boxplus B$ for twice their metric midpoint. With $\langle\cdot,\cdot\rangle$ the rank pairing, it gives

$$
\begin{aligned}
\|A\boxplus B\|^2&=\|A\|^2+\|B\|^2+2\langle A,B\rangle,\\
\langle A,A\boxplus B\rangle&=\|A\|^2+\langle A,B\rangle,\\
\langle V,A\boxplus B\rangle&\ge\langle V,A\rangle+\langle V,B\rangle.
\end{aligned}
$$

For the first two formulas add the scores in the two-flag law. For the third, use the squared midpoint inequality against $V$ and the midpoint norm formula. See the [rank interpolation proof, §1](https://github.com/graviterra/mathematics/blob/0cc34d52bac1640099691eba6b066c0f149d2532/preprints/gaussian-flags/absolute-independence/REDUCTION.md). Pairings are symmetric, with $2\langle U,V\rangle=\|U\|^2+\|V\|^2-d(U,V)^2$. Sums are commutative. We never assume general associativity.

Write $F_P$ for an indicator flag. Thus $\|F_P\|^2=H(P)$. If $Q$ refines $P$, then $[P,Q]=H(P)$ and $d(F_P,F_Q)^2=H(Q)-H(P)$. Any pair of positive reports has nonnegative pairing. Indeed, with $J$ their joint report, the chain law puts each flag a squared distance $H(J)/4$ from $\tfrac12 F_J$. Hence $d^2\le H(J)\le H(P)+H(Q)$. Reports on separate coordinate blocks pair to zero by the sum norm and ordinary entropy additivity.

### Pairing a sum with the full report

Let $T$ be the full indicator flag on a chosen finite support, and $\bar T$ the image of the constant negative quantile on that support. They are opposite, since $\|T\boxplus\bar T\|^2=0$. For any positive report $P$ on that support the chain law gives $\langle T,F_P\rangle=H(P)$ and $\langle\bar T,F_P\rangle=-H(P)$. If $S$ is **any parenthesized sum** of such indicators, then

$$
\langle T,S\rangle=\sum_P H(P).
$$

In fact the pairings against $T$ and $\bar T$ are each bounded below by the sums of their constituent pairings. These lower bounds cancel, and the two pairings add to at most $\langle T\boxplus\bar T,S\rangle=0$. This argument uses the negative quantile only on the designated support.

## 2. Reordering one independent coordinate

Suppose $A,B$ are positive indicators on one block with full flag $U$ and $D$ is the full flag of a separate block. Put $S=A\boxplus B$, $a=\|A\|^2$, $b=\|B\|^2$, $b_D=\|D\|^2$, $c=\langle A,B\rangle$. The full flag on both blocks is $T=U\boxplus D$. Applying the previous identity twice gives

$$
a+b=\langle S,T\rangle\ge\langle S,U\rangle+\langle S,D\rangle
=a+b+\langle S,D\rangle.
$$

The reverse sign follows by testing $A\boxplus B$ against $D$. Therefore $\langle S,D\rangle=0$.

Now put $R=S\boxplus D$, $R'=(A\boxplus D)\boxplus B$ and $q=\langle A\boxplus D,B\rangle$. By the two-flag identities,

$$
\|R\|^2=a+b+b_D+2c,\qquad \|R'\|^2=a+b+b_D+2q.
$$

Expand the first argument of $\langle R,R'\rangle$ by superadditivity. Then test $R'$ against $A,B,D$ respectively. The middle term is exact because $B$ is an outer summand of $R'$.

$$
\begin{aligned}
\langle R,R'\rangle
&\ge \langle A,R'\rangle+\langle B,R'\rangle+\langle D,R'\rangle\\
&\ge (a+c)+(b+q)+b_D
=\tfrac12(\|R\|^2+\|R'\|^2).
\end{aligned}
$$

Thus $d(R,R')^2=0$. Interchanging $A,B$ gives the other ordering as well.

Suppose a uniform $\ell$-bit label $D$ is independent of the **joint report** $(A,B)$, now using report names in place of their flags. All joint cells have sizes divisible by $2^\ell$, split equally by the label. Number the outcomes in each subcell to identify the original cube, by one permutation, with a product in which $A,B$ depend on the first block and $D$ is the second. Therefore on the original cube

$$
\mathcal R(D)=(F_A\boxplus F_B)\boxplus F_D
=F_{(A,D)}\boxplus F_B=F_A\boxplus F_{(B,D)}.
$$

The flag $\mathcal R(D)$ is unchanged by replacing $D$ with $D\oplus f(A)$ or with $D\oplus g(B)$. Indeed these labels remain uniform conditional on $(A,B)$, and the corresponding joint partitions $(A,D)$ or $(B,D)$ are unchanged. Apply the two replacements in succession. No other report needs to be held fixed during the temporary change of coordinates.

## 3. Recovering the order of the two coins

Take $m$ independent copies of the four rows, with strings $Z_m,W_m,X_m,Y_m$. Put $J_m=(X_m,Y_m)$ and append a separate uniform $\ell$-bit coordinate block $D_0$. Conditional on $J_m$, the set $S$ of positions where the coins differ is known. On these positions $Z_m$ is uniformly random, and on all others it is fixed. The same holds for $W_m$.

Take $\ell=\lfloor m/2-m^{2/3}\rfloor$ for large $m$. There exists an $\ell\times m$ binary matrix $L$ whose restriction to the columns $S$ has row rank $\ell$ except with probability $\epsilon_m=o(1)$. In a matrix of independent fair bits, any fixed nonzero row combination vanishes on $s$ specified columns with probability $2^{-s}$. Union bound gives failure probability at most $\min(1,2^{\ell-s})$. Since $|S|$ has mean $m/2$ and variance $m/4$, Chebyshev gives probability at most $m^{-1/3}$ that $|S|<m/2-m^{2/3}/2$. Above that threshold the failure estimate is at most $2^{-m^{2/3}/2}$. Averaging selects one fixed matrix.

Call a context good when the rank is full. Set

$$
D=\begin{cases} LZ_m &\text{on good contexts},\\
D_0 &\text{otherwise},\end{cases}
\qquad
D'=D\oplus LX_m\oplus LY_m .
$$

Every context gives exactly uniform $D$, including the exceptional contexts. The identity $X_m\oplus Y_m=Z_m\oplus W_m$ gives $D'=LW_m$ on good contexts. The two replacements of §2 give **the same flag** $R=\mathcal R(D)=\mathcal R(D')$ with $A=X_m,B=Y_m$. On the two sides we can therefore test the same $R$ using different labels.

We have $H(D\mid Z_m)\le 1+\ell\epsilon_m=o(m)$ by recording success or failure, then the label on failure. Likewise $H(D'\mid W_m)=o(m)$. For any reports $L_1,L_2$, triangle inequality via the joint report yields

$$
d(F_{L_1},F_{L_2})\le \sqrt{H(L_1\mid L_2)}+\sqrt{H(L_2\mid L_1)}.
$$

If $e=H(D\mid Z_m)$, then $H(Z_m\mid D)=m-\ell+e$. Squaring and using polarization gives

$$
[D,Z_m]\ge\ell-e-\sqrt{e(m-\ell+e)}=\ell-o(m).
$$

The same lower bound holds for $[D',W_m]$. In fact $(D',W_m)$ and $(D,Z_m)$ have the same ordinary distribution. Swapping the two strings preserves the good contexts, and on every bad context shifting the unused independent uniform label still gives a uniform label.

## 4. One flag tested in two ways

Set $k=[X,Z]$. Swapping the coins and complementing both shows that $[X,Z],[X,W],[Y,Z],[Y,W]$ are all $k$. Only their partitions matter. The estimate $[X_m,Z_m]\ge mk$ follows by expanding the sums on disjoint copies by superadditivity in both arguments. Diagonal terms are $k$ by relabeling and off-diagonal terms vanish. The same argument works for the other three pairs.

Let $T$ be the full report flag on all $2m+\ell$ bits. Its pairing with $R$ is exactly $2mh+\ell$ by §1. Compute a lower bound on this same quantity by expanding $T$ along its independent blocks. First use the expression for $R$ with $D$ against $Z_m$, then its expression with $D'$ against $W_m$. The auxiliary term is nonnegative by §1.

$$
\begin{aligned}
2mh+\ell=\langle R,T\rangle
&\ge\langle R,F_{Z_m}\rangle+\langle R,F_{W_m}\rangle+\langle R,F_{D_0}\rangle\\
&\ge [X_m,Z_m]+[Y_m,Z_m]+[D,Z_m]\\
&\quad+[X_m,W_m]+[Y_m,W_m]+[D',W_m]\\
&\ge 4mk+2\ell-o(m).
\end{aligned}
$$

Divide by $m$ and use $\ell/m\to1/2$. This proves $4k\le2h-1/2$. Finally, $H(X\mid Z)=1/2$, since one value of $Z$ fixes $X$ and the other leaves it fair. This proves the strict inequality.

## 5. A finite check that already forces a gap

For strictness alone, use $m=1024,\ell=448$. The union-bound average satisfies

$$
2^{-1024}\sum_{s=0}^{1024}\binom{1024}{s}\min(1,2^{448-s})<\frac1{20000}.
$$

This is a finite integer comparison. Multiply through by $2^{1600}$ and use the recurrence $\binom{1024}{s+1}=\binom{1024}{s}(1024-s)/(s+1)$. The left side evaluates to about $0.000049894775$. Then $e<33/32$ and $e+\sqrt{e(576+e)}<27$. Each of the two pairings with a corrected label exceeds $448-27$. The same comparison yields

$$
k<h/2-197/2048<h-1/2,
$$

since $3^{17}<2^{27}$ implies $h>55/68>827/1024$. Thus the comparison on at most 2,496 binary coordinates already precludes equality. This is an existence argument for a matrix. No particular matrix was searched or stored.

## 6. Interpretation and scope

The underlying four-row distribution is a classical example in the study of [violations of Ingleton's inequality](https://pure.york.ac.uk/portal/files/52889147/review_arXiv2.pdf#page=4), up to recoding the outputs. Here $I(X;Y\mid Z)=I(X;Y\mid W)=I(Z;W)=0$, while $I(X;Y)=2h-3/2>0$. The geometric deficit we force for $[X,Z]$ is at least one quarter of that last number. We did not assume an Ingleton inequality for rank pairings.

The [earlier information bounds](information.md) are consistent with the result. In particular $X$ and $Z$ have no nonconstant common deterministic report. The [elliptic examples](elliptic.md) realize the very same four rows. The global disjoint-support and relabeling assumptions matter. A model confined to the four outcomes alone need not obey this estimate.

This is a written derivation from the specified laws. The proof has no new Lean verification here. It neither proves a sharp value for $k$ nor asserts historical priority.
