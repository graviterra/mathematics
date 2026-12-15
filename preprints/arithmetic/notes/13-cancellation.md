# Exact cancellation for products of binary subcubes

Research derivation • 14 December 2026

The parity problem in [note 12](12-parity-reduction.md) asks for a single entry of a vector indexed by the odd residues modulo $2^k$. This note gives an exact test for whether the **entire vector** vanishes, and if it survives, how many low bits of the target determine it. Only the free masks and the exponent enter the test. Fixed bits affect the surviving entries.

The calculation is in characteristic two. All steps are derived below. No claim of historical priority or formal verification is intended.

## 1. The formula

For an odd binary subcube $X$ write the free mask as $4a+2e$ with $e=0$ or 1. For $Y$ use $4b+2f$. Here $b$ is a mask, unrelated to the bit length notation in earlier notes. Put

$$
   L=2^{\nu_2(a+1)},\qquad K=2^{\nu_2(b+1)},\qquad m=2^{k-2},\quad k\ge2 .
$$

Thus $L$ is the value of the first missing bit of $a$ counted from the low end. Let $r$ be a power of two. Define two integers $w,\eta$ by the table.

| Condition | $w$ | $\eta$ |
|---|---|---|
| $r>1$ | $a+r(b+fK)$ | $e$ |
| $r=1$, $ef=0$ | $a+b$ | $\max(e,f)$ |
| $r=1$, $e=f=1$, $L\ne K$ | $a+b+\min(L,K)$ | 1 |
| $r=1$, $e=f=1$, $L=K$ | $a+b+2L$ | 0 |

**Cancellation and period theorem.** The vector of parities $P_k(X,Y,r;n)$ is zero for all odd $n$ if and only if $w\ge m$. Otherwise let $D=m-w$ and $H$ be the smallest power of two at least $D$. Then the answer depends only on $n\bmod 4H$. This is the smallest such power-of-two modulus among moduli at least 4.

More precisely, as an ordinary polynomial in $t$ over $\mathbb F_2$,

$$
  \operatorname{ord}_t\sum_{x\in X,y\in Y}(1+t)^{xy^r}=4w+2\eta .
$$

Here the order is the exponent of the first nonzero term. For $r=1$ this is exactly the first weight with an odd number of covers in the graph of note 12. When the two least missing bits agree, a whole set of would-be leading terms disappears.

## 2. Multiplication of odd residues

Use a formal symbol $[x]$ for an odd residue, with product $[x][y]=[xy]$ and coefficients in $\mathbb F_2$. The coefficient of $[n]$ in

$$
           \mu_X\mu_Y^r,\qquad \mu_X=\sum_{x\in X}[x],
$$

is the desired parity, since raising to a power of two distributes over a sum.

Every odd residue modulo $2^k$ is uniquely $(-1)^s5^j$ for $s\in\{0,1\}$, $0\le j<m$. Indeed $\nu_2(5^{2^h}-1)=h+2$ by induction using the factor $5^{2^h}+1$ of valuation one in the next squaring. Thus 5 generates all residues equal to 1 modulo 4. Negation supplies the rest. The exponent $j$ of a given normalized unit can be computed one bit at a time by modular squaring. At stage $h$, multiplying by $5^{2^h}$ toggles bit $h+2$ and preserves all lower bits.

Use $T=[5]+1$ and $\epsilon=[-1]+1$. The algebra is

$$
 \mathbb F_2[T,\epsilon]/(T^m,\epsilon^2).
$$

Both relations follow by squaring, and the $2m$ basis elements agree in number with the odd residues. We work at arbitrarily high precision by increasing $k$ and reducing back at the end. This amounts to power series in $T$ with $\epsilon^2=0$.

For an ordinary integer $z$, define $\lambda(z)$ by $5^{\lambda(z)}=1+4z$ at every finite precision. Its low bits are compatible. The map $z\mapsto\lambda(z)$ preserves the first bit of disagreement. Indeed if $z-z'$ has valuation $h$ then $(1+4z)/(1+4z')-1$ has valuation $h+2$. The squaring identity gives $\nu_2(\lambda(z)-\lambda(z'))=h$. All expressions involving such exponents below use just their finite binary prefixes.

## 3. A triangular change of coordinates

Write $u\subseteq a$ for bitwise inclusion, and take an integer $c$ with $c\mathbin{\&}a=0$, allowing negative $c$ by using its low residues. Set

$$
 R_{a,c}=\sum_{u\subseteq a}(1+T)^{\lambda(c+u)},\qquad R_a=R_{a,0}.
$$

**Triangularity.** The order of $R_{a,c}$ is $a$ and its leading coefficient is 1.

To prove this, the coefficient of $T^j$ in $(1+T)^s$ is the product of the bits of $s$ in the positions of $j$. This follows by writing the power as a product of $1+T^{2^i}$. A map preserving the first differing bit has output bit $i$ equal to input bit $i$ plus a Boolean function of lower bits. In multilinear Boolean polynomials, give bit $i$ weight $2^i$. The product of the indicated output bits has its top monomial at weight $j$ and all others of smaller weight. When summing over the submasks of $a$, a term must contain every free bit to survive. This requires weight at least $a$. At weight $a$ exactly the top monomial survives.

We also have the change of origin identity

$$
               R_{a,c}=\sum_{d\subseteq c} R_{a+d}.
$$

In additive coordinates the indicator of $c+\{u:u\subseteq a\}$ has generating polynomial $Z^c(1+Z)^a$. Expand $Z^c=(1+(1+Z))^c$ by its binary digits, then change basis by mapping each input $z$ to $(1+T)^{\lambda(z)}$. For a negative $c$, truncate its binary representation first. Triangularity makes every fixed precision stable.

## 4. A shift estimate with a controlled error

Let $J$ be a power of two absent from $a$. Define $E_J=(1+T)^{\lambda(J)}+1$. Its order is $J$, and its next possible term is at least $2J$. We need the stronger assertion

$$
           R_{a+J}=E_J R_a+O(T^{a+4J-1}). \tag{1}
$$

The notation $O(T^h)$ here means exact divisibility by $T^h$.

For each $u\subseteq a$ write $\delta(u)=\lambda(u+J)-\lambda(u)$. It is the exponent of $1+4J/(1+4u)$ in base 5. If $u,u'$ agree modulo $2^s$, then $\delta(u)-\delta(u')$ is divisible by $4J\,2^s$. This follows by subtracting the two fractions and using the loss of exactly two powers of 2 in passing to base-5 exponents. In particular $\delta(u)-\lambda(J)=4J\,g(u)$ where the low $s$ bits of $g$ depend only on the low $s$ bits of $u$.

Subtract $E_JR_a$ from the defining sum for $R_{a+J}$. The remaining expression is

$$
 (1+T)^{\lambda(J)}
 \sum_{u\subseteq a}(1+T)^{\lambda(u)}
                 \big((1+T^{4J})^{g(u)}+1\big).
$$

For $l\ge1$ the coefficient at $T^{4Jl}$ inside the last parentheses depends only on the lowest $\lfloor\log_2 l\rfloor+1$ bits of $u$. Its Boolean weight is at most $2l-1$. A term from degree $v$ in the other factor has weight at most $v$. Survival of the sum therefore requires $v+2l-1\ge a$. Thus $v+4Jl\ge a+(4J-2)l+1\ge a+4J-1$. This proves (1). In particular

$$
             R_{a+J}=T^J R_a+O(T^{a+2J}). \tag{2}
$$

## 5. Decomposing a cube

Write the fixed bits of $X$ as $4c+2s+1$. If bit 1 is free take $s=0$. Put $c'=\mathord{\sim}(a\mathbin{|}c)$, the bitwise complement in arbitrarily many low bits. Then

$$
 \mu_X=
 \begin{cases}
 R_{a,c}, & e=0,\ s=0,\\
 (1+\epsilon)R_{a,c'}, & e=0,\ s=1,\\
 R_{a,c}+R_{a,c'}+\epsilon R_{a,c'}, & e=1 .
 \end{cases}
$$

For the negative sign this uses $-(3+4z)=1+4(-1-z)$. Complementing bits permutes the free assignments.

When $e=1$ put $V=R_{a,c'}$, $A=R_{a,c}+V$. The origin identity shows $\operatorname{ord} V=a$ and $\operatorname{ord} A=a+L$. The $d=0$ terms in $A$ cancel. Exactly one of $c,c'$ has bit $L$, and every remaining nonzero index is at least $2L$. From (2),

$$
        \mu_X=V(S+\epsilon),\qquad
        S=A/V=T^L+O(T^{2L}).
$$

The quotient cancels the common $T^a$ before inverting a unit. It uses no division by a zero divisor. Apply the same construction to $Y$.

## 6. Proof of the table and period

For $r>1$, the $\epsilon$ term of $\mu_Y$ disappears on taking the power, leaving a scalar of order $r(b+fK)$. For $r=1$ and at most one free sign bit, the product also gives the indicated order immediately. With both free sign bits, after removing factors of total order $a+b$ the product is

$$
               S_XS_Y+\epsilon(S_X+S_Y).
$$

For $L\ne K$ the second component starts at $\min(L,K)$, strictly before the scalar. If $L=K$ both $S$ series equal $T^L$ modulo $T^{2L}$. The scalar starts at $2L$ and the second component starts no earlier. Thus the smaller of the orders of the scalar and $\epsilon$ parts is $w$. The table records $\eta=1$ exactly when only the second part achieves that minimum. Reduction modulo $T^m$ proves the zero criterion.

For a surviving vector, invariance under multiplication of the target by $5^H$ means that multiplication of the group element by $[5^H]+1=T^H$ gives zero. For a power of two $H$ this is equivalent to $w+H\ge m$. The subgroup generated by $5^H$ consists exactly of the residues equal to 1 modulo $4H$ by section 2. This proves both the period and its minimality among powers of two at least 4.

Finally send each $[x]$ linearly to $(1+t)^x$, reducing powers modulo $t^{2^k}$ at precision $k$. This is a **linear** change of basis. The image of $T^j$ has order $4j$ by the triangularity argument applied to the inverse map $u\mapsto(5^u-1)/4$ with variable $t^4$ and an overall factor $1+t$. Write that image as $(1+t)F(t^4)$, with $F$ of order $j$. The image of $\epsilon T^j$ is

$$
 (1+t)F(t^4)+(1+t)^{-1}F(t^4/(1+t^4)).
$$

The two leading contributions give order $4j+2$ since $(1+t)+(1+t)^{-1}=t^2/(1+t)$. The change in the argument of $F$ affects only degree $4j+4$ and above. Distinct basis elements thus have distinct leading orders. Taking sufficiently high precision proves the ordinary polynomial assertion.

## 7. Scale and limitation

For odd $x<2^{k-1}$ and odd $y<2^{k-2}$ with $r=1$, $k\ge5$, the table gives $w=m-2$, so only the residue modulo 8 matters. [Note 14](14-short-series.md) gives the actual parity. For the much smaller input boxes needed to enforce the integer equality in [note 12](12-parity-reduction.md), $m-w$ can instead be exponential in $k$. The period theorem alone does not compute the individual bit in that regime.
