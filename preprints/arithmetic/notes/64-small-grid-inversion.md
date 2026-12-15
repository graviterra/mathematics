# Recovering residue classes from unshifted floor parities

Research derivation • 14 December 2026

Here is a way to replace the very fine grid in [note 62](62-jump-recovery.md) by fractions with numerators and denominators **polynomial in the bit length**. The primes used as denominators may vary. The calculation is over $\mathbb F_2$ throughout. No estimate on a class number or hypothesis on primitive roots is used.

## 1. Statement

Fix odd $N>1$, and attach arbitrary bits $c_d$ to its positive divisors. For $0<x<N$ and a positive rational $z$ define

$$
 B(x)=\sum_{d\mid\gcd(x,N)} c_d,\qquad
 Q(z)=\sum_{0<x<N} B(x)\lfloor zx\rfloor .
$$

A term $c_N$ is invisible to $Q$. Set it so that $\sum_{d\mid N}c_d=0$. For an odd prime $\ell\nmid N$, write $s$ for the largest power of two dividing $\ell-1$ and $n_0$ for the least power of two at least $\ell$. Set

$$
 L=16s n_0,\quad D=L\ell,\quad M=L/4,\quad W=M/2 .
$$

**Theorem.** From $N,\ell$ and just $Q(a/D)$ for odd $1\le a<2D$ one can deterministically recover every bit

$$
 C_j=\sum_{d\equiv\pm j\bmod\ell}c_d,\qquad
                  1\le j\le(\ell-1)/2.                         \tag{1}
$$

Here $C_j$ denotes a residue count only within this note. The computation uses polynomially many bit operations in $\ell+\log N$, outside the answers. In particular $D<32\ell^3$, and for $\ell\equiv3\bmod4$ one has $D<64\ell^2$. The same theorem works for a list of pairs $(d,m)$ of positive odd integers with $dm\equiv N\bmod 4D$, if each term contributes $\sum_{0\le j<m}\lfloor adj/D\rfloor$ to the query and the sum of the coefficients is zero. This extension is useful for actually computing the linear transformation.

The significance is that the parity answers contain the distribution of the *divisors causing the weights*. The divisor labels were never supplied to the decoder. [Note 65](65-small-grid-factoring.md) gives the consequences for factoring, and [note 66](66-small-grid-audit.md) gives a shorter implementation and finite checks. Computing the input parities from an unfactored $N$ remains the central open step.

## 2. A lemma about losing a bounded number of coefficients

Let $n$ be a power of two. An array on a cyclic group of order $n$ and a second cyclic group $H$ is a polynomial in the group elements. In the first coordinate put $\delta=1+T$ for the generator $T$. This identifies its group algebra with $\mathbb F_2[\delta]/\delta^n$ since $T^n-1=(T+1)^n$. Reducing modulo $\delta^v$ for a power of two $v\le n$ folds the first coordinate modulo $v$, adding all entries with that residue. Use $h$ for the power of two dividing $|H|$ exactly.

Suppose the array $K$ folded to length $n_0\le n$ has rows spanning all of $\mathbb F_2[H]$. Then from a cyclic convolution $K A$ one can recover $A$ modulo $\delta^{n-h(n_0-1)}$ whenever the exponent is positive. This applies equally to correlations by first inverting the group coordinates of the unknown array.

**Proof.** Split $H$ as its odd component times a cyclic group of order $h$. Over a splitting field of characteristic two the odd part splits into distinct roots since its order is odd. In each component the second coordinate is now a ring in $\eta$ with $\eta^h=0$, where $\eta$ is one plus the generator of the order-$h$ component. Write $K=k+\eta J$. At each odd root, specializing $\eta=0$ is a nonzero linear functional on the row space, taking the identity to one. Thus $k$ has $\delta$-order at most $n_0-1$. If $K A=0$, also $K^h A=k^h A=0$. This forces every coefficient of $A$ in $\eta$ to be divisible by $\delta^{n-h(n_0-1)}$. The result descends to the original field. For computation solve the convolution equations over $\mathbb F_2$ by elimination and take any solution. There is no need to construct an extension field.

We use cyclicity of $(\mathbb Z/\ell)^\times$ and its quotient by sign. For completeness, in a finite subgroup of the multiplicative group of a field, combine the largest prime-power orders occurring in the subgroup by multiplying elements of coprime orders. The resulting element has order the exponent of the group. All the elements are roots of the power of this exponent minus one, so their number cannot exceed this order.

## 3. First inversion, from slopes to odd residue counts

For even $E$ let $b_E(x)=[x\bmod E\ge E/2]$, with least nonnegative residues. We want the vector

$$
 S_M(u,r)=\sum_{\substack{0<x<N\\(x\bmod M,x\bmod\ell)=\pm(u,r)}} B(x),
                     \qquad u\text{ odd},\quad r\bmod\ell .      \tag{2}
$$

In the extended version sum over the multisets of terms $x=dj$ with their coefficients. The signs in (2) change together.

For $E=D$ or $L$, differencing the two queries at $a/E$ and $(a+E/2)/E$ gives

$$
 \sum_x B(x)\lfloor x/2\rfloor+
                   \sum_{x\ {\rm odd}} B(x)b_E(ax).
$$

Indeed only an odd $x$ produces a half in $x/2$. We use odd $a$ between 1 and $E-1$, and for $E=L$ multiply the numerators by $\ell$ to return to denominator $D$. The unknown first term cancels when comparing two such differences.

For the mixed modulus $D$ specify $a$ by its residues $(v,c)$ modulo $(L,\ell)$ with $v$ odd and $c\ne0$. Subtract the difference for $(v,0)$. This is a correlation on the group

$$
 G_L=((\mathbb Z/(L/2))^\times\times(\mathbb Z/\ell)^\times)/\{\pm(1,1)\}
             \simeq C_{L/8}\times(\mathbb Z/\ell)^\times
$$

with kernel
$$
 K_L(u,r)=b_D(\operatorname{CRT}(u,r))+
              b_D(\operatorname{CRT}(u,0)).
$$

CRT in this display uses $(L,\ell)$. Replacing $u$ by $u+L/2$ toggles both terms. Negating both arguments also toggles both terms since the residues are odd and avoid 0 and $D/2$. Terms with $r=0$ are zero. These properties prove the correlation claim. Choose representatives with $u\equiv1\bmod4$ by changing both signs. The first factor is generated by 5 since $\nu_2(5^{2^j}-1)=j+2$ by successive squaring, and the number of such representatives in the first coordinate is $L/8$.

Folding the first coordinate to half length turns $K_L$ into $K_{L/2}$. Indeed add the values at $u$ and $u+L/4$. At fixed $r$ the CRT representatives differ by $D/4$ or $-D/4$, with the same direction for the term at zero. The exclusive-or of the upper-half indicator with its quarter translate is the half indicator at modulus $D/2$ up to a constant depending only on the direction. The two constants cancel.

At $L_0=8n_0$, take $0<u<L_0/2$ and $u\equiv1\bmod4$. Then the first indicator in $K_{L_0}$ tests

$$
       [(r-u)L_0^{-1}]_\ell\ \ge\ (\ell+1)/2 .
$$

The available $u$ cover every residue modulo $\ell$. The rows are therefore all translations of a fixed interval of length $(\ell-1)/2$ in the scaled variable $rL_0^{-1}$, each normalized by subtracting its value at zero. These rows span every vector vanishing at zero. In fact neighboring translations differ by a pair of endpoints at separation $(\ell-1)/2$, which generates the additive group modulo $\ell$. The endpoint pairs span the even-weight subspace on $\ell$ points. Subtracting the coordinate at zero from each coordinate maps this subspace bijectively to the vectors vanishing at zero, since the nonzero constant vector has odd weight.

Section 2 now applies with $n=L/8=2sn_0$ and $h=s$. The recoverable precision is at least $sn_0=M/4$. Folding gives (2) for $r\ne0$.

To obtain $r=0$, first recover the total over $r$. For the pure modulus $L$, compare the differences at multipliers $5v$ and $v$, reduced modulo $L$ before forming the differences. The kernel on $(\mathbb Z/(L/2))^\times/\{\pm1\}$ is $b_L(5u)+b_L(u)$. It has odd weight since on $u=5^j$, $0\le j<L/8$, the sum telescopes to $b_L(5^{L/8})+b_L(1)=1$. A polynomial with odd coefficient sum is a unit modulo $\delta^{L/8}$. Invert the correlation, fold to $M$ and subtract the known nonzero classes. No division by two of signed counts is involved.

## 4. The numerator disappears on taking the odd part

Use
$$
 {\cal A}=\mathbb F_2[Z]/(1+Z+\cdots+Z^{\ell-1}),\qquad
 R={\cal A}[V]/(V^M-1),\qquad X=ZV.
$$

The elements $1+X^d$ for $d$ prime to $\ell$ are invertible. Raising to the power $M$ gives $1+Z^{dM}$, coprime to the cyclotomic polynomial since no nontrivial $\ell$-th root has order dividing $dM$. Set
$$
 A(X)=\sum_d\frac{c_d}{1+X^d},\qquad
 B(X)=\sum_{0<x<N} B(x)X^x=(1+X^N)A(X).
$$
This is the sum of the geometric series for $x=dj$ starting at $j=0$, with the constant contributions canceling. It is valid for the extended pairs since $X^{dm}=X^N$. Inversion replaces $1/(1+X^d)$ by $1+1/(1+X^d)$, so $A(X^{-1})=A(X)$ by the zero total. Hence
$$
       B(X)+B(X^{-1})=(X^N+X^{-N})A(X).
$$

The coefficients at odd powers of $V$ on the left are exactly (2) assembled by their powers of $Z$, using a copy at both signs. On the right the factor $X^N+X^{-N}$ is odd in $V$ and invertible. Each $d$ is odd, and
$$
             \frac{1}{1+X^d}=\frac{1+X^d}{1+X^{2d}} .
$$
Consequently the even part of $A$ is $A^2$. The data give **the entire square** $A^2$ by dividing the odd part of the left side by $X^N+X^{-N}$. Squaring is an automorphism on $\cal A$, since $Z\mapsto Z^2$ permutes the powers and has inverse given by exponent $2^{-1}\bmod\ell$. Halve the even exponents of $V$ and apply the inverse on $\cal A$. This gives
$$
             A_W=\sum_d \frac{c_d}{1+Z^d V^d}
                        \quad\text{modulo } V^W-1,\qquad W=M/2 .
$$
The halving loses exactly the top cyclic coordinate in this operation. Squaring on the full ring $R$ is not injective.

## 5. Second inversion, from the square root to the divisor labels

Expand a single summand by the finite geometric identity
$$
     \frac{1}{1+Z^d V^d}
       =\sum_{j=0}^{W-1}\frac{Z^{dj}}{1+Z^{dW}} V^{dj}
                     \quad (V^W=1).
$$

Add coefficients at $V^x$ and $V^{-x}$ for odd $x$. The contribution is the kernel
$$
        J_W(j;Z^a)=\frac{Z^{aj}+Z^{a(W-j)}}{1+Z^{aW}},
   \quad j=[xd^{-1}]_W,\quad a=d\bmod\ell .
$$
The kernel is unchanged by either sign separately. Its values lie in the subspace of $\cal A$ fixed by $Z\mapsto Z^{-1}$. A basis is $Z^v+Z^{-v}$ for $1\le v\le(\ell-1)/2$, since $Z^1,\ldots,Z^{\ell-1}$ themselves form a basis. Substituting $Z^a$ permutes the basis by multiplying the labels by $a$ modulo sign.

These coefficient vectors are therefore a convolution on
$$
      ((\mathbb Z/W)^\times/\{\pm1\})\times
      ((\mathbb Z/\ell)^\times/\{\pm1\}),
$$
with rows $J_W(j;Z)$ and unknown entries given by the totals of $c_d$ at $(\pm d\bmod W,\ \pm d\bmod\ell)$, taking independent signs. Folding the first coordinate to half length gives $J_{W/2}$, by adding the expressions at $j$ and $j+W/2$ and canceling $1+Z^{W/2}$.

At $W_0=4n_0$ the odd representatives $0<j<W_0/2$ cover every residue modulo $\ell$. Put $h=W_0/2$. The row simplifies to
$$
        (Z^h+Z^{-h})^{-1}(Z^{j-h}+Z^{h-j}).
$$
Multiplication by this common invariant unit is invertible on the invariant subspace. Thus these rows span it. Section 2 applies with first length $W/4=sn_0/2$ and second group of 2-part $s/2$. We recover at least the constant term in $\delta$. This is the sum over the whole first coordinate, exactly (1).

Both inversions are linear computations of polynomial size. The intermediate label counts can contain collisions, and taking the final sum discards the dyadic labels completely. Retaining the dyadic coordinates **during** the two inversions is what lets the calculation work even when there is a linear dependency in the first layer.

## 6. Endpoints and scope

* When the original weights have known total $c$ rather than zero, toggle the coefficient of the invisible $d=N$ by $c$ before applying the theorem. Toggle the output at $\pm N\bmod\ell$ back by the same bit. If $c$ is unknown, the normalized list with that possible extra term still has a precise interpretation.
* The proof used only the congruence $dm\equiv N\bmod 4D$ in the extended case, together with oddness and the unit conditions. In this version the weighted multiset may be longer than $N$, and the same derivation holds.
* All sums over positions in the proof specify the oracle or a polynomial identity. The decoder uses residue arrays of size polynomial in $\ell$. A direct traversal of $0<x<N$ to implement the oracle can still cost exponentially many operations.
* The ordinary fact that a slope $a/D$ only reads the residue of $x$ modulo $2D$ gives one direction immediately. The converse proved here recovers signed residues of the **divisors** from those unshifted slope answers. No free additive shifts or counts on an arbitrary interval were assumed.
