# Public exponentiation applies a hidden vector of divisor sums

For arbitrary $N$ we can generate a translation on an explicitly computable map of integer vectors. The entries of the translation are signed divisor sums. The largest entries reveal small-prime residues. The operation that applies the translation needs just an ordinary $N$th power. Knowing its action and reading its coordinates are different tasks.

## 1. An exact identity through prime powers

Fix any $r>1$ coprime to $N$ and use $A_N=(\mathbb Z/N)[X]/\Phi_r(X)$, with $\sigma_a(X)=X^a$ for $a\in G=(\mathbb Z/r)^\times$. The tests below use odd prime $r$. All identities hold on the abelian group of units of $A_N$. In the group ring of $G$ write $[a][c]=[ac]$, and for an integer vector $z$ put
$$
             \Psi_g(z)=\prod_{a\in G}(\sigma_a g)^{z_a}.
$$
Thus a sum in the group ring acts by multiplication on $g$. A product in the group ring acts by composition of the corresponding homomorphisms. A tuple of units is allowed. For odd prime $r$ the single element $1+X$ is always a unit since $\Phi_r(-1)=1$.

Define in the proof
$$
 P=N\prod_{p\mid N,\ p\ {\rm prime}}\left([1]-\frac{[p]}p\right),
 \qquad W=N[1]-P .
$$
All coefficients are integers. Expanding gives
$$
           W_a=\sum_{\substack{d\mid N,\ d>1\\d\equiv a\bmod r}}
                             -\mu(d)\,\frac Nd,                 \tag{1}
$$
where $\mu$ is the Möbius function. Only squarefree $d$ contribute. The sum of the coordinates is $N-\varphi(N)$.

**Translation identity.**
$$
       \boxed{\Psi_g(W)=g^N,\qquad
              \Psi_g(z+W)=g^N\Psi_g(z)\quad\text{for every }z.}  \tag{2}
$$
In particular applying the hidden shift to an observed point is a public operation. We never have to generate the entries in (1) to apply (2).

**Proof.** If $p^e\parallel N$, reduce first modulo $p$. For every unit $u$ we have $u^p=\sigma_p u$. Therefore $(p[1]-[p])$ sends $u$ to an element congruent to 1 modulo $p$. The $p^{e-1}$th power of such an element is 1 modulo $p^e$, by the binomial expansion at each step. In the group ring,
$$
              P=\frac{N}{\operatorname{rad} N}
                         \prod_{p\mid N}(p[1]-[p]).
$$
The scalar multiplier contains $p^{e-1}$ for each prime. All the operators commute. Hence $P$ sends every unit to 1 in every primary component and therefore modulo $N$. This proves (2), including repetitions. The unexpanded product over primes is used only in this proof.

For $N=pq$ the shift is $q[p]+p[q]-[N]$. Moving the last known term to the other side gives (5) of [note 36](36-collision-maps.md). For $N=45$ the shift is $15[3]+9[5]-3[15]$. At $r=7$ the last coordinate is 1 modulo 7 and the coefficient sum is $21=45-\varphi(45)$.

## 2. Why coarse coordinates suffice

Remove small prime factors by trial division. For the remaining composite, again denoted $N$, let $P_0$ be its least prime, $D_0=N/P_0$, and $b$ its bit length. Suppose $P_0>128b^2$. Separate the singleton terms of (1) as
$$
             W=V+E,\qquad V=\sum_{p\mid N}\frac Np[p].
$$
The $\ell^1$ norm of $E$ is at most the sum of the absolute weights of products of two or more distinct primes. There are at most $b$ primes, so
$$
 \|E\|_1\le N\sum_{k\ge2}(b/P_0)^k\le
        \frac{2b^2 N}{P_0^2}<D_0/64,\qquad
 \|W\|_1\le 2b D_0.                                             \tag{3}
$$
Coincident residues can only reduce this error bound. The singleton terms in the same bucket have positive sign.

Try dyadic scales $A=1,2,\ldots,2^b$ by doubling. At least one has $D_0\le A<2D_0$. For this scale, if $\widehat W_a$ has error at most $A/16$, the threshold $\widehat W_a\ge A/4$ has two properties.

1. The residue of $P_0$ is certainly selected when measured, since $W_{P_0\bmod r}\ge63D_0/64$.
2. Every selected position contains a prime divisor. A position with none has $|W_a|\le D_0/64$.

This remains true if only some positions have estimates and the rest are left off the lists. It is enough to retain the least prime at a sufficient fraction of the fields. On incorrect scales we can discard oversized lists. A recovered factor is always verified. No prior knowledge of $P_0$ is used by the scale search.

## 3. A precise recovery threshold on a batch

Fix an inverse-polynomial fraction $\eta>0$ with $\eta\le1$. Let $n=\lceil 2b/\eta\rceil$. Take successive odd primes $r\nmid N$ until their product $Q$ satisfies
$$
                  \log_2 Q>2n(b+1)/\eta.
$$
Check gcds along the way. A proper gcd already succeeds. This produces polynomially sized primes and a polynomial number of them by the elementary prime estimate in note 30. Use integer or rational upper bounds for the threshold in an implementation.

At each prime let $L_r$ be the retained list, with at most $b$ entries. Pad to degree $b$ by multiplying $\prod_{a\in L_r}(Z-a)$ by an appropriate power of $Z$. Combine by Chinese remaindering to a monic $F$ of degree $b$ modulo $Q$. Suppose the product of primes where $P_0\bmod r$ occurs exceeds or equals $Q^\eta$. Then
$$
                 J=\gcd(F(P_0),Q)\ge Q^\eta .
$$
Apply section 1 of [note 30](30-mixed-residues.md) with the single polynomial $F$, multiplicity 1, scale $N$, and dimension $n$. The base-two logarithm of its norm bound is
$$
 \frac12\log_2 n+\frac{n-1}4+\frac bn\log_2 Q+
                         \frac{n-1}2\log_2 N
         \le n(b+1)+\frac\eta2\log_2 Q <\log_2 J.
$$
The output polynomial has the exact root $P_0$. Rational polynomial factorization and verification finish the split. This proof works if erroneous lists of size at most $b$ occur in all the other fields.

If such splits are available for every residual composite, use [deterministic primality testing](https://doi.org/10.4007/annals.2004.160.781) on the recursion tree and the [digit calculation](01-signatures.md) at its leaves. That would decide all input pairs, retaining the original indices.

## 4. Evidence and scope

[The shift checks](orbit-shifts.csv) cover 264 inputs and 1,753 combinations of input and field, including repeated factors and the two all-negative examples of note 07. We evaluated the two sides of the cleared identity (2) at $g=1+X$. The public side used only $N$. The comparison side generated (1) from the known primes. Every equality held and 124 fields combined at least two prime residues. The exact threshold selected the least prime's residue in all 1,753 cases, including many where the asymptotic sufficient inequality (3) did not apply. Six large inputs, with 144 fields, meet the stated least-prime condition.

Equation (2) gives an accessible operator for every input, even when all pair observations fail. A finite group can have multiple exponent descriptions for the same element. The identity does not imply that $W$ is the unique description or that it can be extracted. [Note 38](38-public-shift-readout.md) describes one quantitative way the operator could suffice without fully inverting the map.
