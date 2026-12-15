# Attach the external references after collecting a relation

Research derivation and replay • 15 December 2026

[Note 221](221-composite-references.md) made the attainable observation space explicit. Its common discriminant can be expensive. Here one can keep the original quadratic field, keep any saved relation in it, and choose the references afterwards. A single list of random seeds works for all the relations even though their auxiliary moduli can differ.

## 1. The identity

Let $N>1$ be odd, $D=hN$ with $h>0$ and $\gcd(h,N)=1$. Let
$$
         A^2-D B^2=T^2,\qquad T>0,\qquad \gcd(T,N)=1.
$$
For example $A+B\sqrt D$ is the product of the quadratic elements of a positive square relation. Put $G=\gcd(A-T,N)$. Fix a seed $s\equiv1\bmod8$ with Jacobi symbol $J(N,s)=1$. Following the notation of note 221, define
$$
 E=8hT,\quad j=((s-1)E^{-1}\bmod N),\qquad R=1+Ej ,
$$
using the least nonnegative representative. Then $R\equiv s\bmod N$ and $R\equiv1\bmod 8hT$. By [quadratic reciprocity](https://crypto.stanford.edu/pbc/notes/numbertheory/quadrecip.html), $J(G,R)=J(G,s)$, and every prime dividing $2hT$ has positive character at $R$.

Take $a$ to contain **the full prime powers of $R$ at primes dividing $A-T$**, and put $b=R/a$. Compute $a$ without factoring. Start with $a=\gcd(R,A-T)$ and $b=R/a$. While $g=\gcd(a,b)>1$, replace $(a,b)$ by $(ag,b/g)$. Every pass reduces $b$ by at least two and keeps exactly the original prime support of $a$. The result satisfies
$$
     \boxed{\ J(G,s)=J(A-T,b)\,J(A+T,a)\,J(D,a)\ }.                  \tag{1}
$$
Each Jacobi symbol is on units. Only $A\bmod R$ is needed. The same formula covers $R=1$ with empty symbols equal to one.

### Proof

First suppose $B\ne0$. In $(A-T)(A+T)=D B^2$ the two factors have a common prime only if it divides $2T$. Consequently, at every prime outside $2hT$, the parity of the valuation in $A-T$ is exactly that in $G$. This uses the whole valuation of $N$ at the selected prime because $T$ is a unit there. The sign of $A-T$ is immaterial at $R\equiv1\bmod4$.

When $A-T$ is a nonunit at $R$, replace it locally on $a$ by $D(A+T)$. This replacement has **the same rational square class** since
$$
                      \frac{D(A+T)}{A-T}
                         =\left(\frac{A+T}{B}\right)^2.
$$
Both representatives have the sign and squarefree part of a common signed integer $W$. A prime of $R$ cannot divide $W$, since one representative is a unit at that prime. The discrepancy between $W$ and $G$ up to sign and squares is supported on $2hT$, all of whose primes have positive character at $R$. Thus
$$
  J(A-T,b)J(D(A+T),a)=J(W,b)J(W,a)=J(W,R)=J(G,s).
$$
When $B=0$, either $A=T$ so $a=R$ and the right side is $J(2TD,R)=1$, or $A=-T$ so $b=R$ and it is $J(-2T,R)=1$. These agree with $G=N$ and $G=1$, respectively.

## 2. Reading the identity on a saved search

Suppose the only supplied data are $N$, $h$, a list of continued-fraction steps and the external seeds. Compute the signed norms from the complete quotients. Verify that their product is a positive square and compute $T$. Construct $R$ separately for each seed. Evaluate the usual convergent recurrence for $x_i,y_i$ modulo $R$ and multiply the selected pairs modulo $R$ using
$$
            (u,v)(x,y)=(ux+Dvy,uy+vx).
$$
The scalar coordinate is $A\bmod R$ and the second coordinate permits an independent norm check. Equation (1) then supplies the label before any gcd of a numerator difference with $N$ is used. During the replay we retained full individual convergents across seeds for convenience and reduced every selected pair before multiplication. We never needed the full product of the quadratic elements.

Changing the representative of any numerator modulo $N$ by a sign can complement the final block. The accepted character of a complement is unchanged. This explains why the signs agree with [note 217](217-convergents.md), where the smaller of the two representatives was used.

For any common seed list, evaluations on a kernel basis determine the signature of every combination by XOR. The relation-specific lift does not change the observed character on divisors of $N$. Thus on the spanning event in note 221 and squarefree $N$, an observer can compute the exact dimension of the sign image modulo global sign for any collection of such relations. The relations may individually use different $h$. Each must admit its own quadratic identity as above. Multiplying arbitrary rows from different fields into a single positive square does not automatically give such an identity.

## 3. Checks and limitations

[The replay table](detached-references.csv) covers six first dependencies and five first splits using one multiplier per relation from the earlier searches. The seed list depended only on the input. Across all 55 individual labels the predicted symbol matched the stored gcd. The six initial triples had zero signatures and all five splitting examples had nonzero signatures. Six evaluations needed to switch representatives on a proper part of the reference. One evaluation in the first triple at $h=61$ required saturation beyond the initial gcd. This exposed an error in a draft that assumed the two pieces of the initial gcd decomposition were coprime. The table was regenerated with the corrected procedure.

For the 127-bit split, $T$ had 18,863 bits and the five lifts had 18,989 to 18,992 bits. The resulting signature was one in the low-bit-first convention. This was a check on an already selected witness. In that example a direct gcd is substantially simpler. The lift provides a separation between the choice of external labels and the arithmetic producing the relation, with no claimed speed advantage.

The time for the lift and its evaluation is polynomial in the explicit relation data, with $\log R=O(\log N+\log h+\log T)$. A compressed description whose positive square root has exponential bit length is outside that claim. The calculation still needs a usable relation and its square root. It neither supplies the missing relation from the integer alone nor establishes an efficient direct order-five average.

### Separate algebraic controls

[The second check](detached-controls.csv) built 1,645 identities using known whole blocks solely for validation. For $g\mid N$ a product of whole prime powers, set $U=g u^2$, $V=h(N/g)v^2$ and $(A,B,T)=c(U+V,2uv,|U-V|)$. Include $A=\pm T$ and $B=0$ separately. This deliberately covers nonprimitive data. The check computed the saturated factor directly as $\gcd(R,(A-T)^{\operatorname{bitlength}(R)})$ by modular exponentiation. Every prime exponent in $R$ is at most the chosen exponent, which proves the shortcut.

All 13,160 evaluations matched. These included 7,056 with even $h$, 2,192 on inputs with repeated prime factors and 1,024 with $B=0$. There were 195 proper mixed decompositions and 26 cases where the ordinary initial gcd was insufficient. These counts overlap. The constructed identities provide no evidence about the difficulty of finding suitable relations.
