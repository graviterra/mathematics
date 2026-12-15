# An external character of the hidden factors of a square relation

Research derivation • 15 December 2026

The question was whether an external reference could detect disagreement between hidden prime factors. **One bit per row suffices to certify some disagreements before calculating any convergent numerator modulo the input.** The bit is obtained from the small norm and the orientation of its prime factors. It gives an exact character of a hidden divisor, including when that divisor is large. The test can be silent on genuine disagreements. [Note 219](219-reference-matrix.md) gives the correction for several references.

This is a quadratic genus calculation. For context see [Stevenhagen on Rédei matrices, reciprocity and quadratic fields](https://arxiv.org/abs/1806.06250). The elementary derivation below specifies the observable, the orientation convention, its computation with composite residuals and the exact scope of the prediction. No historical priority or general complexity improvement is asserted.

## 1. A character visible before the final multiplication

Let $N>1$ be odd. Choose a prime $r\equiv1\bmod8$ with $\chi_r(N)=+1$, where $\chi_r$ denotes the Legendre symbol. Put $D=rN$. Use any primitive integer pairs $(x_i,y_i)$ with
$$
       q_i=x_i^2-Dy_i^2,\qquad \gcd(q_i,D)=1.
$$
For an odd prime $p\mid q_i$, $y_i$ must be a unit there. Choose one root of $D$ modulo $p$ as positive, consistently across all rows containing $p$. Call the other root negative, and set $b_{ip}=1$ if $x_i/y_i$ is the negative root, zero otherwise. The word negative just labels the second root. In the numerical checks using prime factors it means the larger representative.

Assign the sign
$$
 F_i=\left(q_i^{(r-1)/4}\bmod r\right)
          \prod_{\substack{p\mid q_i\\p\ {\rm odd}}}
             \chi_r(p)^{b_{ip}v_p(|q_i|)} .                       \tag{1}
$$
Read the first factor as $\pm1$. It equals $\chi_r(x_i)$ because $q_i\equiv x_i^2\bmod r$. At 2 no orientation is needed since $\chi_r(2)=1$.

Suppose a subset $J$ has $\prod_{i\in J}q_i=T^2$ with $T>0$. Write $X=\prod_{i\in J}x_i$ and $G=\gcd(X-T,N)$. Then
$$
                         \boxed{\ \chi_r(G)=\prod_{i\in J}F_i\ }.        \tag{2}
$$
Thus a product of signs equal to $-1$ proves $1<G<N$. If $N=pq$ for two distinct primes and both are nonsquares at $r$, the prediction is exact in both directions. If both are squares, every predicted sign is positive even when a split exists.

## 2. Proof

In the ordinary integer ring with a formal square root, form
$$
      \prod_{i\in J}(x_i+y_i\sqrt D)=A+B\sqrt D,
      \qquad A^2-DB^2=T^2,\qquad A\equiv X\bmod D.
$$
Let $c=\gcd(A,B)>0$. Then $c\mid T$. Set $(U,V,w)=(A,B,T)/c$. These integers satisfy $U^2-DV^2=w^2$ and $\gcd(U,V)=1$. Also $\gcd(U,w)=1$, since a common prime would divide $DV^2$ and $w$ is a unit at every prime of $D$.

First evaluate the character of the content $c$. For an odd $p\mid T$, the two roots of $D$ lift uniquely to every power of $p$ by solving one linear congruence per lift. The two evaluations at opposite roots have invertible change of coordinates at $p$ because twice the root is a unit. For each row divisible by $p$ precisely one evaluation vanishes modulo $p$, and it has valuation $v_p(|q_i|)$ since their product is $q_i$. Hence the two valuations of the full product are the two sums of row valuations according to orientation. Their minimum is $v_p(c)$. They sum to $2v_p(T)$, so **both have the parity of this minimum**. Either choice of orientation therefore gives the same total character. It follows that
$$
          \prod_{i\in J}F_i=\chi_r(A)\chi_r(c)=\chi_r(U).
$$
Here the congruence for $A$ and $\chi_r(c)^2=1$ were used.

At each odd prime power $p^e\parallel D$ we have $U\equiv\delta_p w\bmod p^e$ for exactly one sign $\delta_p$, since $w$ is a unit and the two differences are coprime away from 2. Therefore $\chi_r(U)=\chi_r(w)$ since $\chi_r(-1)=1$. Write $\delta=\delta_r$. If $V\ne0$, the product
$$
                    (U+\delta w)(U-\delta w)=D V^2
$$
shows that the first factor equals a sign times a power of two times a square times the product of the whole odd prime powers of $D$ whose signs are opposite to $\delta$. No odd prime occurs on both sides. The reference $r$ is absent from the first factor. Reducing it modulo $r$ gives $2\delta w$, whose character is $\chi_r(w)$. The product picked out from $N$ is either $G$ or $N/G$. Their characters agree because $\chi_r(N)=1$. When $V=0$ one has $w=1$ and all signs agree, which gives the same result. This proves (2) for arbitrary odd $N$, including powers.

## 3. Computing the bit without factoring the residuals

For [continued fractions](217-convergents.md), $q_i=(-1)^i Q_i$ and $x_i/y_i=P_i\bmod |q_i|$. Thus the entire prediction can use only $(P_i,Q_i)$, $N$ and $r$. A signed parity matrix $M$ has one column per row and coordinates for the sign and the valuation parity at each prime, including 2. Let $f_i=[F_i=-1]$. A certified split exists in the list precisely when
$$
    \operatorname{rank}\binom{M}{f}>\operatorname{rank}(M).
$$
Indeed this says exactly that $f$ is nonzero on $\ker M$. One binary solve $Mv=0,\ fv=1$ suffices to select a witness. Only that witness needs the modular numerator calculation. A failure of this rank test means this character has no witness in the list.

For small known primes use (1) literally. For arbitrary odd residuals, combine the [gcd refinement of note 214](214-square-kernel.md) with one root per entry. An entry $(a,m,s)$ means that the odd integer $a$ contributes to the row mask $m$, and $s^2=D\bmod a$. On collision with $(u,n,t)$ put
$$
 d=\gcd(a,u),\qquad e=\gcd(d,s-t).
$$
The roots are units and every prime power of $d$ divides exactly one of $s-t,s+t$. Thus $e$ and $d/e$ are coprime and $d/e$ is precisely the component with opposite roots. Flip the bits of $f$ indexed by $m$ if $\chi_r(d/e)=-1$. Replace the entries by
$$
       (a/d,m,s),\qquad(u/d,n,t),\qquad(d,m\mathbin{\rm XOR} n,t).
$$
This changes the first contribution on the shared part to the second orientation. At each prime it preserves (1) up to the freely chosen reference orientation. An initial unknown orientation can equivalently be viewed as the first root encountered at that prime. Changing the final choice adds a parity constraint to $f$, leaving its restriction to the kernel unchanged. Discard square entries and zero masks, which contribute nothing modulo two. Finite refinement terminates because each collision decreases the product of the active integer values by a factor of at least two. Pairwise coprime nonsquare survivors encode the exact remaining parity equations. This argument only needs gcds and the character of possibly composite integers.

## 4. A small example and the stress check

For $N=8149$ use $r=41$. The first and third convergents of $\sqrt{334109}$ give $(P,Q)=(578,25),(536,169)$. Both signed norms are negative squares. Their product is $65^2$. The orientation terms disappear and the two quartic residues are $1,-1$. The prediction therefore guarantees a proper divisor. Only now use the numerator recurrence. It gives $578$ and $106934$, whose product is $5836\bmod N$. Indeed $\gcd(5836-65,8149)=29$.

[The 18 runs](external-character.csv) used the first two eligible references in an ascending list for each of the nine prior stress inputs. Predictions were frozen before generating any numerator residues. All 8,078 basis predictions matched the character of the actual gcd, with 1,888 certified splits. There were 3,496 actual splits, leaving 1,608 unflagged. Five runs had a negative prediction, covering three distinct inputs. Four runs had zero kernel. Basis counts depend on the elimination convention. The rank criterion does not.

## 5. The remaining issue

Equation (2) is an observable of a hidden block before constructing the block. One can evaluate an individual bit and test a polynomial list in polynomial time. There is no proof that a polynomial list contains a negative dependency. Also, the character is quadratic. The 31 requested masses use order-five labels, so in this experiment one still has to extract sufficiently many whole prime powers to compute them. [Note 219](219-reference-matrix.md) measures how many independent separations the external characters certify.
