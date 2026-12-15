# A failed order search still supplies modular roots

Research derivation • 15 December 2026

[The auxiliary-prime search](236-auxiliary-character.md) had 90 unsuccessful order searches out of 108. Each miss left a list of reduced forms. **Every nonidentity table position gives a modular root, even with no collision anywhere in that table.** This turns separate unsuccessful searches into one congruence-of-squares calculation across fields. On these same controls [one value per position](239-pooling.md) resolves seven inputs, and [up to three values](240-companions.md) resolve all nine.

## One square, with no class order

Use the conventions of [note 229](229-reduced-powers.md) with odd $N$ and discriminant $-M=-kN\equiv1\bmod4$. No primality assumption on $k$ is required here. Suppose $(a,B,c)$ represents a primitive class $H$ and $a$ is a unit modulo $N$. Put
$$
 g=\gcd(a,B),\qquad A=a/g,\qquad C=B-2A\big(c(B/g)^{-1}\bmod A\big).
$$
Use zero for the parenthesis at $A=1$. The unreduced square has leading coefficient $A^2$ and middle coefficient $C$. In the composition formula choose $xa+yB=g$. With $u=(B-1)/2$ the identity $u^2-(M+1)/4=uB-ac$ gives the new offset $u-yAc$ modulo $A^2$. This proves the formula since $y$ inverts $B/g$ modulo $A$.

The square form modulo $N$ is the square of the **linear** form with coefficients
$$
       (s,t)=(A,C/(2A))\pmod N .
$$
Indeed $C^2+M$ is four times the product of the outer coefficients. Carry $(s,t)$ as the form is reduced. Centering the middle coefficient by subtracting $2ja'$ at current leading coefficient $a'$ sends $(s,t)$ to $(s,t-js)$. A swap sends it to $(t,-s)$. A final sign tie may reverse the second coefficient and preserves the first. Thus, for the reduced form $H^2=(f,m,d)$ one obtains
$$
        s^2\equiv f\pmod N .
$$
With $f$ a unit, reset $t=m/(2s)$ to fix the final sign convention. For **every** integral pair $(u,v)$,
$$
        (su+tv)^2\equiv f u^2+muv+d v^2\pmod N .                 \tag{1}
$$
The initial inverse is well-defined since $A\mid a$. A nonunit leading coefficient can give a proper gcd. In the tested range $3k<N$ all reduced leading coefficients are below $N$. If using a larger multiplier, separately handle the case of gcd equal to $N$. The algebra also works at that larger multiplier whenever the indicated coefficients are units.

## How the old table supplies the half

In [the two-stage test](235-residual.md), put $b=\operatorname{bitlength}(N)$, $B_0=b^2$ and
$$
 A_0=2^{\operatorname{bitlength}(M)+2}
      \operatorname{oddpart}(\operatorname{lcm}(1,\ldots,B_0)).
$$
The starting class was $J=I^{A_0}$. Use $D=I^{A_0/2}$ with $D^2=J$. Table positions $J^h$ have explicitly known halves $D^h$ for
$$
 h=1,\ldots,B_0-1,\quad B_0,2B_0,\ldots,B_0^2 .
$$
There are $2B_0-1$ positions. We keep only tables where the order search failed. Their positions are drawn from the original search. The half powers and the modular roots require extra work. They can be computed after the support calculation for just the surviving rows. No determination of the order of $I$ enters the root construction.

Two independent implementations were used. The first squares the half by general composition, tracks a norm scalar as in note 236 and divides $a$ by the resulting scalar modulo $N$. The second directly uses the displayed square and transports the linear coefficients. The leading roots agreed on the audited controls. The orientation does not affect a split if it is changed by a global sign.

## What survives across discriminants

The prime ideals of two different fields do not need to be compared. Only the integer pairs $(q,x)$ from (1) are pooled, with $x^2=q\bmod N$. A positive square product of their $q$ values has a sign at every prime power dividing $N$. [Note 238](238-restricted-signs.md) determines exactly which combinations can split the input and how to test restrictions on their provenance.

Every operation here costs polynomial time in the bit lengths and the length of the supplied list. There is no proof that a polynomial list suffices to give a mixed sign on arbitrary inputs. This is a different sufficient condition from finding a class order. The failed order search is a controlled source of rows, not a prerequisite for using the identity.
