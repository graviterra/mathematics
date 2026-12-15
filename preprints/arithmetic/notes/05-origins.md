# From common realizations to a divisibility predicate

This is a record of the chain of ideas behind the present problem. The older experiments below are context. The current proofs and their check ranges appear in the numbered notes and evidence table. None of these notes is a Lean verification or a claim of historical priority.

## A shared witness

The original chemical example concerned twenty poses of cyclododeca-1,5,9-triene in a specified projection experiment. Encoding Z as 0 and E as 1 gave 000, 110, 101 and 011. Every pair of positions allows all four pairs. The full relation has even parity. The restriction belongs to that observation model.

For a report map $q$ and conditions $A_i$, the exact reported intersection is $q(\bigcap_i A_i)$. Intersecting the images separately gives only an outer bound, because different reports can have different witnesses. The relevant earlier source is [CommonRealization.lean](https://github.com/graviterra/stereolib/blob/e26dacd78c63db9d5d91294f733585c41bdde597/TetraStereo/Combinatorics/CommonRealization.lean). The [triene study package](https://github.com/graviterra/mathematics/blob/71ca2fe8e232cf4b6da2a2abc4e7b2f3e5893347/manuscript/supplements/triene-completion.zip) includes the worked example in `triene-completion.md`. The [seven-site ring study and replay materials](https://github.com/graviterra/mathematics/tree/71ca2fe8e232cf4b6da2a2abc4e7b2f3e5893347/preprints/seven) also show different hidden sign systems with identical sets and multiplicities of visible readings.

A corresponding arithmetic question asks if one and the same prime has zeros at all chosen positions. The distinction between joint and separate witnesses is exactly the one needed by the selected-product decoder.

## Characters and averaging

For $N=pq$ with distinct odd primes, write $A,B$ for the two Legendre symbols on the units and $J=AB$ for their Jacobi symbol. Choose a unit $a$ with $J(a)=-1$ and label the components so $A(a)=1$. If $R$ is a uniform unit and $b$ an independent fair bit, then $H=R^2a^b$ is uniform on $\ker A$. This follows from the four equally sized pairs of square classes.

With $U$ a uniform unit, the signed measure $\Pr(H=t)-\Pr(U=t)$ is $A(t)/\varphi(N)$. Multiplying it by $J(t)$ gives $B(t)/\varphi(N)$. Thus the two operators applied to a function $f$ are exactly

$$P_A f(x)=A(x)\mathbb E[A(U)f(U)],\qquad
P_B f(x)=B(x)\mathbb E[B(U)f(U)].$$

They are orthogonal projectors. For $f(x)=J(x+1)$ the two coefficients equal $1/\varphi(N)$. Locally the two sums $\sum_{u\ne0}\chi(1+u)$ and $\sum_{u\ne0}\chi(u(1+u))$ are both $-1$. Efficient single-sample generation need not give efficient estimation at this accuracy. The analogy with music concerns projection onto character components and frequency shifts. Background: [Fourier analysis on finite abelian groups](https://www.cs.mcgill.ca/~hatami/comp760-W2017/files/lectures-14.pdf).

## Trace, coherence and transport

Let $T(x)=x+x^{-1}$ and $L(x)=J(1+x)$. At each prime the two possible roots of the trace equation are reciprocal. Replacing $x$ by its inverse multiplies the local label by $\chi(x)$. Average over the fibre of the trace using uniform units. The label is constant on the square fibres. It has conditional mean zero on the others because inverting a nonsquare component negates the label. A fixed nonsquare under inversion must be $-1$, where the label is zero.

For $N=77$, trace 62 has inputs $4,25,37,58$, all labelled $-1$. Trace 8 has $17,24,61,68$, labelled $-1,+1,+1,-1$. This illustrates perfect correlation versus perfect cancellation. Evaluating the conditional mean from the trace alone is a separate problem.

For a trace $t$ with $t^2-4$ a unit, choose random $a,b$ and retain the pair when $D=a^2+abt+b^2$ is a unit. Write $C=a^2+2ab+b^2(t-1)$. Then

$$
 t'=(t+2)(C/D)^2-2,\qquad L(x')=J(C)L(x),\qquad
 x'=x\left(\frac{a+b/x}{a+bx}\right)^2.
$$

The identities follow by expansion. The pair $(a+b/x,a+bx)$ is uniform after the invertible change of coordinates, restricted to two units. Thus $x'$ is uniform in the original square class. This converts a sufficiently correlated predictor into a statistical decision procedure for quadratic residuosity. It does not construct a predictor or prove a reduction from factoring to quadratic residuosity.

A low-degree obstruction comes from $T+2=(x+1)^2/x$. For a polynomial test $J(P(T))$, every root of $P$ at $-2$ contributes even multiplicity at $x=-1$. Multiplication by the label introduces an odd multiplicity there. Unless $P$ vanishes identically in a component, the resulting rational function cannot be a constant times a square. Clearing denominators by an even power of $x$ and applying [Weil's character-sum bound](https://people.cs.uchicago.edu/~laci/HANDOUTS/weil.pdf) gives a correlation bound $(2\deg P+2)^2\sqrt N/\varphi(N)$. This only treats that specific family.

## Power probes and a change of arithmetic space

For $m=2k+1$ define $B_0=1$, $B_1=t-1$ and $B_{k+1}=tB_k-B_{k-1}$. Then

$$
 B_k(T(x))=x^{-k}\frac{1+x^m}{1+x},\qquad
 (t+2)B_k(t)^2=x^m+x^{-m}+2.
$$

The quotient is a Laurent polynomial, interpreted by cancellation at $-1$. Testing whether the last expression equals 4 at both primes selects exactly $x^m=1$. The selected fraction is $\gcd(m,p-1)\gcd(m,q-1)/\varphi(N)$. Discarding the other responses can lose information. On square units of a Blum modulus, $L(x)J(2B_k(T(x)))=J(2(1+x^m))$. If the residual subgroup has constant local response, even the discarded positions can predict perfectly. See [the subgroup note](06-coherence.md).

The map $M(t)=2-16/(t+2)$ permutes $2,-2,\infty$ and has order three. The three arguments $-(t+2),-(M(t)+2),-(M^2(t)+2)$ have product 64. Their nonzero quadratic characters therefore have even sign parity. The four permitted sign triples are the vertices of a regular tetrahedron. Pair flips and cyclic rotation generate its rotation group. This is a relation between mathematical structures, not an identification of the chemical and arithmetic systems.

For an odd prime $p$, take $x=u^2$ with $x(1+x)\ne0$ in the field. In a field containing $i^2=-1$ put $z=(1+iu)/(1-iu)$. Then

$$M(T(x))=z^2+z^{-2},\quad
 V_{(p-\chi_p(-1))/4}(M(T(x)))=2\chi_p(1+x),$$

where $V_0=2,V_1=w,V_{k+1}=wV_k-V_{k-1}$. For $p\equiv1\bmod4$, write $z=(1+iu)^2/(1+x)$ and apply Euler's criterion. For $p\equiv3\bmod4$, Frobenius sends $1+iu$ to $1-iu$ and its norm is $1+x$, giving the same identity with $p+1$. An odd multiple of the required exponent preserves the sign. A common such multiple yields a projector when the local signs differ.

In the earlier example $N=9,128,809=1907\cdot4787$, $x=121$ and the odd part of $\operatorname{lcm}(1,\ldots,64)$ gave $v=8,659,685$ and $(v+2)/4=4,447,124$ modulo $N$. The latter is zero modulo 1907 and one modulo 4787. Both local $p+1$ periods have small prime factors. This relates to [Williams's 1982 method](https://doi.org/10.1090/S0025-5718-1982-0658227-7). There is no universal exponent selection rule here.

## A universal separation identity with a singular denominator

Let $P_i=p_i^{e_i}$ be the distinct primary components of $N$ and $E_i$ the corresponding Chinese-remainder idempotents. Put $G(Y)=((1+Y)^N-1)^N$. For a small prime $r\nmid N$, use $X^r=1$ and $sN\equiv1\bmod r$. Then over $\mathbb Z/N\mathbb Z$,

$$
 [Y^0]\frac{G(X^sY)}{G(Y)}=\sum_i E_i X^{P_i\bmod r}.
$$

To justify the quotient, reduce modulo $P_i$ first. Modulo $p_i$, $(1+Y)^N-1$ equals $H(Y^{P_i})$ with $H(Z)=(1+Z)^{N/P_i}-1$. Writing the difference as $p_iR$ and raising to $N$ kills every mixed term modulo $P_i$, since $\nu_{p_i}\binom Nl+l\ge e_i-\nu_{p_i}(l)+l\ge e_i$. Hence $G(Y)=Y^{NP_i}$ times a unit series in that component. Formal Laurent division gives the asserted constant there. In contrast, first cancelling over characteristic zero would give $X$, losing the separation.

For $N=77$, $r=3$ this produces $22X+56X^2$. Across small $r$ with product greater than $N$, all primary components have different residue lists. Even support-only answers would suffice. Collisions can occur only at primes dividing $\prod_{i<j}(P_i-P_j)$, of absolute value at most $N^{k-1}$ for $k$ components. Take enough primes with product exceeding $N^{b+2}$. The maximum support size identifies the collision-free primes. Over them the support determines $\prod_i(Z+P_i)$ modulo $r$, with every coefficient bounded by $2^kN$. Chinese remaindering and [integer polynomial factorization](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1982f/art.pdf) then recover the components. The support answers are precisely the missing information.

The dyadic binomial problem was chosen to avoid this division altogether. It retains the difference between a short description and an efficient decision procedure.
