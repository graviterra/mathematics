# A prescribed delay and a shortcut through an earlier square

Research derivation and constructed tests • 15 December 2026

A single supplied relation can require arbitrarily many divisions. There is also a way to bypass that delay when the whole chain of powers is accessible. The quantifiers are important.

## A short ideal next to an involution

Take $N=pq\equiv3\bmod4$ with $p,q>1$ odd and coprime. Write $P_p$ for the nonprincipal ambiguous ideal class belonging to $p$ in discriminant $-N$. It is nonprincipal because its generator if principal would have norm $p$. The norm equation $z^2+Ny^2=4p$ excludes $y\ne0$ if $q>4$, and a rational generator cannot give this primitive ideal. One can swap $p,q$ since $P_p P_q$ is principal. The construction below has $q>4$.

Let $r$ be an odd split prime, $I$ a prime ideal above it, and $a,t$ positive. Suppose
$$
          [I]^a=P_p [D],\qquad \operatorname{Nm}D=m>1,
          \qquad \gcd(m,Nr)=1,\qquad 4 m^{2^{t+1}}<N
$$
with $D$ a primitive integral ideal. Its powers are primitive by split-prime orientation. For $1\le j\le t$, $[I]^{a2^j}=[D]^{2^j}$. Each power of $D$ here has a reduced representative with leading coefficient $m^{2^j}$. Indeed after centering its middle coefficient, the third coefficient is at least $N/(4m^{2^j})>m^{2^j}$, so there is no swap.

Let $v$ denote the signed valuation vector of $D$. The last row alone supplies $2^t(v-ae_r)$. For the delay claim take $m=2$, so $v$ has a coefficient of absolute value one. Dividing this row $j<t$ times yields only the identity class. At division $t$ it yields $P_p$. No alternative basis can help this rank-one lattice, by [note 252](252-powered-saturation.md). Yet the earlier row at $j=1$ gives $P_p$ immediately after one division.

More generally if $X^{2^t}=D^{2^t}$ as classes and $X/D$ has order $2^s>1$, the earlier power $X^{2^s}$ has the same small ideal description whenever the inequalities above hold. Its first division gives $(X/D)^{2^{s-1}}$. This does not assume $X/D$ originally had order two. A long division sequence on a stored row need not imply any additional difficulty for a solver free to revisit its ancestors.

## Guaranteeing the relation without supplying the factor to the solver

One sufficient arithmetic condition is
$$
                p x^2+q y^2=4m r^a
$$
with $x,y$ positive odd coprime, $y$ coprime to $p$, $\gcd(xy,mr)=1$, and $mr$ coprime to $N$. Assume $r\nmid m$. The element $\alpha=(p x+y\sqrt{-N})/2$ has norm $p m r^a$. At primes of $p$ it generates the same local ideal as $\sqrt{-N}$ since $\alpha/\sqrt{-N}=(y-x\sqrt{-N}/q)/2$ is a unit. At split primes of $mr$ it picks only one orientation since its coefficient of $(1+\sqrt{-N})/2$ is the unit $y$. Inert primes are excluded for the same reason, since divisibility of the norm there would force divisibility of the element by the rational prime. Thus its principal ideal is $P_p$ times one orientation of the $r$-power and a primitive ideal of norm $m$. Inverting or conjugating as necessary gives the required relation for either fixed orientation of $I$. This proof includes $m=2$ when two splits.

For all $t\ge2$ take $a=2^t+1$, $r=3$, $m=2$, $x=y=1$, $S=8\cdot3^a$. Choose $p$ the smallest number at least $S/5$ congruent to one modulo six, and $q=S-p$. These are coprime because $p$ is coprime to $S$. Both are odd, $N\equiv7\bmod8$ and $N\equiv-1\bmod3$. Since $S/5\le p\le S/4$ and $q\ge3S/4$ we have $N\ge3S^2/20>4\cdot2^{2^{t+1}}$. This supplies arbitrary depth with no unproved prime existence claim. The known sum also makes this particular family easy by a quadratic equation.

## A search using only the product

In [the eleven constructed prime pairs](weighted-families.csv) use the fixed form $(3,1)$ and scan exponents $a$ from one to the bit length. For each $a$ try repeated squares of $X=I^a$. On seeing leading norm $u^{2^t}$ recover the candidate $(u,B)$ by retaining the middle coefficient and reducing. Test the class quotient against $X$ by squaring. The planted rows first gave a divisor on their intended division rounds two through eight. In **all eleven** cases the first successful probe in the search was already the first square at the planted $a$. All 341 masses agreed with the construction factors. Products reached 660 bits. The hidden multipliers were small in this test.

This experiment separates a theorem about division of a fixed row from the cost of finding a productive row. The solver was not given $p,q,x,y,m,a$ or the delay. The family was deliberately generated from the sufficient condition. [The next test](255-exponent-decoding.md) increases the size of the hidden multiplier and explains why even the exact exponent can be skipped.
