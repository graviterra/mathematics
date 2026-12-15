# Changing the shared order by a quadratic extension

Research derivation with Astra • 14 December 2026

The quadratic construction below extends [note 111](111-order-agreement.md) to a case where the integer $R$ of that theorem comes from $N-1$ itself. With the ordinary multiplicative group, $\gcd(R,N-1)=R$ can make the size estimate fail. A change of sign at just one prime replaces this gcd by $\gcd(R,N+1)$. For odd $R\mid N-1$ the latter gcd is one.

The direct idea, the small generators, and the two-branch counting argument are due to Astra in this collaboration. The underlying use of norm-one groups is classical. See [Żrałek on deterministic extensions of smooth-order methods](https://arxiv.org/abs/0707.4102). We use [the prime number theorem in arithmetic progressions for fixed moduli](https://personal.science.psu.edu/rcv4/personal/Publications/MNTI/15.0_pp_358_396_Primes_in_arithmetic_progressions_II.pdf#page=1) and [quadratic reciprocity](https://dlmf.nist.gov/27.9). Only seven fixed nonsquare integers are needed in the prime count.

## 1. Statement

Let $N=pq$ for distinct odd primes. Fix $C>0$ and $0<\epsilon\le1$. Use $Y=b^A$ and $M$ as in note 111 with $A$ a sufficiently large fixed integer depending on $C,\epsilon$. Suppose that for some $D$ with $0<|D|\le b^C$,
$$
        \eta_p=(D/p),\qquad\eta_q=(D/q),\qquad
                          \eta_p\eta_q=-1 .
$$
The notation denotes Legendre symbols. Let $R$ be positive, coprime to $N$ and free of primes through $Y$. Suppose
$$
      p-\eta_p\mid MR,\qquad R\gcd(R,N+1)\le N^{2-\epsilon}.       \tag{1}
$$
Then a deterministic polynomial-time algorithm splits $N$. Either ordering of the two primes may be used. Supply $D,R$ or try polynomial lists. In particular all $D$ in the stated range can be tried. For the part $R$ of $N-1$ left after small-prime removal, the size assumption holds with $\epsilon=1$. If $p-1\mid MR$ the desired orientation in this example is $(D/p)=1,(D/q)=-1$. If instead $p+1\mid MR$, reverse the two signs.

No general assertion on the existence of a suitable $D$ or a qualifying annihilating exponent is made. Given the split, all coefficient queries follow in polynomial time even at the largest indices.

## 2. The group and the split test

Trial divide through $Y$, handling bounded small inputs separately. Use a branch parameter $W$ specified below and compute in
$$
        (\mathbb Z/N\mathbb Z)[z]/(z^2-W),\qquad
                   \overline{a+bz}=a-bz .
$$
For a unit $\alpha$, use $g=\alpha/\bar\alpha$. The inverse uses the integer norm $a^2-Wb^2$, checked first by gcd. To test $g^E=1$ with $E=MR$, write $g^E=x+yz$ and take $\gcd(N,x-1,y)$. Use the same test for all the lowered exponents in note 111.

At a local prime $v=p,q$ with $(W/v)=1$, evaluate at the two roots to obtain a pair of nonzero elements with product one. This is a cyclic group of order $v-1$. If $(W/v)=-1$ the algebra is the field of $v^2$ elements. The $v$th power sends $z$ to $-z$ by Euler's criterion, so the norm-one subgroup has order $v+1$ by cyclicity of the multiplicative group. For completeness, a finite multiplicative subgroup of a field is cyclic because its exponent is attained by combining the maximal prime-power orders, and the root bound for $X^e-1$ gives group size at most that exponent.

## 3. Getting many generators without a prime estimate uniform in $D$

Consider $2,3,5$ as three vectors in the two-dimensional binary space of pairs of signs at $p,q$. A nonempty product $c$ of them is a square at both primes, by linear dependence. The integer $c$ is one of $2,3,5,6,10,15,30$ and is not an integer square. The algorithm tries all these $c$ and both $W=D,cD$. For the correct $c$ the signs at $p,q$ are unchanged in both branches.

For each fixed such $c$, there are $\gg Y/\log Y$ primes $\ell\le Y$ with $(c/\ell)=-1$. Indeed the symbol on odd primes coprime to $c$ is a nonprincipal character on a fixed modulus dividing $8c$. If $c$ has an odd prime factor, prescribe $\ell\equiv1\bmod8$ and one nonsquare residue at that odd factor and square residues at the other odd factors. For $c=2$ take $\ell\equiv3\bmod8$. The fixed-modulus prime number theorem gives the asserted count. Removing primes through $4(1+30b^C)$ costs a negligible fraction for large enough $A$. At every remaining inert prime for $c$, exactly one of $D,cD$ is a square. Thus one branch admits $\gg Y/\log Y$ split primes. This reasoning never estimates a least splitting prime for the varying $D$.

For each available split prime $\ell>4(1+|W|)$ choose a root $r$ of $W$ modulo $\ell$ and integers $a,b'$ with
$$
  0<\max(|a|,|b'|)\le\lceil\sqrt\ell\rceil,\qquad
                        a+b'r\equiv0\pmod\ell .
$$
Use the difference of two pairs in the square from zero through $\lceil\sqrt\ell\rceil$ with the same image modulo $\ell$, or enumerate the box. The element $\alpha_\ell=a+b'z$ does not vanish at the other root because $r$ is nonzero and $|a|,|b'|<\ell$. On the correct branch $W$ is nonsquare over the rationals by its sign at one prime. Therefore
$$
             0<|a^2-W(b')^2|\le4(1+|W|)\ell .
$$
It is divisible by $\ell$ and by no other selected prime. All its prime factors are at most $Y$. It is a unit at the two remaining prime factors of $N$. A wrong branch with zero norm can simply be skipped.

## 4. A lower bound for both generated groups

Products of $\alpha_\ell$ over different subsets give different ratios $\alpha/\bar\alpha$ over the rationals. Otherwise $\alpha\bar\beta=\bar\alpha\beta$. Reduce at a selected prime occurring in just one subset, then evaluate at its chosen root. Exactly one side vanishes, a contradiction.

Write $B=2(1+\sqrt{|W|})\sqrt Y$. The size $|a|+|b'|\sqrt{|W|}$ is submultiplicative and each generator before taking its ratio has size at most $B$. Take products of
$$
          k=\max(0,\lfloor\log(v/4)/(2\log B)\rfloor)
$$
generators at $v=p$ or $q$. If the ratios agree modulo $v$, the integer cross determinant of their coordinate vectors vanishes modulo $v$ since $2z$ is a unit. Its magnitude is at most $2B^{2k}<v$ for the large inputs under consideration. Hence the determinant is zero over the integers, contradicting the rational separation.

For $m\gg Y/\log Y$ available generators the local group has size at least $\binom mk$. Since $k\le b$ and $2\log B\le(A+C+O(1))\log b$, increasing $A$ gives $\log d_v\ge(1-\delta)\log v-O_{A,C}(\log b)$ for any fixed $\delta>0$. This is the counting estimate (2) in note 111. Neither the large subsets nor the unknown sign pair are required as inputs.

## 5. Recovery

On the successful branch, (1) implies all tested powers succeed at $p$. Unless some gcd splits $N$, the orders have a common observed smooth part $s$ and remaining parts $u_p,u_q\mid R$, just as in note 111. Now
$$
 \gcd(u_p,u_q)\mid\gcd(R,N+1),\qquad
 u_pu_q\mid(p-\eta_p)(p-\eta_q N)
             =-\eta_q p(p-\eta_p)(q-\eta_q).
$$
Indeed a common divisor forces $N\equiv\eta_p\eta_q=-1$ modulo it. Try both orientations and use the three tests
$$
   (N,x),\qquad (s,x-\eta_p),\qquad
   (R\gcd(R,N+1),(x-\eta_p)(x-\eta_q N)).
$$
The agreement and size calculation (3) of note 111 applies unchanged. This proves the result without factoring $R$.

## 6. Checks on a deliberately shared order

For [the test family](order-quadratic.csv) take $p=4r+1$, $q=6r+1$ with all three letters prime, and $r>97$. Then $p\equiv1\bmod4$, $q\equiv3\bmod4$ and $D=-1$ has the needed signs. Both $p-1$ and $q-1$ divide the full exponent $MR$ at cutoff 97, where $R$ is obtained from $N-1$. Ordinary full powering therefore agrees at the two primes for every unit. Lowering a smooth part could still distinguish them.

On 12 constructed products through 65 bits the first norm-one powering split 10. On the remaining two a lowered exponent split each. All 120 tested generator and input combinations split either immediately or on lowering, with 100 immediate successes. There were 590 subset products across the inputs, each checked for distinctness within its input at both primes. These finite examples use a fixed cutoff. They exercise the extension arithmetic and the split test. The no-split interpolation implication in section 5 is a mathematical deduction, with the corresponding ordinary-group lattice experiments in note 111. [Replay details](REPLAY.md) include the branch and root choices.
