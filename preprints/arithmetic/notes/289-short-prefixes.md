# Two short prefixes recover the whole signed divisor table

Research derivation and finite checks • 15 December 2026

The [two-prefix reduction](279-dyadic-prefixes.md) uses the first half of a cycle even at great dyadic depth. Here we can shorten that part drastically. Two special numerators allow a direct inversion which keeps the sign of each residue and costs no extra binary precision. A variant uses **one prefix** and a larger polynomial period. The unknown arithmetic work is still the computation of parities of ordinary nonunits.

## 1. Statement

Let $E$ be a power of two at least 4 and suppose every prime factor of the odd integer $N$ is $1$ or $-1\bmod E$. Suppose there are at least two distinct prime factors. Prime powers can be handled separately. Take **any** odd $q>1$ coprime to $N$, including composite $q$, and any power of two $K$, including 1. Let
$$
  j_1\equiv E\bmod q,\qquad j_2\equiv 2E\bmod q
$$
be positive odd integers less than $E$. When $E\ge 2q$ the least positive odd representatives work. For each $j$ in this pair receive the parity, in each class modulo $qK$, of the ordinary nonunits
$$
             0<x<jN/E,\qquad \gcd(x,N)>1.                         \tag{1}
$$
For a divisor $d$ let $a(d)$ be the signed integer $\pm d$ congruent to 1 modulo $E$. Set $C=a(N)=\eta N$, $B_d=(C-a(d))/E$. The answer recovered from (1) is every bit
$$
 D_{a,i}=\#\{d\mid\operatorname{rad}N:\ a(d)=a\bmod q,\
                                      B_d=i\bmod K\}\pmod2 .       \tag{2}
$$
This is the entire distribution of $a(d)\bmod qEK$ under the promise. Indeed $a(d)\equiv C-Ei\bmod EK$. No residue of $d$ or of $N/d$ at a private factor is provided. The inversion costs polynomial time in $q,K,\log N,\log E$. The largest prefix needed with the least representatives is less than $2qN/E$, independent of $K$.

The main point is why two endpoints suffice even as $K$ grows. Their roles at the constant coefficient differ from their roles at **every higher coefficient**. At a higher coefficient one endpoint supplies the nuisance term in the other. Keeping the two numerators odd preserves the same cancellation at all degrees.

## 2. The endpoint identity

Convert the array to counts of units by adding the unrestricted lengths modulo two. Work with
$$
 A=\mathbb F_2[Y]/(1+Y+\cdots+Y^{q-1}),\quad
 R=A[V]/(V^K-1),\quad X=YV,\quad \delta=V+1 .
$$
Here $\delta^K=0$. For every integer $a$ prime to $q$, $1+Y^a$ is a unit. Its inverse is the sum of $Y^{ia}$ over odd $1\le i<q$, by multiplication. Thus $1+X^a$ is a unit as well. Define $H(z)=z/(1+z)$ where the denominator permits it. The array at $j$ supplies
$$
   P_j=\sum_{\substack{0<x<jN/E\\(x,N)=1}} X^{\eta x}
      =\sum_{d\mid\operatorname{rad}N}
          H(X^{a(d)})(1+X^{j B_d}).                                \tag{3}
$$

To prove this, the unit indicator is the parity of the squarefree divisors of the gcd. For one such divisor write $a=a(d)$, $n=N/d$, $\sigma=C/(an)=\pm1$ and $u=(\sigma n-1)/E$, so $B_d=au$. If $\sigma=1$, the multiples of $d$ have indices 1 through $ju$ since $0<j<E$. Their exponents are $ak$. The resulting geometric sum is the displayed term. If $\sigma=-1$, the indices are 1 through $-ju-1$ and the exponents are $-ak$. The sum is then
$$
                  \frac{1+X^{a+jB_d}}{1+X^a}
           = 1+H(X^a)(1+X^{jB_d}).
$$
The extra constants sum to zero. Indeed the sign of $a(d)$ is multiplicative and either constant positive on the squarefree divisors or negative at exactly half of them. In the constant case $\eta=1$ as well. Half the number of squarefree divisors is even by the assumption on distinct primes. This correction is why one should check repeated powers and the two signs when implementing the formula.

## 3. Inverting in increasing binary degree

For a residue $a$ occurring in (2) define $\beta_a=(C-a)/E\bmod q$ by modular division. Package the unknown bits as $D_a(V)=\sum_i D_{a,i} V^i$. Expanding the geometric kernel gives an exact linear forward map
$$
 P_j=\sum_{a\in(\mathbb Z/q)^\times}\sum_{t=1}^K
 \frac{Y^{at}V^{Ct}}{1+Y^{aK}}
 \left(D_a(V^{-Et})+Y^{j\beta_a}D_a(V^{j-Et})\right).             \tag{4}
$$
In fact $a(d)=C-EB_d$ and $H(z)=(z+\cdots+z^K)/(1+z^K)$ in this ring. This substitution separates the dependence of the kernel itself on the unknown second coordinate.

At degree $n$ in $\delta$ subtract (4) for all already recovered terms of degree below $n$. Write $b_a$ for the unknown coefficient of $\delta^n$ in $D_a$. Denote the two residual coefficients by $R_1,R_2\in A$. Substitution $V\mapsto V^u$ preserves the filtration by powers of $\delta$. At each positive degree $n$, the coefficient of $\delta^n$ in $(V^u+1)^n$ is $u\bmod2$, also for negative $u$. At degree zero it is always 1. Thus the first argument of $D_a$ in (4) contributes a new coefficient only at degree zero. The second argument always contributes because $j$ is odd.

Set
$$
  H_0=\sum_a b_a H(Y^a),\qquad S=\sum_a b_a,\qquad
  L=\sum_a b_a Y^{-a}.
$$
The known exponents satisfy $Y^{j_i\beta_a}=Y^{i(C-a)}$. The two identities
$$
 H(z)z^{-1}=H(z)+1,\qquad H(z)z^{-2}=H(z)+1+z^{-1}
$$
now give
$$
 R_1=[n=0]H_0+Y^C(H_0+S),\qquad
 R_2=[n=0]H_0+Y^{2C}(H_0+S+L).
$$
At degree zero $S$ is the parity of the number of squarefree divisors, hence zero. Therefore
$$
 \begin{array}{ll}
 n=0:& H_0=R_1/(1+Y^C),\qquad L=Y^{-2C}(R_2+H_0)+H_0,\\[2mm]
 n>0:& \boxed{L=Y^{-C}R_1+Y^{-2C}R_2.}
 \end{array}                                                       \tag{5}
$$
The powers $Y^1,\ldots,Y^{q-1}$ are a binary basis. Hence $L$ reads out **every** $b_a$, with all terms at nonunit residues required to vanish. Add the recovered terms and continue up to degree $K-1$. Convert from $\delta$ to $V$ by the same substitution $V\mapsto V+1$. The proof uses no irreducibility condition and no bound on the number of squarefree divisors. It also works when $K>E$, where treating $V^{a(d)}$ as $V$ would be wrong.

## 4. A particularly small illustration

Take $N=197633=257\cdot769$, $E=256$, $q=29$ and $K=16$. The endpoints have numerators 53 and 19, in that order. Their last integer positions are 40,916 and 14,668. The longer cut of note 279 was 98,816. With $C=N$ the four nonzero cells of (2) are given by reducing
$$
        (1,772),\quad(257,771),\quad(769,769),\quad(197633,0)
$$
in the two coordinates. Their first coordinates retain orientation. After the projection of [note 276](276-layer-derivative.md) at $r=4$, both prime labels are recovered.

The [test table](short-prefixes.csv) includes this example. See [note 290](290-one-prefix.md) for the single-prefix reduction, experiments, failed attempts and costs. Equation (5) inverts the observation. It does not generate the nonunit counts efficiently.
