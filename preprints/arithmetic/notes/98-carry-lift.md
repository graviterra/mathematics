# One prefix parity per binary digit

Research derivation • 14 December 2026

For $N=pq$ with distinct odd primes let
$$
 P_N(z)=\#\{1\le x\le\lfloor zN\rfloor:\gcd(x,N)>1\}\pmod2,\qquad 0\le z<1 .
$$
This is the parity of an ordinary count in an initial interval. [Notes 59](59-gauss-lift.md) and [65](65-small-grid-factoring.md) instead sum floor functions over selected positions. Here the floor enters only through the end of the interval.

**Theorem.** Put $T=\max(2,\lceil b/4\rceil)$ where $b$ is the bit length of $N$. At most $T-2$ adaptive questions about $P_N(a/2^T)$ suffice for deterministic polynomial-time factor recovery with the [uniform lattice step](93-binomial-lifts.md). With $T=\lceil b/2\rceil+1$, final recovery uses only division. All queries concern the same $N$. The method supplies a decoder. No efficient universal source of answers has been found.

## 1. The observable carry

Write $[x]_U$ for the least residue. For $U=2^t$ and $0<a<U$ odd let
$$
 K_t(a)=\left[\left\lfloor\frac{[ap]_U[aq]_U}{U}\right\rfloor\right]_2 .
$$
The counted multiples of $p$ and $q$ do not overlap below $N$, so
$$
 P_N(a/U)=[\lfloor ap/U\rfloor+\lfloor aq/U\rfloor]_2,\qquad
 K_t(a)=P_N(a/U)\mathbin{\oplus}[\lfloor a^2N/U\rfloor]_2.        \tag{1}
$$
Indeed, multiplying the two quotient-remainder decompositions leaves two odd cross coefficients and one even high term after division by $U$. The parity is modulo two, so addition and subtraction agree.

This carry is unchanged by **independently** negating either factor. If the residues are $A,B$, replacing $A$ with $U-A$ changes the quotient to $B-1-\lfloor AB/U\rfloor$. The product is odd and $B-1$ even. Thus we may orient both factors to residues $1\bmod4$ by individual signs. Their oriented product is the publicly known $n_*=N$ when $N\equiv1\bmod4$, and $-N$ otherwise.

## 2. Distinguishing the two lifts

Start with the unordered pair $(1,1)$ modulo four. At step $3\le t\le T$ put $H=2^{t-1}$, $U=2H$. Let $x$ be the smaller of the two old representatives in $[1,H)$ and put $y=[n_*x^{-1}]_U$. The two possible lifts, before forgetting order, are
$$
             (x,y),\qquad(x+H,[y+H]_U).
$$
Both coordinates must toggle together since the factors are odd and the product is fixed modulo $U$. The reduced second coordinate is forced by the first. This covers coincident old representatives as well.

Let $d=[yx^{-1}]_U$, so $d\equiv1\bmod4$. If $d=1+H$ the two pairs differ only by exchange and either may be kept. Otherwise choose an odd $a$ for which both first-pair residues after multiplication are below $H$.

* If $d<H$, use $v=1$.
* If $d>H$, put $z=\min(U-d,d-H)$. Here $1<z<H/2$ since $d\equiv1\bmod4$, the exchange case was removed and $z$ is odd. Use the first odd integer $v>H/z$. Then $v<H$ and $H<vz<U$ by $v\le H/z+2$. Both possibilities $d=U-z$ and $d=H+z$ give $0<[vd]_U<H$.

Set $a=[vx^{-1}]_U$. The first two multiplied residues are $A=v,B=[vd]_U$. The other pair gives $A+H,B+H$ since $a$ is odd. The exact change of quotient is
$$
        \frac{(A+H)(B+H)-AB}{U}=\frac{A+B+H}{2}.
$$
This is an odd integer because $A\equiv B\bmod4$ are odd and $4\mid H$. Equation (1) therefore selects the correct unordered pair with one bit. Asking at $a/U$ uses the common grid by multiplying numerator and denominator by $2^{T-t}$. The odd multiplier is used in (1) **before** that rescaling.

## 3. Termination and checks

At the last step the two residues and their negatives modulo $2^T$ contain both actual prime residues. For the longer path the smaller prime is less than $2^T$, so trial division by these at most four candidates greater than one and less than $N$ finds a factor. For the shorter path, [note 93, section 3](93-binomial-lifts.md) applies separately to each residue with no balance assumption. [Note 01](01-signatures.md) then gives every coefficient decision for the supplied semiprime.

[All 18,181 simulations](carry-lift.csv) through 100,000 recovered the correct unordered signed residues at both endpoints. The shorter paths took 27,433 questions and skipped 14,173 exchange steps. The longer paths took 111,146 questions and skipped 18,025 steps. They all split by division. Factors supplied the carry answers.

[A separate direct check](carry-direct.csv) used only gcd scans to supply the answers on 798 inputs through 4095. It visited 1,626,124 positions and made 2,974 decoder queries. It checked (1) independently on all 84,736 odd multipliers at the tested depths and found no discrepancies. Scanning a prefix is exponential in $b$ in the worst case. These finite checks did not run the short lattice finish.

[Note 99](99-carry-frequencies.md) shows how to keep the multiplier odd even at a single fixed cutoff. [Note 100](100-prefix-prediction.md) considers errors and uses only polynomial-size denominators.
