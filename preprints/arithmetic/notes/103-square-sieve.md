# An omitted interval in a proposed polynomial factorization sieve

Research derivation • 14 December 2026

I checked the December 6 version of [Accardi and Cappellini, *A deterministic, polynomial factorization algorithm*](https://arxiv.org/abs/2612.14651v1) because the claimed running time would settle the coefficient question immediately. The modular square tests are valid necessary conditions. The stated stopping argument does not give a polynomial-time factorization algorithm. Below is an explicit counterexample to applying its bound to the full candidate interval, the corrected exact formula and two limits on possible repairs.

## 1. What survives

For $N$ coprime to 6, consider the functions in [section 5.1.1 of the preprint](https://arxiv.org/pdf/2612.14651#page=18),
$$
                   D(a)=N+(3a+e)^2,\qquad e\in\{0,-1,1\}.
$$
If $N=pq$ with odd primes $p<q$, write $(q-p)/2=3a+e$. Then $D(a)=((p+q)/2)^2$. For the numerical checks here the starting interval is $0\le a\le\lfloor N/30\rfloor$, as in (6.6) and (8.3). A smaller upper bound appears elsewhere in the paper. Our counterexample fits both.

For an auxiliary prime $\ell\ge5$ not dividing $N$ let $S_\ell$ be the residues where $D(a)$ is square including zero. The exact size is
$$
                   |S_\ell|=(\ell+\chi_\ell(-N))/2,                 \tag{1}
$$
where $\chi_\ell$ is the quadratic character. Indeed each solution to $y^2-t^2=N$ corresponds to one nonzero $u=y-t$, with $y+t=N/u$. There are $\ell-1$ solutions. Each admissible $t$ has two possible $y$ except when $y=0$, where there are $1+\chi_\ell(-N)$ exceptional values of $t$. Use $t=3a+e$ to obtain (1).

For $j$ distinct auxiliary primes put $M=\prod\ell$, $A=\prod|S_\ell|$. Let $R$ be the set of least representatives satisfying all tests. The Chinese remainder theorem proves $|R|=A$. For a prefix of length $L$, with $L=kM+r$, $0\le r<M$, the exact number of survivors is
$$
                       kA+\#(R\cap[0,r)).                         \tag{2}
$$
The final term lies between $\max(0,A+r-M)$ and $\min(A,r)$. An equivalent expression sums $1+\lfloor (L-1-z)/M\rfloor$ over $z\in R$ with $z<L$.

## 2. The zero quotient matters

[Theorem 7, (10.2)–(10.3)](https://arxiv.org/pdf/2612.14651#page=31) requires the quotient after removing the mixed-radix representative to start at **one**. Thus the hypothesis discards precisely the $a<M$ portion. The upper bound on a fiber in (10.13) works for these positive quotients. Applying that estimate to the entire search as in [section 11.4](https://arxiv.org/pdf/2612.14651#page=38) is unjustified. Once $M\ge L$, the positive-quotient portion is empty and (2) consists solely of the omitted portion. This distinguishes an inapplicable hypothesis from a false implication under that hypothesis.

Take $N=1147=31\cdot37$, $e=0$, $a=1$. Then $D(1)=1156=34^2$. This candidate survives every modular square test. Take the first 14 auxiliary primes from 5 upward excluding the two factors. Their largest member is 61. Already at the eighth test the proposed bound for the full interval gives
$$
                  (3/5)^8 N/30 < 1 ,
$$
while the actual set is $\{1\}$. The first three survivor counts are 15, 9 and 4. After three primes the product is 385, so all four survivors have quotient zero. The example uses $s=14$ strictly between $\log N/\log(5/3)$ and $\log N/\log(5/4)$, and a maximum prime below $9\log N$ with natural logarithms.

There is also an asymptotic issue with [section 7, (7.1)–(7.5)](https://arxiv.org/pdf/2612.14651#page=21) if the comparison constants are uniform. There cannot be $\Omega(\log N)$ distinct primes at most a fixed multiple of $\log N$. For an elementary proof, the product of primes in $(m,2m]$ divides $\binom{2m}m\le4^m$. Summing the resulting log bounds on dyadic intervals gives $\sum_{\ell\le x}\log\ell=O(x)$, hence $\pi(x)\le\sqrt x+O(x/\log x)$. Allowing somewhat larger polynomial-size primes repairs availability and leaves (2) unchanged.

[The direct audit](sieve-stages.csv) checked 137 stages across five semiprimes and seven choices of input and branch. Every true solution survived the actual square tests. Summed over stages, 2,642 representatives belonged to the omitted part. There were 38 violations of the bound when applied to the full interval. These are repeated stage observations, not 38 independent semiprimes.

## 3. Why listing progressions is expensive

If $L\ge M\max\ell$ then every exact union of ordinary arithmetic progressions describing the survivors in $[0,L)$ needs at least $A$ progressions. Indeed a progression with at least $\max\ell$ elements must have step divisible by every $\ell$. Otherwise it covers a forbidden residue modulo that prime. It then meets only one class modulo $M$ and has at most $\lceil L/M\rceil$ points. A shorter progression also has at most that many points. More precisely, every long progression lies in a single class containing at least $\lfloor L/M\rfloor\ge\max\ell$ points. Every admissible class missed by all long progressions must be covered by short progressions. Their combined number is at least the number of missed classes. Adding the long ones proves the claim, with equality by the residue decomposition.

For example, given enough primes of size at most $b^C$, stop just before the product would exceed $L/b^C$ with $L$ comparable to $N$. Then $M>L/b^{2C}$ and $A\ge M/3^j$. Since $M\ge j!$, $j=O(b/\log b)$, so $A=2^{b-o(b)}$. This lower bound concerns explicit progression unions at an intermediate stage. The original local tests themselves are still compact.

## 4. Individual Fourier terms also fail at the transition

There is a second obstruction to evaluating the remainder in (2). Set $\mu=LA/M$ and use the finite Fourier expansion on $\mathbb Z/M$. Its constant term in the count is $\mu$. For a nonzero frequency $k$, let $m=M/\gcd(k,M)$ be its additive order. The corresponding term has absolute value at most
$$
             \mu\,\min(1,m/L)\,4^{\omega(m)}m^{-1/2}.               \tag{3}
$$
Indeed the length-$L$ geometric sum is bounded by $\min(L,m)$, and the normalized sum on $R$ factors by CRT. Each prime dividing $m$ sees a nonconstant character of its one-prime set. Counting $(y,t)$ as in (1), the exponential sum over admissible $t$ is half the sum over $u\ne0$ of the character evaluated at $(N/u-u)/2$, plus half the sum over $t^2=-N$. Affine reindexing changes only the character and a phase. [Weil's Kloosterman bound, Theorem 1 in Harcos's notes](https://users.renyi.hu/~gharcos/weil.pdf) gives magnitude at most $\sqrt\ell+1$ after this correction. Dividing by $|S_\ell|$ gives at most $4/\sqrt\ell$ for $\ell\ge5$. Multiplication proves (3).

For each fixed $\epsilon\in(0,1/2)$ we have $4^{\omega(m)}\le C_\epsilon m^\epsilon$ by absorbing finitely many small primes in the constant. The two cases $m\le L$ and $m>L$ now give a uniform bound $C_\epsilon\mu L^{-1/2+\epsilon}$. Stop when $\mu$ first falls to at most $1/2$. Each step multiplies it by a factor between $2/5$ and $3/5$, so $1/5<\mu\le1/2$. The actual count is an integer. To approximate it within $1/10$ starting with the constant term and adding any selection of the actual nonconstant terms needs $\Omega_\epsilon(L^{1/2-\epsilon})$ of them. This holds even with optimal ordering. The argument does not exclude evaluation of groups of terms by identities or a different representation.

The remaining option examined here is to impose local tests **collectively by polynomial interpolation**. [Note 104](104-residue-trees.md) gives a constructive threshold, and [note 105](105-local-converse.md) shows why simply adding these square filters cannot attain it.
