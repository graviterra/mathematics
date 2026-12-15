# When a full power collision determines a small rational number

Research derivation and finite checks • 15 December 2026

Let $N=pq$ for distinct odd primes. Put $x=p-1$, $y=q-1$, $s=x+y$, $m=xy=N-1-s$. The lower order of a modular power can distinguish the primes. This note studies the case where those orders agree in their two-parts and the power comparison itself holds at **both** primes.

## 1. An identity at the unknown sum

Suppose a public quadratic $F(Z)=aZ^2+bZ+c$ with $a>0$ has given a positive exponent $F(N)$ and a full collision $u^{F(N)}=1\bmod N$. Let the orders of the base in the two fields have indices $h_p,h_q$, so they are $x/h_p$ and $y/h_q$. Assume $F(1)\ne0$. Then
$$
 \boxed{\qquad \frac{F(1+s)}{m}\ \text{has reduced denominator at most}\
              h_p h_q\, |F(1)| .\qquad}                            \tag{1}
$$
Indeed write $x'=x/h_p$, $y'=y/h_q$. Both divide $F(N)$, while $\gcd(x',y')$ divides $N-1$. Hence their gcd divides $F(1)$. Their product divides $|F(1)|F(N)$. Since $N=1+s+m$, reduction modulo $m$ gives exactly the same assertion for $h_ph_q |F(1)|F(1+s)$ modulo $m$. If $m$ itself divides $F(N)$ the quotient in (1) is an integer regardless of the order indices.

If $q/p$ and $p/q$ are bounded by $B\ge1$, then $x/y,y/x\le 2B$. In particular $s^2/m\le 4B+2$ and $(1+s)^2/m\le 9B+5$ by $s\ge 2$. Thus a sufficient absolute bound on the quotient is
$$
           A=(9B+5)(|a|+|b|+|c|).
$$
If a bound $D$ on the reduced denominator is available, enumerate $k/h$ with $1\le h\le D$ and $|k|\le Ah$. Solve the integer quadratic
$$
       ahs^2+\big((2a+b)h+k\big)s+hF(1)-k(N-1)=0 .             \tag{2}
$$
For each candidate test $Z^2-(s+2)Z+N$ for integral proper factors. The cost is polynomial for parameters of polynomial magnitude in $\log N$. One need not know the indices separately. A proposed bound can be tried with exact verification. If $F(1)=0$ the gcd bound is unavailable, while the independent promise $m\mid F(N)$ still works.

For example, at $N=14378701=1733\cdot8297$ the public test finds $2^{N^2-137}=1\bmod N$ and both order levels are 2. Here $s=10028$ and
$$
        (s+1)^2-137=7(N-1-s).
$$
Thus the failed separation by halving leads to a small integer in the quadratic equation. The loop does not require an approximation to $p+q$.

## 2. A deterministic family with just one prescribed local collision

For clarity there is a simple sufficient condition that needs no knowledge of the order indices. Suppose $p=h\rho+1$, $q=k\tau+1$ with distinct primes $\rho,\tau>H$ and $1\le h,k\le H$. Assume $p,q>2H+2$ and the above balance bound. Put $L=\operatorname{lcm}(1,\ldots,H)$. Suppose for some unknown $1\le i,j\le K$ either $\rho$ or $\tau$ divides $iN^2-j$.

Run [note 283](283-shifted-cover.md) with exponents $LiN^2,Lj$ and bases $2,\ldots,2H+2$. There is a collision at every unit base at the promised prime. At most $h$ of these bases have order dividing $h$ at $p$, by the degree of $Z^h-1$ and distinctness modulo $p$. At most $k$ have order dividing $k$ at $q$. Hence at least one base has orders containing both respective large primes. At that base a proper split may already occur. Otherwise a full leaf produces $L(i'N^2-j')$, possibly at different indices. Since $\rho,\tau$ are coprime to $L$, their product divides $i'N^2-j'$. Therefore
$$
      m=hk\rho\tau\mid hk(i'N^2-j').
$$
Use $F(Z)=i'Z^2-j'$ in (2) with denominator bound $H^2$. This argument also covers $i'=j'$. Trying the bounded calculation on each full leaf returned by a trial suffices without identifying the special base in advance. This proves polynomial time for the stated family when $H,K,B$ are polynomial in the bit length. If instead $\rho=\tau$, simply enumerate $h,k$ and solve $(hZ+1)(kZ+1)=N$.

## 3. Deliberately making the difficult branch occur

To force a simultaneous relation take positive even $x,y$ and a small integer $k$. Set
$$
          j=(x+y+1)^2-kxy .
$$
Holding $y$ fixed, the other root in the variable $x$ is $(k-2)y-2-x$. Replacing $(x,y)$ by $(y,(k-2)y-2-x)$ thus preserves $j$. Whenever $p=x+1,q=y+1$ become prime, $m$ divides $N^2-j$. This is a construction by exchanging roots of a quadratic. It uses no hypothesis on the frequency of prime pairs in a recurrence.

The [agreement controls](full-agreement.csv) selected 16 products through 122 bits with equal two-parts of the base-two orders in the sense of note 283. The solver saw $N$, the fixed search range $2\le j\le512$ and the bound $1\le k\le40$. Fifteen first full collisions remained tied after halving and were solved by (2) at denominator 1. One input produced a proper row gcd before the constructed tie. That exception is recorded. All 496 mean comparisons are included in the [exact mean table](collision-averages.csv). This test exercises the integer-quotient case. The larger unknown-denominator statement follows from the proof and is not measured by that particular test.

The [separate rational controls](rational-agreement.csv) use section 2 with $H=8$, $K=16$ and $B=8$. Among 87 deliberately selected products there were 52 row and 26 internal splits, five level splits and four tied leaves resolved by (2). All four needed a nonintegral quotient, with reduced denominator as large as eight. At $N=1030327$ the full leaf had $F(Z)=Z^2-9$ after removing $L$. The quotient was $9/2$, and the recovered factors were 719 and 1433. The table gives zero for the ratio fields when the earlier gcd was sufficient.
