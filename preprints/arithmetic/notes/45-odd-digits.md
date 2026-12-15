# Exact order finding by parity of ordinary digits

## 1. Two reciprocals in the same even base

Let $N>1$ be odd and $1\le a<N$ a unit, with unknown order $r$ modulo $N$. Let $b$ be the bit length of $N$. For even $A\ge2$ and odd $D>1$, write $P(A,D,L)$ for the parity of the number of odd digits among the first $L$ base-$A$ digits of $1/D$ after the point.

**Theorem.** The exact multiplicative order of $a$ is determined by $4b+2$ nonadaptive calls to $P$ on two explicit denominators, one common base and power-of-two lengths. The construction and decoding take polynomial time. No random masks, moment estimation, or supplied order bound beyond $r<N$ is required. The cost of answering the parity queries is a separate problem.

Put $K=2N-1$, $M=NK$. Let $h$ be the unique odd representative of $1-a\bmod N$ between 1 and $2N-1$ inclusive. Set $A=1+hK$. Then $A$ is even, $A<2M$, $A\equiv a\bmod N$ and $A\equiv1\bmod K$. In particular $A$ is a unit modulo $M$.

For $D=N,M$ let $x_j(D)=[A^j]_D$ be the least nonnegative remainder. The $j$th digit $d_j(D)$ satisfies $Ax_{j-1}=Dd_j+x_j$, so $d_j\equiv x_j\bmod2$. If $y=x_j(N)$ then
$$
                x_j(M)=2N-Ky+M[y\ne1].
$$
Indeed the right side is $y$ modulo $N$ and 1 modulo $K$. Before the correction it is 1 at $y=1$ and strictly between $-M$ and 0 for $2\le y<N$. As $K,M$ are odd, this gives the exact pointwise cancellation
$$
       (d_j(N)+d_j(M))\bmod2=[a^j\not\equiv1\bmod N].
$$
Thus
$$
       P(A,N,L)\oplus P(A,M,L)\oplus (L\bmod2)
                     =\lfloor L/r\rfloor\bmod2.             \tag{1}
$$
The two streams differ in digit parity exactly away from the returns. The absolute values of the digits play no further role.

For $L=2^i$, $0\le i\le2b$, the bits on the right in increasing order of $i$ are the binary digits of $u=\lfloor 2^{2b}/r\rfloor$ from high to low, padded to length $2b+1$. This follows by dividing $u$ by $2^{2b-i}$ and taking the floor. We have $u>r$ and $0\le2^{2b}-ru<r$, so $r=\lfloor2^{2b}/u\rfloor$. This also covers $a=1$.

The order-to-factor argument of [note 42, section 4](42-ordinary-periods.md) gives a randomized verified reduction for all moduli. [Note 46](46-quadratic-digits.md) gives a distinct, deterministic reduction to binary prefixes with varying numerators.

## 2. A binary version for the order of two

For base two one can remove the need to sample a stride of isolated digits. In this section the input to the digit test is a general rational number, and only the order of **two** is recovered.

Write $B(f,T)=s_2(\lfloor2^T\{f\}\rfloor)\bmod2$ with $\{f\}=f-\lfloor f\rfloor$. Let $\sigma=1$ if $N\equiv1\bmod4$ and $\sigma=-1$ otherwise. Put $c=(N+\sigma)/2$. Choose $s\ge3b$ and define
$$
   K=2^s-1,\qquad \alpha=2^{s-1}/K,\quad \beta=2^{s-b}/K,
   \qquad f_{uv}=c/N-u\alpha-v\sigma\beta
           \quad (u,v\in\{0,1\}).
$$
All fractions can use the common denominator $NK$. For $r_s=\operatorname{ord}_N(2^s)$ the four complete prefixes satisfy
$$
                   \bigoplus_{u,v}B(f_{uv},sL)
                         =\lfloor L/r_s\rfloor\bmod2.       \tag{2}
$$

**Proof.** For $j\ge1$ the digit at position $j$ is $\lfloor2^j f_{uv}\rfloor\bmod2$, even for a negative representative. Put $y=[2^j c]_N$, so $1\le y<N$. At each position take any representatives $\alpha_j,\beta_j$ of $2^j\alpha,2^j\beta$ modulo one. The four integer parts of $2^jc/N$ cancel in the XOR, as do any integer changes linear in $u$ or $v$. It suffices to XOR
$$
               \lfloor y/N-u\alpha_j-v\sigma\beta_j\rfloor .
$$

For $j\bmod s=i\in\{1,\ldots,b-1\}$ use $\alpha_j=2^{i-1}/K$ and $\beta_j=2^{i-b}(1+1/K)$. The distance of $y/N$ from the dyadic $2^{i-b}$ is at least $2^{i-b}/N$ by oddness of $N$. The combined displacement from that dyadic is at most $(2^{b-2}+1)/K<1/(2^{b-1}N)$. The same lower bound applies to the distance modulo one from the negative dyadic. Also $\alpha_j<1/N$. Thus changing $u$ does not cross any integer for either value of $v$. The XOR is zero.

At all other positions write $j\equiv-\ell\bmod s$ with $0\le\ell\le s-b$. Use $\alpha_j=\alpha/2^\ell$, $\beta_j=\beta/2^\ell$. Since $\beta<1/N$, the two $u=0$ floors agree. The two remaining floors differ exactly when the even integer $2^{\ell+1}y$ lies between
$$
                N(1+1/K),\qquad N(1+\sigma 2^{1-b})(1+1/K).
$$
The only even integer between these endpoints is $N+\sigma$. Indeed $1+2^{1-b}\le N2^{1-b}\le2-2^{1-b}$, and the displacement of either endpoint due to $1/K$ is less than $2^{1-b}$. No even integer is an endpoint. The sign was chosen so that $N+\sigma$ is divisible by two exactly once. Hence $\ell=0$ and $y=c$. This is equivalent to $s\mid j$ and $2^j\equiv1\bmod N$, because $c$ is a unit. The number of such positions through $sL$ is exactly $\lfloor L/r_s\rfloor$. This proves (2).

Apply the same binary decoder as before for $s=3b$ and $s=3b+1$. If $r=\operatorname{ord}_N(2)$ then $r_s=r/\gcd(r,s)$, so the lcm of the two recovered orders is $r$ by coprimality of consecutive strides. This needs $8(2b+1)$ parity answers, all with polynomial-size descriptions. It does not assume that an order of two suffices for universal splitting.

## 3. Finite checks

[The paired table](paired-digits.csv) includes all 3,326 units of the odd moduli from 3 to 127. Direct long division gave 95,388 parity answers using 87,354,688 digit visits with shared prefixes. Every decoded order agreed with the first return under modular multiplication. A separate calculation regenerated both parity streams from their remainder cycles and matched all hashes.

[The binary table](binary-powers.csv) includes every odd modulus through 511 greater than one. Both strides were used. All 34,808 parity answers, representing 8,305,064,256 bits of longest prefixes across the separate fractions, were checked by a second periodic-remainder implementation. All 255 orders agreed.

The first tests explicitly traversed the digits or formed the long binary quotients. Cycle replay can itself use exponential time. The novelty of the reduction within this research record is exact cancellation at every position. No rapid general digit algorithm is claimed. [Note 47](47-digit-complexity.md) studies the complexity of a related unrestricted binary question.
