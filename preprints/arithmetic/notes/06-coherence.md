# When the power probe keeps every square label

Let $p\equiv3\bmod4$ be prime. Write $\chi$ for the local Legendre symbol. Let $H$ be a subgroup of the nonzero squares of order $n$, necessarily odd. The response on $H$ is constant and correct when

$$
             \chi(2(1+y))=1 \qquad(y\in H).
$$

For $s=\chi(2)$ this says $\chi(1+y)=s$. As all members of $H$ are squares, the condition is equivalent to asking that every element of $2(H+H)$ be a square. This relates to [work on shifted multiplicative subgroups](https://arxiv.org/abs/2309.09124). No claim of historical priority is made for the argument below.

## Criterion for existence across primes

For fixed odd $n>1$ and fixed $s\in\{1,-1\}$, infinitely many primes with these properties and this sign exist if and only if

$$2^k\equiv s\bmod n\quad\text{for some odd positive }k.$$

This is a condition for realizability somewhere. It does not certify a given prime.

**Necessity.** For a nonidentity $y$ use

$$
 \prod_{j=0}^{m-1}(1+y^{2^j})=(1-y^{2^m})/(1-y).
$$

For each prime power $\ell^e\parallel n$ choose $y$ of that order, and write $r$ for the order of 2 modulo $\ell^e$. Taking $m=r$ gives $s^r=1$. If $r$ is even then $2^{r/2}\equiv-1\bmod\ell^e$ by uniqueness of the nonidentity square root of one of order two. The quotient is $-y^{-1}$, a nonsquare, so $s^{r/2}=-1$. For $s=1$ every $r$ is odd. For $s=-1$ every $r/2$ is odd and integral. The least common multiple of the corresponding odd exponents gives $k$.

**Sufficiency.** Let $K=\mathbb Q(\zeta_n)$ and $\sigma(\zeta_n)=\zeta_n^2$. In $K^\times/K^{\times 2}$ consider the classes $s(1+\zeta_n^a)$ including $a=0$. Apply the homomorphism $u\mapsto\prod_{j=0}^{k-1}\sigma^j(u)$. All generators for nonzero $a\bmod n$ map to squares. Indeed the product is 1 for $s=1$ and $\zeta_n^{-a}$ for $s=-1$. The remaining generator maps to the class of $2s$, while $-1$ maps to $-1$. Because $n$ is odd, $K$ is unramified at 2 and contains none of $\sqrt{-1},\sqrt{2},\sqrt{-2}$. It follows that $-1$ is outside the generated square classes.

Let $L$ be obtained by adjoining square roots of all generators to $K$. By [Kummer theory](https://www.math.mcgill.ca/darmon/courses/18-19/cft/refs/kedlaya.pdf), $i\notin L$. The Galois extension $L(i)$ has an automorphism fixing $L$ and negating $i$. By [Chebotarev's density theorem](https://math.mit.edu/classes/18.785/2015fa/LectureNotes25.pdf), infinitely many unramified rational primes have this Frobenius conjugacy class. They split completely in $L$ and are $3\bmod4$. Reducing the generators gives all required square conditions. For $s=-1$ the test at $a=0$ gives $\chi(-2)=1$, so $\chi(2)=-1$ as required. Discard the finitely many primes where any chosen element reduces to zero.

## Unbounded relative gain

One may also prescribe $\nu_\ell((p-1)/2)=\nu_\ell(n)$ for each $\ell\mid n$. Over $K$, the cyclotomic extension to conductor $n\operatorname{rad}(n)$ has odd degree $\operatorname{rad}(n)$ and so is linearly disjoint from the 2-extension $L(i)/K$. Choose an automorphism nontrivial in each added prime direction and use the same Frobenius argument. For two such primes $p,q$ take $m$ the least common multiple of $(p-1)/(2n)$ and $(q-1)/(2n)$. This odd $m$ is coprime to $n$. The image of the $m$-th power map on squares has order $n$ in each field.

The earlier order test keeps exactly $1/n^2$ of the square pairs. The ungated label in [the origins note](05-origins.md) is correct on every square pair. For $n=7^a$, 2 has odd order modulo $n$ since the order modulo 7 is 3 and lifting only introduces factors of 7. This gives unbounded relative gain. The choice of $m$ in this proof uses the primes.

Examples from the preceding work, verified by enumerating the local squares, are $(p,q,m,n)=(239,2143,153,7)$ and $(2971,26731,1215,11)$.

## Safe prime limit

If $(p-1)/2=r$ is an odd prime, the image is trivial or all squares. In the latter case the mean of $\chi(2(1+y))$ on the squares has magnitude $1/r$. To see it, expand the square indicator as $(1+\chi(y))/2$ over the nonzero field elements. The sums of $\chi(1+y)$ and $\chi(y(1+y))$ are both $-1$. The second follows by substituting $z=1+1/y$ for $y\ne0$. For the trivial image the mean is one. These are exactly the fractions accepted by the old order test in the corresponding cases. Thus the absolute gain can disappear on safe primes.

## Why the other coordinate helped

For $p\equiv3\bmod 8$, $w=M(T(x))$ and the element $z$ of the origins note, let $a=(p+1)/4$ and $\epsilon=\chi(1+x)$. The relation $(z^2)^a=\epsilon$ holds. If $m$ is odd and $a\mid 9m$, then $z^{2m}=\epsilon h$ with $h^9=1$. Consequently $V_m(w)=\epsilon(h+h^{-1})$. For $m=7049$ the positive-label images in the two safe fields from that note are

| Prime | Positive-label trace values |
|---:|---|
| 1907 | 2, 82, 824, 1001, 1906 |
| 4787 | 2, 1533, 3584, 4457, 4786 |

All five values in each row are nonsquares. The negative-label images are their negatives. The local prediction therefore has the opposite sign, and multiplying the two local predictions cancels the two minus signs. These sets contain 2 but omit 4. They are not multiplicative subgroups. The extended group and its order still enter the construction.
