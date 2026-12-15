# A finite certificate for separating two prime actions

Research derivation • 14 December 2026

The large constants in [note 158](158-growing-periods.md) concern constructing a sufficient family for every allowed conductor. For a particular conductor we can prove the required separation with a much smaller family. Here the certificate has 1,600 rows. It certifies a product count of over $2^{151}$ in the largest trial without constructing those products. The underlying input family is deliberately structured.

## 1. A reusable certificate at conductor 263

Let $\zeta$ be a primitive 263rd root of unity, $\eta_j=\zeta^j+\zeta^{-j}$. Use $H=\{1,-1\}$ inside the unit group modulo 263. Its index is the prime 131. Every residue outside $H$ generates the quotient.

A row $(L,z,i,j,k,h)$ of [the certificate](period-labels.csv) represents
$$
                 \alpha=\eta_i+\eta_j-\eta_k-\eta_h .
$$
The integers $L$ are distinct primes congruent to one modulo 263 and $z$ has exact order 263 modulo $L$. Evaluation at $\zeta=z$ kills the element of its row and no other row. All $1,600^2=2,560,000$ evaluations were checked, along with primality by trial division and the order test. Every complex conjugate has magnitude at most eight by the triangle inequality.

**Finite theorem.** Let $N$ have two prime divisors $p,q$ with $p=\pm1\bmod263$ and $q\bmod263$ a unit outside that pair. Assume $T\ge2$, $p-1\mid T-1$ and for some positive integer $k$ we have
$$
                       2\cdot8^k<q,\qquad \binom{1600}k>T.          \tag{1}
$$
Then at least one of these 1,600 public elements gives a proper split by the coefficient gcd of $\alpha^T-\alpha$ modulo $N$ in the cyclotomic ring. This is exactly the finite lemma of note 158. No asymptotic estimates enter (1). The proof covers the case where a primitive root has degree 131 at $q$ as well as degree 262.

The coefficient test is implementable without the prime factors. Take vectors of length 263 with entries in $\mathbb Z/N$, multiply by cyclic convolution and exponentiate by squaring. For the resulting difference $v$, take $\gcd(N,v_i-v_{262}:0\le i<262)$ since $1+X+\cdots+X^{262}=0$. Every proper gcd can be verified even if the promises are unknown. The auxiliary primes $L$ do not need to divide any number related to the input.

## 2. Dense comparisons where the certificate applies

Write $X=2^w$ and take equal-width primes $p<q$ with $3X^2/8<N=pq<2X^2/5$. For $i=j=w+1$, [note 150](150-cofactor-boxes.md) gives
$$
              N\mid C_i^2\quad\Longleftrightarrow\quad 3q<2X .
$$
The candidate count there is at least $X/32$ after the parity and square cuts. At the widths used here this exceeds $N^{1/6}$. Thus the size test of [note 157](157-small-line.md) with $K=0$ does not guarantee these decisions.

Use $p=13t+1,\ q=15t+1$ with positive even $t$. Then $t\mid N-1$, so the public choice
$$
                            T=195(N-1)+1
$$
satisfies both $p-1\mid T-1$ and $q-1\mid T-1$. Consequently $a^T=a\bmod N$ for **every ordinary integer** $a$. The gcd of the full difference cannot give a proper split on any such base.

Prescribe $p=-1\bmod263$. Then $q=1-30/13\bmod263$ is outside $H$. The [twenty products](period-certified.csv) have widths $w=36,39,\ldots,63$, one on either side of the decision threshold at each width. Every $q$ is farther than $N^{1/4}$ from $\lfloor2X/3\rfloor$. With $k=\lfloor(w-2)/3\rfloor$, every row satisfies (1). For the largest two rows $k=20$, the product count has 152 bits and $T$ has 133 bits. Only the integer binomial with upper index 1,600 is used in this certificate check. Neither target coefficient is expanded.

Every tested product split at the first row, $\eta_{14}+\eta_4-\eta_{12}-\eta_8$. Each decision matched the independent carries, ten yes and ten no. The computation used the degree-131 matrix in section 4, then a second check using the length-263 cyclic calculation. The theorem guarantees a hit somewhere in the family. It makes no guarantee about the first row.

**The known ratio is a shortcut.** In these generated examples $N=(13t+1)(15t+1)$ is a public quadratic if the generation rule is known. Solving that quadratic is simpler. The purpose of these experiments is to test the field separation mechanism and the original decision on a dense band. There is no assertion of a new hard input class or a practical advantage over a solver that knows the ratio.

## 3. Holding one condition fixed while changing the other

For each certified row construct three more products, holding the same width, band, side of the threshold and power rule. The [control table](period-controls.csv) includes the twenty originals.

| Power condition at $p$ | Residues separate | Products | Observed first gcd |
|---|---|---:|---|
| Yes | Yes | 20 | $p$ in all 20 |
| Yes | No | 20 | $N$ in all 20 |
| No | Yes | 20 | 1 in all 20 |
| No | No | 20 | 1 in all 20 |

Here the power condition is $p-1\mid T-1$, and separating residues mean $p\in H$ and $q\notin H$ modulo 263. To preserve just the residues one can keep $p$ and replace $q$ by a slightly larger prime in its progression modulo 526. For the power-only control take $263\mid t$, so both primes are one modulo 263. All twenty in that arm pass on every $H$-invariant test by the base-field argument. The other two negative arms are observations about the first test alone. They are not impossibility results.

## 4. Computing a pair of characters in dimension $m$

For an odd prime $m$ let $r,s$ be distinct primes one modulo $m$. Choose nontrivial additive characters $f,g$ from their multiplicative groups to $\mathbb F_m$. Fix $1\le a<m$ and consider $f+a g$ on the product. In a cyclotomic field of conductor $rs$ take
$$
                \theta_i=\sum_{f(x)+a g(y)=i}\zeta_r^x\zeta_s^y ,
$$
summing over nonzero residues. These form an integral basis for the invariant part of the cyclotomic **power basis module** in use. Indeed $\zeta_r^x\zeta_s^y$ with $x,y$ both nonzero give an integral basis by eliminating the two constant terms and using the Chinese remainder isomorphism. There are precisely $\varphi(rs)$ such elements. Invariance means that the coefficient vector is constant on each orbit. Their sums are the $\theta_i$. This argument also holds after reduction modulo $N$. A single conductor has the analogous basis with $\sum\theta_i=-1$. For the pair the sum is one.

Let $n_f(i,j)$ count $x\ne0,1$ with $f(x)=i$ and $f(1-x)=j$, and define $n_g$ similarly. In $\mathbb F_m^2$ convolve the first array with the second after multiplying both of its indices by $a$, obtaining $n$. Write $u=(r-1)/m$, $v=(s-1)/m$. Multiplication by $\theta_0$ has matrix
$$
              M_{ij}=n(-i,j-i)+(muv+u+v)[j=0]-2uv .               \tag{2}
$$
For a unit output, divide the two summands by the output in each coordinate to get the first count. Output $(0,0)$ contributes $muv[j=0]$. Outputs $(x,0)$ with $x\ne0$ have multiplicity $(u-[j=0])v$ for each $x$. To see this choose the ratio of the two nonzero summands in the first coordinate with character $j$, excluding $-1$. In the second coordinate the summands must be opposites. The character of $-1$ is zero since $m$ is odd. Summing these outputs multiplies their multiplicity by $-1$. The case $(0,y)$ supplies the other correction. This proves (2). For one conductor the matrix is $n_f(-i,j-i)-u[j=0]$.

Multiplication by $\theta_k$ shifts both matrix indices by $-k$. Thus a small linear combination of the periods can be powered in the same dimension. For the first row of section 2 use $r=263$ and label each $\eta_i$ by $f(i)$. Integer powers and the final coefficient gcd suffice. The [replay guide](REPLAY.md) gives the exact polynomial method used.

## 5. Other tests of growing index

* The [complete two-character scans](period-pairs.csv) use the last eleven products in [the earlier progression table](period-powers.csv) at the eleven odd prime indices from 3 through 37. We tested the two individual characters and all $m-1$ nontrivial combinations of the form $f+a g$. Of 2,266 tests, 124 gave a proper split. In 92 paired tests the smaller prime was recovered after neither individual character split the product. The simple period by itself made no membership errors at the designated prime in this sample.
* At [indices 131, 137 and 149](period-high.csv), the last three progression products gave nine checks where the combining scalar was chosen using the reference primes, with nine different-scalar controls. All nine selected combinations split and all nine controls returned one. These were targeted tests. They do not measure the cost of finding the scalar by a full scan.
* In [twelve dense comparisons](period-dense.csv) we used the $13,15$ family again, choosing products to have the same linear dependencies at the two primes in the specified two-character lists of orders 3, 5 and 7, and different ones at 11. Every individual and paired full-power test on the first three lists missed. The list of order 11 split all twelve, including nine cases using a pair. The algorithm scanned the scalars, receiving the product only. The [earlier twelve comparisons closer to the threshold](period-near.csv) behaved similarly. They are kept separate because the distance from the threshold can matter for an interval method. The controls deliberately favor the designated order, and only the specified lists were tested.

The first two bullets use $T=N$ and the last uses $T=195(N-1)+1$. The group-count guarantee is proved separately from these single-period trials. The prime checks for the tables were repeated by recursive primality certificates, and the dense decisions were independently compared with carries. All data are synthetic or reused from the project's arithmetic tests.

The main unsolved problem remains supplying the arithmetic conditions to start this procedure. The data show how the two conditions can fail separately. Neither (1) nor growing the index alone is a universal algorithm.
