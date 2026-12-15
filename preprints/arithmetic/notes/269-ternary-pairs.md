# Complementary divisor pairs suffice at linear ternary precision

Research derivation and tests • 15 December 2026

A choice between $d$ and $N/d$ is unnecessary. The following decoder takes only even moments of their logarithmic difference, averaged over unordered coprime factor pairs. This matches the pairing of [note 268](268-complement-bases.md) when its discriminant is the input. The decoder works for general positive integers after removing powers of three. It does not require a quadratic form.

The difference from [ordinary divisor moments](24-divisor-moments.md) and [small-field histograms](27-residue-counts.md) is a single fixed base, a unit at every cumulant order and a direct bound on how much precision clustered roots consume. The input measurements still need an evaluator. [Note 270](270-one-contrast.md) gives a separate route using one scalar per requested direction.

## 1. Measurements

Take $N>1$, $3\nmid N$, and let $w$ be the largest integer with $(w+1)!\le N$. Put
$$
 L=\min\{j:3^j>2N\},\qquad K=5L+\nu_3(w!).
$$
The maximal prime powers $P_i=p_i^{e_i}$ in $N$ number $t\le w$, by ordering them. Use $\lambda(u)$ to denote the base-four logarithm of the choice of $\pm u$ equal to one modulo three, calculated modulo $3^K$ in the exponent and modulo $3^{K+1}$ in the unit. Cubing gives $\nu_3(4^{3^j}-1)=j+1$. Thus the logarithm exists, is additive on products, and can be found by testing three alternatives at each digit. Compatible lifts define the same notation in the 3-adic integers. In particular
$$
 \lambda(u)=\lambda(v)\bmod3^h
 \quad\Longleftrightarrow\quad u=\pm v\bmod3^{h+1}.
$$

Use uniform unordered pairs $d,N/d$ with $\gcd(d,N/d)=1$. The only supplied measurements are
$$
      m_j=\mathbb E[(\lambda(d)-\lambda(N/d))^{2j}]\bmod3^K,
                    \qquad 1\le j\le w .
$$
The division is legitimate because there are $2^{t-1}$ pairs. The decoder needs neither that count nor $t$. With both orientations allowed the difference has distribution $\sum_i\epsilon_i x_i$, with $x_i=\lambda(P_i)$ and independent uniform signs. Even moments agree in the two distributions.

## 2. A unit at every order

Write $g_j$ for the cumulant of order $2j$ and $c_j$ for that of one uniform sign. Compute
$$
 g_j=m_j-\sum_{i=1}^{j-1}\binom{2j-1}{2i-1}g_i m_{j-i}.
$$
For $c_j$ replace every moment by one. This is coefficient comparison after differentiating the logarithm of the moment generating function. One can do the formal identity over rationals first. The displayed recurrence uses only integers. Since that generating function is $\prod_i\cosh(x_i Z)$, logarithmic differentiation gives
$$
                     g_j=c_j\sum_i x_i^{2j}.
$$
Every $c_j$ is one modulo three. In the variable $y=\tanh Z$, differentiation is $D=(1-y^2)d/dy$ and $c_j$ is $D^{2j-1}y$ at zero. In characteristic three $D^3$ is a derivation by the product rule, and $D^3y=-2(1-3y^2)(1-y^2)=Dy$ there. The derivations agree on the generator, hence agree everywhere. This proves the unit claim without a Bernoulli denominator estimate.

Thus the first $w$ power sums of the $x_i^2$ are known modulo $3^K$. Newton's recurrence for coefficients $e_j$ of $\prod_i(1-x_i^2 Z)$ divides by $j$ at step $j$. Dividing by the power of three first, then inverting the unit part, costs at most $\nu_3(w!)$ digits altogether, leaving precision $5L$. The largest nonzero index is exactly $t$. Indeed the final nonzero coefficient has valuation $2\sum_i\nu_3(x_i)<2\log_3 N$, since $3^{\nu_3(x_i)+1}$ divides $P_i-1$ or $P_i+1$. Build the monic polynomial
$$
               F(X)=\sum_{j=0}^t e_j X^{2(t-j)}
                    =\prod_i(X-x_i)(X+x_i)
$$
to this precision.

## 3. A bound on an entire path through clustered roots

Let the $2t$ actual roots be $y_a=\pm x_i$ and attach size $U_a=P_i$ to either sign. They are distinct. For different roots,
$$
                    \nu_3(y_a-y_b)<\log_3(U_a U_b).
$$
For the same choice of sign the corresponding power of three one level higher divides $U_a\pm U_b$, with the nonzero choice given by the logarithm. For opposite signs it divides $U_aU_b\pm1$. These integers have magnitude less than $3U_aU_b$. This includes the two signs of one block.

Fix one root $y_1$. Order the others by decreasing $h_j=\nu_3(y_j-y_1)$, starting with $j=2$. The useful step is to charge each agreement to **adjacent roots in this ordering**. They agree with each other through at least the shorter prefix. Consequently
$$
  \sum_{j=2}^{2t}h_j\le\sum_{j=2}^{2t}\nu_3(y_j-y_{j-1})
     <\sum_{j=2}^{2t}\log_3(U_jU_{j-1})
     \le4\log_3 N .
$$
Charging every agreement separately to $U_1$ could spend its entire bit length many times.

For a node polynomial $G$ try each digit $a=0,1,2$. Let $c$ be the multiplicity of $a$ modulo three. Skip $c=0$, and otherwise continue with
$$
                      G(a+3X)/3^c .
$$
This removes $c$ precision digits. Initially and inductively the polynomial is a product of the active linear factors times a polynomial constant and nonzero modulo three. Indeed factors whose next digit differs become units constant modulo three upon substitution. The others give precisely the $c$ factors of three removed. Thus multiplicity counts actual roots even under collision. A path through $L$ digits containing $y_1$ spends
$$
                    L+\sum_{j\ge2}\min(L,h_j)<5L .
$$
No branch runs out of precision. There are at most $2t$ surviving nodes per level. At level $L$ the pair bound ensures all roots have separated.

For each surviving residue $a$, take the smaller representative of $\pm 4^a\bmod 3^{L+1}$. Keep values $d>1$ dividing $N$ with $\gcd(d,N/d)=1$, then keep divisibility-minimal values. Every $P_i$ occurs from its positive logarithm. All other retained numbers would be products of these same blocks, so minimality returns precisely the $P_i$. Extract their prime bases by integer roots and primality tests and compute the [target averages](196-interval-masses.md). All decoder costs are polynomial in the bit length.

## 4. Checks

The [direct census](ternary-census.csv) generated the moments by scanning complementary pairs from $N$ alone on 4,688 inputs. It recovered 9,621 prime-power blocks and verified 145,328 projective masses. In 3,984 inputs some distinct roots overlapped at the first digit or beyond. The scan through the square root is exponential in input bits.

The [44 additional controls](ternary-pairs.csv) used supplied prime powers to generate the measurements, including inputs up to 411 bits, collisions through 48 digits and a case with twelve blocks. All 1,364 masses matched. The largest observed path cost was 591 digits on the 411-bit input, against $5L=1,300$. These controls check the decoder and the collision calculation. They provide no evidence of fast public measurement generation.
