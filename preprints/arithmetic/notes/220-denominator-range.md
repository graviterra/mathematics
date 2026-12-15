# A density bound for every small-norm rational approximation in a denominator range

Research derivation • 15 December 2026

[Note 215](215-private-primes.md) addressed a grid around integer square roots. The new point is to allow a large arbitrary denominator and choose the approximants after seeing the input. The number of possible denominators greatly exceeds the number present at any one input. Counting only **overlapping intervals of admissibility** keeps the collision estimate small.

## 1. Statement

Use natural logs and write $X\le N<2X$, $S=\sqrt{\log X\log\log X}$ and $L(t)=\exp(tS)$. Fix $0<s<1/\sqrt8$, $v>5s/4$, $H\le L(s)$ and $Y=X^{1/4}/L(v)$. For every squarefree $1\le h\le H$ take all coprime positive integers $x,y$ satisfying
$$
              y\le Y,\qquad |q|=|x^2-hNy^2|\le 3\sqrt{hX}.          \tag{1}
$$
Outside a fraction $O(\exp(-cS))$ of inputs for some $c>0$, every row has a prime to an odd exponent that divides no other row in this whole list. Hence the signed parity kernel is zero. This includes [the continued-fraction rows](217-convergents.md) of that denominator range since $2\sqrt{2}<3$. The first $\lfloor(\log X)/16\rfloor$ steps of every such continued fraction lie in the range outside an exceptional set of the same order.

In particular this holds for every fixed polynomial in the bit length as the multiplier bound and every fixed cutoff $X^{1/4-\epsilon}$, $0<\epsilon<1/4$. The conclusion allows adaptive choices from the list. It leaves open longer continued fractions, nonunit tests and other constructions. It gives no sharp transition at exponent $1/4$.

## 2. Few rows have squarefree part supported on small primes

Choose $2s<u<1/(4s)$ and set $B=L(u)$. By equation (1) of note 215 the number of positive integers at most $W_h=3\sqrt{hX}$ having no prime above $B$ to odd exponent is at most
$$
           W_h\exp\big((-1/(4u)+o(1))S\big),
$$
uniformly in $h$. Negative signs cost a factor two. The zero case requires $hN$ square and occurs for at most $O(H\sqrt{HX})$ inputs by enumeration.

Fix $h,y$ and nonzero $q$. Any admissible $x$ gives at most one $N$, and satisfies $x^2=q\bmod hy^2$. Primitivity forces $\gcd(y,q)=1$. At primes dividing $y$ there are only unit roots, and at primes of $h$ outside $y$ the modulus has exponent one. The number of roots is at most $4\tau(h)\tau(y)$, by the elementary local count of note 215. In $0<x\le 3y\sqrt{hX}$ each class occurs $O(\sqrt{X/h}/y)$ times, since $y\le\sqrt{X/h}$. Summing over $q$ cancels the square roots of $h$. The remaining denominator sum satisfies
$$
                  \sum_{y\le Y}\frac{\tau(y)}y
                   \le (1+\log Y)^2
$$
by summing over pairs with product at most $Y$. Since $\tau(h)=\exp(o(S))$ uniformly here, the exceptional count is at most $X\exp((s-1/(4u)+o(1))S)$.

## 3. Large primes shared by two approximants

For each triple $h,x,y$, condition (1) cuts out one interval of inputs. The crude number of nonempty intervals is
$$
       I\ll \sum_{h\le H}\sum_{y\le Y} y\sqrt{hX}
                       \ll H^{3/2}\sqrt X\,Y^2 .
$$
At any one input the number of active intervals is only $M\ll H\log(2Y)$. Indeed (1) implies $|x/y-\sqrt{hN}|\le3/y^2$. For fixed $h$ and $T\le y<2T$, all reduced fractions lie in width $6/T^2$ and distinct ones have spacing at least $1/(4T^2)$. Sum the resulting constant over dyadic ranges.

The total number of intersecting pairs of integer intervals is at most $IM$, by charging each pair at the later left endpoint and breaking ties by index. The sum of their intersection sizes is $O(XM^2)$ by counting at each input.

On an intersection for two distinct triples $(h,x,y),(k,z,t)$ any common prime divides
$$
                       kt^2x^2-hy^2z^2.
$$
This integer is nonzero. Equality would make $h/k$ a rational square, forcing $h=k$, and then the two reduced fractions coincide. It has $O(\log X)$ bits. For a prime $p>B$ in it, $p\mid q$ is impossible if $p\mid y$, and otherwise fixes a unique residue of $N$ modulo $p$ since $h<B$. Thus an intersection of size $a$ costs $O((a/B+1)\log X)$ exceptions. The total fraction is bounded by
$$
 O\left(\left(\frac{M^2}{B}+\frac{IM}{X}\right)\log X\right)
 \le \exp((2s-u+o(1))S)+\exp((5s/2-2v+o(1))S).
$$
Both exponents are negative. Combining sections 2 and 3 proves the private-prime claim. Every nonempty product has a prime of odd valuation.

## 4. A uniform initial segment

For a fractional part in $(0,1)$, let $b_j$ be its continued-fraction digits after the integer part, and $d_j$ the denominator after $j$ such digits, with $d_0=1$. Discard the square inputs already counted. The recurrence yields $\prod b_j\le d_k\le\prod(b_j+1)$ with products through $k$. A cylinder of $k$ digits has length $1/(d_k(d_k+d_{k-1}))$ by evaluating its two endpoints and using the determinant. Consequently the Lebesgue measure of $d_k>Y$ is bounded by
$$
       Y^{-1/2}\left(\sum_{b\ge1}\frac{\sqrt{b+1}}{b^2}\right)^k
       \le Y^{-1/2}(3\sqrt2)^k .
$$
This uses $\sum b^{-3/2}\le3$. For $k=\lfloor(\log X)/16\rfloor$ it is $X^{-\eta+o(1)}$ for some $\eta>0$ because $\log(3\sqrt2)<2$.

To apply the bound at the discrete values $\{\sqrt{hN}\}$, split the bad set by the first digit crossing $Y$. Each preceding finite prefix ends in a reduced rational of denominator at most $Y$. There are $O(Y^2)$ such prefixes in total since a rational has at most two finite simple continued fractions with positive digits. For each prefix, the next digits causing a crossing form one tail of consecutive digits and hence one interval up to rational endpoints. The initial empty prefix is included.

For fixed $h$ there are $O(\sqrt{hX})$ integer parts of $\sqrt{hN}$. On each such cell the inverse map to $N$ has derivative $O(\sqrt{X/h})$. Integrating the bad length and allowing one rounding error per interval per cell costs at most
$$
               O(X^{1-\eta+o(1)}+\sqrt{hX}Y^2)
$$
inputs per $h$. After summing and dividing by $X$ the second term is at most $L(3s/2-2v)$, again exponentially small in $S$. This proves the stated initial segment, with slack for the integer-part step.

The exception bound remains negligible on balanced products of two distinct primes by the counting argument in note 215. For the external characters the immediate consequence is that any useful square dependency on a typical input must leave this entire denominator range, under the stated multiplier bound. Going deeper is computationally possible. No polynomial upper bound for the first useful dependency is obtained here.
