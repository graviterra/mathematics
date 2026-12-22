# The pairing when we allow arbitrarily many coins

**Graviterra** · Michael J Reale, Ph.D. and ChatGPT Astra (AI)

**Local research note · 19 December 2026 · Written proof**

Let $Z,W$ be independent fair bits, $X=Z\land W$ and $h=2-\tfrac34\log_2 3$. Use the rank pairing of positive unit indicator flags in bits. Under the full partition hypotheses below,
$$
 \boxed{0.20101941729 < k=[X,Z]\le h/2-1/8=0.2806390622\ldots .}
$$
The [upper bound](strictness.md) uses the two ways to recover the order of the coins. Here we prove the lower bound and a data processing inequality. Neither endpoint is asserted to be optimal. The [exact interval on four outcomes alone](pairing.md) addresses a different question.

We use the chain, permutation and disjoint sum axioms with the rank interpolation facts of [§1 of the upper bound](strictness.md). We also use (O7) of [Ulam.ai, Definition 4.1](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=11) to replicate any pair. The product isometry under (A2) would suffice instead. Finite rational laws can be realized on blocks of the unrestricted mixed-alphabet product. Reports with the same joint law have the same pairing. Append unused coordinates to make both spaces equally large, then permute the equal-sized joint cells into one another.

## 1. Two consequences of the axioms

Write reports for their flags, and $\boxplus$ for twice the metric midpoint. First, for any four flags,
$$
 [U,S]+[V,T]-[U,T]-[V,S]\le d(U,V)d(S,T). \tag{1}
$$
Indeed $d(U\boxplus xT,V\boxplus xS)^2$ is nonnegative and, by the norm formula and superadditivity of the cross pairing, at most
$$
 d(U,V)^2+x^2d(S,T)^2-2x\big([U,S]+[V,T]-[U,T]-[V,S]\big).
$$
Optimize over $x>0$. This uses no subtraction of flags.

Second, if $R$ refines $P$, then
$$
 [Y,R]\ge [Y,P],\qquad
 [Y,R]=[Y,P]\ \text{if }Y\text{ and }R\text{ are conditionally independent given }P. \tag{2}
$$
In particular, if $Y-P-V$ is a Markov chain, $[Y,V]\le [Y,(P,V)]=[Y,P]$.

For the proof, (O7) on one input block with two identical scalar columns preserves the dimension of the sum of the two cuts, hence the intersection ranks by modularity. Apply it at all thresholds. The positive indicator on $m$ disjoint copies is the sum of the individual indicators by (O5). Scaling by $1/\sqrt m$ gives
$$
 [Y^m,P^m]=m[Y,P]
$$
and likewise for every pair. Recall the chain bound $d(L,N)\le\sqrt{H(L\mid N)}+\sqrt{H(N\mid L)}$ by passing through the joint report. Changing either input by $o(\sqrt m)$ in distance changes pairings of flags of norm $O(\sqrt m)$ by $o(m)$, by polarization.

Put $r=H(R\mid P)$. At $r=0$ there is nothing to show. Otherwise extract a uniform binary label $D$ of length $\lfloor m(r-m^{-1/4})\rfloor$ from $R^m$, with $H(D\mid R^m)=o(m)$, exactly independent of $P^m$. In the conditional independence case require exact independence of $(Y^m,P^m)$ instead. The conditional entropy rate is still $r$. Indeed [random binning](information.md) with the specified side information makes the joint law $o(1)$ in total variation from the side law times the uniform law. Append a fresh block of the label size. In each side cell reassign surplus labels to deficient labels until the counts are equal, possible by divisibility. This changes an $o(1)$ fraction of labels. Recording an error bit and the label just on error proves the entropy estimate.

Now $K=(P^m,D)$ has entropy $mH(R)-o(m)$ and $H(K\mid R^m)=o(m)$, so $d(K,R^m)=o(\sqrt m)$. A relabeling puts $P^m,D$ on separate blocks, giving $K=P^m\boxplus D$. Thus $[Y^m,K]\ge [Y^m,P^m]$ by nonnegativity. In the conditional independence case $D$ is independent of the pair. The [reordering identity](strictness.md) gives
$$
 Y^m\boxplus K=(Y^m\boxplus P^m)\boxplus D,\qquad
 [Y^m\boxplus P^m,D]=0 .
$$
Taking norms gives $[Y^m,K]=[Y^m,P^m]$ in that case. Divide by $m$ and take the limit to prove (2).

## 2. A four-point inequality

Name the four equiprobable outcomes $a,b,c,d$. Write $A,B$ for the events singling out $a,b$ respectively, viewed as binary reports. Let $\ell=[A,B]$, and set
$$
 U=a\mid c\mid bd,\qquad V=b\mid d\mid ac,\qquad P=ac\mid bd.
$$
Here vertical bars separate cells. Both $U,V$ reveal $P$, and given $P$ one of the two is constant. By (2), $[U,V]=[U,P]=1$. Also $A$ and $V$ are independent given $P$, as are $B$ and $U$. Thus $[A,V]=[A,P]=k$ and $[B,U]=k$ by symmetry. Since $[A,U]=[B,V]=h$, (1) gives
$$
 2(h-k)\le d(A,B)d(U,V)=\sqrt{2(h-\ell)},\qquad
 k\ge h-\sqrt{(h-\ell)/2}. \tag{3}
$$

With $J=(A,B)$, $H(J)=j=3/2$, test $A\boxplus B$ against $J$. Then $(2h)^2\le j(2h+2\ell)$ gives $\ell\ge 4h^2/3-h$. This already proves $k\ge h-\sqrt{h(1-2h/3)}$. We improve the estimate by testing against several coarsenings of $J$ simultaneously.

## 3. Keep part of a report and resample the rest

The following argument works for arbitrary finite rational reports $A,B$. Take a function $G$ of $B$, and put
$$
 R=(A,G),\quad J=(A,B),\quad a=H(B\mid R),\quad b=H(B\mid G).
$$
Draw $B'$ independently of $B$ conditionally on $R$, with the same conditional law. All probabilities are rational and the enlargement is finite. Set $J'=(A,B')$. Then $G$ is also the same function of $B'$, and $R$ is common to $J,J'$. By (2),
$$
 [B,J']=[B,R]=[B',J],\qquad [J,J']=H(R).
$$
Also $[B,B']\ge H(G)$ by (2). Hence $d(B,B')^2\le2b$ and $d(J,J')^2=2a$. Applying (1) to the two pairs gives
$$
 \boxed{[B,R]\ge H(B)-\sqrt{ab}.} \tag{4}
$$
If $R$ reveals some of $B$ through $A$, the entropy $a$ is smaller than $b$. The square root in (4) then improves the bound $[B,R]\ge H(G)$.

We can even replace $b$ under the square root by $H(B,B'\mid G)/2$. Indeed $B,B'$ both lie at squared distance $H(B,B'\mid G)/4$ from the midpoint of $G$ and $(B,B')$, by the entropy-chain law. Apply the triangle inequality. This refinement measures how often two resampled words still agree.

## 4. A nested family of partial reports

Return to disjoint quarter events $A,B$. Use $m$ independent trials and write the event strings as $A_m,B_m$. Fix rational numbers $0<u_1<\cdots<u_N<1/4$. Define, with $H_2$ the binary entropy,
$$
 w_i=3/4+u_i,\quad
 a_i=(1/2+u_i)H_2(u_i/(1/2+u_i)),\qquad
 b_i=w_i H_2(u_i/w_i).
$$
We construct functions $G_i$ of $B_m$ that reveal $(1/4-u_i)m$ positions known to be ones on typical words. The flags $R_i=(A_m,G_i)$ form a chain, with $R_0=(A_m,B_m)$ the finest. We claim
$$
 H(B_m\mid G_i)=mb_i+o(m),\qquad
 H(B_m\mid R_i)=ma_i+o(m). \tag{5}
$$

Take $m$ through multiples clearing the denominators. An atypical $B_m$ has weight outside $m/4\pm m^{2/3}$. Its probability tends to zero by Chebyshev. On such words reveal the entire word at every level. Otherwise record the weight and choose the marks in the order $N,N-1,\ldots,1$. Keep the history of **all** selections in each successively finer label.

Here is the covering count guaranteeing short labels. For the initial stage use $u_{N+1}=1/4$, $w_{N+1}=1$, $b_{N+1}=h$. At the step from $i+1$ to $i$ there are $L=w_{i+1}m$ unmarked slots with $K=u_{i+1}m+O(m^{2/3})$ ones. To mark another $D=(u_{i+1}-u_i)m$ ones, a uniformly chosen $D$-subset works with probability
$$
 p=\frac{\binom KD}{\binom LD}
   =\frac{\binom{L-D}{K-D}}{\binom LK}
   =2^{-m(b_{i+1}-b_i)+o(m)}.
$$
The last estimate is the binomial entropy estimate, uniform over the stated weights. A list of $\lceil 2m/p\rceil$ independent attempts misses any fixed support with probability at most $e^{-2m}$. There are at most $2^m$ supports, so a fixed covering list exists. For each weight and history fix such a list, numbering the remaining slots in order. Record the first successful index. Summing the logarithms telescopes. The atypical branch costs $o(m)$ in expectation and the weight takes $O(\log m)$ bits. Therefore $H(G_i)\le m(h-b_i)+o(m)$.

Given the marks, the remaining ones are in $w_i m$ slots, giving the matching upper bound $H(B_m\mid G_i)\le mb_i+o(m)$ by counting. Given $A_m$ as well, its ones are excluded, leaving $(1/2+u_i)m+O(m^{2/3})$ places on typical pairs, giving $H(B_m\mid R_i)\le ma_i+o(m)$. The atypical contribution is $o(m)$, using one bit to indicate typicality. For the reverse bound use
$$
 H(A_m\mid G_i)\le m w_i H_2(1/(4w_i))+o(m)
$$
since the ones of $A_m$ avoid all marks. Subtract this and $H(G_i)$ from $mj$. The identity $j-h+b_i-w_iH_2(1/(4w_i))=a_i$ follows by expanding the logarithms. This proves (5).

### Overlap in the resampled word

For each $i$ resample $B_m'$ given $R_i$ as in §3. Different tests can use different resamplings. Temporarily omit the index $i$ and put
$$
 q=u/w,\qquad \rho=\frac{q^2}{1-1/(4w)},\qquad
 f=\frac{w}{2}H(\rho,q-\rho,q-\rho,1-2q+\rho).
$$
Here $H$ is Shannon entropy in bits. Then
$$
 H(B_m,B_m'\mid G_i)\le 2mf_i+o(m).
$$
To see this, condition on the typical branch for $B_m$ and select a uniformly random unmarked position $I$ given $G_i$, independently of the words given that label. Put $p=\Pr((B_m)_I=1\mid R_i,I)$. Its mean tends to $q$, and it vanishes if $(A_m)_I=1$. The latter event has probability tending to $1/(4w)$, since all ones of $A_m$ are unmarked. The chance of two ones at the chosen position is $\mathbb E p^2$, at least $\rho-o(1)$ by Cauchy's inequality. Subadditivity of entropy over the unmarked positions and removal of the conditioning bound the entropy per unmarked position by that of the random pair of bits at $I$. Both marginals tend to $q$. At fixed equal marginals the joint entropy decreases as the overlap increases above $q^2$, since its derivative at overlap $x$ is
$$
 \log_2\frac{(q-x)^2}{x(1-2q+x)}.
$$
Continuity gives the bound, and on the atypical branch the label determines the word.

Define $a_0=z_0=0$ and $z_i=\sqrt{a_i f_i}$ for $i\ge1$. Equations (4)–(5), with the improvement at the end of §3, give
$$
 [B_m,R_i]\ge m(h-z_i)-o(m),\qquad
 H(R_i)=m(j-a_i)+o(m).
$$
The case $i=0$ is direct. Since $R_i$ always contains $A_m$, we have $[A_m,R_i]=mh$.

## 5. Testing the entire chain at once

For $t>0$ put $S=tA_m\boxplus B_m$, $v=(t+1)h$. By exact replication and superadditivity,
$$
 \|S\|^2=m((t^2+1)h+2t\ell),\qquad [S,R_i]\ge m(v-z_i)-o(m).
$$
Choose slopes
$$
 s_i=\frac{z_i-z_{i-1}}{a_i-a_{i-1}}\quad(1\le i\le N),\qquad
 c=\frac{v-z_N}{j-a_N}.
$$
Suppose $0\le s_1\le\cdots\le s_N\le c$. On the chain use the weighted sum
$$
 L=s_1R_0\boxplus(s_2-s_1)R_1\boxplus\cdots\boxplus
    (s_N-s_{N-1})R_{N-1}\boxplus(c-s_N)R_N.
$$
All coefficients are nonnegative. On one chain this is ordinary addition of the entropy quantiles by the chain law and uniqueness of metric interpolation. In the layer between $R_{i-1}$ and $R_i$ the score is $s_i$, and on the common initial interval it is $c$. Consequently
$$
 \|L\|^2=mE+o(m),\qquad
 E=(j-a_N)c^2+\sum_{i=1}^N(a_i-a_{i-1})s_i^2 .
$$
Superadditivity and telescoping give
$$
 [S,L]\ge m\left(c(v-z_N)+\sum_{i=1}^N s_i(z_i-z_{i-1})\right)-o(m)=mE-o(m).
$$
Use $d(S,L)^2\ge0$ and let $m$ tend to infinity. We obtain
$$
 \ell\ge \ell_*=\frac{E-(t^2+1)h}{2t},\qquad
 k\ge h-\sqrt{(h-\ell_*)/2}
$$
by (3). No common probability space for the geometric scores of different chains was assumed.

### A numerical certificate

Take $N=64$, $u_i=\frac3{20}(i/64)^2$, $t=1023/1000$. The following open intervals enclose the quantities in the test.

| Quantity | Lower | Upper |
|---|---:|---:|
| $s_1$ | 1.01908507 | 1.01908508 |
| $\min_{2\le i\le64}(s_i-s_{i-1})$ | 0.00088418 | 0.00088419 |
| $s_{64}$ | 1.10083482 | 1.10083483 |
| $c$ | 1.10492919 | 1.10492920 |
| $E$ | 1.79625424929 | 1.79625424930 |
| $\ell_*$ | 0.06644674512 | 0.06644674513 |
| $h-\sqrt{(h-\ell_*)/2}$ | 0.20101941729 | 0.20101941730 |

The arithmetic can be checked entirely with integers. For each rational probability $p$ write $p=2^d x$ with $1\le x<2$. Evaluate $\log_2 p=d+\log x/\log 2$. For $1\le y\le2$ set $r=(y-1)/(y+1)$ and enclose $\log y$ between
$$
 2\sum_{j=0}^{35}\frac{r^{2j+1}}{2j+1}
 \quad\text{and that sum plus}\quad
 \frac{2r^{73}}{73(1-r^2)} .
$$
This follows by integrating the geometric series. Use the exact rational endpoints before dividing to obtain each base-two logarithm. Round that interval and subsequent arithmetic operations outwards to multiples of $10^{-30}$. For square roots use the integer square root after multiplying the endpoints by $10^{60}$ and rounding down, adding one to the upper integer root. These checks give the intervals above. They certify only the final numerical inequalities. The construction and the limiting argument are written proofs, with no Lean verification here.

## What is still missing

An interval of necessary bounds cannot establish that two distinct values occur in the unrestricted system. The [two-bit models](pairing.md) answer the restricted question, and their other pairings obstruct extension. The unrestricted uniqueness question would require a further rigidity argument or two full assignments with different values of $k$.
