# Recovering a period from distances to the nearest multiple

Before the exact cancellation of [note 45](45-odd-digits.md), we investigated whether a short arithmetic expression could replace the quadratic Boolean masks in [note 43](43-digit-orbits.md). This note gives a statistical reduction and a finite search that takes only a modulus and a base. Its remaining cost is evaluating a comparison of two long sums.

## 1. A comparison with two or three coefficients

Let $a$ be a unit modulo $N$, $b$ its modulus bit length, $y_i=[a^i]_N$, $r=\operatorname{ord}_N(a)$ and $L=4^k$ for $k\ge0$. Brackets denote least nonnegative residues. Define $D_Q(z)=\min([z]_Q,Q-[z]_Q)$. We ask for the single bit
$$
         [8|X|\ge\sqrt L],\qquad
 X=\frac1Q\left(\sum_{i=0}^{L-1}D_Q(z_i)
                 -\sum_{i=t}^{t+L-1}D_Q(z_i)\right).
$$
Use $z_i=u y_i+v y_i^2+w$. The random coefficients in either choice are uniform and independent modulo $Q$.

* **Lift.** Take $Q=2^{2b+2}$, random $u,v$ and $w=0$. This works for every $N$.
* **Native.** Take $Q=N$ and random $u,v,w$. This guarantee uses odd squarefree $N$ with a public polynomial bound $U\ge2^{\omega(N)}$ where $\omega$ counts distinct prime factors. For distinct odd semiprimes take $U=4$. In this version $h_i=z_i-w$ obeys $h_{i+2}=(a+a^2)h_{i+1}-a^3h_i\bmod N$, since its two components have ratios $a,a^2$.

For $r\ge2L$, cancellation of common residues leaves $2m$ distinct points with signs $\epsilon_y=\pm1$, where $m=\min(L,\operatorname{dist}(t,r\mathbb Z))$. Each sign occurs $m$ times by the geometry of two cyclic intervals. Write $U=1$ in the lift.

## 2. Moment estimates

Let $e(x)=\exp(2\pi i x)$. The distance $\rho(x)$ to the nearest integer has expansion
$$
 \rho(x)=\frac14-\sum_{j\ne0,\ j\ {\rm odd}}c_j e(jx),
             \qquad c_j=\frac1{\pi^2j^2}.
$$
Integrating twice on the two linear pieces gives these coefficients. Absolute convergence and the Fourier series of a continuous piecewise linear function give equality also at the corners. Evaluation at zero gives $\sum c_j=1/4$. The constant cancels, so $X=-\sum c_j S_j$ with
$$
              S_j=\sum_y\epsilon_y e(j(uy+vy^2+w)/Q).
$$

**Lift.** A mixed contribution for distinct $y,z$ to $\mathbb E(S_j\overline{S_k})$ would require $jy=kz$ and $jy^2=kz^2$ modulo $Q$. Subtraction gives $Q\mid y(y-z)$ since $j$ is odd. This is impossible for distinct nonzero representatives below $N$. At the same point all surviving contributions are nonnegative. Keeping $j=k=1$ and $j=k=-1$, then using the triangle inequality for the upper bound, gives
$$
              4m/\pi^4\le\mathbb E X^2\le m/8 .
$$
The fourth moment of $S_j$ requires equal sums and equal sums of squares of two ordered pairs modulo $Q$. Both congruences are integer equalities since $Q>2N^2$. The sum and product determine the unordered pair, hence $\mathbb E|S_j|^4\le 2(2m)^2$. Taking the triangle inequality in the fourth-power norm and using $\sum c_j=1/4$ gives $\mathbb E X^4\le m^2/32$.

**Native.** Averaging $w$ kills mixed terms unless $j=k\bmod N$, where the sums are identical. The two diagonal terms at $\pm1$ again give $\mathbb E X^2\ge4m/\pi^4$. For the fourth moment of $S_j$ put $g=\gcd(j,N)$ and $M=N/g$. Equal sums and sums of squares hold modulo $M$. At each odd prime of $M$, the pair is determined up to interchange by its sum and product. Squarefreeness gives at most $2^{\omega(N)}$ choices for the second pair modulo $M$, then at most $g^2$ lifts per choice. Consequently
$$
    \|S_j\|_4\le U^{1/4}\sqrt{2m}\sqrt g,\qquad
    \sum c_j\sqrt g\le \frac2{\pi^2}\sum_{j\ge1}j^{-3/2}<1.
$$
The final bound follows by the integral test. Thus $\mathbb E X^4\le4Um^2$ and $\mathbb E X^2\le2\sqrt U m$.

## 3. Search guarantee

In either version $\mathbb E X^2\ge m/25$, $\mathbb E X^2\le2Um$ and $\mathbb E X^4\le4Um^2$. For disjoint stretches ($m=L$), Cauchy–Schwarz on the event $X^2\ge L/64$ gives
$$
 \Pr[8|X|\ge\sqrt L]\ge
       (1/25-1/64)^2/(4U)>1/(8192U).
$$
For $m\le L/(2^{23}U^2)$ the second moment bounds the rate by $128Um/L\le1/(65536U)$. Declare a match when the estimated rate is below $1/(16384U)$. Error at most $1/(65536U)$ suffices. Polynomially many samples suffice by the variance bound for an average of independent bits and a union bound over the polynomial number of comparisons, conditioning on earlier choices.

Use the search of [note 43, section 4](43-digit-orbits.md) with mesh $\max(1,\lfloor L/(2^{23}U^2)\rfloor)$ and include the right endpoint. At unit mesh the exact period is on the grid. Otherwise some grid point within the promised near radius occurs. Try all powers of four with $2L\le N$, retain the first accepted point in $[2L,8L]$, refine around it at a quarter of the scale, and continue through $L=1$. On the branch $2L\le r<8L$, the first accepted point is within strictly less than $L$ of $r$ and no subsequent accepted point can be close to a different multiple. The final integer is $r$. Check order one separately. Return the smallest verified positive candidate. On correct estimates a good branch exists, and all verified candidates are multiples of $r$.

This proves sufficiency of an efficient comparison, with randomized factoring as in [note 42](42-ordinary-periods.md). It leaves the cost of the two long sums. In the lift alone one can use $m\le L/2048$, a cutoff of $0.01$ and sufficiently small estimation error. The sharper fourth moment gives a disjoint rate above $0.019$ and the near rate is at most $1/256$.

## 4. Finite search

[The search table](distance-periods.csv) used a smaller, empirical grid and sample count. Each of 75 inputs was searched in both versions using the least unit at least two. No order was given to the search. All 150 returned orders agreed with independent checks. The half-order gcd on that single base split 65 inputs in each version. A correct order can leave a trivial gcd. Some native tests intentionally fall outside the odd squarefree hypothesis.

| Version | Comparisons | Summand visits | Near hits / tests | Disjoint hits / tests |
|---|---:|---:|---:|---:|
| Lift | 5,290,608 | 36,636,624 | 0 / 13,776 | 2,188,012 / 4,027,440 |
| Native | 5,247,504 | 36,499,536 | 0 / 13,536 | 2,143,113 / 4,011,888 |

Here near means $128m\le L$. Diagnostics only use scales with $2L\le r$. The test used 48 reproducible coefficient choices per scale, reusing them across shifts. These choices and thresholds are outside the probability guarantee above. Summand visits count construction of the shared prefix arrays. Their size can grow exponentially in $b$. An independent audit used scalar modular powers in the lift, the second-order recurrence in the native ring and integer squared comparisons. It matched every search path, count and comparison digest. See [the replay guide](REPLAY.md).
