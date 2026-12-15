# From a near-square grid to deep continued fractions

Research derivation and finite audit • 15 December 2026

The [earlier grid](214-square-kernel.md) succeeded on two of nine fixed stress inputs. All nine now have [independently replayable square witnesses](convergent-witnesses.csv) supplying all 279 masses from [note 196](196-interval-masses.md). Six succeeded on the first continued-fraction schedule. Two more required concentrating the same row budget, and the last needed a larger budget in this experiment. These schedules were explored in sequence on known controls. They are neither a blind validation set nor an asymptotic guarantee.

The row source is classical CFRAC, as in [Morrison and Brillhart, A Method of Factoring and the Factorization of F₇](https://www.jstor.org/stable/2005475) and [Williams on quadratic irrationals](https://cr.yp.to/bib/1987/williams.pdf). The points of the exercise are the controlled comparison, the exact analysis of the first dependencies and the external character calculation in [note 218](218-external-character.md). We make no historical priority claim.

## Small norms far from the starting point

Set $D=hN$, positive and nonsquare. Start at $(P_0,Q_0)=(0,1)$, $a_0=\lfloor\sqrt D\rfloor$. At step $i\ge1$ use
$$
 P_i=a_{i-1}Q_{i-1}-P_{i-1},\quad Q_i=(D-P_i^2)/Q_{i-1},
 \qquad a_i=\lfloor(a_0+P_i)/Q_i\rfloor.
$$
With $(x_{-1},x_0)=(0,1)$ and $(y_{-1},y_0)=(1,0)$ form $u_i=a_{i-1}u_{i-1}+u_{i-2}$ for both sequences. This indexing puts the integer part at step one. Successive complete quotients are $(\sqrt D+P_i)/Q_i$, as follows by rationalizing the reciprocal. They exceed one and have conjugates in $(-1,0)$ after step one inclusive. Thus $0<P_i<\sqrt D$ and $0<Q_i<2\sqrt D$.

Substitution into the continued fraction gives $x_i=P_i y_i+Q_i y_{i-1}$ and $D y_i=P_i x_i+Q_i x_{i-1}$. The determinant alternates, so
$$
 q_i=x_i^2-Dy_i^2=(-1)^i Q_i,\qquad x_i^2\equiv q_i\pmod N.
$$
The convergents are primitive. In particular $y_i$ is a unit modulo $Q_i$ and $P_i$ supplies the oriented root $x_i/y_i$ there. This last fact will matter in the next note. The denominator may have hundreds of thousands of bits even as the residue $q_i$ stays small. Computing the residue and $x_i\bmod N$ does not require the full denominator.

## What the nine tests establish

Let $b$ be the bit length of $N$, $L=b^2$. [The table](convergent-search.csv) records four schedules. The many schedule takes the same 12 squarefree multipliers as the earlier grid and $L$ convergents per multiplier. The one schedule puts $12L$ convergents on its highest-scoring multiplier other than one. The rank schedule chooses a single multiplier by the local score below and uses $12L$ convergents. The long schedule doubles this last budget to $24L$ on the remaining failure. Runs with identical choices are retained for comparison.

| Input bits | Earlier grid kernel | Many kernel | Many splitting basis vectors | First successful schedule here | Step of its first split |
|---:|---:|---:|---:|---|---:|
|63|908|9089|4531|many|277|
|72|165|7176|3574|many|621|
|79|0|4752|2335|many|1230|
|87|0|3019|1509|many|2356|
|96|0|1119|536|many|5256|
|104|0|200|86|many|9311|
|111|0|1|0|one|64914|
|120|0|0|0|one|119853|
|127|0|0|0|long|348628|

The many schedule tested 1,030,140 distinct rows, matching the previous total. Across its nine runs 1,577 rows satisfied $y_i^4\le N$. The kernel restricted to these rows was zero each time. [Note 220](220-denominator-range.md) proves a related density bound below a smaller cutoff. Equal row counts need not mean equal wall times.

For the rank score take squarefree $1\le h\le128$ maximizing
$$
   -\tfrac12\log h+\sum_{p\le199}\log(p)\ \lambda_p(hN).
$$
For a random primitive pair over the $p$-adics the probability that $p^j$ divides its norm is $\rho(p^j)/(p^{j-1}(p+1))$, where $\rho$ counts roots of $D$ modulo that power. Indeed the denominator coordinate must be a unit with conditional probability $p/(p+1)$, and its ratio with the numerator then gives a uniform residue. Sum these probabilities over $j$. At odd primes this gives $\lambda_p=2p/(p^2-1)$ for a split prime, zero for an inert prime and $1/(p+1)$ at valuation one in $D$. At 2, for $4\nmid D$, it gives $4/3$ for residue one modulo eight, $2/3$ for five and $1/3$ otherwise. The experiments meet these valuation restrictions. This is only a multiplier heuristic. The actual convergents need not follow the random-pair model.

## Why the first dependency repeatedly gives no information

Write $\alpha_i=x_i+y_i\sqrt D$. Every one of the 16 runs with a nonzero kernel had a first dependency of weight three on a single multiplier. Some runs share this triple. In [all 16 recorded instances](convergent-identities.csv) direct integer multiplication verified
$$
            \alpha_i\alpha_j=c\alpha_k,\qquad
            c=\sqrt{q_iq_jq_k}/|q_k|\in\mathbb Z_{>0}.
$$
Both coefficients were checked, including those at the largest indices. Thus $x_i x_j x_k\equiv c x_k^2\equiv c q_k\pmod N$. This equals the positive square root up to a single global sign. Replacing any numerator by its smaller signed representative can only change that common sign. Such a dependency cannot split any odd input on which the numerators are units. This explains these particular failures. Weight three alone does not prove the identity.

On the 127-bit product the first one-multiplier trial with $h=61$ had only this type of dependency. The rank score selected $h=1$. At $12L$ it had three dependencies and no split. At $24L$ it had 192 dependencies of which 78 basis vectors split. The first split used 607 convergents. Its two modular values were
$$
 161412060944044815083068174874928246867,\qquad
 18426362685987034323512458617729896561.
$$
The gcd of their difference with $163502268715333671828163937440777170781$ is $11073244426191177941$. The complementary factor is $14765525118239707241$. No row with a nonsmooth residual was ruled out solely because of that residual. In fact the rows smooth through $L$ alone still had zero kernel on this run.

The [replay instructions](REPLAY.md) include the step lists, signs, indexing, rank calculation and independent witness checks. A draft denominator diagnostic initially updated the wrong previous term. The reported schedules use the corrected recurrence above. The modular residues and split counts were unchanged on the repeated nine-run comparison. No bound on the depth of a successful search follows.
