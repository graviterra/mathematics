# A weak measurement whose training labels can be generated publicly

The weak predictions in [note 28](28-disagreement.md) use a hidden prime's label as the target. Here a training example needs only the public integer, a small auxiliary ring, and a choice of random **known** integers. A second, publicly computable observation applies an unknown translation to the example. The phase difference between two averages measures a coordinate of that translation.

This is a conditional algorithm. The nontrivial unresolved part is to find a sufficiently correlated function that is cheap to evaluate. In the deterministic version we must also approximate the two averages in polynomial time. The small dictionary experiment at the end gives a working exponential-cost example.

## 1. A general measurement lemma

Write $e(u)=\exp(2\pi i u)$. Suppose $\Psi:\mathbb Z^s\to G$ is a public homomorphism into a finite abelian group written multiplicatively. Let $T$ be a publicly supplied point satisfying
$$
                    T=\Psi(W),\qquad \|W\|_1\le2bA,
$$
where $W$ is unknown and $A$ is a positive integer scale. The map need not be injective. Take a positive integer $B\ge2$ and
$$
        K=16 b A,\qquad L=2^{18} b B K,\qquad
        \epsilon=1/(2^{14}bB).
$$
Let $x$ be uniform on $\{0,\ldots,L-1\}^s$. For a coordinate $a$ choose **one and the same** complex function $f$ of group elements with $|f|\le1$. Auxiliary public parameters may enter the function. Compute or estimate
$$
 c=\mathbb E_x f(\Psi(x))e(-x_a/K),\qquad
 c'=\mathbb E_x f(T\Psi(x))e(-x_a/K).                           \tag{1}
$$
The two input distributions are accessible without $W$. The signs in the exponents matter.

Substitute $y=x+W$ in the second average. On the overlap of the original and translated boxes the summands agree after extracting $e(W_a/K)$. The fraction lost on either side is at most $\sum_i|W_i|/L$ by the union bound. Hence
$$
                   |c'-e(W_a/K)c|\le2\|W\|_1/L\le\epsilon.       \tag{2}
$$
Large box length and shorter wavelength are separate choices. Using the entire box as the wavelength can make the boundary error as large as the signal.

Suppose both estimates $\widehat c,\widehat c'$ have absolute error at most $\epsilon$. Retain the coordinate if $|\widehat c|\ge1/(2B)$. Every coordinate with $|c|\ge1/B$ is retained. For every retained coordinate we can recover $W_a$ to error at most $A/16$.

For a proof, on the grid of step $A/256$ in $[-2bA,2bA]$ minimize
$$
                         |\widehat c'-e(z/K)\widehat c|
$$
to additive error $\epsilon$. There are at most $1024b+1$ points. At $z=W_a$ the residual is at most $3\epsilon$ by (2). A nearest grid point increases this by at most $|\widehat c|2\pi A/(512K)$. Thus the selected point satisfies
$$
 |e(z/K)-e(W_a/K)|
             \le 7\epsilon/|\widehat c| + 2\pi A/(512K).
$$
Both arguments lie between $-1/8$ and $1/8$ in turns. The left side is at least $4|z-W_a|/K$ by the sine chord bound. Using $|\widehat c|\ge1/(2B)$ gives $|z-W_a|<A/16$. Rational arithmetic with sufficient guard bits implements the grid comparisons. Complex exponentials of rational turns in a bounded interval can be approximated by range reduction and the Taylor series with polynomially many bits of precision. Compare the squared modulus of the estimated coefficient to the squared rational cutoff.

## 2. What must be predicted

The training label $e(x_a/K)$ in (1) is known at sampling time. The prediction sees the **group image** and public parameters. It cannot use $x$ directly or be told which of the two experiments produced a point. The two averages must use the same frozen predictor. In a training scenario, use fresh independent observations to measure it.

A binary target suffices. For example generate a random sign of mean $\cos(2\pi x_a/K)$ using a random threshold. A sign predictor from the image with accuracy at least $1/2+1/(2B)$ against that label has real part of $c$ at least $1/B$. Finite-precision generation can use slightly more advantage or enlarge $B$ by a constant factor. The label is a function of the chosen exponents and a public sampling rule. Generating it requires no test of a hidden divisor or binomial coefficient.

There are two cost statements.

* Given deterministic inverse-polynomial approximations to (1) with the specified precision, the decoder is deterministic. The proof does not establish such approximations for arbitrary predictors.
* Given an efficient bounded predictor, fresh uniform sampling gives a randomized estimate in polynomial time when $B$, $s$, the number of measurements and $\log A$ are polynomially bounded in $b$. For instance, for $M$ complex averages, take $\lceil16M/\epsilon^2\rceil$ samples per average. The mean squared deviation is at most the reciprocal sample count. Markov's inequality at error $\epsilon/2$ and a union bound give simultaneous success probability at least $3/4$, leaving $\epsilon/2$ for numerical error. If the predictor guarantee holds on every residual input, each attempted split can be verified and failed attempts repeated. This gives expected polynomial time, with no acceptance of an unverified factor. It does not imply a deterministic bound.

## 3. A sufficient condition for the original problem on all inputs

Apply [note 37](37-divisor-shift.md). For each residual odd composite after the small-prime test, generate the auxiliary batch of its section 3. For each trial scale $A$ and prime $r$ take $\Psi=\Psi_g$ on the $r-1$ residue coordinates, and $T=g^N$. The units may be chosen by any deterministic polynomial-time public rule. Use (1) for each coordinate. Retain the coordinates passing the correlation cutoff and having estimated displacement at least $A/4$. Drop overlong lists as in note 37.

Here is an explicit sufficient hypothesis. For fixed inverse-polynomial $\eta$ and polynomially bounded $B$, at the scale $D_0\le A<2D_0$ of note 37, the fields where $|c|\ge1/B$ **at the least prime's coordinate** have product at least $Q^\eta$. A polynomial-size collection of candidate predictors per coordinate also works, since we can select the first one meeting the cutoff. The procedure never needs the least prime's name. It tries every coordinate and every scale.

The measurement lemma, (3) of note 37, and list decoding then recover a proper factor. The hypothesis is required at every residual composite. With the corresponding access to the averages this yields the two conditional complexity conclusions of section 2 for the full divisibility task.

One cannot simply assume a predictor exists. If $\Psi$ has a short kernel vector $V$, equation (2) with $T=1$ forces
$$
        |c|\,|1-e(V_a/K)|\le2\|V\|_1/L .
$$
A hidden period with a large phase can rule out the desired correlation for the chosen observation. With unrestricted computation a kernel-free box admits a perfect dictionary on the training inputs. Its evaluation may still cost exponential time.

## 4. A stronger information guarantee for semiprimes

On $N=pq$ the publicly generated family of [note 36](36-collision-maps.md) contains the map $\Psi(x,y)=A_1^x A_2^y$ of its section 4 with $T=\Psi(q,p)$. The two bases here are tuples. For this paragraph use scale $A=N$ and take the height $H$ large enough to include exponents up to $L+N$. The theorem makes this entire box injective on one member. Thus the training coordinate is uniquely specified by its image, irrespective of how hard it is to compute.

For **exact** recovery using a single coordinate, replace the wavelength $K$ in (1) by $16N$ and take $L=2^{18} B K$. Suppose a single predictor with $|c|\ge1/B$ works for the first coordinate on this member. Keep the training box and predictor fixed. Starting with $s_0=0$, use translations
$$
                          T_j=T^{2^j} A_1^{-s_j}
$$
only if the second coordinate is also kept small. Simply ignoring its growth would invalidate (2). One valid procedure uses predictors for **both** coordinates and separate correction integers. With $z_0=(0,0)$ and $w=(q,p)$, take
$$
       T_j=T^{2^j}\Psi(-z_j)=\Psi(2^j w-z_j).
$$
Apply the lemma with its parameter $b$ replaced by 1, scale $N$, and the two predictors, to estimate the two residuals to $N/16$. Twice the sum of $z_j$ and the residual estimate, rounded coordinatewise to an integer, gives $z_{j+1}$. The next residual in each coordinate is at most $N/8+1/2\le N$ for $N\ge2$. The first residual also obeys the bound. After $b+2$ steps rounding $z_{b+2}/2^{b+2}$ gives both primes exactly. Inverses of the tuple entries exist on a good member. Test unit status on other members by polynomial inversion or the resultant with $\Phi_r$. A proper gcd can itself give a split.

One predictor for the first coordinate actually suffices with a change of the second sampling range. Use the same $K,L$ for the first coordinate but a range of length $2^{b+3}L$ for the second, increasing $H$ accordingly. Require the bias for this new box. With $T_j=T^{2^j}A_1^{-s_j}$, the first displacement stays below $N$ by the same correction recurrence and the second is at most $2^{b+1}N$ through the last measurement at $j=b+1$. Its contribution to the boundary fraction is at most $N/(4L)$. The proof of (2) still applies, and the first coordinate yields $q$. This version needs no predictor for the other exponent. The bias promises for the two box shapes are different.

## 5. A fully public but expensive check

[The dictionary results](public-labels.csv) use all 48 products of primes $7\le p<q<60$ with $q<2p$. The procedure receives only $N$. It tries $r=13,17,23$ in order, skipping $r\mid N$, and all nonzero $t$ with $v=N/t\bmod r$. Use the single base $1+X$. Take the least power of two $L$ with $L^2\ge4N$. For all $0\le x,y<L$ store the known first exponent for the image $A_1^x A_2^y$. Skip a branch if its dictionary has repeated keys.

On each translated example $T A_1^x A_2^y$ with a dictionary match of label $x'$, contribute $e((x'-x)/L)$. A miss contributes zero. Round the phase of the sum to a residue modulo $L$ and accept only a verified proper factor. This finite check uses a full dictionary, a single ring element, and exact overlapping samples. It does not implement the asymptotic weak-bias parameters of section 1.

All 48 inputs split. On the successful branches 494,592 labeled inputs gave 212,700 shifted matches. Every match on a given branch had the same exponent difference. For example at $N=77$, $r=13$, $t=7$, $v=11$, the $32^2$ labels had 525 matches, all displaced by 11 in the first coordinate. On every recorded branch the number was exactly $(L-p)(L-q)$ after recovering the factors. Counts exclude unsuccessful branches. Building even one such table costs $\Theta(N)$ entries. This is a demonstration of the public training mechanism, not an improvement over ordinary trial division.

The unresolved constructive question is whether a much smaller computation can give the required phase correlation from images of chosen powers. Publicly generated labels make that a measurable question before any factors are supplied.
