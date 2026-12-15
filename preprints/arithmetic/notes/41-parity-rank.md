# Almost full matrix rank is necessary to read the bit

[Note 40](40-parity-readout.md) asks for a correlation between a known random exponent bit and a function of two inputs, the base $h$ and the resulting point $Y$. We can rule out broad classes of predictors **without any restrictions on the time spent on an individual input**. The result applies to the random odd-order bases of note 39, not to every possible base distribution.

Let $M_{h,Y}$ be the real matrix of a predictor's responses, with coin averages taken in the case of randomized prediction. Assume $|M_{h,Y}|\le1$ everywhere. Write $d=\varphi(r-1)$. For polynomial $B\ge2$ and the box in [note 39](39-primitive-powers.md), the following implication holds uniformly on the residual inputs:
$$
 \boxed{\quad
 |\mathbb E_{h,x} M_{h,F_h(x)}(-1)^{x_1}|\ge1/B
       \quad\Longrightarrow\quad
 \log_2\operatorname{rank}_{\mathbb R} M
                  \ge d\big(b-O(\log b)\big).
 \quad}                                                         \tag{1}
$$

The matrix need only include the subgroup of possible bases and points. A finite inequality appears in section 5. The proof uses no assumption about the availability of an efficient solver or about the correctness of any learning algorithm.

Here are consequences.

* Any sum of $k$ terms of the form $a(h)c(Y)$ has rank at most $k$. In particular a function of $Y$ alone cannot reach the required advantage for sufficiently large inputs. The individual functions can be arbitrarily complicated.
* Any representation that stores at most $s$ bits about $h$ before seeing $Y$ and then uses just that representation and $Y$ has at most $2^s$ different rows, for fixed-length storage. Swapping the inputs gives the same bound. Thus $s\ge d(b-O(\log b))$. Random coins independent of the samples can be fixed for this consequence by averaging the signed bias.
* More generally in a two-party bit protocol with one input per party, at a leaf the set of pairs is a Cartesian product. This follows inductively since each sent bit restricts just the speaker's inputs given the transcript. A deterministic protocol of cost $s$ with output determined at the leaf has rank at most $2^s$. An output computed privately can be sent with one more bit. The same fixing of coins applies to randomized protocols with the correlation guarantee.

An efficient **joint** calculation can have enormous matrix rank. For example the matrix $(-1)^{v\cdot w}$ on two binary strings has orthogonal rows by cancellation in any differing bit, while a linear number of bit operations evaluates an entry. Even the lower bound here on bits communicated is polynomial in $b$. This result does not prove computational hardness for a general predictor.

## 1. The finite ring acting on the samples

Use additive notation for the odd-order group $H$ of possible bases. It is the image under $D$ of the odd-order unit subgroup, and $h$ is uniform on $H$. Rotations preserve this group. The ring
$$
                   \mathcal O=R/\ker(D:R\to R)
$$
has the retained coordinate basis $I$ of note 39 and rank $d$. Over the rationals it is a field. Indeed the kernel is precisely the polynomials vanishing on the primitive $n$th roots for $n=r-1$, as in the rank test there. The product of two basis elements reduces to a column with entries $0,\pm1$ and sum of absolute values at most
$$
                       C=\prod_{\ell\mid n}(\ell-1)\le d .
$$

The action on $H$ factors through $\mathcal O$. Put $S=\mathcal O/\operatorname{ann}(H)$, a finite ring of odd size since the odd integer $|H|$ kills $H$. The element $P$ of note 39 also kills $H$. On the rational field the determinant of multiplication by $P$ has absolute value at most $(2N)^d$. Its eigenvalues are evaluations of $P$ at primitive characters, each nonzero and of magnitude at most
$$
                  N\prod_{p\mid N}(1+1/p)\le2N
$$
by the trial bound. Consequently $|S|\le(2N)^d$ by the index of $P\mathcal O$. This is a bound on the acting ring. It need not be the order of $H$.

For $z\in S$ let $A(z)=\mathbb E_h M_{h,zh}$. For integral $x$ the action $xh$ denotes exactly $F_h(x)$ after reduction to $S$. For an additive character $\psi$ of $S$ use normalized coefficients
$$
                 \widehat A(\psi)=\mathbb E_z A(z)\overline{\psi(z)} .
$$
The finite Fourier identities used below follow by summing a nontrivial character over the group, a sum fixed by multiplication by any value of that character and hence zero. The dual has the same size as the group by decomposing a finite abelian group into cyclic factors.

## 2. One coefficient is controlled by the multiplicative orbit

Define the ideal and index
$$
  J_\psi=\{z:\psi(zw)=1\ \text{for every }w\in S\},
  \qquad q_\psi=|S/J_\psi|.
$$
Let $\mathcal U\psi$ be the orbit of $\psi$ under multiplication of its argument by units of $S$. If $\rho_M$ is the matrix rank, then
$$
       |\widehat A(\psi)|\le\sqrt{\rho_M/|\mathcal U\psi|},
 \qquad
       |\mathcal U\psi|\ge q_\psi/(1+d(b+1))^d .                \tag{2}
$$

For the first inequality, use an orthonormal basis of the column space for the uniform measure on $h$. This gives $M_{h,Y}=\sum_{i=1}^{\rho_M} a_i(h)c_i(Y)$ with
$\mathbb E_h\sum_i|a_i(h)|^2=\rho_M$ and $\sum_i|c_i(Y)|^2\le1$ at every $Y$. Let $V_h$ be the vector function $z\mapsto(c_i(zh))_i$. For each $h$, Parseval gives $\sum_\psi\|\widehat V_h(\psi)\|_2^2\le1$. Replacing $h$ by $u h$ for a unit $u$ permutes the uniform distribution and acts on the frequencies by $u^{-1}$. Thus the expected squared norm is constant along every orbit and at most its reciprocal size. Cauchy–Schwarz proves the first inequality.

Two unit multipliers act identically on $\psi$ precisely when equal modulo $J_\psi$. Units of a finite commutative ring surject onto the units of every quotient. Indeed any lift of a unit already avoids the maximal ideals containing the quotient ideal. By Chinese remaindering one can additionally prescribe value 1 at each of the other maximal ideals, keeping the class modulo the quotient ideal. An element outside all maximal ideals is a unit. Thus the orbit size is the number of units of $S/J_\psi$.

In a finite ring of size $q$ generated additively by at most $d$ elements, the fraction of units is the product of $1-1/|k|$ over the maximal residue fields $k$, by the same Chinese remainder argument. For any prime $p$ there are at most $d$ such fields of characteristic $p$, by mapping the additive group modulo $p$ onto their product. There are at most $\log_2 q$ distinct residue characteristics. Ordering them increasingly and using $p_i\ge i+1$, the fraction is at least $(1+\log_2 q)^{-d}$. This proves (2), with the trivial character interpreted as an orbit of size one.

## 3. Distances in the dual

For a character $\psi$ let $\theta\in[-1/2,1/2)^d$ give its values on the retained basis in turns. Distances between frequencies below are maximum distances modulo 1.

First, any two different frequencies are separated by at least
$$
                             \delta=1/(2CN).
$$
Apply the character difference to multiplication by $P$. The resulting vector of phases is integral since $P$ kills $S$. The integer matrix of multiplication by $P$ is nonsingular and every column has sum of absolute values at most $C\|P\|_1\le2CN$. A nonzero reduced vector must therefore have norm at least $\delta$.

Second, for a nontrivial character,
$$
                     \|\theta\|_\infty\ge
                         1/(C\sqrt d\,q_\psi^{1/d}).             \tag{3}
$$
The entries of $\theta$ are rational since the characters have finite order. Extend them linearly as a nonzero rational linear functional on $\mathcal O\otimes\mathbb Q$. In the chosen basis form the matrix of the pairing $(a,c)\mapsto\theta(ac)$. It is nonsingular because multiplication by any nonzero field element is invertible. Each entry has magnitude at most $C\|\theta\|_\infty$. Multiplying this matrix by the basis matrix of the inverse image of $J_\psi$ in $\mathcal O$ gives an integer matrix. That lattice has index $q_\psi$. Hence the pairing determinant has magnitude at least $1/q_\psi$, and the row norm determinant bound gives (3).

Set $\beta=(1/2,0,\ldots,0)$ with the half at coordinate 1. Doubling permutes the odd-order dual and leaves $J_\psi$ unchanged. Applying (3) to $2\theta$ shows that the distance from $\theta$ to $\beta$ is at least $1/(2C\sqrt d\,q_\psi^{1/d})$. This holds also for the trivial character directly. It is here that eliminating the even-order part of the group has a second use.

## 4. Smoothing the exponent distribution

Let $x$ have the uniform box law of note 40. Set
$$
 t=4d(b+1),\qquad m=\lfloor L/(16 B d t)\rfloor,\qquad
 Q_0=m/(4C\sqrt d).
$$
Suppose $m\ge1$. Add $t$ independent uniform integral boxes $[0,m)^d$ to $x$, calling the result $x'$. The signed function being averaged is $A(z)(-1)^{z_1}$ on integer vectors. Its absolute value is at most 1. Shifting the original box by the realized noise changes the mean by at most $2dtm/L\le1/(8B)$ by overlap. This smoothing is for the proof only. The original samples in note 40 are unchanged.

For $s\ge1$ write $D_s(y)=s^{-1}\sum_{k=0}^{s-1}\exp(2\pi i k y)$. By geometric summation its absolute value is at most $\min(1,1/(2s\|y\|))$, where $\|y\|$ denotes distance to the nearest integer and the second bound is omitted at zero.

After Fourier expansion the weight at frequency $\theta$ has absolute value
$$
         \prod_{j=1}^d |D_L(\theta_j-\beta_j)|
                         |D_m(\theta_j-\beta_j)|^t .
$$
For $q_\psi^{1/d}\le Q_0$ one coordinate has distance at least $2/m$ from the target by section 3. Hence the total absolute contribution of these frequencies is at most $(2N)^d4^{-t}$, using $|\widehat A|\le1$.

For the remaining frequencies we need a bound on the sum of the weights. Partition distances around the target in each coordinate into a central interval of radius $\delta/4$ and the intervals at distances from $j\delta/4$ to $(j+1)\delta/4$ on either side for $1\le j\le\lceil2/\delta\rceil$, assigning endpoints once. Every product cell contains at most one frequency by separation. The central one-dimensional weight is at most one, and either interval with index $j$ has weight at most $2/(Lj\delta)$. Summing the product bound and writing $H_s=\sum_{j=1}^s1/j$ gives a total at most $G^d$, where
$$
                         G=1+4H_{\lceil2/\delta\rceil}/(L\delta).
$$

## 5. Finite inequality and size of the restriction

Together these estimates give
$$
 \left|\mathbb E_{h,x} M_{h,F_h(x)}(-1)^{x_1}\right|
 \le\frac1{8B}+(2N)^d4^{-t}
                 +G^d\sqrt{\rho_M}\left(\frac{1+d(b+1)}{Q_0}\right)^{d/2}.
                                                                    \tag{4}
$$
The same inequality follows for complex responses of modulus at most one using complex rank. For polynomially bounded $B$, eventually the second term is at most $1/(8B)$. A correlation of $1/B$ then implies, conservatively,
$$
   \rho_M\ \ge\ \frac{1}{4B^2}
        \left(\frac{Q_0}{G^2(1+d(b+1))}\right)^d .               \tag{5}
$$
Here $L>N/(16n^2)$, $n\le b^{32}$, and $C,d\le n$. Hence $Q_0\ge N/\operatorname{poly}(b)$ and $G\le\operatorname{poly}(b)$, proving (1). The natural comparison is the $d\log_2 L$ bits used for the original exponent vector.

[The numerical lower bounds](parity-rank.csv) use $B=2$ at the fixed field of the large examples in note 40. They use integer roundings in the unfavorable direction and no predictor outputs. At 782 bits the log-rank lower bound is 18,546,684 bits, versus $db=25,624,576$. The 177-bit row gives only the trivial bound after rounding. The columns report the log of the necessary rank, not the physical size of any stored matrix. See [the replay guide](REPLAY.md).

The mechanism has two parts. Large orbits spread the squared Fourier coefficients over many equivalent frequencies. Small orbits keep their frequencies away from the half-turn defining parity. The second fact uses the field structure of the chosen rational component, and the first uses the random base. Neither argument applies to an unrestricted joint predictor with a large response rank.
