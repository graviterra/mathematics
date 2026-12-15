# Testing the frequency readout and a shorter reconstruction

The deterministic theorem in [note 49](49-loudness.md) allows a very large set of auxiliary primes and uses an integer lattice. This note tests different, much smaller parameter choices. The second test includes a quicker way to reconstruct a frequency when its residue is the strongest in one congruence class on sufficiently many grids. That condition is checked after reconstruction and has no universal guarantee here.

## 1. Direct comparison with the Salié definition

For every odd $5\le N\le257$ and six additional moduli through 5005, evaluate the original sum and the real root formula separately on every unit. [The direct table](salie-direct.csv) records 22,076 inputs on 133 moduli, with 19,195,616 summands in the original sums. The counts above and below the threshold were 13,410 and 8,666. There were no disagreements.

The first calculation formed the complex sum term by term with a binary Jacobi calculation, a table of sines and cosines and compensated summation. It checked even the complex phase after multiplication by $G(-1)/N$. The maximum observed absolute discrepancy was below $4\cdot10^{-14}$. The smallest observed gap of $|T_N(a)|$ from one exceeded $0.000755$. An independent check used Euler's criterion at each prime, an inverse Fourier transform for all additive twists, and the cosine product for the roots. The threshold digests agreed. These are floating point checks. The mathematical identity follows from the complete sum calculation of note 49.

## 2. A finite dyadic search from the modulus alone

For [the spectrum table](root-spectrum.csv), compute the square roots of one by testing every residue, form their indicator vector and take its Fourier transform. Turn the absolute values into signed comparisons as in [note 50](50-individual-frequencies.md). Feed only the modulus and the resulting signed function to the dyadic search. This deliberately expensive implementation makes the source of the input bit explicit.

Use 16,384 offset pairs per stage and keep up to 16 children with the largest empirical scores. Evenness allows a search over the first half of the frequency circle. Sample positions are shared across all candidates at the same stage. The run uses reproducible pseudorandom streams. There is no calibration with the factors.

All 13 inputs split into their correct prime powers. The search used 7,962,624 bit calls including nonunit zeros and repetitions. The inputs reached 6,678,671 with up to six distinct primes. The smallest designated Fourier amplitude measured across the sample exceeded 0.058. Two runs, at 1,616,615 and 1,062,347, lost one or more designated frequencies from the retained lists. The remaining frequencies and gcds still recovered every primary component. The rank value 999 marks such a loss. The finite search does not enforce the sample sizes of the theorem.

The initial enumeration and transform cost at least linear work in $N$. Feeding only a table of bits to the decoder verifies an information claim. It leaves the central computational obstacle in place.

## 3. Linking a frequency across small grids

Fix an auxiliary prime $A$ called the anchor. For each additional prime $p$, use the grid of denominator $m=Ap$. On a candidate frequency $k$, taken signed with $-N/2<k<N/2$, the points satisfy
$$
       e(ka/N)=e((t_m+k/N)j/m),
         \qquad a=j/m\bmod N,\qquad t_m=-k/N\bmod m .
$$
In particular the integer labels $t_m$ always agree modulo $A$. For a **single** tone, the closest discrete Fourier bin to $t_m+k/N$ is $t_m$. It has the largest response, by summing a geometric progression and minimizing its sine denominator. For a mixture the largest response can move.

For each $h=1,\ldots,A-1$, on each grid retain only the largest absolute Fourier response at a bin $t$ with $t\equiv h\bmod A$. Assemble one integer $T\bmod M$ from $h$ modulo $A$ and those selected labels modulo each $p$, with $M=A\prod p$. Set $z=[-NT]_M$.

**Recovery with errors.** Suppose a genuine signed frequency $k$ of magnitude below $N$ has the correct anchor label. Let $E$ be the product of primes with an incorrect label for that frequency. If
$$
                          2N E^2<M,                           \tag{1}
$$
then $z=k+h'M/E$ for some integer $h'$. The distance from $z/M$ to the reduced fraction $h'/E$ is $|k|/M<1/(2E^2)$. By the continued fraction criterion, that reduced fraction is a convergent. Its denominator $v$ divides $E$, so $v\mid M$ and $2Nv^2<M$. For every convergent $u/v$ satisfying these checks, try $k'=z-u(M/v)$ and compute its gcd with $N$ if $0<|k'|\le N$. One gives the desired signed integer. For a proof of the underlying approximation criterion see [the continued fraction notes of Ben Lynn](https://crypto.stanford.edu/pbc/notes/contfrac/converge.html). This algorithm uses neither the unknown frequency nor the bad product.

For a specified $k$ the condition is also meaningful for the stationary label $h=0$ if the implementation specifies what is kept there. In the experiment that class always supplies zero. Thus its assembled value is zero and it contributes no proper split. The sufficient inequality cannot hold for a nonzero hidden frequency on this class with $M>2N$.

A practical distinction from note 49 is important. The test with a single strongest answer per anchor class needs a dominant correct residue on many grids. The theorem in note 49 permits full lists and much lower agreement, using a larger reconstruction procedure.

## 4. Large simulated tests, including uncertain comparisons

[The grid table](root-grids.csv) uses $A=151$ and grids $151p$ for primes from 157 upward until $M>4N^2$. For each of 13 factorizations run once with the exact mathematical comparison simulated in floating point and once returning zero on the entire uncertain range $3/4\le|T_N(a)|\le4/3$. Use the given primary components **only inside the source of the test bits and for the independent audit**. The algorithm selecting frequencies sees $N$ and grid answers.

| Test | Grids and answers | Result |
|---|---|---|
| Ordinary comparison | 13 runs with 23,070,837 entries | All 13 decomposed into the specified prime powers |
| Uncertain range | Same entries, 1,992,279 returned as zero | All 13 decomposed again |
| Largest run in each mode | 417 bits, 16 distinct primes, 96 grids, 6,380,656 entries | 14 designated components certified by (1), all 16 recovered after gcd refinement |

These inputs have up to 16 primary components, with individual primes deliberately kept small for the simulator. The bit size of their product is not a measure of their difficulty as factoring challenges. A large fraction of the returned splits can also come from harmonics or differences of components. The count labelled certified checks only the designated $2E_i$ with signed representatives. A few large bad products show why the short method has no demonstrated worst-case guarantee.

The first implementation computed the signals by local cosines, used complex FFTs, ordinary CRT and continued fractions. A second calculation used shifted sines, a real-input transform, different CRT formulas and a Euclidean remainder test. All 26 digests and split lists matched. A proposed shortcut in the replay initially failed because the index $m-j$ represents $1-a$ rather than $-a$. The corrected replay takes the entire grid, with symmetry applied only to the magnitude of the transform of the real data.

The [replay guide](REPLAY.md) specifies these calculations. The long-input simulations demonstrate the readout when the comparison is supplied. They have no bearing on the running time of producing the comparison from an unfactored modulus.

## 5. Error check on the simulated input labels

[The margin table](root-grid-margins.csv) recomputes all 23,070,837 grid positions using the formula below. Each position supplies both the ordinary label and the label with the uncertain range. This check avoids assuming a particular library cosine error. It assumes ordinary round-to-nearest binary64 addition, subtraction, multiplication and division with unit roundoff $u=2^{-53}$, as well as exact integer arithmetic within the stated ranges.

For each primary block $q$ compute $z=[j(mN/q)^{-1}]_q$ exactly. Here $m$ denotes the grid denominator. With $r=|[4z+q]_{2q}-q|$, the local absolute value is $2\cos x$, $x=(r/q)(\pi/2)\in[0,\pi/2]$. All these integer products fit signed 64 bits and the operands converted to binary64 fit 53 bits. The stored half-pi constant was checked within $2^{-53}$ by exact rational comparison with 30 terms of each arctangent in $\pi/2=8\arctan(1/5)-2\arctan(1/239)$, allowing $10/5^{61}$ for the omitted terms.

Compute $w=x^2$ after rounding the ratio and multiplication. Its relative error is at most $8u$ when $x$ is nonzero. At zero it is exact. Start with $y=1$ and for $h=10,9,\ldots,1$ replace
$$
                     y\leftarrow 1-\frac{wy}{2h(2h-1)}.
$$
Return $2y$. The omitted Taylor tail is at most $2(\pi/2)^{22}/22!<10^{-16}$. In the expanded recurrence a term of degree $j$ in $w$ acquires $j$ perturbations from $w$, two arithmetic roundings per multiplication and division pair, and at most $j+1$ subtraction roundings. Its relative perturbation is bounded by $2(11j+1)u$, using the product bound for at most 111 units of first-order error. The small integer ratios in these runs keep all nonzero intermediate values in the normal range. Summing absolute errors, using $\cosh(\pi/2)<3$ and $(\pi/4)\sinh(\pi/2)<2$, bounds each factor's error by $4u(3+22)+10^{-16}<2^{-45}$.

Absorb product roundings into per-factor errors of at most $2^{-44}$. With at most 16 factors the total error is bounded by $16(2+2^{-44})^{15}2^{-44}<3.0\cdot10^{-8}$. Even including the rounding of $4/3$ and the final comparisons, the conservative check $3.1\cdot10^{-8}$ is sufficient. The smallest computed gap to one exceeded $1.93\cdot10^{-7}$ and the smallest gap to either uncertain boundary exceeded $4.59\cdot10^{-8}$. All three threshold comparisons matched the earlier cosine implementation at every position.

This checks the input labels of the two simulated experiments under the stated arithmetic assumptions. The empirical FFT rankings are separately replayed numerically. No bound on the error of an unfactored-input approximation follows from this test.
