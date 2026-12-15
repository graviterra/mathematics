# Short binary projections of the pair measurements

Research derivation and finite checks • 15 December 2026

[Note 274](274-original-parity.md) used a full list of $m$ bits for each pair of marks. The pair lists dominate the number of separate inputs at large mark counts. With a supplier for an arbitrary subset of the $m$ labels, only logarithmically many parities per pair are necessary. This is a statement about the information requested from such a supplier. It does not assume that summing over a subset is as cheap as testing one label.

## 1. Projecting before reading a pair list

Keep the empty and single-mark lists, including the original coefficients for the cubed substitution. Discard singular cases as in note 273. Choose a binary linear functional $\theta$ on $\mathcal A=\mathbb F_2[T]/\Phi_m(T)$ by independent uniform bits on the polynomial basis. The projected covariance is
$$
 \theta(C_{ij})=\theta(M_i M_j)+
       \sum_{d\mid N}\theta(D^{-1} T^{v(d)})\lambda_i(d)\lambda_j(d).
$$
The first term and the short selection list $w_v=\theta(D^{-1}T^v)$ are computable from the retained data. The second term needs just one parity at the two marks restricted to the selected labels. For $i=j$ no additional input is needed. This is an adaptive reduction since $D$ determines the selection list.

With $t$ active columns and $h$ independent functionals, two distinct covariance weights collide in all projections with probability $2^{-h}$. Include zero as one further weight. A union bound gives loss probability at most
$$
                    \binom{t+1}{2}2^{-h}.
$$
Outside these collisions the intersection algorithm of [note 273](273-two-markers.md) gives exactly the same partition as with all coefficient matrices. The triangularity of the projections is unnecessary. In particular the functionals may be dense. For $Q$ auxiliary primes in the guaranteed finite batch of note 274 use $2^h\ge4Q(b+1)^2$ to keep the total added failure probability below $1/4$. The batch size is polynomial in $b$, so $h=O(\log b)$. Do not reuse a single unverified projection on multiple inputs to infer a probabilistic guarantee.

The remaining data per auxiliary prime consist of $m(k+1)$ ordinary empty and single-mark bits and at most $h\binom{k}{2}$ subset bits. The claim concerns the number of supplied bits. Forming the projections from already obtained full tables is a different way to test the linear algebra.

## 2. Combining the lists given a factorization

A reverse algorithm can update all the moment lists together. At an intermediate product write its lists as $D_J$. Initialize with $D_\varnothing=1$ and the other lists zero. When adjoining a prime power $p^e$ use the cyclic variable $T^m=1$ first, before any cyclotomic reduction. Let $A$ be the set of marks with negative symbol at $p$. Update simultaneously by
$$
 D'_J=\sum_{a=0}^e T^{a v(p)}
       \sum_{U\subseteq J\cap A_a}D_{J\setminus U},
 \qquad
 A_a=\begin{cases}A&a\text{ odd},\\\varnothing&a\text{ even}.\end{cases}
$$
Expand the product of the bits of $p^a d$. The set $U$ records exactly those positions at which the bit from $p^a$ was chosen. Since $|J|\le2$ the inner sum has at most four terms. A rotation of a length-$m$ binary vector performs the monomial multiplication. This gives a polynomial-time supplier with a known factorization, including when the divisor count exceeds the available memory by many orders of magnitude.

## 3. Independent checks

[Direct projections](projection-bits.csv) compared this recurrence to enumeration of the divisors of 255 odd inputs through 511, at 979 eligible input and modulus pairs. All 21,538 complete lists matched. For each invertible empty list the check then evaluated the selected-label sum directly on divisors and compared it to projecting the full covariance. All 54,900 projected off-diagonal bits agreed.

[Large synthetic inputs](projection-blocks.csv) used the recurrence with known prime powers on twelve products with 14 through 48 distinct primes. The largest was 626 bits and had $24^{16}=12{,}116{,}574{,}790{,}945{,}106{,}558{,}976$ divisors. At $q=1319$ it used 53 marks, 1,432 lists, and 24 projected matrices drawn from 329 nonzero distinct coefficient matrices. All 48 columns were recovered, and their first and cubed responses matched the local geometric series. Across the twelve products all 356 columns passed both comparisons.

The large trials project **after** forming the full lists, using 24 reproducible binary combinations at one successful auxiliary prime per input. These are local response checks. They do not reconstruct the complete primes by CRT, demonstrate the random error bound or provide a way to generate the data without the factors.
