# A logarithmic number of losses suffices for deterministic recovery

Research derivation • 14 December 2026

Consider the **same prepared state** as [note 129](129-loss-and-deficit.md), with its original decoding operation and no change to the modulus. Permit losses on a nonempty subset of left flags and supply the exact integer contrast after multiplication by its known normalization $Q$. All prime factors can then be recovered deterministically, including multiplicities, with at most $b\,\Omega(N)$ queries and at most
$$
                   1+\lfloor\log_2\Omega(N)\rfloor
$$
flags lost per query. Thus it is unnecessary to measure every combination of that many positions. The oracle must answer exactly. The proof does not give such an evaluator from $N$.

## 1. A hidden multiset of short binary strings

Remove powers of two. For the odd residual $N>1$ and $b=\operatorname{bitlength}(N)$ use the $w=\Omega(N)$ strings
$$
       u_{p,t}(i)=[\nu_p(C_i)\ge t],\qquad
       p\mid N,\quad 1\le t\le \nu_p(N),\quad 1\le i\le b.
$$
There can be coincidences. The scaled contrast after losing the nonempty set of left flags $S$ counts the strings zero on $S$ with multiplicities. Invalid labels have every left flag active and contribute zero. Thus we have access to
$$
                H(S)=\sum_{u}\prod_{i\in S}(1-u(i)).
$$
Every string starts at zero since $C_1=2$. Hence $H(\{1\})=w$. This supplies the empty moment without leaving the invalid labels intact. The first-level word $u_{p,1}$ is the [signature of note 01](01-signatures.md). Recovery of the whole multiset suffices. For each nonzero word run the decoder and retain verified prime divisors. Divide repeatedly to find exponents. The higher thresholds may produce duplicate or spurious candidates, which do not affect this procedure.

For squarefree inputs $H(\{i,j\})=D_N(i,j)$, so two losses on this bank are interchangeable with the original pair for counts. With repeated primes the left pair counts $(e_p-\max(v_p(i),v_p(j)))_+$ at a prime. The original pair counts $(e_p-v_p(i)-v_p(j))_+$. They can differ.

## 2. Interpolation on the prefixes that actually occur

Suppose the first $k$ positions are known as a list of distinct prefixes $x_1,\ldots,x_m$ with positive integer masses $c_1,\ldots,c_m$. Initialize with $k=1$, $x_1=0$, $c_1=w$. For each prefix let $y_j$ be its unknown mass whose next bit is zero. An observation with the next position adjoined gives one linear equation
$$
      H(S\cup\{k+1\})=\sum_{j=1}^m y_j f_S(x_j),\qquad
      f_S(x)=\prod_{i\in S}(1-x(i)),\quad S\subseteq[1,k].           \tag{1}
$$
It suffices to choose $m$ independent evaluation rows before making any query. For the following argument identify each coordinate with its complement. Scan squarefree monomials in increasing degree, breaking ties by lexicographic order on the increasing tuples of indices. Keep an evaluation row if independent of earlier rows over the rationals.

* All monomials together span every function on the known prefixes. Products of coordinates and their complements can pick out any one of the distinct points.
* If a row is dependent, multiplying its relation by an additional variable outside the monomial expresses the larger row in earlier rows. Repeated variables collapse by the Boolean identity $z^2=z$. Terms of the same degree retain their earlier order on insertion of the same new index. The selected family is consequently closed under subsets.
* A selected monomial of degree $r$ requires at least $2^r$ selected rows. Thus $r\le\lfloor\log_2 m\rfloor$. Generate only children of accepted rows, appending one index larger than the preceding indices, breadth first. At most $1+km$ candidates need to be tested.

Solve (1) exactly. Keep the extensions by zero of masses $y_j$ and by one of masses $c_j-y_j$, dropping zeros. The true masses solve this nonsingular system, so induction recovers the full multiset. All queried entries are integers between zero and $w$. Determinant bounds for zero-one matrices give polynomial bit complexity. The first count and each of the $b-1$ stages use at most $1+(b-1)w\le bw$ calls in total. No factor label is needed to design the next query.

This is a discrete reconstruction problem related to [population recovery](https://www.math.ias.edu/~avi/PUBLICATIONS/WigdersonYe_ML2016.pdf) and [identification from moments](https://proceedings.mlr.press/v247/gordon24a.html). Here the positions are chosen adaptively, the responses are exact integer counts and the latent strings are deterministic. The proof above is self-contained.

## 3. Why the logarithm arises

For arbitrary multisets it is sharp at powers of two. The even and odd parity classes of $r$ bits each have $2^{r-1}$ words. Their projections on every proper subset are identical as multisets. A constant leading zero may be added to both. A query of size $r$ distinguishes them. For intermediate sizes add identical extra words on both sides. This example has no asserted realization by prime signatures. It is a lower bound for general word reconstruction, with no lower bound implied for arithmetic inputs.

A useful refinement for these arithmetic strings follows from the nesting in $t$ at each prime. A selected degree-$r$ monomial implies that all patterns on its $r$ positions occur. Otherwise the product indicator of the absent pattern would express the selected row using proper subsets. The $\binom r{\lfloor r/2\rfloor}$ distinct middle-weight patterns form an antichain. Each prime contributes only a chain, so this binomial coefficient cannot exceed the **number of distinct primes**. This distinguishes repeated copies from genuinely different factors.

## 4. Finite checks

The [prefix census](loss-prefix.csv) uses every odd composite below 65,536. All 26,226 inputs returned the correct multiset and all 65,308 distinct prime occurrences across the inputs. Of 74,240 labels, 74,086 distinct words remained after merging within each input. The decoder asked for 916,355 counts. Exactly 300 inputs used a third loss in the fixed column order, including 82 squarefree inputs. The other 25,926 used at most two. This measures use by a specific algorithm. It does not prove that any of the 300 requires three losses for arithmetic recovery.

The simulation forms the hidden multiset from known factors and answers the observation requests from it. It does not evaluate the contrast efficiently on an unfactored input. [The signed alternative](134-signed-readout.md) removes integer precision from the oracle's output alphabet by changing the decoding gates.
