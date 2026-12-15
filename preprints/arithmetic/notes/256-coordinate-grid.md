# A two-dimensional check with ordinary small products

Finite experiment • 15 December 2026

[The inversion theorem](255-exponent-decoding.md) describes all addresses giving a small square as disjoint sets around uniquely determined centers. To check the converse, including negative exponents and the orientation at two, use every pair of distinct primes in $[101,419]$ with product $N\equiv23\bmod24$. This gives 188 inputs. No weighted relation was planted. The congruence ensures that both $(2,1)$ and $(3,1)$ exist.

Compute every $X_h$ in the box $[-10,10]^2$ and decode the square of the class as in note 255. Independently, the generation factors give the one nonprincipal involution $T$ for each input. By the boundary description in [note 252](252-powered-saturation.md), a product of two distinct odd primes has just two classes of order dividing two. The direct enumeration of centers looked at both $X_a$ and $T X_a$ in an enlarged box. A reduced leading coefficient $m\le Y$ coprime to $6N$ is a center candidate. For each such candidate mark every point in the original box with $m2^{|h_1-a_1|}3^{|h_2-a_2|}\le Y$. An enlargement of $\lfloor\log_2Y\rfloor$ in each coordinate suffices since no larger displacement is admissible.

| Quantity | Count |
|---|---:|
| Addresses checked | 82,908 |
| Qualifying small squares | 16,434 |
| Productive addresses | 7,526 |
| Productive addresses correcting both exponents | 1,918 |
| Distinct centers with trivial class meeting the box, summed over inputs | 1,478 |
| Distinct productive centers meeting the box, summed over inputs | 1,472 |
| Overlaps or mismatched decodings | 0 |
| Inputs with at least one split | 186 |
| Mass comparisons on those inputs | 5,766 |

The [record](weighted-grid.csv) includes every input. Addresses can repeat a group element and are counted separately. This finite comparison can validate the formulas and give counterexamples to a proposed search rule. It gives no asymptotic density estimate.

For $40247$ there were 83 hits with no split. For $120983$ there were 57. [The full subgroup check](257-subgroup-criterion.md) proves that even an unbounded exponent range would miss with these two axes and this cutoff.
