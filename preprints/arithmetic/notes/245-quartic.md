# A quartic character recovers a sign invisible to the Jacobi symbol

Research derivation and computation • 15 December 2026

The 104-bit case of [note 242](242-public-signs.md) has 1,277 splitting basis vectors and no nonzero Jacobi bits. A single auxiliary reading from continued fractions supplies a square root of minus one. The resulting quartic character flags **all 1,277 splits and none of the 1,295 nonsplits** by evaluating individual column labels and then XORing. The extra root came from a second calculation on the same input. Obtaining such roots in general remains an open step of this approach.

## A root from a relation with the wrong sign

Use $N=13219655430579256288747721812729$. The convergents of $\sqrt N$ in [note 217](217-convergents.md) give $x_j^2\equiv(-1)^j Q_j\bmod N$ for $j$ starting at one. Omit the sign coordinate while searching for square products of $Q_j$. A dependency with an odd sum of indices gives
$$
  \iota=\prod_j x_j\left(\sqrt{\prod_j Q_j}\right)^{-1}\pmod N,\qquad
  \iota^2=-1\bmod N .
$$
The first such basis vector in our ordered test has 205 terms, ending at step 38,803. [The saved indices and results](quartic-carry.csv) give
$$
    \iota=6351689109784537300890768119899 .
$$
The earlier positive-sign search on this same sequence had a splitting witness ending at 38,850. These are two different outcomes. The extra negative relation alone gives no split by this argument.

## A character without the factorization

In the Gaussian integers let $\beta$ generate the ideal $(N,i-\iota)$, computed by Euclidean gcd. Evaluation $i\mapsto\iota\bmod N$ gives a surjection onto $\mathbb Z/N$ with that kernel, so $\operatorname{Norm}(\beta)=N$. The computation returned
$$
        \beta=2189227187339373+2902919177792140i .
$$
Define $\chi(x)\in\mathbb Z/4$ by $(x/\beta)_4=i^{\chi(x)}$ for units $x$. Quartic reciprocity gives an evaluation without factoring $\beta$. For the standard laws and Euclidean procedure see [Computing the quartic residue symbol, section 4.3](https://rasmusfl.github.io/Documents/project_revised.pdf#page=25).

At each prime $p$ of the input the chosen orientation is $i=\iota\bmod p$. Its residue character is $x^{(p-1)/4}$. In particular the sign $-1$ contributes exponent two if $p\equiv5\bmod8$, zero if $p\equiv1\bmod8$, with multiplicities. The existence of $\iota$ rules out odd primes three modulo four. Thus at $N\equiv1\bmod8$ this character kills the global minus sign. For the particular product both construction primes are five modulo eight. The character detects precisely their relative sign. Knowledge of those residues is needed to explain completeness on this case, but the character computation and a successful gcd certificate do not require the primes.

## From one reading to the sign of the whole kernel

Use the 7,562 surviving columns in the 104-bit instance of [note 239](239-pooling.md), with the gcd basis of note 242. Evaluate
$$
           c_j=\frac{2\chi(x_j)-2\chi(t_j)-\sum_i E_{ij}\chi(d_i)}4\bmod2 .
$$
The carry calculation of [note 241](241-carry.md) proves the XOR formula. In this run 3,738 entries of the chosen extension were one. Its restriction to the kernel agreed with the proper gcd test on each of the 2,572 basis vectors. Since both are linear on this two-prime example, this verifies agreement on every combination, including all restricted sublists. The ordinary Jacobi character was zero on all of them.

The calculation uses only public arithmetic through prediction. Verification compared the character on integers 1 through 500 with the local fourth powers at the known factors and checked every predicted sign by the integer square product. The method is conditional on an accessible orientation and useful character. In particular it gives no universal procedure for constructing $\iota$, and an input all of whose primes are one modulo eight would still hide every sign from this character.
