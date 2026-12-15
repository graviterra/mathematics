# The eight dependencies that disappear over the integers

Research derivation and finite certificate • 15 December 2026

For the 136-bit consecutive walk with multiplier 101, [the two-value list](250-walk-controls.md) had 813,802 columns, binary nullity eight and no split. There is a stronger explanation than unsuccessful gcd trials.

In the notation of [the next note](252-powered-saturation.md), let $E_i$ denote the signed split-prime exponents of an equivalent ideal, with the auxiliary factor 101 deleted. The seed has signed vector $e$. The class relation column is $W_i=E_i-A_0 h_i e$. The [eight exact identities](walk-triples.csv) are all of the form
$$
       E_i+E_j=E_l,\qquad h_i+h_j=h_l .
$$
The first uses $21279+32323=53602$. The final one uses $69971+333637=403608$. The leading-only list already contains six of the eight. The recorded middle coefficient for the trailing value is the negative of the original middle coefficient, as required by the oriented swap. Every term of these triples has zero valuation at 101.

For an independent check, split the recorded norms by gcd and compare the middle coefficients as in [note 229](229-reduced-powers.md). In this certificate even the unsigned identity $q_i q_j/q_l$ being a rational square can be checked with integers. The signed identities imply that the three columns cancel over the integers after subtracting the seed row. The distinct triples have disjoint sets of addresses. Hence their reductions modulo two are independent. The original binary kernel dimension was eight, so these dependencies exhaust it. For one value the same reasoning gives six.

## Why no deeper halving helps on this input list

The rank of an integral matrix over the rationals is at least its binary rank by the nonzero-minor test. The eight independent integer relations force the opposite bound here. Equivalently, remove the final term of each triple. This preserves the entire integer column lattice, and the remaining columns are independent modulo two. If an integer linear combination of them is even coordinatewise, every coefficient is even. Dividing the combination by two therefore stays in the lattice. Iteration proves that its entire saturation at two is unchanged.

This argument also covers every column removed by the initial parity screen. The eight relations account for the full kernel before peeling. The computation formed the signed columns only on the two-value survivors. For the leading-only test it kept all leading rows among these survivors, explaining the 1,216 rows in the table compared with 18 in the separately peeled run.

The conclusion applies to **this particular list and this saturation operation**. A third evaluation changed the answer. The [division test](252-powered-saturation.md) and [finite comparison](253-deeper-splits.md) also give examples where integer rank and binary rank differ and deeper tests succeed.
