# What the unselected kernel vectors recovered

Finite audit • 15 December 2026

Repeat [the projected experiment](261-projected-walks.md) with precisely the same class generators, exponents, points and binary elimination order. This time read all kernel basis vectors in order up to the first proper split. [The full data](full-walks.csv) use the same witness digest as the restricted run. Every split was verified by the integer square product, modular root product, gcd and 31 masses.

The 104 one-start lists gave 103 splits, including 59 recovered after the one-representative test had missed. For $146087$ the kernel had dimension 956 and projected rank one, but every basis vector yielded a uniform sign. The eight-start list on this product succeeded.

The sole failure in the restricted eight-start comparison was $2700557903508324439$. Its full kernel had dimension 1,888. Basis vector 11, with just 18 terms, split the product at 1481646421. The eight selected projected representatives had all failed. Subtracting their combination with the same projected exponent from this successful vector gives an element of $K_0$ with a nonuniform sign. Thus on this specific list a split was **forced for every choice of the eight halves**. The probability formula for the selected representatives still allows the observed miss.

For another useful distinction, the one-start list for $1567187$ had 1,100 dependencies and projected rank zero. It also split under the full test. The projection measures the part of the answer that can be randomized by changing hidden halves. A zero rank says nothing conclusive about the remaining, fixed sign map.
