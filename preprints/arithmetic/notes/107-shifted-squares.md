# Splitting a product of two shifted squares from one relation between the shifts

Research derivation with Astra • 14 December 2026

Suppose $N=pq$ with integers $p,q>1$. Imagine that both factors have the form
$$
               p=d u^2+a,\qquad q=d v^2+c .
$$
The shifts $a,c$ can be exponentially large in the bit length. Under the size bound below, knowing just their **sum or difference** among polynomially many possibilities suffices. Neither square root, neither individual shift and neither factor is required. When the lists are fixed rules computed from $N$, this is a deterministic algorithm from the product alone on the promised family.

Astra suggested inferring a nearby product of roots from the product of shifted factors. For example if $(p-a)(q-c)=d z^2$, $p,q$ are comparable and the known shifts have polynomial magnitude, $z\ge0$ is within polynomial distance of $\sqrt{N/d}$. This follows by bounding $|cp+aq-ac|=O(\operatorname{poly}(b)\sqrt N)$ and dividing the difference of squares. Each candidate gives $cp^2-(N+ac-dz^2)p+aN=0$, useful if at least one shift is nonzero. A more effective choice for the two-square family is to infer the **sum** $u+v$ first. It leaves only a narrow error in a second relation.

## 1. Statement and the invariant

Let $b$ be the bit length of $N$, $X=\sqrt N$, $u,v,d$ positive integers, $a,c$ signed integers and $B\ge1$ an explicit integer of polynomial magnitude in $b$. Assume
$$
           L=|a|+|c|+d(v-u)^2\ \le\ B\sqrt{dX}.                   \tag{1}
$$
Give a polynomial-size list of candidate $d$ values and either a list for $s=a+c$ or a list for $h=c-a$, also polynomial in size. Entries have polynomial bit length. Then a proper factor of $N$ can be found in deterministic polynomial time. It is enough for one pair of listed values to work. When $N$ is a product of two distinct primes this determines all the original coefficient decisions by [the local digit formula](01-signatures.md). For arbitrary composite factors a proper split alone need not suffice to answer them.

Write
$$
 R=u+v,\quad w=v-u,\quad K=dw^2,\quad S=p+q,\quad D=q-p,\quad F=S-K.
$$
Then
$$
 S=s+d(R^2+w^2)/2,\quad D=h+dRw,\quad F=s+d(R^2-w^2)/2.
$$
The useful cancellation is
$$
                    \boxed{F^2-4N=-2sK+2h d Rw+h^2.}             \tag{2}
$$
Expand $(S-K)^2-4N=D^2-2SK+K^2$ and cancel $d^2R^2w^2$. The leading dependence on the separation of the two squares has disappeared.

Use $|\sqrt p-u\sqrt d|\le\sqrt{|a|}$ and its counterpart for $q$. Squaring the triangle bound gives
$$
       0\le S-2X=(\sqrt p-\sqrt q)^2\le3L,\qquad
       |dR^2-4X|\le8L .
$$
The second inequality uses $dR^2=2S-2s-K$ and $2|s|+K\le2L$. It follows that
$$
                         |R-2\sqrt{X/d}|\le4B .                  \tag{3}
$$
Try those positive integers $R\ge2$, rounding the search endpoints outwards. The floor of $2\sqrt{X/d}$ is obtained by comparing $d^2 r^4$ with $16N$. All searches below use only integer arithmetic or exact comparisons of fixed-degree radicals. Every proposed factor is verified by division.

## 2. Knowing the sum

If $X\le256 B^2d$, then $R\le36B$ and all possible $|w|\le R$ can be tried directly in the formula for $S$. Check whether $S^2-4N$ is a nonnegative square and whether the resulting factors are integral and proper.

Otherwise $L\le X/16$, $dR\le3\sqrt{dX}$ and $F+2X\ge 4X-L>3X$. By (2)
$$
       |F-2X|\le B^2d+2Bd|w| .
$$
For $Z=R^2-4X/d+2s/d$ this gives
$$
                  |w^2-Z|\le 2B^2+4B|w| .                        \tag{4}
$$
If $|w|\ge1$, divide by $|w|+\sqrt{\max(0,Z)}$ after clipping $Z$ at zero. If $w=0$ use $Z\le2B^2$. Thus an interval of radius $2B^2+4B+2$ about $\lfloor\sqrt{\max(0,Z)}\rfloor$ contains $|w|$. Its center can be computed by binary search and squaring with sign checks. Try the nonnegative integers in that interval. Only $w^2$ enters $S$. This proves the sum case.

## 3. Knowing the difference

Put $M=dR$. The factor difference obeys $D\equiv h\bmod M$, so the target $p$ satisfies
$$
                     p^2+hp-N\equiv0\pmod M.                     \tag{5}
$$
This need not be solved by taking a square root modulo $M$. Use [the mixed agreement lemma, section 2 of note 30](30-mixed-residues.md) with tests $(N,z)$ and $(M,z^2+hz-N)$ at $z=p$, translating **both** polynomials if the interval is centered away from zero. Check $\gcd(M,N)$ first, returning any proper factor.

To see why the successful $M$ is admissible, (3) and $R\ge2$ give $4d\le4X+8B\sqrt{dX}$, hence $\sqrt{d/X}\le3B$ and $M\le14 B^2 X$. For $X\le32B^2$ use trial division. Otherwise $2\le M<N$ for the successful guess and any unsuccessful guess with $M\ge N$ can be skipped. In the coprime case the score in that lemma, with all logarithms base two, is
$$
                         \frac{\log^2 p}{\log N}+\tfrac12\log M . \tag{6}
$$

* If $X\le256B^2d$, then $M\ge2d\ge X/(128B^2)$. Completing the square gives $(\log p)^2/\log N\ge\log p-(\log N)/4$. Thus (6) reaches $\log p-O(\log b)$. Try dyadic upper bounds for $p$ up to $2N$. One search radius is at most $2p$ and at least $p$.
* Otherwise $L\le X/16$, $S<3X$, $p\ge X/3$ and $M\ge\sqrt{dX}$ by (3). Hence $D^2=(S-2X)(S+2X)\le15LX\le15BMX$. Since $X$ is between $p$ and $q$, an interval at $\lfloor X\rfloor$ of radius $2+\lceil\sqrt{15BM\lceil X\rceil}\rceil$ suffices. Its log radius is at most $(\log X+\log M)/2+O(\log b)$. The first term of (6) is at least $(\log X)/2-O(1)$, so here too the lemma applies.

The lemma permits fixed logarithmic slack by polynomial subdivision. Its multiplicity search uses the two public moduli, with no knowledge of $p$. This proves the difference case even when $d$ and $h$ have large magnitude. The proof uses a lattice in this generality. The experiments below instead use a faster elementary specialization.

## 4. Small differences allow a quartic

In the regime $X>256 B^2d$, if $d$ has polynomial magnitude and $|h|\le B(X/d)^{1/4}$, equation (2) gives $|F-2X|=O(B^2 d)$. Indeed $|w|\le\sqrt B(X/d)^{1/4}$, $dR\le3\sqrt{dX}$ and the denominator exceeds $3X$. One can try integers $F$ near $2X$ and take integer roots of
$$
                    (F+d z^2)^2-(h+dRz)^2-4N=0 .
$$
Its degree is four and it has nonzero leading coefficient. Rational polynomial factorization is polynomial time, as in [Lenstra, Lenstra and Lovász](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1982f/art.pdf). For each integer root recover $S=F+dz^2$ and $D=h+dRz$. Verify both factors. For $X\le256B^2d$ with polynomial $B,d$, trial division is polynomial.

Here are two fixed choices requiring only $N$. Take $d=B=1$ and $N\ge2^{32}$, so $Y=N^{1/4}\ge256$. For both choices use $R=2\lfloor Y\rfloor-4,\ldots,2\lfloor Y\rfloor+6$.

* **D** assumes $h=4$. By (2), $|F-2X|\le(2X+8(2Y+4)\sqrt Y+16)/(4X-Y)<1$. The last inequality follows on dividing by $Y^2$ and using $Y\ge256$. Try $\lfloor2X\rfloor-1$ through $\lfloor2X\rfloor+2$ and use the quartic.
* **S** assumes $s=0$. The same identity gives $|F-2X|\le2|w|+1$. Hence $|w^2-(R^2-\lfloor4X\rfloor)|\le4|w|+3$. Try nonnegative integers within eight of $\lfloor\sqrt{\max(0,R^2-\lfloor4X\rfloor)}\rfloor$. Skip mismatched parities of $R,w$, then test the sum and discriminant.

Both searches can always be run. A failure of both is inconclusive.

## 5. What was tested

[The 26 constructed inputs](shift-squares.csv) range from 33 to 258 bits, with 13 per choice. For example $N=21\,750\,635\,693$ gives $R=768$, $F=294962$ in D. The quartic has root $8$. The recovered sum is $295026$ and the difference is $6148$, giving $144439\cdot150587$. The hidden shifts were $39,43$. Neither was an input.

All 26 split in 1,067 total candidate tests with the corresponding fixed choice. [Recursive primality certificates](shift-primes.csv) cover all 52 reference factors. Reciprocal bit signatures and independent base-prime carries agreed on 479,607 ordered queries, 155,180 positive. Each product was selected outside the unit-multiplier guarantee $|\operatorname{odd}(p-q)|\le N^{1/4}$ of [note 94](94-odd-gap.md) and after excluding a hit in the 96 trials of [note 97](97-signed-suffixes.md). This selection shows the tests can complement each other. It gives no estimate of their frequency on random inputs. See [the reproduction guide](REPLAY.md).

The unresolved issue is how to guarantee suitable short lists, or remove the relation on the shifts. Rounding each factor to a nearby square would by itself supply no promise on $s$ or $h$, and the separation term in (1) also matters. No universal running time for successful splitting follows from these tests.
