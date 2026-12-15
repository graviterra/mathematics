# Arbitrary depth before a nonuniform sign first appears

Research construction • 15 December 2026

The repeated operation in [note 223](223-dyadic-saturation.md) need not stabilize at depth one or any other fixed depth. The input integer can even remain fixed. This is a statement about a supplied family of rows. The construction deliberately hides a known split and gives no evidence of efficiency on unknown integers.

## 1. Construction

Use $N=15$, $D=-15$ and the projective group of note 223. Write the operation additively. The class $w$ of $(1,1)$ has norm 16 and $\gcd(1-4,15)=3$. Thus $w$ has a nonzero sign and cannot be twice a class in the group.

For a desired depth $m$ take $m$ distinct odd primes $r_i$ away from 15 at which $-15$ is a square. There are arbitrarily many. Given finitely many such primes take $x=30$ times their product. Then $x^2/15+1$ is an odd integer greater than one, coprime to all the old primes and to 15. A prime divisor supplies another root. For the finite checks we instead used consecutive primes congruent to one modulo 60.

Choose $x_i$ to be a root of $-15$ modulo $r_i$ but not modulo $r_i^2$, and congruent to one modulo 15 and every other $r_j^2$. The conditions are compatible by CRT. The root at $r_i$ has a unique lifting digit since its derivative is a unit, so avoiding that digit suffices. Let $u_i$ be the class of $(x_i,1)$. Each $u_i$ has signed valuation one at its own prime after choosing the root orientation, zero at the others. The class $w$ has zero valuation at every $r_i$.

For $m\ge1$ take the $m+1$ generators
$$
         w+u_1,\qquad 2u_1+u_2,\quad\ldots,\quad
         2u_{m-1}+u_m,\qquad 2u_m .
$$
For $m=0$ use $w$ alone. Let $H_0$ be their group and $H_t$ its successive enlargements as in note 223.

## 2. Exact depth

The alternating combination of these rows with coefficients $2^m,-2^{m-1},\ldots,(-1)^m$ gives $2^m w$. Therefore $w\in H_m$, which exposes the split.

Conversely, suppose $t<m$ and $v\in H_t$ has positive square norm. Write $2^t v$ in the displayed generators with integer coefficients $c_0,\ldots,c_m$. At each private prime the signed valuation of $v$ is even because the norm is a square. These valuations are defined for arbitrary classes in the group by the difference of the two lifted valuations at the odd split prime. We get
$$
                    c_{i-1}+2c_i\equiv0\bmod 2^{t+1}
                    \qquad(1\le i\le m).
$$
Back substitution gives $c_0\equiv(-2)^m c_m\equiv0\bmod2^{t+1}$. The coefficient of $w$ and all coefficients of the $u_i$ in $2^t v$ are therefore multiples of $2^{t+1}$. Since there is no nonidentity element killed by two, cancel $2^t$ to see $v\in2P$. Its sign is uniform. This rules out every earlier square dependency, irrespective of elimination order.

## 3. Replay

[Seventeen instances](saturation-chain.csv) used depths zero through twelve, then 16, 20, 24 and 32. Each first useful sign occurred on pass $m+1$ with initial parity counted as pass one. At depth 32 there were 33 input rows and the largest initial coordinate had 2,050 bits. Both the triangular update and the separate Hermite/digit implementation recovered exactly the same pass counts and final blocks. For this family the input classes are independent over the integers. Taking signed valuations at all private primes leaves only a possible relation in $w$. This class has infinite order, because $w/\overline{w}$ has rational trace $-7/4$ and a root of unity would have integral trace.

The result concerns the first appearance **inside this particular ascending sequence of groups**. It gives no lower bound for a different algorithm. The known integer 15 in these examples could of course be split without the sequence.
