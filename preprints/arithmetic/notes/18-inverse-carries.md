# A computable sum of the hidden carries

[Note 16](16-deep-coefficients.md) reduced one of the sixteenth-interval problems to the parity of a particular two-bit pattern. There is a way to obtain a complete first moment of those bits without listing the inverses. It also provides a small counterexample to one possible shortcut.

## 1. Exact product formula

Let $H\mid L$ be powers of two with $H\ge 2$. Fix an odd residue $a$ modulo $H$ and an odd target $n$. For every $0<u<L$ with $u\equiv a\bmod H$ write

$$
    n u^{-1}\bmod HL = v(u)+L t(u),\qquad 0<v(u)<L,\quad 0\le t(u)<H .
$$

The low residues $v(u)$ run exactly once through the positive representatives below $L$ in class $b=na^{-1}\bmod H$, since the inverse map is a bijection. Define
$$
 P_a=\prod_{j=0}^{L/H-1}(a+Hj),\qquad
 P_b=\prod_{j=0}^{L/H-1}(b+Hj),
$$
with $1\le a,b<H$. Then
$$
 \boxed{\displaystyle
 \sum_{u\equiv a}t(u)\equiv
 a^{-1} n\,\frac{1-P_aP_b n^{-L/H}}{L}\pmod H .}
$$

Evaluate the numerator modulo $L^2$ using the inverse of the odd integer $n$. Its residue is divisible by $L$. The quotient is well defined modulo $L$ and hence modulo $H$.

Indeed $q_u=(n-u v(u))/L$ is an integer and $t(u)\equiv a^{-1}q_u\bmod H$. Multiplying $u v(u)=n-Lq_u$ over the class gives
$$
 P_a P_b n^{-L/H}\equiv
   1-L n^{-1}\sum q_u\bmod L^2.
$$
Every term involving two deviations vanishes. This proves the formula.

## 2. The product has a short computation

For a starting representative $a$, set $F_0(T)=a+HT$ and double the length by
$$
          F_{j+1}(T)=F_j(T)F_j(T+2^j).
$$
This gives the product over $2^{j+1}$ consecutive indices beginning at $T$. Every coefficient in degree $d$ is divisible by $H^d$, directly from the product of the linear factors. Compute modulo $L^2$ and discard degrees at least $2\log_2 L$. Those discarded coefficients are already zero in the coefficient ring and stay zero under translation. There are $\log_2(L/H)$ stages, all on polynomials with polynomially many bits in $\log_2 L$. Evaluate at $T=0$ to get the required product residue.

For background on small-prime modular computations see [Granville, *Binomial coefficients modulo prime powers*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/granville.pdf). The calculation above is given directly for the progression used here.

## 3. What information is lost

In the rank-one correction of note 16, $H=16$ and the required quantity is the parity of the number of $t(u)$ congruent to a specified value modulo 4. Knowing the first moment modulo 16 yields the parity of odd $t(u)$ but need not separate 1 from 3 modulo 4.

Take $L=128$, $H=16$. The two targets $1025$ and $1281$ have the same residue modulo 16. The vectors of first moments over $a=1,3,\ldots,15$ coincide, with entries
$$
                     (1,7,1,4,12,15,9,15).
$$
For $a=3$ the complete values in increasing order of $u$ are

| $n$ | $t(u)$ | Count congruent to 1 modulo 4 |
|---:|---|---:|
| 1025 | $13,12,7,13,0,15,10,1$ | 3 |
| 1281 | $3,2,13,3,6,5,0,7$ | 2 |

Thus even all eight first moments together with $n\bmod16$ lose the correction bit. This does not preclude using additional information about $n$. The coincidence has a simple cause. Replacing $n$ by $n+2L$ adds $2a^{-1}$ to every $t$ in that class modulo 16. There are eight terms in each class.

## 4. A more precise target

The correction for the residue 1 can equivalently be written
$$
       \sum_u [t(u)\equiv1\bmod4]
            \equiv \frac{\sum_u(t(u)^2+t(u)^3)}2\bmod2.
$$
For residue 2 it is
$$
       \sum_u [t(u)\equiv2\bmod4]
            \equiv \frac{\sum_u(t(u)-t(u)^3)}2\bmod2.
$$
Each follows by checking the four residue classes modulo 4. Both numerators need precision only modulo 4. These are concrete second and third moment questions. Keeping more digits of the product does not automatically give them. Terms involving different $u$ survive at the higher precision, and the linear term itself has unknown higher digits.

The first-moment identity was independently checked on 31,744 combinations of $L,n,a$ for $L=16,32,64,128,256$, every odd $n<16L$ and every odd $a<16$. The two correction identities were also checked on each residue class. No efficient general extraction of those higher moments is asserted.
