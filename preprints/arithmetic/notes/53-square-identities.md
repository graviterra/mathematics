# Nine divisibility identities from quadratic reciprocity

Research derivation • 14 December 2026

A small modulus can sometimes answer the question simultaneously for every hidden prime power. For example, for every positive even $L$,

$$
 13L^2-1\ \mid\
 \binom{L^2}{L^2/2}\binom{16L^2}{8L^2}.
$$

This includes $L=2^m$. Then the modulus has $b=2m+4$ bits and the indices are $b-4,b$. The interval parameter of [note 08](08-two-intervals-and-small-roots.md) is $2L^2+1$, of order $N$. Here the two residue classes that could spoil the argument are both quadratic nonresidues modulo 13. No size, balance, primality or squarefreeness hypothesis on the factors is needed.

## 1. Statement

Set $Z=L^2$, $F(U)=\binom{U}{U/2}$ for nonnegative even $U$, including $F(0)=1$. In every row below,

$$
 M=dZ+\sigma \quad\Longrightarrow\quad
 M\mid F(aZ)F(RZ).
$$

In fact every divisor $D>1$ of $M$ has at least one of $\lfloor aZ/D\rfloor,\lfloor RZ/D\rfloor$ odd. Taking $D=p^h$ for each required prime-power level proves divisibility by the [factorial valuation formula](01-signatures.md). Specializing to $L=2^m$, $m\ge1$, gives $2^b=RZ$ and the smaller index $2m+\log_2 a$ when $a>0$. With $a=0$ the large coefficient alone suffices, so any additional index works.

The fourth and fifth columns list **all** odd unit representatives for the stated tests. Use modulus $2d$ except for the second row, which uses 12. The last column is a bound for larger offsets in [note 56](56-square-offsets.md).

| $d,\sigma$ | $a$ | $R$ | permitted $y$ | both ideal bits zero | $K$ |
|---|---:|---:|---|---|---:|
| $3,+1$ | 0 | 4 | 1 | 5 | 4 |
| $3,-1$ | $1/2$ | 4 | 1,11 | 5 | 2 |
| $5,-1$ | 1 | 8 | 1,9 | 3 | 4 |
| $5,-1$ | 4 | 8 | 1,9 | 3 | 4 |
| $11,+1$ | 4 | 16 | 1,3,5,9,15 | 7,13,17 | 4 |
| $13,-1$ | 1 | 16 | 1,3,9,17,23,25 | 5,7 | 4 |
| $13,-1$ | 4 | 16 | 1,3,9,17,23,25 | 7,15 | 4 |
| $21,-1$ | 1 | 32 | 1,5,17,25,37,41 | 11,19 | 16 |
| $35,+1$ | 4 | 64 | 1,3,9,11,13,17,27,29,33,39,47,51 | 19,23,41,43,53,57 | $64/11$ |

## 2. What the cofactor knows

Put $y=M/D$. Both $D$ and $y$ are odd units modulo $d$. Since $(dL)^2\equiv-\sigma d\bmod y$, the Jacobi symbol $(-\sigma d/y)$ is $+1$, with the usual convention at $y=1$. Except in the second row, $-\sigma d\equiv1\bmod4$. By [quadratic reciprocity for Jacobi symbols](https://dlmf.nist.gov/27.9), this gives $(y/d)=+1$. Composite $d$ is allowed. For $d=3,\sigma=-1$ the condition $(3/y)=+1$ gives $y\equiv1,11\bmod12$.

For $r=a,R$ the **ideal bit** is the parity of $\lfloor ry/d\rfloor$. It depends only on the listed residue. The two columns of residues in each row are disjoint. Thus some ideal bit is one. We must check that rounding the exact value preserves at least one such bit.

## 3. Exact floors

The exact value is

$$
 \frac{rZ}{D}=\frac{ry}{d}-\frac{r\sigma}{dD}.
$$

Suppose $q=\lfloor ry/d\rfloor$ is odd. For $\sigma=-1$, a jump would give $d(rZ-D(q+1))\ge0$. The difference is strictly smaller than $r<2d$, and is a multiple of $2d$ since $rZ$ and $q+1$ are even. Equality to zero would imply $D\mid rZ$, impossible because $\gcd(D,Z)=1$ and $r$ is a power of two, possibly $1/2$. This also handles the fractional multiplier without changing variables.

For $\sigma=+1$, a lost bit requires $d(Dq-rZ)>0$. This is an odd multiple of $d$, at most $r$. Hence only $r=R$ is at risk, and $d(Dq-RZ)=d$. Substitution gives

$$
              D(Ry-dq)=R-d.
$$

For $d=3$ this is impossible. For $d=11$ it forces $D=5$ and then $y\equiv9\bmod22$, since $M\equiv1\bmod2d$. For $d=35$ it forces $D=29$ and $y\equiv29\bmod70$. In both instances $\lfloor4y/d\rfloor$ is odd and $4<d$, so the smaller coefficient supplies the level.

## 4. Checks and scope

[The direct checks](square-checks.csv) used all 32 positive even values of $L$ through 64 in each row. All 288 products passed exact integer division. The 572 required prime-power levels split into 148 supplied by the first coefficient only, 285 by the second only and 139 by both. Direct integer valuations also matched the separate floor counts, including 870 extra contributions above required levels. Expansion was confined to this small validation.

[Note 54](54-square-classification.md) classifies a wider family with a prescribed sign. [Note 55](55-residue-proof.md) proves the finite-residue assertion used in that classification. The identities here hold without the analytic results needed for the converse. There is no claim of priority or a universal decision procedure.
