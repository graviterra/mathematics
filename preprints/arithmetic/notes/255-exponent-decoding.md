# Recovering the exponent from a nearby square

Research derivation and controlled experiment • 15 December 2026

A search expected to hit one specific power instead succeeded early on all four weighted test cases. In the first case the planted exponent was 83 and the search first succeeded at 76. The observed integer root was the hidden multiplier times $2187=3^7$. Both the displacement and its direction can be read from the successful form. Here is the precise rule in any number of exponent coordinates.

## Exact inversion of an exponent offset

Use the discriminant $-N$ of [note 229](229-reduced-powers.md) with $N>3$ odd, $N\equiv3\bmod4$. Let $G$ be its proper class group and $G[2]=\{C:C^2=1\}$. Choose distinct split primes $r_i$ coprime to $N$, oriented by odd middle coefficients $B_i$ such that $B_i^2\equiv-N\bmod 4r_i$. Allow two when it splits. Write
$$
  I_i=(r_i,B_i),\qquad X_h=\prod_i[I_i]^{h_i},
  \qquad R(d)=\prod_i r_i^{|d_i|},
  \qquad Y=\left\lfloor\sqrt[4]{(N-1)/4}\right\rfloor.
$$
Let a center be an integer vector $a$ for which
$$
                 X_a=C[D],\quad C\in G[2],\quad
                 \operatorname{Nm}D=m\le Y,\quad
                 \gcd(m,N\prod_i r_i)=1
$$
with $D$ a primitive integral ideal, including the unit ideal. Associate to it the set of integer vectors $h$ satisfying $mR(h-a)\le Y$. In logarithms this is a weighted $\ell_1$ ball.

**Theorem.** These sets are pairwise disjoint. Their union is exactly the addresses $h$ where $X_h^2$ has reduced leading coefficient $u^2$ with $1\le u\le Y$ and $\gcd(u,N)=1$. From that single reduced form $(u^2,B)$ one can recover $a,m,[D]$ and $C$. The address splits $N$ by [the first-level test](252-powered-saturation.md) if and only if $C\ne1$.

**Forward proof.** For each displacement $d_i=h_i-a_i$, multiply $D$ by $I_i^{d_i}$ for positive $d_i$, and by the conjugate ideal to power $-d_i$ for negative $d_i$. The product $P$ is primitive, because the supports are disjoint and only one orientation is used at each prime. It has norm $u=mR(d)$ and class $C^{-1}X_h$. Thus $X_h^2=[P]^2$. The primitive square of $P$ has norm $u^2$. Centering its middle coefficient already reduces it, since $4u^4<N$. This is a strict inequality, avoiding the equal-outer-coefficients tie.

**Reverse proof and algorithm.** For a qualifying reduced form, $P=(u,B)$ is defined by reducing the middle coefficient modulo $2u$. Its square has the required middle coefficient modulo $2u^2$ by unique lifting of each split orientation. Consequently
$$
             C=X_h[P]^{-1}\in G[2].
$$
Divide $u$ repeatedly by the public primes $r_i$. The residual is $m$. Write $t_i=v_{r_i}(u)$. For $t_i>0$ put
$$
 d_i=\begin{cases}
        t_i & B\equiv B_i\pmod{2r_i},\\
       -t_i & B\equiv-B_i\pmod{2r_i}.
     \end{cases}
$$
These are distinct orientations, including modulo four at the prime two. Set $d_i=0$ for $t_i=0$. Then $a=h-d$ and $D=(m,B)$ with middle coefficient reduced as usual. Removing those prime factors proves $X_a=C[D]$ and $u=mR(h-a)$. Every step was forced, proving uniqueness. If $C$ is nonprincipal, the ambiguous boundary supplies a proper gcd. Alternatively [note 237](237-failed-roots.md) gives a root $s^2=u^2\bmod N$ using $X_h$ as the half and [note 252](252-powered-saturation.md) proves that $\gcd(s-u,N)$ is proper exactly then.

The cutoff is part of the theorem. Certain larger squares also split, but the exact description above counts only this strict small range. No class order, factorization of $u$, known factor of $N$ or table of centers is required for decoding.

## A deterministic search with skipped powers

In one coordinate suppose a productive center $1\le a\le b=\operatorname{bitlength}(N)$ has $m r^L\le Y$ for a chosen integer $L\ge0$. Probe the midpoints
$$
             1+L+j(2L+1),\quad 0\le j<\lceil b/(2L+1)\rceil .
$$
The last point may exceed $b$. Every integer in the range is within $L$ steps of a midpoint. The theorem guarantees a productive hit. Continuing the scan recovers every center with the promised radius. When $r$ is fixed and $m\le N^{1/4-\epsilon}$ for fixed $\epsilon>0$, one can take $L$ proportional to $b$ for all sufficiently large inputs. This gives a bounded number of probes each costing polynomial bit time. For the arithmetic family of [note 254](254-weighted-families.md) a sufficient promise is a primitive relation $p x^2+q y^2=4mr^a$ with the coprimality conditions there. That promise is about the input. The search itself takes only $N$ for a fixed axis and schedule.

## What happened with large hidden multipliers

Use $r=3,B_1=1,L=\lfloor b/64\rfloor$. The solver was given only the product. A separate audit checked the construction equation, the whole interval $[a-L,a+L]$, a sequential search, both recovered factors and all 31 normalized masses per input. The [full data](weighted-decode.csv) retain the generation parameters.

| Product bits | Hidden multiplier bits | Planted exponent | First sequential split | Midpoint spacing | Midpoint probes | Successful midpoint | Decoded exponent |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 273 | 56 | 83 | 76 | 9 | 9 | 77 | 83 |
| 541 | 107 | 157 | 140 | 17 | 9 | 145 | 157 |
| 768 | 152 | 227 | 202 | 25 | 9 | 213 | 227 |
| 987 | 205 | 293 | 267 | 31 | 10 | 295 | 293 |

On the largest product the midpoint gave $u=9m$ with positive orientation at 3, recovering $295-2=293$. One additional center probe per case verified the result. The multiplier can be composite. Identifying it required just an integer square root and division by three. The tests were designed around the weighted relation and the skip schedule was devised after observing the early sequential splits. They give no estimate of the frequency of these relations on ordinary large products.

The [two-dimensional check](256-coordinate-grid.md) tests the inversion independently of the planted generation rule. The [subgroup count](257-subgroup-criterion.md) explains two cases where no change of exponent could succeed for those axes.
