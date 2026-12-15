# Two adjacent counts replace the nonlinear moments

Let $H\mid L$ be powers of two with $H\ge2$. Take an odd $a$ in $[1,H)$ and an odd $n$. For odd $0<u<S$ write $t_S(u)$ for the carry above the low block of length $S$. Precisely, its value modulo $D$ for any power of two $D$ is
$$
 t_S(u)\bmod D=\left\lfloor\frac{n u^{-1}\bmod SD}{S}\right\rfloor .
$$
The inverse on the right is modulo $SD$. Use least nonnegative residues throughout. The index $n$ is implicit in $t$.

## 1. The first moment needs just two inverses at small precision

Set $B=L/H$ and let $R$ be the odd representative of $n/a^2\bmod 2H$. Then
$$
 \boxed{\displaystyle
 \sum_{\substack{0<u<L\\u\equiv a\bmod H}}t_L(u)
 \equiv t_H(a)-(B-1)\frac{R+1}{2}
          +[B>1]\frac H2\pmod H .} \tag{1}
$$
This replaces the progression products of [note 18](18-inverse-carries.md). Only $n\bmod H^2$ is needed, even if $L$ is much larger. For parity alone, $n\bmod 2H$ suffices.

For the proof, pair $u$ and $u+S$ when doubling from $S$ to $2S$. Their low parts modulo $S$ agree, while the two carries at $S$ differ by
$$
          -R_S(u)=-\frac{n}{u(u+S)}\pmod{2H}.
$$
Here the second carry at $S$ just means the same quotient expression, now with input $u+S$. Passing to $2S$ divides each carry by two and rounds down. Exactly one was odd. Therefore
$$
        t_{2S}(u)+t_{2S}(u+S)
           \equiv t_S(u)-\frac{1+R_S(u)}2\pmod H.
$$
For $S\ge 2H$ and $u\equiv a\bmod H$, one has $u^2\equiv a^2\bmod 2H$, giving $R_S(u)=R$. At the first step $S=H,u=a$ we have $R_H(a)\equiv R+H\bmod2H$ because adding $Ha$ to the odd denominator changes its inverse by $H$ modulo $2H$. There are $1+2+\cdots+B/2=B-1$ pairs across all doublings when $B>1$. This proves (1), including the first-step correction. At $B=1$ the statement is immediate.

## 2. A stronger identity about ordinary integer counts

Write
$$
 m_L=\#\{0<u<L:u\equiv a\bmod H,\ t_L(u)\text{ odd}\},
 \qquad D_j=\#\{0<u<L:u\equiv a\bmod H,\ t_L(u)\equiv j\bmod4\}.
$$
For $L\ge4$ there are exact **integer** identities
$$
 \boxed{\displaystyle
   2D_1=B+m_L-m_{2L}\quad(n\equiv1\bmod4),\qquad
   2D_2=m_{2L}-m_L\quad(n\equiv3\bmod4).} \tag{2}
$$

For a given $u$, the two carries before dividing by two are $t=t_L(u)$ and $t-n\bmod4$, since $u(u+L)\equiv1\bmod4$. The number of odd children after division is as follows.

| $t\bmod4$ | 0 | 1 | 2 | 3 |
|---|---:|---:|---:|---:|
| $n\equiv1\bmod4$ | 1 | 0 | 1 | 2 |
| $n\equiv3\bmod4$ | 0 | 1 | 2 | 1 |

Adding the entries gives (2). Thus for the single correction in [note 16](16-deep-coefficients.md), it is enough to obtain one additional bit of each of two counts of a **single output bit**. The first moments in (1) give the bottom bits. The next bit of each count is a different quantity from the next bit of the sum of the carries.

In fact, for a fixed $H,a,n$ these tasks reduce to one another. The count at $L=H$ is a single bit. Equation (2) then propagates $m_L\bmod4$ through every doubling using just the relevant $D_j\bmod2$ at each step, starting at $H$ if $H\ge4$. Conversely two counts modulo 4 give that parity. The number of steps is logarithmic in $L$.

## 3. The saved example

With $H=16,L=128,a=3$, both targets have $R\bmod16=9$.

| $n$ | First moment mod 16 | $m_{128}$ | $m_{256}$ | $(8+m_{128}-m_{256})/2$ |
|---:|---:|---:|---:|---:|
| 1025 | 7 | 5 | 7 | 3 |
| 1281 | 7 | 5 | 9 | 2 |

The distinguishing information first appears here in the next count modulo four. The displayed counts were enumerated. We have no fast general evaluation of their second bit.

There is also a fast **relative** test. Replacing $n$ by $n+2L$ adds 2 to each carry modulo four. Hence the XOR of the two $D_1$ parities is $m_L\bmod2$. For $D_2$ it is $(B-m_L)\bmod2$. Formula (1) predicts the flip in the table without scanning a list. Predicting the flip does not choose the absolute answer.

## 4. Why follow a second count bit?

The definition of $m_L$ counts a modular inverse landing in a specified half of the residues modulo $2L$, with the input in a fixed progression. [Note 20](20-translated-halves.md) shows that if we instead take all odd inputs in a translated half and translate the output half independently, the second count bit alone can recover an arbitrary rectangle parity. [Note 21](21-ordinary-products.md) shows that this would suffice for the original decision on all inputs. The families have different restrictions, so solving just the example here would not establish the general result.

The checks in [the replay guide](REPLAY.md) cover 486,830 instances of (1) and 486,828 of (2).
