# Deciding a binomial product beyond the fixed combined carry bound

Research derivation • 14 December 2026

In [note 123](123-carry-curve.md) a product carry could be free, but the combined carry had to fit a bounded list. Here both can grow as powers of the input. The proof uses [small rational coordinates on both sides of a product](136-small-coordinates.md). The price is a fixed, unspecified and possibly very small improvement in an exponent on a special family. A short numerical procedure is given separately below.

## 1. Direct consequence for the requested bit

Let $L=2^\ell$, $P=L^3$, $U=L^2$, $V=L^4=2^i$, so $i=4\ell$. Suppose $M=pq$ for distinct odd primes $p<q$. There exists an absolute $\eta>0$ such that for $1\le T\le L^\eta$ and $H=UT$ the following hypotheses suffice:
$$
     |p-P|,\ |q-P|\le H,\qquad |M-P^2|\le H^2.                    \tag{1}
$$
There is a deterministic polynomial-time algorithm from $M,\ell$ alone that either splits $M$ or proves that $\lfloor V/p\rfloor,\lfloor V/q\rfloor$ have **different parity**, under (1). Thus it decides $M\mid C_i^2$. It also decides $M^2\mid C_i C_j$ whenever $2^j<(P-H)^2$ and the indices are legal. In the latter case take the integer square root to get $M$. If the parities differ, a missing contribution at $i$ cannot be replaced by two at $j$ because both coefficients see only first powers. On a split apply the full digit calculation. For the first question $V<(P-H)^2$ holds for all sufficiently large $L$, which is all that is needed below. Finitely many small cases can be handled by direct factoring.

The prime bounds are a promise. The last inequality on $M$ alone is insufficient. At $T=L^\eta$ the displacement from $P$ can be of order $M^{1/3+\eta/6}$. The plateau in [note 126](126-gap-grid.md) was $M^{1/3}$ at this spacing. The conclusion is a statement about a guaranteed range of a particular algorithm. It is not an estimate of how often these primes occur.

## 2. Agreement forces small remainders

We can take $\eta<1/8$. Put $F=H^2/P=LT^2$. For $x_p=p-P$, $x_q=q-P$,
$$
 |x_p+x_q|\le 2F,\qquad
 V/p=L-x_p/U+x_p^2/(pU)
$$
and likewise for $q$. Hence $|V/p+V/q-2L|\le 14F/(3U)<1$ at large $L$. Neither quotient is integral. If the two parities agree, the floors sum to $2L$ when the real sum is larger, and the ceilings sum to $2L$ when it is smaller. At equality the floors have odd sum. Write the chosen integers as $L+m,L-m$, with $m\ge0$. The reciprocal identity now gives
$$
      p=P-mU+r,\qquad q=P+mU+s,\qquad
      |r|,|s|\le4LT^2,\quad m\le 2T .                             \tag{2}
$$
Indeed for floors both $r,s$ are at most $4F/3$, and for ceilings they are nonnegative. Their sum has magnitude at most $2F$. This also gives the bound on $m$.

At $m=0$ the half-gap is at most $4LT^2$, making the distance of the half-sum from $\sqrt M$ at most $O(T^4/L)$. Test the first few possible half-sums by a square check. In the remaining argument $m>0$.

## 3. The two carries become small coordinates

Compute the unique public digits
$$
 M=P^2+P S_0+U t_0+w,\qquad 0\le w<U,\quad 0\le t_0<L ,
$$
using floor division also when $M-P^2$ is negative. Put
$$
       x=m^2,\qquad y=(rs-w)/U,\qquad
       z=(m(r-s)+y-t_0)/L.
$$
They are integers since expansion of (2) gives
$$
       M-P^2=P(r+s)-m^2 U^2+U m(r-s)+rs
$$
and $P=LU$, $U^2=LP$. Consequently
$$
  r+s=S_0+Lx-z,\qquad m(r-s)=t_0+Lz-y,                            \tag{3}
$$
$$
   x\le4T^2,\qquad |y|\le17T^4,\qquad |z|\le34T^3 .
$$
For the last estimate use $T\le L$. Both $y$ and $z$ are free. The important point is that even though $r$ and $s$ individually have scale $LT^2$, **the integer factor pair can be written using rational coordinates of height only $O(T^4)$**:
$$
 \begin{aligned}
  2p&=2P+S_0-2Um+Lm^2-z+t_0/m+Lz/m-y/m,\\
  2q&=2P+S_0+2Um+Lm^2-z-t_0/m-Lz/m+y/m .
 \end{aligned}                                                    \tag{4}
$$
Use the two public coefficient rows after division by two on the coordinate list $(1,m,m^2,z,1/m,z/m,y/m)$. Each entry has reduced height at most $34T^4$. The same coordinates suffice for both primes. The theorem in note 136 allows separate coordinates as well.

Let $C=C(7,7)$ in that theorem, increased to at least one. Take, for example, $\eta<\min(1/8,1/(4C))$. Then $(34T^4)^C<L^3/2$ for sufficiently large $L$. Hence (4) gives a deterministic polynomial-time split whenever (2) holds. The procedure in note 136 tries height caps without knowing $T$. For a fully uniform implementation also try the bounded $m=0$ test. Finite initial cases can be covered by a fixed threshold obtained from the fixed-format degree and height bounds in note 136. This proves section 1.

Failure of the fast numerical test below never justifies a negative answer. The asymptotic theorem uses the full algorithm and its finite initial range. For a specific uncalibrated input a successful split is a certificate, whereas an unsuccessful search should be reported as inconclusive.

## 4. A nine-dimensional shortcut for finding a factor

A direct computation can be much simpler on individual examples. On substituting (3) in $m^2((r+s)^2-4rs)=m^2(r-s)^2$, one gets
$$
   x((S_0+Lx-z)^2-4w-4Uy)-(t_0+Lz-y)^2=0 .                       \tag{5}
$$
This polynomial has three unknowns. Group its coefficients into the following two rows with zero dot product:
$$
 \begin{aligned}
 c={}&(L^2,\ 2S_0L,\ S_0^2-4w,\ -t_0^2,\ 2L,\ -2S_0,\ 1,\ -2t_0L,\ 2t_0),\\
 v={}&(x^3-4xy-z^2,\ x^2,\ x,\ 1,\ yz-x^2 z,\ xz,\ xz^2-y^2,\ z,\ y).
 \end{aligned}
$$
The degrees in the small scale $T$ suggested by the bounds above are
$$
                         (6,4,2,0,7,5,8,3,4).
$$
For a candidate scale $T$ and these weights $d_j$, take the nine integer lattice rows consisting of a diagonal entry $T^{8-d_j}$ and a final coordinate $2^{10}\cdot20T^8 c_j$. Reduce by LLL. Sort rows with final coordinate zero by squared length and undo the diagonal scaling. When coordinate four is $\pm1$, normalize it to one. Take coordinates three and eight as candidates for $x,z$. Keep only nonnegative square $x$ and test
$$
                   (2P+S_0+Lx-z)^2-4M
$$
for a square giving a proper factorization. The remaining coordinates can be checked after recovery. Every success is verifiable directly by multiplication, even when an auxiliary vector was spurious.

This method tests reduced basis vectors individually. There is no assertion that the target is always among them. Many independent short relations can remain. The general theorem instead retains a span and uses the multiplicative structure of all its rank-one points. Its proof does not justify any particular numerical $\eta$ in this shortcut.

## 5. A blind instance with two substantial carries

For [the fresh 2,400-bit case d1200](blind-public.csv) the shortcut used $L=2^{400}$ and $T=2^{20}$. The first zero-residual row by length produced
$$
    m=810126,\quad y=3047141716344313468493,\quad z=45881494807592574 .
$$
The [locked factorization](blind-splits.csv) matches the generator's prior hash. Both first-level quotients at $i=1600$ are even, so the answer at $(1600,1600)$ is negative. This input is in a specially constructed family. The two listed carry values were recovered before the generator checked the predictions. The test does not establish the size of the general theorem's exponent or a general method for products of random primes.
