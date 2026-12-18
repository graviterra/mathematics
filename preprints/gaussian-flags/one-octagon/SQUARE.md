# A square that hides independent readings

The integer transport proof uses the identity $\ker(U^2-I)=\ker(U-I)$ for a unipotent map $U$ in characteristic zero. It is tempting to replace ranks by distances between flags to remove the restriction on the number of levels. The following example rules out one such step.

On $n^2$ rational basis positions, $n\ge2$, there is a unit-variance flag $F$ and a rational lower unitriangular $U$ for which

$$
F,UF\text{ have exactly independent scores},\quad d^2(F,UF)=2,
\qquad d^2(F,U^2F)=\frac{8(2n^2-4n+3)}{n^2(n+1)}.
$$

Thus the square has vanishing cost. The same example admits a local involution. We identify the first chain length where it fails the extra braid relation for exchanging two coordinates. This is a two-coordinate transport example only.

## The two readings

Index positions by $0\le i,j<n$. Score $F$ by $h(i-(n-1)/2)$ and $G$ by $h(j-(n-1)/2)$, where $h=\sqrt{12/(n^2-1)}$. Each has mean zero and variance one. Split into chains of constant $i+j$, ordering each by decreasing $i$. On a chain of length $m$, with basis $e_0,\ldots,e_{m-1}$, let $S$ send $e_k$ to $e_{k+1}$, killing the last vector. Use the truncated rational series

$$
U=\left(\frac{1+S}{1-S}\right)^{1/2}
=\frac{1+S}{\sqrt{1-S^2}}
=\sum_{k=0}^{m-1} c_k S^k,\qquad
c_{2a}=c_{2a+1}=\binom{2a}{a}/4^a.
$$

Within each chain $F$ uses prefixes and $G$ suffixes. The map $U$ fixes the suffix flag and acts by the identity on successive suffix quotients. Let $H=UF$. The map $U$ preserves the two-coordinate total since that total is constant on each chain.

### Every complementary block is nonsingular

Write $A_b$ for the first $b$ positions of the chain. We claim $UA_b\cap A_{m-b}=0$. First take $1\le b\le m/2$. In the last $b$ rows of the first $b$ columns of $U$, reverse the columns. The resulting Hankel matrix has entries $c_{d+1+i+j}$ for $d=m-2b$ and $0\le i,j<b$.

These are moments. Let $\mu$ be the law of $\cos\theta$ for $\theta$ uniform on $[0,2\pi]$. Expanding the cosine in exponentials gives zero for each odd moment and $\binom{2a}{a}/4^a$ for the moment of order $2a$. Thus $c_{k+1}=\int t^k(1+t)\,d\mu(t)$. For even $d$ the Hankel matrix is positive definite by integration of polynomial squares against $t^d(1+t)\,d\mu$.

For odd $d$ the weight changes sign. If the matrix is singular choose a nonzero polynomial $p$ of degree below $b$ in its kernel. Then $u=t(1+t)p$ is orthogonal to every polynomial of degree below $b$ for the symmetric positive measure $t^{d-1}d\mu$. Its even and odd parts are separately orthogonal by symmetry. The even part is divisible by $t^2$, since $u(0)=0$. Test against that even part divided by $t^2$. The test degree is at most $b-1$ since $\deg u\le b+1$, and the nonnegative integral forces the even part to vanish. Now $u$ is odd and $u(-1)=0$, so $1-t^2$ divides $u$. Test against $u/(1-t^2)$ to obtain $u=0$, a contradiction.

For $b>m/2$ apply $U^{-1}$ to the intersection. The alternating diagonal $D e_k=(-1)^k e_k$ preserves each prefix and satisfies $DUD=U^{-1}$, since it replaces $S$ by $-S$. This reduces to the previous case with $m-b$.

It follows that $F,H$ are opposite on each chain. Indeed the dimension of $UA_b\cap A_a$ is $\max(0,a+b-m)$ by nesting and the complementary case. Reversing the chain exchanges $i$ and $j$. Hence the two-flag splitting of $F,H$ gives precisely the same joint law as $F,G$, the uniform independent pair.

The example does give a full signed plane. On each chain let $s$ be the constant sum of the two original scores. Use $F,G,H$ at $p,q,p+q$ and $G-s,F-s,H-s$ at $p^*,q^*,p^*+q^*$, respectively, combining chain cuts by direct sum. All three pairs among $F,G,H$ are opposite on each chain, since $U$ fixes $G$. Thus each positive pair has the independent law and total $s$, and the corresponding negative pair has opposite scores in the same splitting. The independent singleton blocks have exact matrix independence by their product basis. Adding a spectator by a tensor factor preserves exact independence for this particular division. The compatibility of different divisions is a further condition.

### The square moves just the two endpoints in the two-flag splitting

Now $U^2=I+2S+2S^2+\cdots$. For $0<b\le a<m$ the last $m-a$ rows of the first $b$ columns consist entirely of twos. Thus $\dim(U^2A_b\cap A_a)=b-1$. For $0<a<b<m$ applying the inverse gives $a-1$ by the same alternating-diagonal identity. These dimensions are exactly the prefix intersections for a permutation exchanging the two endpoints and fixing the middle. A chain of length $m$ contributes $2h^2(m-1)^2$ to the unnormalized squared cost. There are two chains of each length $1,\ldots,n-1$ and one of length $n$. Summation and division by $n^2$ give the claimed formula.

## What survives for weighted transport

For an adapted basis with scores $f_i$ let $c_f(T)$ be half the mean absolute distance between $F$ and $TF$, for an invertible $T$. With ambient dimension $N$,

$$
N c_f(T)=\max_{\det T[I,J]\ne0}
\left(\sum_{j\in J}f_j-\sum_{i\in I}f_i\right).
$$

Include the empty minor. Indeed, concatenate the basis and its image, with the same scores. Greedy descending selection has excess above the original basis weight equal to the integral of the rank gain at each threshold. This gain is the dimension of the sum of the two cuts minus the dimension of either cut, half their symmetric rank distance. Replacing basis columns $I$ by image columns $J$ gives a basis exactly when the displayed minor is nonsingular.

If a second score $g$ uses the same basis and every nonzero $T_{ij}$ satisfies $f_i\le f_j$ and $g_i\le g_j$, every nonzero determinant has a permutation term with both score differences nonnegative. It follows that

$$
\max(c_f(T),c_g(T))\le c_{f+g}(T)\le c_f(T)+c_g(T).
$$

However, even lower unitriangular conjugation can change a vanishing cost to a macroscopic one. On each chain take $W=I+S$ and define $A e_j=(U-I)^j e_0$. The first subdiagonal of $U$ consists of ones, so $A$ is lower unitriangular, preserves the same total and satisfies $AWA^{-1}=U$. For $b<m$, the first $b$ columns of $W$ have last nonzero positions $1,\ldots,b$, respectively. The paired scores of $F,WF$ therefore follow a cyclic shift of each chain. A chain contributes $h^2m(m-1)$ to the unnormalized squared cost. Thus

$$
d^2(F,WF)=\frac{4(2n-1)}{n(n+1)}\longrightarrow0,
\qquad d^2(F,AWA^{-1}F)=2.
$$

The mean absolute costs separate too, by Cauchy–Schwarz on the left and by bounded score range on the right. A transport argument using either operation must exploit more than triangularity and preservation of the plane total.

## First braid failure

On a single chain $X=UD$ is an involution taking $F$ to $H$ and fixing $G$. To represent the local permutation group, ask for an involution $Y$ exchanging $F,G$ and satisfying $XYX=YXY$. An invertible linear exchange of the two coordinate flags must be antidiagonal, since each coordinate line is the intersection of a prefix with a suffix.

At length one take the identity. At lengths two and three the following choices work.

$$
Y_2(u,v)=(-v,-u),\qquad Y_3(u,v,w)=(2w,v,u/2).
$$

At length four write $Y(u,v,w,z)=(az,bw,cv,du)$, with $a\ne0$. Comparing the second and third coordinates of the two braid words on $e_0$ gives $a=b$ and $a/4-b/2+c=0$. Comparing the third coordinate on $e_1$ gives $-a/4+b-c=0$. Together these force $a=0$. The failure occurs before requiring $Y^2=I$.

In fact, even changing the chosen involution $X$ while keeping the three flags cannot repair this particular chain. Any such braid would require $YH=H$ by applying it to $F$. The first two prefixes of $H$ are generated successively by $(1,1,1/2,1/2)$ and $(0,1,1,1/2)$. Preservation of the first forces $(a,b,c,d)=(2t,2t,t/2,t/2)$ for some nonzero $t$. But the second generator then maps to $(t,2t,t/2,0)$, outside their span.

The Lean namespace `Graviterra.HalfCayley` checks the chain formulas for lengths one through four, including the contradiction for every antidiagonal candidate at length four. The general chain and distance argument above is a written proof. The braid obstruction concerns this specific involution on one chain. It does not exclude a different third flag, larger multiplicities or the unrestricted signed construction.
