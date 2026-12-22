# A convex geometry can persist for arbitrarily many copies and still be temporary

**Graviterra** · Independent composition

[Tests and budgets](PROBES.md) · [Topological obstruction](DUALITY.md) · [Long delays for a fixed design](GEOMETRY-COST.md)

An early observation may already satisfy anti-exchange. Its closed sets may all have unique least generators. It may even keep giving **exactly the same closure** for an arbitrarily large multiplicative increase in copies. None of these observations certifies that the generators have stabilized.

**Theorem.** Given any number $K$ and factor $R>1$, one can choose four integer-valued primitive scores on a finite catalogue, and integers $N_0<N_*$ with $N_*>R N_0$, such that

* $C_N$ is the same convex geometry $G$ at **every** $N_0\le N<N_*$.
* Any additive experiment reproducing $G$ permanently needs more than $K$ primitives, even if arbitrary real scores and unlimited copies are allowed.
* At exactly $N_*$ the closure becomes the identity forever. Its permanent realization requires just two primitives.

Only one point can enter any closure in the indicated interval. Every minimal implication there has two premises. The difference between the irredundant generators of the full catalogue before and after $N_*$ is just that one point.

## 1. A small example with three probes

Give $z$ the zero profile. Set $a=(-5,1,4)$, $b=(-5,3,2)$ and give the four other labels the following profiles.
$$
 A=8a-\mathbf1,\quad B=-8a-\mathbf1,\qquad
 C=8b+\mathbf1,\quad D=-8b+\mathbf1 .
$$
From degree two onward all four leaves win uniquely against every other label on some available word. Use respectively $(0,0,1)$, $(1,1,0)$, $(0,1,0)$ and $(1,0,0)$. Thus it suffices to record the largest subsets of leaves that $z$ can beat on a single word. These are the facets of the [avoidance complex](DUALITY.md).

| Budget | Maximal sets beaten by $z$ | Minimum probes for that closure permanently |
|---|---|---:|
| 2 | $AC,\ BD$ | 2 |
| 3 through 5 | $AB,\ AC,\ AD,\ BC,\ BD$ | 4 |
| 6 through 8 | $ABD,\ AC,\ BC$ | 3 |
| 9 and later | $ABC,\ ABD$ | 2 |

To verify the table, $C,D$ can never both lose, since their sum is strictly positive. At length $n\le8$, beating $A,B$ simultaneously requires $a\cdot c=0$. Up to length eight the only possibilities are multiples of $(1,1,1)$ and the word $(1,5,0)$ at length six. The former beat neither $C$ nor $D$ at the root, and the latter beats $D$. The word $(4,0,5)$ beats $A,B,C$ at length nine. The four cross pairs $AC,BD,AD,BC$ have first witnesses $(1,0,0),(0,0,1),(1,2,0),(1,0,2)$, respectively, by direct substitution and checking the six directions through length two.

Here is why the permanent probe counts are exact. Two disjoint edges and the final two triangles are each obtainable from two probes by the [interval characterization](ONE-ROOT.md). Each needs at least two since the singletons are closed. The intermediate complexes have first Betti numbers two and one respectively, forcing at least four and three probes by [transpose duality](DUALITY.md#2-a-lower-bound-read-directly-from-the-closure). For the four-probe upper bound use the four winning regions $w_i>\theta_i$ on the frequency simplex, with $\theta=(1/3,1/3,1/2,1/2)$. For the three-probe bound use $w_1>1/3,w_2>1/3,w_3>1/3,w_3<1/4$. In each case the stated nerve follows directly from the inequalities. The [one-root realization lemma](ONE-ROOT.md) ensures all leaves can be exposed without changing that nerve.

Thus even on five labels the minimum probe count of the successive convex geometries can first increase and then decrease.

## 2. The exact cost of the temporary geometry

For $k\ge1$ take $2k$ free leaves $A_1,\ldots,A_k,B_1,\ldots,B_k$ and one root $z$. Define $G_k$ by
$$
 \{A_i,B_j\}\longrightarrow z\quad\text{exactly for }i\ne j
$$
and enlargement of these premises. No leaf can be generated. Thus the avoidance complex consists of two disjoint simplices on the two groups plus the $k$ matching edges $A_iB_i$. Its first Betti number is $k-1$, since one can contract each of the two simplices to a point. The transposition bound already forces unboundedly many probes. In fact
$$
 \boxed{\displaystyle p_\infty(G_k)=\lceil2\sqrt{k}\rceil.} \tag{1}
$$

**Lower bound.** Write scores relative to the root. A leaf is beaten if its score is negative. Each probe used alone beats either some $A$'s only, some $B$'s only, a matched pair, or no leaves. Let $l,r,t$ count the first three types.

Each matched pair can be beaten by some word, and it can be beaten by mixing at most two probes. To see this last assertion, project the probe values onto the two coordinates of the pair and take their convex hull. From any point in the open negative quadrant in that hull move southwest as far as possible. The endpoint is on an edge or a vertex, and the lower-dimensional cases are immediate.

A pair not beaten at any one vertex therefore uses an edge from an $A$-only vertex to a $B$-only vertex. Along this oriented edge the region beating the $A$ of the pair extends from the left, and that beating its $B$ extends from the right. The same edge cannot serve two distinct matched pairs. At the earlier of their two witnesses the $B$ of the earlier pair and the $A$ of the later pair would both be beaten. Hence
$$
 k\le t+lr,\qquad l+r+t\le d. \tag{2}
$$
For $d\ge4$ this implies $k\le\lfloor d^2/4\rfloor$, since the maximum of $t+(d-t)^2/4$ on $[0,d]$ is at an endpoint.

For $d=2,3$, exceeding $\lfloor d^2/4\rfloor$ in (2) requires $k=t=d$, with one matched pair at each vertex. This case is impossible. Negate the leaf scores and rescale each so its value at its own vertex is one. All its other values are nonpositive. For $i\ne j$ write $-a_{ij}$ for the value of the rescaled $A_i$ at vertex $j$ and $-b_{ji}$ for that of $B_j$ at vertex $i$. The inability to beat $A_i,B_j$ along their edge gives $a_{ij}b_{ji}\ge1$, since their simultaneous positive inequalities there would be $a_{ij}<w_i/w_j<1/b_{ji}$, with the evident interpretation at zero. A word beating all $A$'s has frequencies $u$ satisfying $u_i>a_{ij}u_j$, and one beating all $B$'s has $v_j>b_{ji}v_i$. Every entry is positive. Thus $u_i v_j>u_j v_i$, contradicted by interchanging $i,j$. One probe is ruled out by the closed singletons. This proves the lower bound.

**Upper bound.** Choose positive integers $l,r$ with $lr\ge k$ and $l+r=\lceil2\sqrt k\rceil$, by splitting that sum as evenly as possible. Assign the $k$ indices to distinct cells $(s_i,t_i)$ of an $l$ by $r$ grid. On the simplex with $l$ left and $r$ right coordinates let $g$ be left mass minus right mass and put
$$
 h_i=w_{s_i}^{L}+w_{t_i}^{R}-4/5.
$$
Let the root beat $A_i$ where $g+h_i>0$ and $B_i$ where $-g+h_i>0$. The left face covers every $A$, the right face every $B$, and the midpoint of the assigned edge covers each matched pair. Beating a mismatched pair would require $|g|<1/5$ and $h_i+h_j>0$. But distinct cells share at most one coordinate, whose mass is at most $(1+|g|)/2$. Consequently
$$
 h_i+h_j\le 1+(1+|g|)/2-8/5<0.
$$
The [one-root lemma](ONE-ROOT.md) makes every leaf free with the same number of probes. This proves (1). ∎

## 3. Holding this geometry for any prescribed factor of the budget

Choose an integer $m>R$. Our construction will keep $G_k$ from budget $B+O_{k,m}(1)$ through $m(B+1)$ for arbitrarily large integers $B$. The **first** word beating every leaf will have cost $m(B+1)+1$.

### Integer parameters

Choose distinct increasing powers
$$
 u_i+v_i\sqrt2=(3+2\sqrt2)^{hi},\qquad 1\le i\le k,
$$
where $h>0$ is chosen so $(u_i,v_i)\equiv(1,0)\pmod m$. This is possible because multiplication by $3+2\sqrt2$ permutes the finite set of pairs of residues, with inverse multiplication by $3-2\sqrt2$. Thus
$$
 u_i^2-2v_i^2=1,\quad v_i>0,\quad
 \sqrt2<u_i/v_i\le3/2,
$$
and the ratios decrease strictly. Put
$$
 b=v_k,\qquad a=u_k-v_k,\qquad M=b(B+1/m).
$$
Here $M$ is integral and $0<a<b$. Take $B$ larger than $b+k+2$ and later increase it as needed.

For counts $c=(x,y,s,t)\in\mathbb Z_{\ge0}^4\setminus\{0\}$ define the following integer linear forms,
$$
\begin{aligned}
 D&=ax+by+s-Mt,\\
 U&=(mB+1)t+mx-my,\qquad W=mx,\\
 d_i&=u_i U-2v_i W,\qquad F_i=3t-2d_i.
\end{aligned} \tag{3}
$$
The root has score zero. The scores of the two groups are
$$
 A_i(c)=L_iD-F_i,\qquad B_i(c)=-J_iD-F_i, \tag{4}
$$
for sufficiently large positive coefficients $L_i,J_i$ to be chosen in Section 4. All scores are linear in the counts, as required for four primitives.

Set $N_*=m(B+1)+1$. For $|c|\le N_*$ and $D\ne0$, the first terms in (4) dominate $|F_i|$ by choosing the coefficients large enough, since $|D|\ge1$. Thus the root beats exactly one whole group or the other. **All cross comparisons are decided on the slice $D=0$.**

### Why the slice gives just a matching

On the slice, $t\ge1$ and
$$
 |c|\ge (B+1/m+1)t,\qquad bU-u_k W=ms\ge0. \tag{5}
$$
The first inequality follows from $Mt=ax+by+s\le b(x+y+s)$. At cost below $N_*$ we have $1\le t<m$. Therefore $U>\sqrt2 W$, since $u_k/b>\sqrt2$ and $U\equiv t\pmod m$ rules out $U=W=0$. In particular $d_i>0$. The congruences give $d_i\equiv t\pmod m$. It follows that
$$
 F_i>0\quad\Longleftrightarrow\quad d_i=t.
$$
Indeed the next possible value $t+m$ already exceeds $3t/2$.

If $d_i=t$, put $e_i=u_iW-v_iU$. We have $m\mid e_i$ and
$$
 t^2-2e_i^2=U^2-2W^2>0.
$$
Since $t<m$, we must have $e_i=0$. Inverting the two linear equations using $u_i^2-2v_i^2=1$ gives
$$
 (U,W)=t(u_i,v_i).
$$
This can happen for at most one index $i$. On the slice the scores of $A_i$ and $B_i$ both equal $-F_i$, so the root beats at most one matched pair and no mismatched pair.

### Every intended comparison actually occurs

Each matched pair has a witness with $t=1$,
$$
 c_i=\left(\frac{v_i}m,\ B+\frac{1-u_i+v_i}m,\
 \frac{b u_i-u_k v_i}m,\ 1\right).
$$
The entries are integral by the congruences, and nonnegative by the ordering of the ratios and the choice of $B$. Substitution gives $D=0$ and $(U,W)=(u_i,v_i)$. These counts have cost at most $N_0=B+b+2$, since $0\le b u_i-u_k v_i\le b(u_i-\sqrt2v_i)<b$ and $1-u_i+2v_i<1+b$. Both full groups already have one-slot witnesses of opposite $D$ signs.

The first budget attaining the whole temporary closure can even be given exactly. Any earlier witness beating the $i$-th matched pair must have $(U,W)=t(u_i,v_i)$ and $D=0$, hence must equal $tc_i$. With $v_0=0$, multiplication of the powers gives $b u_i-u_kv_i=v_{k-i}$. Thus
$$
 |c_i|=B+1+(1+2v_i-u_i+v_{k-i})/m.
$$
The maximum occurs at $i=k$. For $i<k$ the varying term $2v_i-u_i+v_{k-i}$ is smaller than $2v_{k-1}$, while $2v_k-u_k\ge v_k/2>2v_{k-1}$ by the recurrence. Section 4 exposes every leaf by cost $k$, so the first such budget is $B+1+(1+2v_k-u_k)/m$.

At cost exactly $N_*$ the word
$$
 c_*=(0,mB+1,0,m)
$$
has $D=U=W=0$, so $F_i=3m>0$ for every $i$. The root now beats all leaves simultaneously. The earlier argument forbids this for $k\ge2$ at every shorter cost. Since $N_*/N_0\to m>R$ as $B$ grows with $m,k$ fixed, the desired ratio follows.

## 4. Ensuring that every leaf is indispensable

It remains to choose the coefficients in (4). The choices must allow **each** leaf to score strictly above all others on some short word. The following elementary fact will be useful. Given $k$ distinct real slopes and $k$ distinct sample locations, one can choose intercepts so each line is uniquely highest at one location. Sort both lists increasingly. Prescribe the intersection of each pair of successive lines halfway between their assigned locations, and solve for successive intercepts. At each assigned sample the strict comparisons with successive lines imply all required comparisons. Rational data give rational intercepts.

For the $A$ group use words $(0,j,1,0)$ for $j=0,\ldots,k-1$. Here $D=bj+1>0$ and
$$
 A_i(c)/D=L_i-2m u_i\,\frac{j}{bj+1}.
$$
These are lines of distinct slopes evaluated at $k$ distinct locations. Choose the $L_i$ as above. For the $B$ group use $(0,0,j,1)$ for the same $j$. We have $D=j-M<0$ and
$$
 B_i(c)/(-D)=J_i+\big[2( mB+1)u_i-3\big]\frac1{M-j}.
$$
Again the slopes and locations are distinct. Choose the $J_i$ independently.

Add a common sufficiently large integer to both lists of intercepts. This preserves all within-group winners and ensures the required strict sign domination whenever $|c|\le N_*$ and $D\ne0$. The winning group is then positive, the opposite group negative, and the root zero. These exposure words cost at most $k$. Clear a common denominator and, if desired, translate each primitive across all labels to make all scores nonnegative. Neither operation changes any comparison.

Thus for every $N_0\le N<N_*$ all leaves are free and the root's avoidance complex is exactly the one in Section 2. At $N_*$ every label wins uniquely against all others, so the closure stays the identity. Pick $k\ge2$ with $\lceil2\sqrt k\rceil>K$. This proves the theorem. ∎

## 5. What this rules out

Even observing the entire closure on **every subfamily** over a long interval cannot certify stabilization from the interval's length ratio and the anti-exchange property alone. The real score values or a bound on their precision can supply additional evidence. For the particular temporary geometries here, knowing the number of primitive probes already certifies that stabilization has **not** occurred whenever $\lceil2\sqrt k\rceil>4$. The intrinsic lower bound on a permanent realization detects a future change without identifying the word that will cause it.
