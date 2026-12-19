# What survives small frame errors?

Use the labelling of [the exact optimization](Packing.md). Now take any seven subgroups of any finite abelian group $V$. Use $L(U)=\log_2|U|$ and $m(U,W)=L(U)-L(U\cap W)$. The Lean file uses natural logarithms throughout. Multiplying all lengths by one positive constant preserves the inequalities.

Let $i$ bound every oriented incidence loss $m(R,P+Q)$ on a line. Let $j$ bound both $L(P\cap(Q+R))$ for each ordered frame and $L(V)-L(P+Q+R)$ for each frame. Then

$$
 L(2G)\le 7i+3j,\qquad L(2V)\le21i+10j.
$$

[Lean verifies both bounds](lean/TetraStereo/Combinatorics/FanoLength.lean), with the exact terms listed in the hypotheses. The constants here are upper estimates for losses. The sharp optimization in the exact-frame case is proved separately.

## A proof without coordinates

Restrict to $g\in G$ admitting three expressions

$$
 g=a+f=b+e=c+d,\qquad
 f\in F\cap(B+C),\quad e\in E\cap(A+C),\quad
 d\in D\cap(A+B)\cap(E+F),
$$

with $a\in A,b\in B,c\in C$. The subgroup of good elements loses at most $7i$. Each imposed sum condition costs its original incidence loss plus at most the amount removed from its summand. Intersecting conditions costs at most the sum of their losses. Both facts follow from the subgroup cardinality formula.

Write $f=b'+c'$ with $b'\in B,c'\in C$. Then

$$
 b-b'=a+c'-e\in B\cap(A+C),\qquad
 c-c'=a+b'-d\in C\cap(A+B).
$$

Consequently $2g=e+f+d+(b-b')+(c-c')$ lies in $G$ intersected with the sum of $E+F$ and the last two overlap groups. This has length at most $3j$. Doubling cannot increase the cost of removing the other elements of $G$. This proves the point estimate. Apply it with each of $A,B,C$ in the target role, and add the loss for their sum inside $V$.

For example, on the free module $V=(\mathbf Z/2^n)^d$, $L(2V)=(1-1/n)L(V)$. Thus all ten relative losses in the point argument cannot tend to zero for all relabelings as the depth grows. The seven-reading [exterior construction](https://github.com/graviterra/mathematics/blob/0cc34d52bac1640099691eba6b066c0f149d2532/preprints/gaussian-flags/seven-closure/SEVEN.md) applies large tensor powers and cuts before measuring its errors. The inequality here concerns raw subgroup incidence.

## The grid obstruction over arbitrary finite abelian groups

Here is a written consequence for the [35-bit arrangement](Obstruction.md). Let each bit have length $k>0$, the ambient length be $3k$, and let the frame and incidence losses be $o(k)$ along a sequence. For a frame its sum deficiency alone bounds all three intersection losses since its summands have total length $3k$. Use sums of two coarsening groups for the matching groups, or groups at symmetric length distance $o(k)$ from those sums.

Take any seven-point frame chart. The estimate gives $t=L(2V)=o(k)$. The common elementary group $V[2]$ has binary dimension $d=3k-t$. Each restricted bit $U_h\cap V[2]$ has binary dimension $a_h$ in $[k-t,k]$ because its loss is $L(2U_h)$. Embed this binary space in dimension $3K$ with

$$
 K=\max\big(\lceil d/3\rceil,\max_h a_h\big).
$$

Then $k-t\le K\le k+2t$. Indeed $d-3\min_h a_h$ is a nonnegative integer at most $2t$. Pad each restricted bit to a $K$-space. Restriction loses at most $st$ on any sum of $s$ original groups, and padding adds at most $3st$. This bound follows by taking the image of the direct sum of the group quotients. All frame and incidence discrepancies remain $o(K)$, and all matching intersection lengths change by $o(k)$ using the sum and intersection formula.

Apply [the field stability proof](Robust.md) with $K/k\to1$. The average normalized intersection of neighboring matching groups has upper limit at most $107/72$. The [conditional grid](Conditional.md) requires $108/72$. This rules out obtaining those covariances as normalized subgroup intersection lengths under the stated approximation assumptions, including nonfree modules of variable arithmetic depth. It imposes no such representation on unrestricted filtrations.
