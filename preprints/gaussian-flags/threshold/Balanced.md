# A quarter split obstructs approximation by arbitrary finite real flags

**Written theorem.** Even allowing arbitrarily many score levels, an arbitrary finite dimension at each stage and errors tending to zero, a finite real vector-space model with ordinary normalized dimension cannot pass the two-bit tests below. The same holds over the rationals by scalar extension. No simultaneous basis of the entire diagram, subgroup representation of the readings, or common grading by the total flag is assumed.

The argument uses the [volume method](https://github.com/graviterra/mathematics/blob/0cc34d52bac1640099691eba6b066c0f149d2532/preprints/gaussian-flags/arithmetic-depth/MOMENT.md). Two features matter here. The six partial flags can be balanced together with a negative total even when their midpoint relations are approximate. The four ways to isolate an outcome then test the same six balanced operators.

## Finite tests

Label the four outcomes by two bits. Let $T,N$ be the positive and negative full flags. For each of the three balanced questions $i=1,2,3$, let $F_i$ denote the positive score flag and $G_i^+,G_i^-$ the flags of the two partial refinements obtained by splitting just one half into singletons. For each outcome $e$ let $B_e$ be its binary indicator partition against the other three. For $G_i^{s_i(e)}$ choose the refinement splitting the half that contains $e$. The signs $s_i(e)$ are unbiased and pairwise independent as $e$ ranges over the four outcomes.

All flag pairings below use ordinary normalized dimension. Write $K_i=G_i^+\boxplus G_i^-$. Assume in the limit

$$
 d(K_i\boxplus K_j,3T)\to0\quad(i\ne j),\qquad
 \|T\boxplus N\|\to0. \tag{1}
$$

Assume also the following limiting entries, where $G$ ranges over the six partial flags and $\beta>0$.

$$
\begin{aligned}
 \|T\|^2,\ \|N\|^2 &\to 2,\\
 \|G\|^2,\ [G,T]&\to 3/2,\qquad [G_i^+,G_i^-]\to 1,\\
 \|B_e\|^2,\ [B_e,T],\ [B_e,G_i^{s_i(e)}]&\to\beta,\qquad [B_e,N]\to-\beta .
\end{aligned} \tag{2}
$$

We prove $\beta\le4/5$. The entropy of a quarter split is $\beta=2-(3/4)\log_2 3>4/5$, since $3^5<2^8$.

The first limit of (1) follows from the usual frame and conditional midpoint requirements

$$
 d(F_i\boxplus F_j,T)\to0,\qquad d(K_i,F_i\boxplus T)\to0.
$$

For $T_{ij}=F_i\boxplus F_j$, the pair $F_i,F_j$ admits a common splitting which also computes $T_{ij}$. Consequently $(F_i\boxplus T_{ij})\boxplus(F_j\boxplus T_{ij})=3T_{ij}$. The sum is 1-Lipschitz in each input. Indeed apply the squared midpoint inequality twice to midpoints sharing one endpoint, obtaining $d(m(P,Q),m(P,R))^2\le d(Q,R)^2/4$, then scale by two. Thus the error for this pair in (1) is bounded by the two conditional errors plus five times the frame error. One cannot simply distribute the pairing with an arbitrary test flag over $F_i\boxplus T$.

The relation $[G_i^+,G_i^-]\to1$ follows as well if the partial midpoint law holds with the prescribed chain norms, since $\|F_i\boxplus T\|^2\to5$. The conditional midpoint law uses the three-bit grid through $F_i$ with a spectator coordinate. The exclusion concerns models satisfying that law. It is not an assertion that the law follows just from four isolated outcomes. The remaining entries of (2) are companion chain tests. No matrix independence assumption beyond the stated tests is needed.

## A potential with a controlled slope

Work at a single finite stage of dimension $n$. For a real flag $P$ and invertible $g$ write $X_P(g)$ for the symmetric operator with the given scores on the orthogonal successive parts of the transformed cuts. Use the normalized trace inner product $\mathrm{tr}(AB)/n$ on symmetric operators and its induced norm. The projection inequality in the volume method gives

$$
 \|X_P(g)\|=\|P\|,\qquad \langle X_P(g),X_Q(g)\rangle\ge[P,Q],
 \qquad \|X_P(g)-X_Q(g)\|\le d(P,Q).
$$

The potential $\Phi_P(g)$ is the sum of the lowest score times $\log|\det g|$ and each positive score jump times the log volume expansion on the corresponding upper cut, all divided by $n$. Its derivative along $g\mapsto \exp(tA)g$ for symmetric $A$ is $\langle A,X_P(g)\rangle$. It vanishes at the identity and is invariant under left orthogonal multiplication. Write $g=k\exp H$ with $k$ orthogonal and $H$ symmetric. Integrating on this path gives

$$
 |\Phi_P(g)-\Phi_Q(g)|\le d(P,Q)\,\|H\|. \tag{3}
$$

For any two fixed flags there is a finite constant independent of $g$ with

$$
 \Phi_P(g)+\Phi_Q(g)\ \ge\ \Phi_{P\boxplus Q}(g)-C_{P,Q}. \tag{4}
$$

To see this, choose a fixed common splitting basis $u_1,\ldots,u_n$ for $P,Q$. Write $v_g(I)$ for the log volume of the columns $gu_j$ with $j\in I$, taking $v_g(\varnothing)=0$. This is submodular since appending a column contributes the logarithm of its distance to the earlier span. That distance decreases as the span grows.

For real weights $p$, order the indices by decreasing weight and sum the weights times the increments of $v_g$ on this order. Write the resulting number as $L_g(p)$. It is the maximum over all orders. Indeed any order's increments sum to at most $v_g(I)$ on every subset $I$, since deleting outside columns can only increase the corresponding increments. Equality holds on the prefixes of that order. Summation by parts on the sorted order of $p$ now gives the maximum, as the full-set increment sum is the same even when the lowest weight is negative. Thus $L_g(p+q)\le L_g(p)+L_g(q)$. Since $n\Phi_P(g)=L_g(p)-L_{\mathrm{id}}(p)$ in this basis and the sum flag uses $p+q$, this proves (4). It does not assume additivity of slope operators.

## Balancing without a common total grading

Set

$$
 \Psi=\sum_{i,\pm}\Phi_{G_i^\pm}+\tfrac92\Phi_N,\qquad
 \delta=\tfrac12\sum_{i<j} d(K_i\boxplus K_j,3T)+\tfrac92\|T\boxplus N\|.
$$

Applying (4) first to each pair $G_i^\pm$ and then to the three pairs of $K_i$ gives

$$
 \sum_{i,\pm}\Phi_{G_i^\pm}\ \ge\ \tfrac12\sum_{i<j}\Phi_{K_i\boxplus K_j}-C.
$$

Apply (3) to replace each sum by $3T$. This gives $\tfrac92\Phi_T$ up to the indicated error and a constant. Apply (4) to $T,N$, then (3) to their sum and the zero flag. Altogether

$$
 \Psi(g)\ge -C'-\delta\|H\|.
$$

The constants may depend on the individual finite stage. They do not enter the next bound.

For $\eta>0$, minimize $\Psi(g)+(\delta+\eta)\sqrt{1+\|H\|^2}$. Its sublevel sets have bounded log singular values, hence are compact in the invertible group. Along $\exp(tA)g$ the derivative of the regularizer without its coefficient has absolute value at most $\|A\|$. Indeed write $D=gg^{\mathsf T}$ and $J=\tfrac12\log D$, so $\|H\|^2=\mathrm{tr}(J^2)/n$. The derivative of the latter is $2\langle J,A\rangle$. To verify this, differentiate the trace of $(\log D)^2$ using cyclicity and $D'=AD+DA$. The scalar derivative rule inside a trace follows by expanding the logarithm in a power series around a positive multiple of the identity chosen so the series and its derivative converge in operator norm in a neighborhood of $D$.

At a minimizing metric, take $A$ to be the sum of the slope operators with the same coefficients as in $\Psi$. Stationarity yields

$$
 \left\|\sum_{i,\pm}X_{G_i^\pm}(g)+\tfrac92 X_N(g)\right\|\le\delta+\eta.
$$

As the stage varies choose $\eta\to0$. By (2) all entries of the finite list of operator Gram matrices are bounded. Pass to a convergent subsequence and represent the limiting positive semidefinite Gram matrix by vectors $x_P$ in one real inner product space. With (1) we have

$$
 \sum_{i,\pm}x_{G_i^\pm}=-\tfrac92 x_N.
$$

Dotting with $x_T$ bounds the left side below by $6(3/2)=9$ and the right side above by 9. Equality forces $x_N=-x_T$ and $\langle x_G,x_T\rangle=3/2$ for every partial flag. Also $\langle x_{B_e},x_T\rangle=\beta$ by the two lower bounds using $T,N$ in (2).

## Four sign choices

Set $Y_i^\pm=x_{G_i^\pm}-\tfrac34x_T$ and $Z_e=x_{B_e}-\tfrac{\beta}{2}x_T$. The preceding identities and (2) give

$$
\begin{aligned}
 \sum_{i,\pm}Y_i^\pm&=0, &
 \|Y_i^\pm\|^2&=3/8, &
 \langle Y_i^+,Y_i^-\rangle&\ge-1/8,\\
 \|Z_e\|^2&=\beta-\beta^2/2, &
 \langle Z_e,Y_i^{s_i(e)}\rangle&\ge\beta/4 .
\end{aligned}
$$

Put $M_i=(Y_i^++Y_i^-)/2$ and $A_i=(Y_i^+-Y_i^-)/2$. Then $\sum_i M_i=0$, $\|M_i\|^2\ge1/8$, and $\|A_i\|^2\le1/4$. Pairwise independence of the three signs gives

$$
 \mathbb E_e\left\|\sum_iY_i^{s_i(e)}\right\|^2
 =\mathbb E_e\left\|\sum_i s_i(e) A_i\right\|^2
 =\sum_i\|A_i\|^2\le3/4.
$$

On the other hand the dot product of each tested sum with $Z_e$ is at least $3\beta/4$. Cauchy–Schwarz followed by averaging yields

$$
 (3\beta/4)^2\le (\beta-\beta^2/2)\,3/4.
$$

This is exactly $\beta\le4/5$.

The comparison uses genuine Euclidean volumes and ordinary finite dimension. It applies with no bound on the number of thresholds. Relative ranks in an abstract rational linear structure need not admit this comparison, nor do normalized composition lengths over finite rings automatically supply it. The argument leaves those routes open.
