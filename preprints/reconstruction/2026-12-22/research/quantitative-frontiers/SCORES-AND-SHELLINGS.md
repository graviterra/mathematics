# How many probes does a low-dimensional geometry require?

**Graviterra** · Quantitative reconstruction

Two representations give the same abstract class on finite labels. Their dimensions can be very different. Here a probe is a primitive real score coordinate. All nonnegative integer combinations of the probes are available, with a maximum over alternatives.

**Theorem.** For every fixed $d\ge3$ and all sufficiently large $n$, there are separated convex shellings in $\mathbb R^d$ on $n$ labels for which **both** of the following hold.

* Every shelling in the same dimension, even after moving all labels, needs $\Omega_d(n^{d-1})$ auxiliary points.
* Every additive maximum-score representation, with unrestricted real coefficients and arbitrarily long words, needs
$$
             \boxed{\ \Omega_d(n^{d-2}/\log n)\ \text{primitive probes}.\ }
$$
The second bound holds even if it suffices to reproduce all but a fixed fraction $\delta<1/2$ of a prescribed list of $\Theta_d(n^{d-1})$ closure entries. Its implicit constant may then depend on $\delta$. Each of those entries has just $d$ premises. The assertion is existential. The proof does not give a method to locate the hardest member of the family efficiently.

## 1. Translating a score table to a shelling

Write $u_x\in\mathbb R^p$ for the scores of label $x$. For nonempty $A$ a root is invisible against $A$ on every word exactly when
$$
 u_x\in\operatorname{conv}\{u_y:y\in A\}-\mathbb R^p_{\ge0}.          \tag{1}
$$
A dominating mixture implies every word inequality. In the other direction strict separation from this closed downward convex set gives a nonnegative direction, and a sufficiently close nonnegative rational direction gives an integer word after scaling.

Use homogeneous columns $(u_x,1)$ for labels and $(-e_j,0)$ for auxiliaries. Equation (1) is exactly cone membership. Divide each column by the strictly positive value of $L(v,t)=Ct-\sum_j v_j$, taking $C$ larger than every label coordinate sum. In the affine space $L=1$ this is a generalized convex shelling in dimension $p$ with $p$ auxiliary points, and the last coordinate separates the two hulls.

Conversely every finite convex geometry has some real score representation. To see this, use all maximal chains of closed sets. In a finite convex geometry each cover adds just one point. Indeed if $U\subsetneq V$ is a cover, two distinct points of $V\setminus U$ would each generate the other over $U$, violating anti-exchange. Each chain thus orders the labels. Use one score coordinate per chain, assigning the value $(n+1)^j$ at position $j$. If $x$ lies outside the closure of $A$, extend that closed set to a maximal chain. This coordinate separates $x$ from $A$. If $x\in C(A)\setminus A$, some member of $A$ is later than $x$ in every chain, so the **same uniform mixture** of $A$ dominates $x$ on all coordinates. Membership of the input labels and the empty-input case are automatic.

## 2. Counting only short premises

Apply the affine construction in [Moving the labels](MOVING-LABELS.md) with $k=d-1$, a side length $m=\Theta_d(n)$ that leaves room for the calibration labels, and $b=m^k$ possible centres. Use the same label names and pad to $n$ for every choice of centres. Choose any subset of $\lfloor b/2\rfloor$ centres. Its full geometry costs exactly this many auxiliaries even with movable labels. On the $b$ single entries (4) at the centres the answer is the indicator vector of that subset. Each entry uses $E_0$ and $k$ axis labels as premises.

How many different lists of answers can $p$ unrestricted probes produce? There are $np$ real variables. For one entry with root $x$ and $d$ premises $y_i$, the test in (1) is feasibility in $d$ unknowns of
$$
 \lambda_i\ge0,\qquad \sum_i\lambda_i=1,\qquad
 \sum_i\lambda_i (u_{y_i,j}-u_{x,j})\ge0\quad(1\le j\le p).
$$
A nonempty feasible polytope has a vertex, determined by the sum equation and $d-1$ independent active inequalities. For every choice take the determinant and the signs of all inequalities evaluated by Cramer's rule after clearing the denominator, retaining its sign separately. This gives $O_d((p+d)^d)$ polynomials of degree at most $d$ for the entry. Zero signs are included, so ties and degeneracies are allowed.

If $p>n^{d-2}$ the desired lower bound is immediate. Otherwise, over the $b$ tests there are polynomially many polynomials in $n$ for fixed $d$. Include the coordinate polynomials too if necessary to reach $np$ polynomials. By [Alon and Scheinerman, Theorem 2](https://www.tau.ac.il/~nogaa/PDFS/warren4.pdf#page=3), the number of answer lists is at most
$$
                            2^{O_d(np\log n)} .
$$
Padding with zero probes covers smaller probe counts as well.

Each list is within $\delta b$ errors of at most $2^{H_2(\delta)b}$ binary strings, by the binomial bound with binary entropy in bits. But the fixed-weight layer contains at least $2^b/(b+1)$ strings. Since $H_2(\delta)<1$, covering this layer requires $np\log n=\Omega_{d,\delta}(b)$. This proves the theorem. ∎

A three-dimensional shelling can therefore require at least order $n/\log n$ primitive probes, even with no limit on copies. In dimension four the bound is already of order $n^2/\log n$. This is a different quantity from the number of words measured once the probes have been chosen.

This is a written deduction from the movable-label construction and the classical sign bound. For comparison, [Chalopin, Chepoi and Knauer, Corollary 34](https://arxiv.org/pdf/2405.12660#page=16) construct shellings using the number of critical rooted circuits. That construction allows the ambient dimension to vary. The theorem here starts with fixed ambient dimension and asks what an additive score representation of the resulting closure must cost.
