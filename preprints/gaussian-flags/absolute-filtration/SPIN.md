# A closed formula for the limiting rank of many lines

**Theorem.** Let K be a field of characteristic zero and let k be a positive integer. Start with k distinct lines in K². Give each line grade +1 and its quotient grade −1. On the nth tensor power, add the n grades of the corresponding flag and divide by √n. Add the same independent real standard normal B to every resulting grade. For each of the k filtrations take its level-zero subspace. Let Rₖ(n) be the expected dimension of the sum of these k spaces, divided by 2ⁿ. Then

$$
\lim_{n\to\infty} R_k(n)
 = \frac12 + \frac{k}{8} - \frac{k-2}{2\pi}\arctan\left(1-\frac2k\right).
$$

The first two limits are 1/2 and 3/4. The third is

$$
\frac78-\frac{\arctan(1/3)}{2\pi}=0.8237918088\ldots
$$

It differs from both 3/4 and 19/24 in the [direct folded-normal construction](DOUBLING.md). In both constructions the limiting pairs of distinct grades are independent Gaussians of variance two. In this model any pair of lines forms a basis, so the two normalized tensor grades before adding B are opposite normalized sums of fair signs. The ordinary central limit theorem gives the asserted pair law.

This calculation describes a single rank statistic in a particular model. It gives no full matrix comparison, no construction in all characteristics and no historical priority claim. It is a written proof.

## A simultaneous decomposition

Write V = K². Decompose the tensor power as a direct sum of copies of

$$
\operatorname{Sym}^d V\otimes(\det V)^{\otimes (n-d)/2}
$$

with d between 0 and n, congruent to n modulo two. For completeness, multiplication from Symᵈ V ⊗ V onto Symᵈ⁺¹ V splits by averaging the d+1 choices of the factor to remove from a monomial. The kernel is Symᵈ⁻¹ V ⊗ det V when d is positive. Its inclusion takes $P\otimes(x\wedge y)$ to $Px\otimes y-Py\otimes x$. This map is injective, and dimensions agree. Iterating gives the decomposition. Each map is equivariant under invertible linear substitutions, so it respects the grade decomposition for every basis separately. In particular one fixed direct sum works for all k flags.

In each summand the determinant twist contributes zero grade. Before scaling, the grades read

    d, d−2, …, −d.

If m of these grades pass the level-zero test after scaling and adding B, the resulting subspace is the space of degree-d forms divisible by the (d+1−m)th power of a generator of the chosen line. For m=0 take the zero space.

**Its sum over k lines has dimension min(km,d+1).** In the dual Symᵈ(V*) the annihilator imposes divisibility by the mth power of the linear form vanishing on that line. Indeed in a basis beginning on the line the allowed primal monomials have second exponent less than m, and the monomial pairing is diagonal with nonzero entries. Distinct lines give pairwise coprime factors. Their product has degree km, so the common annihilator has dimension max(d+1−km,0).

## The radial law

Choose a summand with probability proportional to its dimension, counting separate copies separately. Write Dₙ for its d. In this summand choose a uniformly random unscaled grade Jₙ. Unconditionally Jₙ has the law of a sum of n independent fair signs by counting in an ordinary tensor basis. Conditionally its second moment is d(d+2)/3. Thus E[Dₙ(Dₙ+2)]=3n, giving tightness of Dₙ/√n.

Let U be independent and uniform on [−1,1]. Using consecutive equal-length intervals for the d+1 possible grades couples Jₙ to DₙU with discrepancy at most two. Consequently any subsequential limit R of Dₙ/√n is nonnegative and RU is standard normal. In particular R has no mass at zero. For x>0 with standard normal density φ and distribution Φ,

$$
 2(1-\Phi(x))=\mathbb E(1-x/R)_+.
$$

Taking right derivatives gives $\mathbb E[\mathbf{1}_{R>x}/R]=2\phi(x)$. Substitute this into the preceding equation to obtain $\Pr(R>x)=2(1-\Phi(x))+2x\phi(x)$. Hence R has density $2r^2\phi(r)$ on r>0, the distribution of the Euclidean norm of three independent standard normals. Since every possible limit has this law the full sequence converges.

## Evaluating the integral

In the selected summand m/(d+1) differs from the proportion of [−1,1] above −B√n/d by at most 2/(d+1) for d>0. Since Dₙ tends to infinity in probability, this proportion converges in law to (1+B/R)/2 clipped to [0,1]. B and R are independent. The dimension formula and bounded convergence of expectations for bounded continuous test functions give the required rank limit as the expectation of this clipped proportion multiplied by k and capped at one.

The density of T=B/R is $2/(\pi(1+t^2)^2)$, by integrating $r\phi(rt)\,2r^2\phi(r)$ over r>0. Write $a=1-2/k$. By symmetry of T the limit equals

$$
 1 - \int_1^\infty f(t)\,dt
   - \frac{k}{2}\int_a^1 (t-a)f(t)\,dt,
 \qquad f(t)=\frac{2}{\pi(1+t^2)^2}.
$$

Using the primitives $(\arctan t+t/(1+t^2))/\pi$ for f and $-1/(\pi(1+t^2))$ for tf gives the displayed formula.

For this statistic alone the limit is unchanged if each of the n slots is replaced by q equal-weight copies, since the replicated model is the same construction at qn and the sum of q independent standard normals scaled by 1/√q is again standard normal.
