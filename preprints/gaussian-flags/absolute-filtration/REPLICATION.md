# Replication for finite flags via logarithmic weights

**Result.** A single sequence of weights makes every fixed finite block replication preserve normalized column ranks in the limit. The input can be a different flag in each column, without any common splitting of those flags. This proves the numerical content of (O7) in the finite tensor model below, for the block identifications that it implements. It also gives a sharp leading constant for the cost of matching weights. It supplies neither the other axioms nor a construction of an unrestricted arithmetic object.

This is a written argument. No Lean verification or historical priority is claimed.

## Relation to the source

The target is the column-rank identity of [Ulam, Definition 4.1, (O7)](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=11). The public Lean sources already treat power invariance. They use divisors of the i-th power of i factorial and weights that match exactly away from a small exceptional set. See [weight construction](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/13-abc-number-fields/src/P/Framework/GaussianModels/CentralLimitModels/MemInjInjectiveUnpairData.lean#L49-L170) and [matrix comparison](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/13-abc-number-fields/src/P/Framework/GaussianModels/CentralLimitModels/ExistsUltrafilterFilter.lean#L86-L126). Their argument passes through column functionals. Here we compare subspaces directly in a particular tensor model. The harmonic sequence below is the familiar [van Dam–Hayden embezzling amplitude](https://arxiv.org/abs/quant-ph/0201041), used here for a rank comparison.

## 1. The finite model

Fix a field \(K\), finitely many nonzero finite-dimensional spaces \(E_j\), and columns \(v_i\in K^\rho\). Give each pair \(i,j\) a finite real weighted flag on \(E_j\). Split that flag, assigning to each basis element its jump value. Center the jump values by subtracting their mean. Write \(Z_{ij}\) for the centered value on a uniform basis element and \(\sigma_{ij}^2\) for its variance.

For a nonnegative finite sequence \(w\) with \(\sum_k w_k^2=1\), take one copy of each \(E_j\) for each slot \(k\) and tensor them all. For column \(i\) retain basis tensors whose weighted sum of centered jumps is at least \(a_i\). Write \(U_i\) for their span. This does not depend on the splitting. Indeed, the span is the sum of tensor products of flag steps whose weighted thresholds add up to at least \(a_i\). Denote the entire tensor product by \(E\). Our statistic is

\[
 R=\frac{\dim_K\bigl(\sum_i v_i\otimes U_i\bigr)}{\dim_K E}.
\]

Replicate block \(j\) exactly \(q_j\) times with the standard \(1/\sqrt{q_j}\) normalization, where each \(q_j\) is a fixed positive integer. Reordering tensor factors identifies the new weights for that block with

\[
 (D_qw)_k=q^{-1/2} w_{\lceil k/q\rceil},\qquad k\ge1.
\]

Use zero extension throughout. Zero-weight slots are harmless since every column is tensored with the same full factor. Pad each block to compare both statistics inside one ambient space. If the copies were relabeled, the identification must transport every column flag in the block simultaneously. In particular the following argument requires a genuine tensor factorization on the given disjoint supports.

## 2. Matching weights suffices

Suppose \(\|w^{(N)}\|_\infty\to0\) and \(\|D_q w^{(N)}-w^{(N)}\|_2\to0\) for each fixed \(q\). Then the difference of the two statistics tends to zero, uniformly in the thresholds and the column vectors for a fixed finite family of input flags.

For a single column take the same splitting for both sides and couple the scores \(Y,Y'\) using the same independent basis choices. Then

\[
 \sigma_i^2=\operatorname{Var}Y=\operatorname{Var}Y'=\sum_j\sigma_{ij}^2,\qquad
 \mathbb E(Y-Y')^2=\sum_j\sigma_{ij}^2\|D_{q_j}w-w\|_2^2.
\]

The fraction of disagreeing basis tensors equals
\((\dim U_i+\dim U'_i-2\dim(U_i\cap U'_i))/\dim E\).
It is bounded by

\[
 \Pr\{|Y-a_i|\le\epsilon\}
 +\epsilon^{-2}\sum_j\sigma_{ij}^2\|D_{q_j}w-w\|_2^2.
\]

If \(\sigma_i=0\) the decisions agree identically, even at zero. Otherwise the triangular-array central limit theorem applies since all unweighted variables are centered, uniformly bounded for this fixed family, and the largest weight vanishes. The limit is a continuous normal distribution of variance \(\sigma_i^2\), so convergence of the cumulative distribution functions is uniform. First let \(N\) grow, then let \(\epsilon\) decrease to zero.

The same conclusion now holds for \(R\). Both column sums contain \(\sum_i v_i\otimes(U_i\cap U'_i)\). The excess dimension on either side is at most the sum of the corresponding individual excesses by taking quotients. This only requires splitting one column at a time. Any common ultralimit of the normalized ranks therefore satisfies the exact identity. No averaging of final ranks is needed.

## 3. A simple choice

Let \(H_N=\sum_{k=1}^N 1/k\) and \(w_k=(H_N k)^{-1/2}\) on \(1\le k\le N\), zero elsewhere. On the first \(N\) slots, \(D_q w\le w\) pointwise. Thus
\[
 \langle D_q w,w\rangle\ge \sum_{k\le N}(D_qw)_k^2
 \ge H_{\lfloor N/q\rfloor}/H_N.
\]
Both vectors have norm one. This proves the required convergence, and the maximum weight tends to zero. By contrast the uniform vector on \(N\) slots has overlap exactly \(1/\sqrt q\) with its normalized replication regardless of divisibility of \(N\). Divisibility alone does not give this coupling.

## 4. Sharp leading constant for the weight match

For every fixed integer \(q>1\),
\[
 \lim_{N\to\infty}(\log N)
 \inf_{\substack{w\ge0,\ \|w\|_2=1\\ \operatorname{supp}w\subseteq[1,N]}}
 \|D_q w-w\|_2=\pi\log q.
\]
One sequence attains these asymptotics simultaneously for all fixed \(q\). The optimality here concerns weight error in the displayed matching problem. It does not imply a lower bound for errors of arbitrary column ranks.

Identify \(w\) with the step function \(f(t)=w_{\lceil t\rceil}\) on the positive half-line. In log coordinates \(h(u)=e^{u/2}f(e^u)\) is an isometric image in \(L^2(\mathbb R)\). Replication becomes translation by \(b=\log q\).

**Lower bound.** Put \(L=\log N\). The logarithmic function vanishes above \(L\). Cutting off \(u<-\sqrt L\) removes a function of norm at most \(e^{-\sqrt L/2}\), since \(f\) is constant of magnitude at most one on \((0,1]\). For a function supported on an interval of length \(L+\sqrt L\), integrate separately on the translates of the lattice \(b\mathbb Z\). Each resulting sequence is supported on at most \(m=\lfloor(L+\sqrt L)/b\rfloor+1\) consecutive indices. For such a sequence \(z\),
\[
 \sum_i z_i z_{i+1}\le\cos\left(\frac{\pi}{m+1}\right)\sum_i z_i^2.
\]
This is the top eigenvalue of the symmetric tridiagonal matrix with off-diagonal \(1/2\) and zero diagonal, found by substituting the \(m\) sine eigenvectors. Consequently the translation error of the truncated function is at least \(2\sin(\pi/(2(m+1)))\) times its norm. Restoring the removed tail costs at most twice the tail norm in the error. Multiplying by \(L\) gives the lower bound \(\pi b\).

**Construction.** Start with
\[
 h_L(u)=\sqrt{2/L}\sin(\pi u/L)\mathbf1_{[0,L]}(u),\qquad
 f_L(t)=t^{-1/2}h_L(\log t).
\]
The norm is one. Its translation error is at most \(b\|h_L'\|_2=\pi b/L\), by integrating the derivative. Let \(P\) average over each unit interval of the positive half-line. On \(1<t<N\),
\[
 |f'_L(t)|\le \sqrt{2}\,\pi L^{-3/2}\,t^{-3/2}(1+\tfrac12\log t).
\]
There are no jumps at \(1,N\). The unit-interval inequality \(\|Pf_L-f_L\|_2\le\|f'_L\|_2\), obtained by integrating squared differences and using Cauchy–Schwarz, bounds the projection error by \(O(L^{-3/2})\). Normalizing the projected function changes it by at most that much again. Use its nonnegative step values for \(w\), ignoring any zero slot if needed. The resulting error is at most \(\pi b/L+O(L^{-3/2})\), proving the claim. The estimate
\[
 w_k\le C L^{-3/2}\frac{1+\log k}{\sqrt{k}}
\]
follows by integration on each interval and \(\sin x\le x\) for nonnegative \(x\). In particular \(\sum_k |w_k|^3=O(L^{-9/2})\), since \(\sum_k k^{-3/2}(1+\log k)^3\) converges.

## 5. A quantitative bound for column ranks

For column \(i\) of nonzero variance put
\[
 b_i=\left(\frac{\sum_j\sigma_{ij}^2(\log q_j)^2}{\sum_j\sigma_{ij}^2}\right)^{1/2}.
\]
Take \(b_i=0\) for zero variance. For the sine construction,
\[
 |R_{\mathrm{rep}}-R|\le\frac{\sum_i b_i}{\log N}+o\bigl(1/\log N\bigr).
\]
If \(b_i=0\), the column decisions agree exactly. Otherwise write \(\rho_i\) for the correlation of the two scores at size \(N\). By Section 4,
\[
 2(1-\rho_i)=\pi^2 b_i^2/L^2+o(L^{-2}).
\]
Whiten \((Y,Y')\) by the inverse square root of its covariance matrix. The operator norm of this transformation is \(O(L)\), because the smaller eigenvalue is \(\sigma_i^2(1-\rho_i)\). The sum of absolute third moments of the independent two-dimensional summands before whitening is \(O(L^{-9/2})\), using the bound of Section 4 and \(\sum_k |(D_qw)_k|^3=q^{-1/2}\sum_k |w_k|^3\). After whitening it is \(O(L^{-3/2})\). All constants here may depend on the fixed finite flags and replication counts.

By [Raič, Theorem 1.1](https://arxiv.org/pdf/1802.06475#page=2), probabilities of convex Borel sets for the whitened sum and a standard Gaussian differ by \(O(L^{-3/2})\). The disagreement event is a disjoint union of two intersections of half-spaces, so the same estimate applies. For a Gaussian pair with equal variances, the difference and sum are independent. Conditional on the difference, disagreement asks that the sum lie in an interval centered at \(2a_i\) and of radius the absolute difference. The largest probability occurs at \(a_i=0\). There it equals \(\arccos(\rho_i)/\pi\), by rotational symmetry in the plane. Hence the disagreement fraction is at most \(b_i/L+o(L^{-1})\), and equality holds to leading order at threshold zero for each individual disagreement fraction. Summing as in Section 2 proves the rank bound.

The argument also works for fixed nonuniform threshold sequences varying with \(N\). It asserts no uniformity over unbounded numbers of columns, changing flag distributions, or growing replication counts.
