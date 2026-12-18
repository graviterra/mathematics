# When the singlet returns in a six-spin magnet

**Research preprint · 18 December 2026 · TetraStereo · Awaiting peer review**

[**Read the 15-page paper**](manuscript.pdf) · [Explore the diagram](https://www.graviterra.org/v6-reentry) · [Download the study](https://raw.githubusercontent.com/graviterra/mathematics/main/preprints/v6-reentry/2026-12-18/reproduction.zip) · [LaTeX source](manuscript.tex)

[Reentry precedents](reentry-precedent.md) · [Multiplicity precedents](multiplicity-precedent.md) · [Adversarial audit](adversarial-audit.md)

[Zero-field map](zero-field.svg) · [Field sweeps](phase-map.svg) · [Lean theorem](TetraStereo/Combinatorics/UniversalMolResonancePhaseWindow.lean) · [Independent calculation](validation/check_v6_ground_phases.py)

Two antiferromagnetic triangles can lose and then recover a singlet ground state as the exchange between them increases. Hold $J_1>0$, $J_2\ge 0$ and the field at zero. The sequence of exclusive ground spins $0\to1\to0$ occurs at three increasing positive values of $J_3$ **if and only if**

$$
\boxed{\frac12<\frac{J_2}{J_1}<\frac{5\sqrt{85}-23}{38}=0.6078347970\ldots}
$$

Throughout this open window there are exactly two crossings for $0<J_3<J_1$. Both spin sectors occur at each crossing. The two boundaries arise from **different singlets**.

![At zero field the triplet region rises from the limiting ratio 0.5 to a maximum at 0.607835 and falls to zero. The horizontal line at 0.55 crosses the boundary twice.](zero-field.svg)

For example, fix $J_2/J_1=11/20$. With $w=J_3/J_1$, the following bounds are strict and verified in [Lean](TetraStereo/Combinatorics/UniversalMolResonancePhaseIllustration.lean).

| Change | Equation on the selected branch | Interval for $w$ |
|---|---|---|
| Singlet to triplet | $100w^2-460w+63=0$ | $(0.141296685507,\ 0.141296685508)$ |
| Triplet to singlet | $80000w^4+8000w^3-961000w^2+57510w+86751=0$ | $(0.334083663540,\ 0.334083663541)$ |

The polynomial equations follow by substitution in the two boundary formulas below. The formal isolation uses determinant signs at four rational points. It identifies the physical crossings even when the equations have other real roots.

Torrico and Plascak studied this Hamiltonian by exact diagonalization. Their [Figure 4](https://arxiv.org/pdf/2011.12266v1#page=7) takes $J_2/J_1$ equal to $0.5,0.8,1,1.5$. The first lies on the excluded endpoint and the others are above the window. Those four sections alone cannot reveal the return. This observation concerns the sampled parameter values. We make no historical priority claim.

## Model and scope

We use the isotropic model of [Torrico and Plascak, Eq. (1)](https://arxiv.org/pdf/2011.12266v1#page=2), with $x=J_1$, $y=J_2$, $z=J_3$, $S_i=\sigma_i/2$ and $B$ in energy units.

$$
H=\sum_{i<j}J_{ij}\,\mathbf S_i\cdot\mathbf S_j-B\sum_i S_i^z .
$$

In site order $1A,2A,3A,1B,2B,3B$ numbered from 0, the edges are

| Exchange | Edges counted once |
|---|---|
| $x$ | 01, 02, 34, 35 |
| $y$ | 12, 45 |
| $z$ | 04, 05, 13, 15, 23, 24 |

Positive exchange favors an antiparallel pair. All results concern zero-temperature level crossings in this finite model. They give no experimental assignment to a particular molecule and do not include anisotropy, other interactions or temperature-dependent thermodynamics. A winning spin means that the ground space contains a state with that total spin. Different magnetic projections and independent copies of the same spin can coexist.

## Why one sign decides zero field

Write $e_S$ for the least zero-field energy at spin $S$. Assume $x,y\ge0$ and $z>0$. Only $S=0,1$ can win at zero field. One scalar singlet has energy $A=-x-y/2-3z/2$. Measure other levels by $s=A-E$, so a larger $s$ means lower energy. On $s\ge0$ the only candidates are this scalar at $s=0$, roots of a singlet cubic $P$, and roots of a triplet quartic $Q$. The key simplification is their shared quadratic $R$.

$$
\begin{aligned}
d&=z(x-z), & a&=2(x-z)+y, & b&=(x+2y+3z)/2,\\
\ell&=(4y-x-5z)/2, & r&=4z^2-(x-y)^2-yz,\\
R(s)&=s^2+4zs+r,\\
P(s)&=(s+a)R(s)+2d(\ell-s),\\
Q(s)&=(s+b)P(s)-dR(s).
\end{aligned}
$$

Evaluate the following piecewise polynomial test.

$$
T=
\begin{cases}
1 & x<z,\\
\max(0,yr) & x=z,\\
Q(\max(0,\ell)) & x>z .
\end{cases}
$$

**The sign of $T$ equals the sign of $e_1-e_0$.** Positive selects the singlet, negative selects the triplet and zero retains both. This works directly with rational arithmetic for rational couplings. The [zero-field theorem](TetraStereo/Combinatorics/UniversalMolResonancePhaseZero.lean) includes the exceptional plane $x=z$, where coincident factors would otherwise lose ties.

For $x>z$, set $t=\max(0,\ell)$ and $c(s)=s+a-d/(s+b)$. For $s\ge0$, $c(s)>x-z>0$ and $c$ is increasing. Recurrence gives

$$
\frac{Q(s)}{s+b}=c(s)R(s)+2d(\ell-s).
$$

Once $s\ge t$ and $Q(s)\ge0$, we have $R(s)\ge0$. For $u>s$, the increase in $R$ is at least $4z(u-s)$. Since $4zc(s)>2d$, both $Q(u)$ and $P(u)$ are strictly positive. At a quartic root,

$$
[(s+b)(s+a)-d]P(s)=2d^2(s-\ell).
$$

Thus a negative test forces a quartic root beyond $t$ with no singlet at or below its energy. A zero test gives the common lowest energy $A-t$. For a positive test any competing quartic root must be below $t$ in the reversed coordinate, where $P$ is negative and therefore has a root at still lower energy. [The comparison proof](TetraStereo/Combinatorics/UniversalMolResonancePhaseRight.lean) clears denominators. [The other side](TetraStereo/Combinatorics/UniversalMolResonancePhaseLeft.lean) treats $d\le0$ separately.

### The two boundaries and their meeting point

For each fixed $0<z<x$, [exactly one threshold](TetraStereo/Combinatorics/UniversalMolResonancePhaseThreshold.lean) in $0<y<x$ separates spin 1 below it from spin 0 above it. At a tie, $s=t$.

- If $\ell>0$, the triplet meets the **cubic singlet**. Now $P(\ell)=Q(\ell)=0$ requires $R(\ell)=0$. Equivalently $D=3x^2-2xz-12y^2+12yz-z^2=0$. The selected conic branch is $y=(3z+\sqrt{(3x-z)^2+5z^2})/6$.
- If $\ell<0$, it meets the **scalar singlet** at $A$. The condition is $Q(0)=0$.
- If $\ell=0$, both singlets meet the same triplet. Substituting $y=(x+5z)/4$ in $4D$ gives $9x^2-26xz-19z^2$. Its positive root gives the peak.

$$
\left(\frac{z_*}{x},\frac{y_*}{x}\right)
=\left(\frac{2\sqrt{85}-13}{19},\frac{5\sqrt{85}-23}{38}\right)
\approx(0.286268,\;0.607835).
$$

The [threshold rises and then falls strictly](TetraStereo/Combinatorics/UniversalMolResonancePhaseCusp.lean). The proof uses a chord inequality on the scalar branch and a signed divided difference in $z$. For any $x>0,y\ge0$, some positive $z$ gives spin 1 alone precisely when $y<y_*$. The [return theorem](TetraStereo/Combinatorics/UniversalMolResonancePhaseReentry.lean) locates the two transitions on opposite sides of the peak. The [converse](TetraStereo/Combinatorics/UniversalMolResonancePhaseWindow.lean) excludes any other ratio, even if the three sampling points may use arbitrary positive $z$. When $z=0$ the two triangles decouple, and spins 0 and 1 tie at zero field for nonnegative exchanges.

### Counting the states at the peak

On this boundary with $0<z<x$ and $y\ge0$, the [real ground eigenspace](TetraStereo/Combinatorics/UniversalMolResonancePhaseMultiplicity.lean) has **dimension four everywhere except the peak, where it has dimension five**. The usual boundary contains one singlet and a triplet with three magnetic projections. At the peak two independent singlets coexist with that triplet. Counting spin labels alone would miss the extra state.

The dimension proof identifies all occupied exchange blocks at the common energy $A-\max(0,\ell)$. In each occupied magnetic copy a single coordinate determines the whole eigenvector. Conversely, every assignment of these coordinates extends to a ground vector. This bijection is on the full real eigenspace and includes superpositions.

The [symmetry calculation](TetraStereo/Combinatorics/UniversalMolResonancePhaseParity.lean) separates the two singlets. Under simultaneous reversal of the two bases and exchange of the triangles, respectively, the cubic singlet has signs $(+,-)$ and the scalar has $(-,+)$. A perturbation preserving either permutation has zero matrix element between them.

Outside the open strip, [two more five-state ratios](TetraStereo/Combinatorics/UniversalMolResonancePhaseSeam.lean) occur at $z=x>0$, for $y/x=0$ and $(1+\sqrt{13})/2$. Together with the peak these exhaust five-dimensional zero-field ground spaces with both spin 0 and spin 1 present for $x>0$, $y\ge0$, $z>0$.

### A crossing that magnetization misses

For $0<y<x$ the [singlet switch above $x$](TetraStereo/Combinatorics/UniversalMolResonancePhaseReturn.lean) occurs at the unique $c\in(x,2x+y)$ solving

$
-3c^3+(4x+2y)c^2+(x-y)^2(c-2x-y)=0.
$

On a return cut the winning branches are **cubic singlet → triplet → scalar singlet → cubic singlet**. At $y/x=0.55$ the last change is at $z/x\approx1.679152$. The same cubic equation gives another positive root near $0.330761$. At this earlier equality the triplet lies below both singlets. The [full sweep theorem](TetraStereo/Combinatorics/UniversalMolResonancePhaseSweep.lean) orders both singlet coincidences relative to the two spin crossings on **every** return cut. Page 9 gives the proof.

At the lower endpoint $y=x/2$ the quadratic term in $e_1-e_0$ vanishes and the leading term is $-4z^3/(27x^2)$. The [polynomial residuals](TetraStereo/Combinatorics/UniversalMolResonancePhaseWeak.lean) are checked in Lean. The paper supplies the analytic argument.

## All spin sectors and all fields

For **arbitrary real** $x,y,z,B$, use the least real root over the blocks of each spin in the following table. The [coefficient tables](TetraStereo/Combinatorics/UniversalMolResonancePhaseData.lean) give $H_k=(xC_{x,k}+yC_{y,k}+zC_{z,k})/36$. A root is a zero of $\det(H_k-EI)$.

| $S$ | Blocks | Orders | Number of magnetic copies per block | States |
|---|---|---|---|---|
| 0 | 0–2 | 1, 1, 3 | 1 | 5 |
| 1 | 3–7 | 1, 1, 1, 2, 4 | 3 | 27 |
| 2 | 8–12 | 1, 1, 1, 1, 1 | 5 | 25 |
| 3 | 13 | 1 | 7 | 7 |

The [general diagram](TetraStereo/Combinatorics/UniversalMolResonancePhaseDiagram.lean) retains every minimizer of $e_S-|B|S$. At nonzero field the winning magnetic projection is $M=\operatorname{sgn}(B)S$. At zero field all projections of each winning multiplet occur. This rule includes nonadjacent comparisons for signed couplings.

**For nonnegative exchanges** put $g_{01}=e_1-e_0$, $g_{12}=e_2-e_1$ and $g_{23}=e_3-e_2$. The two upper intercepts are particularly simple.

$$
\begin{aligned}
e_2&=\min\{(x-y)/2,(y-x)/2,x+y/2-z/2\},\\
e_3&=x+y/2+3z/2,\\
g_{23}&=\tfrac12\max\{3(x+z),x+2y+3z,4z\}.
\end{aligned}
$$

The [field law](TetraStereo/Combinatorics/UniversalMolResonancePhaseLaw.lean) gives the exact intervals for $h=|B|$.

| Ground spin | Condition |
|---|---|
| 0 | $h\le g_{01}$ |
| 1 | $g_{01}\le h\le g_{12}$ |
| 2 | $g_{12}\le h\le g_{23}$ |
| 3 | $g_{23}\le h$ |

A negative $g_{01}$ removes the singlet. All endpoints are included. With $L=x+y+z$, the [separation bounds](TetraStereo/Combinatorics/UniversalMolResonancePhaseWidths.lean) imply

$$
g_{12}\ge13L/28,\qquad
g_{12}-\max(0,g_{01})\ge L/16,\qquad
g_{23}-g_{12}\ge z/6.
$$

Consequently a field sweep must visit both intermediate spins on open intervals when $z>0$. At $z=0$, the spin-2 interval collapses exactly to the common crossing of spins 1, 2 and 3. If all exchanges vanish, spin 0 is also present at that point. The bounds above need not be optimal.

![Four field sweeps at fixed intertriangle exchange. The spin-two interval opens for positive intertriangle coupling.](phase-map.svg)

### How the calculation is certified

The Hamiltonian acts by $\mathbf S_i\cdot\mathbf S_j=(2P_{ij}-I)/4$, with $P_{ij}$ the two-site swap. On six sites $S_{\rm tot}^2=\sum_{i<j}P_{ij}-3I$. Lean checks the action of all exchange classes, total spin and magnetization on every basis column. The 64 columns are nonzero and orthogonal, giving an invertible change of basis. They need not be normalized, so the displayed coefficient matrices need not be symmetric in the ordinary Euclidean metric. The [variational theorem](TetraStereo/Combinatorics/UniversalMolResonancePhaseVariational.lean) bounds the expectation for **every complex trial vector** in the original space and supplies a joint eigenstate attaining the minimum.

The width proof splits the nonnegative cone according to which linear expression realizes $e_2$. For a fixed trial vector the exchange expectation is linear. Lower bounds for the low-spin sectors reduce to sums of squares on seven rays,
$(0,1,0),(0,1,2),(1,1,3),(1,1,0),(1,0,0),(1,0,3),(0,0,1)$.
Three explicit triplet trials give the upper bounds. This argument controls the interior even when the minimizing eigenvector varies with the couplings. Claude Fable 5.2 independently recovered the saturation formula by a one-flipped-spin graph Laplacian calculation. The formal proof derives saturation by comparing all four sectors.

## A correction with a measurable effect on the diagram

The [earlier variance study](https://github.com/graviterra/mathematics/tree/main/preprints/v6-variance/2026-12-17) asked whether proposed singlet energies or states solve the eigenproblem. This calculation also determines which energy is lowest **across spins**. In particular the proposed zero-field triplet expression in [Eq. (20) of arXiv v1](https://arxiv.org/pdf/2011.12266v1#page=4) is

$$
p=(y-x)/2-z-\Delta/2,\qquad \Delta=\sqrt{9x^2-10xz+5z^2}.
$$

Substitution into the four-dimensional triplet block gives the identity

$$
\det(H_7-pI)=\tfrac14 z(x-y)(x-z)(\Delta+3x-5z).
$$

Thus $p$ belongs to that block exactly on $z=0$, $x=y$ or $x=z$. Membership alone does not imply minimality. The [all-coupling comparison](TetraStereo/Combinatorics/UniversalMolResonancePhaseObstruction.lean) checks the remaining triplet blocks as well. In particular, for every $z>0$,

| Condition | Comparison with the lowest triplet |
|---|---|
| $y<x$ and $x\ne z$ | $p<e_1$ |
| $x=y$ or both $x=z$ and $y\le x$ | $p=e_1$ |
| $x<y$ | $e_1<p$ |

For the parameters in [Fig. 2(b)](https://arxiv.org/pdf/2011.12266v1#page=5), $(x,y,z)=(1,1/2,3/10)$, the proposed value is $-(11+\sqrt{645})/20<-1.8$, strictly below the entire zero-field spectrum. The corresponding [Table I](https://arxiv.org/pdf/2011.12266v1#page=6) formula places the first positive transition at about $1.569843$, consistent with the text's rounded $1.57$. [Lean isolates the actual crossing](TetraStereo/Combinatorics/UniversalMolResonancePhasePanelB.lean) at

$$
1.540781781155<g_{12}<1.540781781156.
$$

At $B=1.55$ the quintet has energy $-3.35$. The true lowest triplet has energy about $-3.340782$. The printed expression gives about $-3.369843$ and reverses the ordering. Spin 2 is the unique winning sector there. This comparison addresses the displayed formula for the specified Hamiltonian and version. It establishes neither how the figures were generated nor the cause of the discrepancy.

The [independent replay](validation/check_v6_ground_phases.py) gives the following signed adjacent crossings, rounded to nine decimal places, for the four Fig. 2 parameter sets. The unit is $J_1$.

| Panel | $J_2/J_1$ | $J_3/J_1$ | $g_{01}$ | $g_{12}$ | $g_{23}$ |
|---|---|---|---|---|---|
| a | 1 | 0 | 0 | 1.5 | 1.5 |
| b | 0.5 | 0.3 | −0.004396225 | 1.540781781 | 1.95 |
| c | 1 | 1 | 1 | 2 | 3 |
| d | 0.5 | 2 | 1.031603289 | 3.393819629 | 4.5 |

**Reference.** J. Torrico and J. A. Plascak, “Ground state and thermodynamic properties of spin-1/2 isosceles Heisenberg triangles for V₆-like magnetic molecules,” [Phys. Rev. E 102, 062116 (2020)](https://doi.org/10.1103/PhysRevE.102.062116). The equation and figure numbering here refers specifically to [arXiv:2011.12266v1](https://arxiv.org/abs/2011.12266v1).

## Reproduction and audit

[Verification guide](verification.md) · [Main calculation](verification/replay.txt) · [Fixed-projection results](verification/fixed-m.txt) · [Checksums](SHA256SUMS) · [Stereolib proof guide](https://github.com/graviterra/stereolib/blob/main/docs/research-notes/v6-reentry.md)

From the project root, run the independent Pauli calculation with Python, NumPy and SymPy. The verified run used NumPy 2.3.5 and SymPy 1.14.0.

```sh
mkdir -p tmp/v6-replay
python3 -B validation/check_v6_ground_phases.py --polynomials \
  --point 1 0.5 0.3 1.55 --svg tmp/v6-replay/field.svg \
  --zero-svg tmp/v6-replay/zero.svg
```

The replay constructs the full 64-dimensional Pauli Hamiltonian independently of the Lean tables. It verifies all magnetic copies, checks the seven rays, and compares the zero-field sign test with simultaneous polynomial root isolation at 754 exact triples. The results were 645 singlet-only, 90 triplet-only and 19 tied. The latter include six selected rational points on the common-root conic. The figures use sampled curves. The optional point query is numerical and reports its tolerance.

The [fixed-projection replay](validation/check_v6_reentry_multiplicity.py) recovers the spin factors from nested projection spaces and checks eleven energies, including the five-state crossings. Run `python3 -B validation/check_v6_reentry_multiplicity.py` with SymPy.

The [focused Lean entry point](TetraStereo/Combinatorics/UniversalMolResonancePhaseResults.lean) checks the central theorem dependencies with [the project's kernel-only audit](TetraStereo/KernelOnly.lean). It permits Lean’s standard logical axioms and rejects proof holes, native evaluation axioms and new project axioms. The proof covers the encoded spin Hamiltonian. Its identification with the published model depends on the stated transcription of the edges, spin normalization and field convention.

Read [the build instructions](verification.md) first. The following command only inspects the selected plan in a checkout whose index includes the sources.

```sh
python3 -B tools/build_lean_project_bounded.py --check \
  --module TetraStereo.Combinatorics.UniversalMolResonancePhaseResults
```

Use the same named module with the bounded helper inside a verified aggregate process-tree memory limit for a build. The local verification used Lean 4.28.0, the pinned Mathlib version, a 4 GiB cgroup and zero swap for the build scope.
