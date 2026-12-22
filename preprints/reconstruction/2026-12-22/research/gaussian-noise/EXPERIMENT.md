# Can two copies reveal a third direction?

**Graviterra** · Michael J Reale, Ph.D. and ChatGPT Astra (AI)

Give two devices independent uniform labels $i,j$ from $\{1,2,3\}$. The first prepares two qubits in the same known state $u_i$. The second tests both qubits along $u_j$. Answer **equal** if both tests pass. Count a win if this answer agrees with $i=j$.

| Model | Win probability before residual errors |
|---|---:|
| Replication with the cut interpretation below and ideal projectors | At most $5/6$ |
| Same interpretation with setting-specific efficiencies in $[0,1]$ | At most $8/9$ |
| Ordinary independent tensor copies of the three ideal qubit states | $23/24$ |

**Primary proposed test.** Fix 1,500 trials. Reject the second model with its stated calibration allowance at 1,416 or more wins. Record every trial, including losses. Under its hypotheses the false-rejection probability is at most $10^{-6}$. These are predictions. No physical trials have been performed here.

[Definition 4.1, (O7)](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=11) constrains ranks under normalized replication. It supplies no rule for preparing a quantum state or reading a detector. A prepare-and-measure dimension witness has [experimental precedent](https://www.nature.com/articles/nphys2334). Here it tests the consequence of one proposed physical interpretation of those ranks.

## How two coins lead to this test

The first fair coin, the second and their agreement are pairwise independent. Fix two and the third is determined. These ordinary bits share a joint law. The geometric question concerns their derived real-valued score filtrations.

In a restricted model the three readings correspond to three distinct lines in a plane. Draw independent standard normal $B,G$ and put $R=|G|$. The high line receives score $(B+R)/\sqrt2$ and the lower grade receives $(B-R)/\sqrt2$. For all three readings use the same $B,R$. At level zero all three cuts are zero, all are their respective lines, or all are the plane. Their join always equals the join of the first two. Its expected normalized rank is $3/4$.

Apply (O7) separately to the one-row matrices $(1,1)$ and $(1,1,1)$ at level zero. **If** these readings have the proposed realization and the physical two-copy operation realizes the replication, both replicated joins must have the same expected rank. For doubled cuts $P,Q,R'$ the difference
$$
g=\dim(P+Q+R')-\dim(P+Q)
$$
is nonnegative. Hence $g=0$ almost surely, which forces $R'\subseteq P+Q$ almost surely. This conclusion survives selection of any positive-probability window of the original draws. It uses equality in expectation and positivity, without a pointwise replication assumption. See [containment](TetraStereo/Gaussian/TensorWindow.lean).

The additional physical rule under test is that cut inclusion is literal inclusion of subspaces in a common finite-dimensional Hilbert space. On eligible draws each click tests a unit vector in its cut and the first two cuts fit in one plane. Under the null all three detector vectors must then lie in that plane. An efficiency can multiply the click probability for a setting, provided it is the same for every preparation at that setting, conditional on the shared draw and past. Arbitrary additional dependence on the preparation label could defeat the test.

## Why there is an eligible window

The competing tensor model adds independent scores from two copies and divides by $\sqrt2$. For $D=B_1+B_2$ the signs of its four grades are those of $D\pm R_1\pm R_2$. Keep the region
$$
E=\{-(R_1+R_2)\le D<-|R_1-R_2|\}.
$$
Only the top tensor survives. For line $u_j$ the click projector there is onto $u_j\otimes u_j$. Testing both qubits separately and taking the logical AND realizes its click probability. There is only one setting in a trial.

The variables $D,G_1+G_2,G_1-G_2$ are independent normals of variance two. The extreme absolute values of the last two are $R_1+R_2$ and $|R_1-R_2|$. Up to null boundaries, selection means the first magnitude is the median and its sign is negative. Thus $\Pr(E)=1/6$. Outside this window either no high tensor survives, or the first two cuts already span the full space since each includes its high line on the dominant factor times the other space. On $E$ the third tensor square is independent of the first two. This gains $1/4$ in normalized rank on $1/6$ of the draws.

For a pair of distinct readings the two lines form a common algebraic basis. A uniform basis position sees the scores $(B+\varepsilon R)/\sqrt2,(B-\varepsilon R)/\sqrt2$ for a fair independent sign $\varepsilon$. These are independent normals, so the pair law survives normalized addition. In particular the pair join stays at $3/4$ and the triple rises to $19/24$. These are subspace ranks. The overlap of two nonorthogonal detectors is a different probability. [Strata](TetraStereo/Gaussian/Strata.lean) proves the algebra of the event and the rank calculation given the symmetry and local rank inputs.

The tensor model already contradicts the proposed replication algebraically. The experiment tests which behavior a device shows. It cannot undo this incompatibility by verifying a pair of marginal distributions.

## A protocol to preregister

1. **Choose the decision rule before collecting data.** Use the 1,500-trial test as primary. Reserve the shorter test for a separate run with an independent justification of the stronger calibration assumption. Choosing whichever rule rejects after seeing results invalidates the quoted risk.
2. **Implement three known states.** In the real qubit plane use
   $u_1=(1,0)$, $u_2=(-1/2,\sqrt3/2)$ and $u_3=(-1/2,-\sqrt3/2)$. On a processor initialized to $|00\rangle$, apply the same $R_y$ rotation to both qubits, with angle $0,4\pi/3,-4\pi/3$ for the three labels. Measure by applying the inverse rotation for $j$ and reading both in the computational basis. Only 00 gives a click. The input is a classical instruction for two independent preparations. It requires no copying of an unknown state.
3. **Fix eligibility first.** One option is to sample the continuous model conditioned on $E$, before generating either label. Since every eligible draw has exactly the same physical test in the ideal realization, the instrument can instead use one fixed eligible circuit under the explicit assumption that the apparatus depends on the continuous draw only through eligibility. This is a latent conditional distribution. A single chosen value or digitally rounded draws used as exact inputs do not by themselves give absolute continuity. For a guarded region one may condition each copy on $-3/4<B<-1/2$ and $1<R<5/4$ instead. [Strata.window](TetraStereo/Gaussian/Strata.lean) shows every such pair is eligible. Record any approximation error in the budget.
4. **Separate the devices.** Supply only $i$ to the preparer. Generate independent $j$ after preparation, with no physical or classical leakage of $i$ to the controller setting the readout, beyond the two qubits. Do not compile a circuit that uses both labels to simplify the gates. Log trial number, time, eligibility, both labels, both raw detector responses, failures, click and win. A failed readout counts as no click. No data-dependent removal is allowed. Blind the analysis until all trials have been logged.
5. **Calibrate separately.** Check the full single-copy transition table, label frequencies, leakage to extra modes, setting-dependent readout errors, reset correlations and distinguishability of any classical side channels. Hold the preparation fixed while varying the detector label and vice versa. Use an independent one-qubit control stream, whose ideal win rate is $5/6$. Also check the two-qubit readout on known basis inputs. These controls can detect model failures. They cannot by themselves prove that an abstract cut is a detector.
6. **Specify an error model.** The theorem assumes the conditional win rate, given any past win/loss history, is at most the model average plus $1/60$. This allowance was chosen for the design. It is not an observed error bar. For example, a uniform total-variation bound on the joint label law of $0.002$, together with a uniform per-cell residual click probability error of $0.014$, suffices by the triangle inequality. Losses already included in the efficiency model need no second allowance. The bounds must hold conditionally. A pooled mean or a calibration confidence interval with no drift guarantee cannot supply them. If external calibration itself has failure probability $\alpha$, add $\alpha$ to the testing risk when justified by the joint design. Without an appropriate validation the test is exploratory.
7. **Score the predetermined run.** Report the entire $3\times3$ table and the number of wins. Count each run at most once and never stop early to claim significance.

## Why these numbers distinguish the models

Write $p_{ij}$ for the conditional click probability. Under independent uniform labels the success probability is
$$
w=\frac{6+\sum_i p_{ii}-\sum_{i\ne j}p_{ij}}9.
$$
The tensor prediction follows from squared overlaps. A single ideal copy gives $1$ on the diagonal and $1/4$ elsewhere. Two independently prepared copies give $1$ and $1/16$. Thus $w=23/24$. [Lab.tensor_prediction](TetraStereo/Gaussian/Lab.lean) checks all nine terms using the explicit [trine matrices](TetraStereo/Gaussian/SequentialTrine.lean).

For ideal projectors in one plane use unit Bloch vectors $x_i$ and write the compressed preparation with trace $t_i\le1$ and vector $q_i$ satisfying $\|q_i\|\le t_i$. The click probability is $(t_i+q_i\cdot x_j)/2$. Put $s=\sum_i x_i$. The diagonal entry minus the two off-diagonal entries of row $i$ is $(q_i\cdot (2x_i-s)-t_i)/2$. Completing a square bounds this by $\|2x_i-s\|^2/8$. The three squared norms sum to $12-\|s\|^2$. Hence the total margin is at most $3/2$ and $w\le5/6$. A single trine attains equality. The [Born calculation](TetraStereo/Gaussian/Born.lean) derives the Bloch data from unit detector vectors and preparation maps. [Lab.calibrated_test](TetraStereo/Gaussian/Lab.lean) connects the rank integrals to the finite test.

**The efficiency loophole is real.** Take orthogonal preparations $e_1,e_2,e_3$, and tests onto $e_1,e_2,(e_1+e_2)/\sqrt2$ with efficiencies $1,1,1/10$. All three tests lie in the same plane. The win rate is $7.9/9$, above the ideal ceiling even with the $1/60$ margin.

For the correction let $d_j$ be column $j$'s diagonal entry minus its two other entries before thinning. Each $d_j\le1$, and $\sum_jd_j\le3/2$. If all are positive, reducing efficiencies cannot increase the sum. Otherwise at most two positive columns contribute, giving a bound of two. This yields the sharp $8/9$ ceiling. If every setting has efficiency at least $r$, split off $r$ of the ideal sum to get $8/9-r/18$. See [Loss](TetraStereo/Gaussian/Loss.lean) and [LossLab](TetraStereo/Gaussian/LossLab.lean).

## Risk and power

| Prespecified design | Null plus allowance | Reject if wins reach | Ideal IID power | IID tail at null bound |
|---|---:|---:|---:|---:|
| Primary, unknown efficiencies | $163/180$ | 1,416 of 1,500 | 99.68% | $3.20\cdot10^{-8}$ |
| Calibrated projectors | $17/20$ | 375 of 400 | 98.18% | $4.59\cdot10^{-8}$ |

The kernel-checked risk bound is $10^{-6}$ for either rule separately, allowing history-dependent rates under the stated conditional bound. For the primary test multiply a running value, initially one, by $171/163$ on a win and $9/17$ on a loss. Its conditional expected multiplier is at most one under the null. Every rejecting history finishes at a value of at least one million. The [finite history calculation](TetraStereo/Gaussian/LossShots.lean) also proves power at least $39/40$ if the conditional win probability always reaches $23/24$.

The power guarantee requires that win rate. Loss changes the prediction. With common net double-click efficiency $\eta$ and no other error, the tensor win probability is $2/3+7\eta/24$. At $\eta=0.95$, primary IID power falls to about 51%. At $\eta=0.98$ it is about 94%. Use [the exact binomial calculation](predictions.py) and [the saved forecasts](evidence/predictions.txt) for planning. These IID numbers are separate from the Lean guarantees.

## What a result would mean

A high score rejects the conjunction of rank preservation, the physical interpretation of the cuts and the stated device assumptions. Standard quantum mechanics already predicts that outcome for the specified preparation. A low score can result from loss, decoherence or side conditions. It cannot establish arithmetic geometry. A classical simulator that knows both labels can reproduce the entire ideal table. This is why isolation and the physical identification matter.

An abstract field object can coexist with any unrelated laboratory data. To make a positive claim about nature requires a physical law specifying which natural observables are the cuts and which process implements replication, with a prediction that competes with existing physics before the data are taken. The present experiment can eliminate a concrete assignment. It cannot identify a unique geometry of nature.

