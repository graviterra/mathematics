# The same triene circuit works at every formal order

**Graviterra Mathematics · 15 December 2026**

Suppose a circuit squares an input. Two inputs, zero and *T*<sup>3</sup>, have identical outputs through degree five. They first differ at degree six. Can the geometric equations introduce a spurious difference at a lower order, or lose the difference at degree six?

**The same geometry preserves the entire expansion.** The [all-orders theorem](lean/TetraStereo/Combinatorics/LeapJetResults.lean#L28) chooses a rational arithmetic script, a real layout, a polynomial system and rational output rows once. For *n* inputs and *b* products the layout uses *n* + 2*b* ring slots. The choices precede every quantifier over coefficient algebras and precision.

## What a jet records

A polynomial jet modulo *T*<sup><i>N</i></sup> retains terms from degree zero through *N* − 1. The input has zero constant term. The output may have a nonzero constant, determined by the circuit at zero. On the geometric side the scaled frame at every slot reduces to the same reference (1, 0, 1).

For every positive *N*, a prescribed output agrees with the original script modulo *T*<sup><i>N</i></sup> **if and only if** there is exactly one reference-branch field of frames satisfying the geometric equations, reading back the given input and reporting that output. [Correct.jet](lean/TetraStereo/Combinatorics/LeapJetOrder.lean#L67) treats ordinary truncated polynomials. [Correct.compatible](lean/TetraStereo/Combinatorics/LeapJetOrder.lean#L41) proves that forgetting high-order terms gives the same answer as lifting at the lower order directly.

## Why the same choice works at every order

The [local square gate](lean/TetraStereo/Combinatorics/LeapJetFrame.lean#L99) fixes the branch of a square root by its reference value. Its correction process removes the residual exactly when sufficiently high powers vanish. [Composition](lean/TetraStereo/Combinatorics/LeapJetCompiler.lean) adds two frames at each product and carries along the rational row coefficients.

The result works over any commutative algebra over the rationals for input components that become zero after raising to a sufficiently large power. It also applies [modulo powers of any ideal](lean/TetraStereo/Combinatorics/LeapJetOrder.lean#L34), provided the input reduces to zero modulo that ideal and the frame reduces to the specified reference. The lift [commutes with changes of coefficients](lean/TetraStereo/Combinatorics/LeapJetNatural.lean#L66). Its input can always be recovered.

## What remains separate

The [real measurement bridge](lean/TetraStereo/Combinatorics/LeapJetBridge.lean) identifies the polynomial equations with the real unit and structural rows. Carrier inequalities are used on real normals. The formal system selects the branch by reduction at the reference. Agreement through arbitrarily high finite orders gives no general assertion that a proposed formal path converges, that arbitrary jets extend to real motions, or that the result holds around a different base point.

## Verification and citation

The 10 new Lean modules contain 42 explicit kernel-authority checks. A separate Lean kernel replay matched all 121 project modules in the dependency closure. An independent agent reviewed the claims and their hypotheses. External expert review and historical priority remain open.

[How to reproduce](REPLAY.md) · [Replay log](evidence/kernel-replay.log) · [Archive contents](SHA256SUMS)

Suggested citation — Graviterra. *The same triene circuit works at every formal order*. Graviterra Mathematics, 15 December 2026. Include the repository revision and theorem name. The original exposition is licensed under CC BY 4.0 and the Lean sources under [Apache 2.0](lean/LICENSE). Third-party dependencies retain their own terms.
