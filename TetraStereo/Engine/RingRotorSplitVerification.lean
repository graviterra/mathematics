module

public import TetraStereo.Engine.RingRotorSplitProof
public import TetraStereo.Engine.RingRotorSplitDelay

import all TetraStereo.Engine.RingRotorSplitDelay
import all TetraStereo.Engine.RingRotorSplitProof

/-!
# Combined audit including the strict delay comparison

The previous audit supplies its full imports. Load the newly covered local
modules in full as well, so private and generated proofs are checked again.
-/

run_cmd TetraStereo.checkSplitAxioms 112
