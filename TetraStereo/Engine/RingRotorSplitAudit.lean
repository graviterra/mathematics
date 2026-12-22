module

public import TetraStereo.Engine.RingRotorSplitLattice
public import TetraStereo.Engine.RingRotorSplitPredict
public import TetraStereo.Engine.RingRotorSplitPopulation
public import TetraStereo.Engine.RingRotorSplitBoundary
public import TetraStereo.Engine.RingRotorSampledPrecision
public import TetraStereo.Engine.RingRotorSplitAdvantage
public import TetraStereo.Engine.RingRotorSplitCost
public import TetraStereo.Engine.RingRotorSplitRange
public import TetraStereo.Engine.RingRotorSplitInverseBounds
public import TetraStereo.Engine.RingRotorSplitInverseDepth
public import TetraStereo.Engine.RingRotorSplitSpectralCrossings
public import TetraStereo.Engine.RingRotorSplitTime
public import TetraStereo.Engine.RingRotorSplitTimeBias
public import TetraStereo.Engine.RingRotorSplitTimeExit
public import TetraStereo.Engine.RingRotorSplitPowerJoint
public import TetraStereo.Engine.RingRotorSplitFisher

import all TetraStereo.Engine.RingRotorCylinders
import all TetraStereo.Engine.RingRotorExposure
import all TetraStereo.Engine.RingRotorGaussianBound
import all TetraStereo.Engine.RingRotorGaussianStream
import all TetraStereo.Engine.RingRotorGaussianTest
import all TetraStereo.Engine.RingRotorInnovation
import all TetraStereo.Engine.RingRotorPopulation
import all TetraStereo.Engine.RingRotorReadLaw
import all TetraStereo.Engine.RingRotorSampled
import all TetraStereo.Engine.RingRotorSampledOU
import all TetraStereo.Engine.RingRotorSampledPrecision
import all TetraStereo.Engine.RingRotorSplit
import all TetraStereo.Engine.RingRotorSplitAdvantage
import all TetraStereo.Engine.RingRotorSplitBoundary
import all TetraStereo.Engine.RingRotorSplitBridge
import all TetraStereo.Engine.RingRotorSplitCost
import all TetraStereo.Engine.RingRotorSplitDecode
import all TetraStereo.Engine.RingRotorSplitExact
import all TetraStereo.Engine.RingRotorSplitFisher
import all TetraStereo.Engine.RingRotorSplitInverse
import all TetraStereo.Engine.RingRotorSplitInverseBinary
import all TetraStereo.Engine.RingRotorSplitInverseBounds
import all TetraStereo.Engine.RingRotorSplitInverseDepth
import all TetraStereo.Engine.RingRotorSplitInverseFinite
import all TetraStereo.Engine.RingRotorSplitInverseLimit
import all TetraStereo.Engine.RingRotorSplitLattice
import all TetraStereo.Engine.RingRotorSplitLaw
import all TetraStereo.Engine.RingRotorSplitLimit
import all TetraStereo.Engine.RingRotorSplitMirror
import all TetraStereo.Engine.RingRotorSplitPopulation
import all TetraStereo.Engine.RingRotorSplitPower
import all TetraStereo.Engine.RingRotorSplitPowerJoint
import all TetraStereo.Engine.RingRotorSplitPredict
import all TetraStereo.Engine.RingRotorSplitRange
import all TetraStereo.Engine.RingRotorSplitSpectral
import all TetraStereo.Engine.RingRotorSplitSpectralCrossings
import all TetraStereo.Engine.RingRotorSplitTime
import all TetraStereo.Engine.RingRotorSplitTimeBias
import all TetraStereo.Engine.RingRotorSplitTimeExit
import all TetraStereo.Engine.RingRotorSplitTiming
import all TetraStereo.Engine.RingRotorSplitZeta
import all TetraStereo.Engine.RingRotorStreamAmplitude
import all TetraStereo.Engine.RingRotorStreamRead
import all TetraStereo.Engine.RingRotorThermal
import all TetraStereo.KernelOnly

/-!
# Transitive axiom check for the two launch-information papers

Inspect every imported local theorem, including private and generated proofs.
The public imports retain the public interface. The extra `import all` edges
load private bodies for the local modules first covered here. Later audits
import this layer in full and inherit those edges. Reject a partial import
even if the number of modules still matches.

Lean 4.37 records dependency summaries for exported declarations. Its public
`collectAxioms` API also traverses private proofs from the full environment.
The reported hidden count measures theorem entries absent from the public
view. This source check complements the separate kernel replay.
-/

open Lean in
public meta def TetraStereo.checkSplitAxioms (expected : Nat) : Elab.Command.CommandElabM Unit := do
  let env := (← getEnv).setExporting false
  let mut modules : Nat := 0
  let mut proofs : Nat := 0
  let mut hidden : Nat := 0
  let mut axioms : NameSet := {}
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for mod in env.header.modules, data in env.header.moduleData do
    if `TetraStereo |>.isPrefixOf mod.module then
      unless mod.importAll do
        throwError "Missing private declarations for {mod.module}"
      modules := modules + 1
      for decl in data.constants do
        match decl with
        | .axiomInfo _ => throwError "Local axiom {decl.name}"
        | .thmInfo _ =>
          unless (env.find? decl.name).isSome do
            throwError "Inaccessible theorem {decl.name}"
          proofs := proofs + 1
          if (env.setExporting true |>.find? decl.name).isNone then
            hidden := hidden + 1
          for axName in ← collectAxioms decl.name do
            unless allowed.contains axName do
              throwError "Unexpected dependency {axName} in {decl.name}"
            axioms := axioms.insert axName
        | _ => pure ()
  unless modules == expected && proofs > 0 && hidden > 0 do
    throwError "Unexpected coverage of {modules} modules, {proofs} theorem entries, {hidden} hidden"
  logInfo m!"Checked {proofs} theorem entries ({hidden} hidden) in {modules} local modules. \
    Axioms {axioms.toArray.qsort Name.lt}"

run_cmd TetraStereo.checkSplitAxioms 45
