import TetraStereo.Combinatorics.UniversalMolJointPick
import TetraStereo.Combinatorics.UniversalMolJointEnvelopeMeter

/-!
# Work of testing and selecting a regular point

The whole-line test uses a two-variable satisfiability decision. For
the derivative, specialize the first coordinate before the decision.
The eager arithmetic RAM model charges both tests on every probe,
including the suffix after the first successful probe.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line
open Universal Universal.Work HexagonCage.Runtime

def wholeLineM (f : Formula (Fin 2)) (e : Plane) : Meter Bool :=
  ((unitOp (exceptions f e)).next (decideSatM [0,1])).localOp (!·)

def wholeLineCost (f : Formula (Fin 2)) (e : Plane) :=
  1 + work [0,1] (exceptions f e) + 1 + 1

@[simp] theorem wholeLineM_out (f : Formula (Fin 2)) (e : Plane) :
    (wholeLineM f e).out = wholeLine f e := by
  simp only [wholeLineM,Meter.localOp,Meter.next,unitOp,decideSatM_out,wholeLine]

theorem wholeLineM_steps (f : Formula (Fin 2)) (e : Plane) :
    (wholeLineM f e).steps = wholeLineCost f e := by
  simp only [wholeLineM,Meter.localOp,Meter.next,unitOp,decideSatM_steps,wholeLineCost]

def nonzeroAtM (f : Formula (Fin 2)) (e : Plane) (n : ℕ) : Meter Bool :=
  ((unitOp (exceptions f e)).next (fun g => atIndexM g n)).next (decideSatM [()])

def nonzeroAtCost (f : Formula (Fin 2)) (e : Plane) (n : ℕ) :=
  1 + atIndexCost (exceptions f e) n + 1 + work [()] (atIndex (exceptions f e) n) + 1

@[simp] theorem nonzeroAtM_out (f : Formula (Fin 2)) (e : Plane) (n : ℕ) :
    (nonzeroAtM f e n).out = nonzeroAt f e n := by
  simp only [nonzeroAtM,Meter.next,unitOp,atIndexM_out,decideSatM_out,nonzeroAt]

theorem nonzeroAtM_steps (f : Formula (Fin 2)) (e : Plane) (n : ℕ) :
    (nonzeroAtM f e n).steps = nonzeroAtCost f e n := by
  simp only [nonzeroAtM,Meter.next,unitOp,atIndexM_out,atIndexM_steps,decideSatM_steps,nonzeroAtCost]

def goodM (f : Formula (Fin 2)) (p : Probe) : Meter Bool :=
  (wholeLineM f p.1).and ((diffAtM 1 p.1).next fun e => nonzeroAtM f e p.2)

def goodCost (f : Formula (Fin 2)) (p : Probe) :=
  wholeLineCost f p.1 + (diffAtCost 1 p.1 + nonzeroAtCost f (diffAt 1 p.1) p.2 + 1) + 1

@[simp] theorem goodM_out (f : Formula (Fin 2)) (p : Probe) :
    (goodM f p).out = good f p := by
  simp only [goodM,Meter.and,Meter.both,Meter.next,wholeLineM_out,diffAtM_out,
    nonzeroAtM_out,good]

theorem goodM_steps (f : Formula (Fin 2)) (p : Probe) :
    (goodM f p).steps = goodCost f p := by
  simp only [goodM,Meter.and,Meter.both,Meter.next,wholeLineM_steps,diffAtM_out,
    diffAtM_steps,nonzeroAtM_steps,goodCost]

def pickM (f : Formula (Fin 2)) : Meter Probe :=
  ((probesM f).next (fun ps => first ps (goodM f))).localOp (·.getD (0,0))

def pickCost (f : Formula (Fin 2)) :=
  probesCost f + cells (probes f) (goodCost f) + 1 + 1

@[simp] theorem pickM_out (f : Formula (Fin 2)) : (pickM f).out = pick f := by
  simp only [pickM,Meter.localOp,Meter.next,probesM_out,first,goodM_out,pick]

theorem pickM_steps (f : Formula (Fin 2)) : (pickM f).steps = pickCost f := by
  simp only [pickM,Meter.localOp,Meter.next,probesM_out,probesM_steps,first,goodM_steps,pickCost]

theorem pickM_spec {f : Formula (Fin 2)} {x y : ℝ}
    (hf : ∀ b t : ℝ, f.Holds ![b,t] ↔ t = x+b*y) :
    good f (pickM f).out = true ∧ (pickM f).steps = pickCost f :=
  ⟨by rw [pickM_out]; exact pick_spec hf,pickM_steps f⟩

assert_kernel_only wholeLineM_out
assert_kernel_only wholeLineM_steps
assert_kernel_only nonzeroAtM_out
assert_kernel_only nonzeroAtM_steps
assert_kernel_only goodM_out
assert_kernel_only goodM_steps
assert_kernel_only pickM_out
assert_kernel_only pickM_steps
assert_kernel_only pickM_spec

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line
