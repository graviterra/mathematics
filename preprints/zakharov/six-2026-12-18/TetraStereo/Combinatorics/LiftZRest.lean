import TetraStereo.Combinatorics.LiftZTen
import TetraStereo.Combinatorics.FiveFinite

/-!
# Model 10 no longer requires a table hypothesis at mass twenty

At mass nineteen the original five implications are retained.
Model 8 is the only remaining implication at mass twenty.
-/
namespace Zakharov.Family.LiftZ
open Ten Face

def CheckModel (m : ℕ) (s : Sites) :=
  ∀ (Y : Configuration (Fin m) 3), (∀ i, Y i ∈ s) → CutRules Y →
    ∀ (Z : Fin m → Site) (a b c d : I), Distinct a b c d →
      (∀ i, ∑ j, (Z i j).val = 3) → (∀ i, Z i d = 0) →
      (∀ j, Generated Y (fun _ => True) (fun i => tetraCoord Z i j)) →
      Full ![fun i => tetraCoord Z i a, fun i => tetraCoord Z i b] →
      (table Z a b c d).Bounded → (table Z a b c d).mass = m → (table Z a b c d).Listed

theorem pyramid20 : CheckModel 20 model9 :=
  fun _ mem h _ _ _ _ _ hd ht hz hg hf _ _ => listed (shape h mem hd ht hz hg hf)

def Remaining :=
  (∀ s ∈ [model2,model7,model9,model10,model11], CheckModel 19 s) ∧ CheckModel 20 model7

theorem finish (rest : Remaining) : FinalTable := by
  rintro _ ⟨bt,m,lo,hi,hm,s,hs,Y,mem,h,Z,a,b,c,d,hd,ht,hz,hg,hf,rfl⟩
  have can : CheckModel m s := by
    rcases (show m = 19 ∨ m = 20 by omega) with rfl|rfl
    · exact rest.1 s hs
    · change s ∈ [model7,model9] at hs
      rcases List.mem_cons.mp hs with rfl|hs
      · exact rest.2
      · rw [List.mem_singleton.mp hs]
        exact pyramid20
  exact can Y mem h Z a b c d hd ht hz hg hf bt hm

assert_kernel_only pyramid20
assert_kernel_only finish
end Zakharov.Family.LiftZ
