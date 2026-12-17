import TetraStereo.Combinatorics.TernaryWitness

/-! # Seven independent heights in an extremal lift of the odd four-cube

Choosing the seventh scale requires only z, since a nonzero fifth
coordinate with x = y = 0 is over a z-axis site or the negative t-axis.
-/
namespace Zakharov.OddLift
open Finset Edel

def sx (a : ℤ) : Fin 7 := if a < 0 then 0 else 1
def sy (a : ℤ) : Fin 7 := if a < 0 then 2 else 3
def sz (a : ℤ) : Fin 7 := if a < 0 then 4 else if a > 0 then 5 else 6

def axis (i : I) : Fin 7 :=
  if x i ≠ 0 then sx (x i) else if y i ≠ 0 then sy (y i) else sz (z i)

def scaled (g : Fin 7 → ℤ) : Configuration I 5 :=
  fun i => ![x i,y i,z i,t i,g (axis i) * h i]

theorem scales : ∀ i : I,
    (x i ≠ 0 → axis i = sx (x i)) ∧
    (y i ≠ 0 → axis i = sy (y i) ∨ h i = 0) ∧
    (i.2.val < 6 → axis i = sz (z i) ∨ h i = 0) := by
  decide +kernel

theorem seven {g : Fin 7 → ℤ} (nz_g : ∀ i, g i ≠ 0) : UnitConfig (scaled g) := by
  intro w A
  have X : w.agrees x := A 0
  have Y : w.agrees y := A 1
  have Z : w.agrees z := A 2
  have T : w.agrees t := A 3
  have H : w.agrees (fun i => g (axis i) * h i) := A 4
  obtain ⟨u,_,_⟩ := w.mixed
  have done_at (k : Fin 7) (same : ∀ i, axis (w.left i) = k ∨ h (w.left i) = 0) :
      False := by
    have hag : w.agrees h := by
      apply Comparison.agrees.cancel (nz_g k)
      apply H.congr
      intro i
      rcases same i with p|p <;> simp only [p,mul_zero]
    apply unit w
    intro j
    fin_cases j
    · exact X
    · exact Y
    · exact Z
    · exact T
    · exact hag
  by_cases nx : avg w x ≠ 0
  · have p := fixed_peak X (fun i => (projection _).1) nx
    apply done_at (sx (x (w.left u)))
    intro i
    rw [←p.1 i u]
    exact Or.inl ((scales _).1 (p.2 i))
  by_cases ny : avg w y ≠ 0
  · have p := fixed_peak Y (fun i => (projection _).2.1) ny
    apply done_at (sy (y (w.left u)))
    intro i
    rw [←p.1 i u]
    exact (scales _).2.1 (p.2 i)
  have nz : avg w z ≠ 0 ∨ avg w t ≠ 0 := by
    have r := residue (w := w) (u := fun i => x i + y i + z i + t i) 1 2
      (fun i => (projection _).2.2.2.2)
    rw [avg_add,avg_add,avg_add] at r
    omega
  have ftz : Fixed w t ∧ Fixed w z := by
    rcases nz with p|p
    · have f := fixed_peak Z (fun i => (projection _).2.2.1) p
      exact ⟨two T 0 1 (fun i => (bridge (w.left i) (w.left i)).1 (f.2 i)), f.1⟩
    have f := fixed_peak T (fun i => (projection _).2.2.2.1) p
    refine ⟨f.1,?_⟩
    by_cases one : t (w.left u) = 1
    · exact two Z (-1) 1 (fun i => (bridge (w.left i) (w.left i)).2.2.1
        ((f.1 i u).trans one))
    have zero (i) := ((bridge (w.left i) (w.left i)).2.1 (f.2 i)).resolve_right
      (fun e => one ((f.1 u i).trans e))
    exact fun i j => (zero i).trans (zero j).symm
  have b (i) := (bridge (w.left i) (w.left u)).2.2.2.1 (ftz.1 i u) (ftz.2 i u)
  by_cases small : (w.left u).2.val < 6
  · apply done_at (sz (z (w.left u)))
    intro i
    rw [←ftz.2 i u]
    exact (scales _).2.2 ((b i).mpr small)
  have both := dual X Y (fun i =>
    (horizontal (w.left i).2).2.2.2 (not_lt.mp (mt (b i).mp small)) |>.1)
  apply done_at (axis (w.left u))
  intro i
  left
  unfold axis
  rw [both.1 i u,both.2 i u,ftz.2 i u]

assert_kernel_only scales
assert_kernel_only seven
#print axioms Zakharov.OddLift.seven
end Zakharov.OddLift
