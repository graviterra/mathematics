import TetraStereo.Combinatorics.GeoReducedBalance
import TetraStereo.Combinatorics.GeoReducedGlue

/-!
# A good occupied mask forces a gain on the entire original facet

Unoccupied sites have no labels and are never added. The mask
certificate applies even when the centre itself is unoccupied.
-/
namespace Zakharov.Family.Tetra
open Finset Face
open scoped Classical
variable {n : ℕ} {f : Family 5 n} {B : Base f 3}
variable {a b c d : I}

theorem good_gain (P : Tetra B) (hp : Cover.Pulls B P.coord)
    (hd : Distinct a b c d) (good : Good (P.faceMask a b c d)) :
    f.PatchGain B.b (facet P.c d) := by
  let X : Configuration (Fin n) 2 := fun i j => P.axes a b j i
  have mass (i) (hi : facet P.c d i) :
      (P.c i a).val + (P.c i b).val + (P.c i c).val = 3 := by
    have eq := P.total i
    change P.c i d = 0 at hi
    rwa [Chart.sum4 hd,hi,Fin.val_zero,add_zero] at eq
  have occ (j : Fin 10) (hj : (P.faceMask a b c d).testBit j) :
      ∃ i : Subtype (facet P.c d), X i.val 0 - 1 = Remedy.dx j ∧ X i.val 1 - 1 = Remedy.dy j := by
    obtain ⟨i,ha,hb,_,hi⟩ := (P.faceMask_bit a b c d j.isLt).mp hj
    refine ⟨⟨i,hi⟩,?_,?_⟩
    · change ((P.c i a).val : ℤ) - 1 = _
      rw [ha]
      rfl
    · change ((P.c i b).val : ℤ) - 1 = _
      rw [hb]
      rfl
  obtain ⟨w,he,hw⟩ := Remedy.balance (facet P.c d) X (fun i => (P.c i a).val)
    (fun i => (P.c i b).val) (fun i => (P.c i c).val) mass
    (fun _ => rfl) (fun _ => rfl) good occ
  have onFace : w.On (facet P.c d) := by
    rw [← he]
    exact fun i => ⟨i,rfl⟩
  rw [← he]
  exact f.forced_gain w (fun l => (P.on_face hp hd l).agrees onFace hw)

theorem not_good (P : Tetra B) (hp : Cover.Pulls B P.coord)
    (hd : Distinct a b c d) (bad : ¬ f.PatchGain B.b (facet P.c d)) :
    ¬ Good (P.faceMask a b c d) := fun good => bad (P.good_gain hp hd good)

assert_kernel_only good_gain
assert_kernel_only not_good
end Zakharov.Family.Tetra
