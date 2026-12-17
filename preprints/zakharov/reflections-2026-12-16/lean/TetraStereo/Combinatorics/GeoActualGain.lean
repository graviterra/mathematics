import TetraStereo.Combinatorics.GeoActualPlane
import TetraStereo.Combinatorics.GeoProjectLarge

/-! # An unlisted facet must either be full or have mass 19 or 20. -/
namespace Zakharov.Family
open Face
variable {n : ℕ} {f : Family 5 n} {B : Base f 3} {a b c d : I}

theorem Tetra.facet_gain21 (P : Tetra B) (h : SolidClassification)
    (hp : Cover.Pulls B P.coord) (hd : Distinct a b c d) (hn : L 5 < n)
    (size : 21 ≤ (P.counts.face a b c d).mass) : f.TwoGain B.b (facet P.c d) := by
  obtain ⟨v,hv,flat,away⟩ := P.normal hp hd hn
  rw [P.face_mass hd] at size
  exact B.level_ge21 h hv flat away size

theorem Base.unlisted_small (B : Base f 3) (h : SolidClassification)
    (hn : L 5 < n) (fit : Ten.Fits (fun i j => B.b j i) Ten.model7) :
    ∃ P : Tetra B, Cover.Pulls B P.coord ∧ ∃ a b c d, Face.Distinct a b c d ∧
      ¬ (P.counts.face a b c d).Listed ∧
      (P.counts.face a b c d).mass = mass (facet P.c d) ∧
      19 ≤ mass (facet P.c d) ∧ mass (facet P.c d) ≤ L 4 ∧
      (mass (facet P.c d) ≤ 20 ∨ f.TwoGain B.b (facet P.c d)) := by
  obtain ⟨P,hp,a,b,c,d,hd,lo,bad⟩ := B.unlisted h (lt_of_le_of_lt edel hn) fit
  refine ⟨P,hp,a,b,c,d,hd,bad,P.face_mass hd,?_,?_,?_⟩
  · rwa [← P.face_mass hd]
  · rw [← P.face_mass hd]
    exact P.facet_le hp hd
  · rw [← P.face_mass hd]
    exact or_iff_not_imp_left.mpr fun e => P.facet_gain21 h hp hd hn (by omega)

assert_kernel_only Tetra.facet_gain21
assert_kernel_only Base.unlisted_small
end Zakharov.Family
