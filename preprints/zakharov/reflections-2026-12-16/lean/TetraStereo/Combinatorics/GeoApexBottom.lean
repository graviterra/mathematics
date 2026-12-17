import TetraStereo.Combinatorics.GeoApexCover
import TetraStereo.Combinatorics.GeoProjectRank
import TetraStereo.Combinatorics.GeoPlaneBase

/-!
# Rank four on the bottom face

An integral multiple of the height is a global normal. Compress the
21 labels at height zero by removing this normal. Full rank of the
compressed family forces a second gain on this face.
-/
namespace Zakharov.Cover
open Finset Family Ten
open scoped Classical
variable {n : ℕ} {f : Family 5 n} {B : Base f 3} {Y : Configuration (Fin n) 3}

theorem floor_gain (hp : Pulls B Y) (bot : bottom Y = 21)
    (top : pop Y (site10 2) = 4)
    (full : ∀ g : Family 4 21, ∀ k, Base g k → k = 4) :
    f.TwoGain B.b (floorFace Y) := by
  let I := floorFace Y
  have size : mass I = 21 := (mass_filter (fun i => Y i 2 = 0)).trans bot
  obtain ⟨j,hj,_⟩ := apex_label top
  obtain ⟨m,c,hm,a,ha⟩ := height_gen hp
  dsimp only at ha
  let v := fun i => c + ∑ l, a l * B.b l i
  have hv : f.Global v := B.affine a c
  have hz (i) (hi : I i) : v i = 0 := by
    change Y i 2 = 0 at hi
    exact (ha i trivial).symm.trans (by rw [hi,mul_zero])
  have away : ∃ i, v i ≠ 0 := by
    refine ⟨j,?_⟩
    unfold v
    rw [←ha j trivial,hj]
    exact mul_ne_zero hm (by decide)
  obtain ⟨g,he⟩ := cut_at (d:=4) hv hz away (by omega)
  obtain ⟨k,⟨R⟩⟩ := g.integral_base ⟨0,by omega⟩
  refine rank_cut_two R he (B.span_total hv) hz away ?_
  have general (m : ℕ) (e : m = 21) : ∀ g : Family 4 m, ∀ k, Base g k → k = 4 := by
    subst m
    exact full
  rw [general _ size g k R]
  decide

assert_kernel_only floor_gain
end Zakharov.Cover
