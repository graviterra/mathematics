import TetraStereo.Combinatorics.GeoActualLift
/-!
# Necessary restrictions on every model lift

The actual model coordinates are global integer rows by saturation.
Each plane level containing nine labels therefore satisfies the
congruence on every model coordinate. Point and line bounds are
included by the existing parameterized ticket inequality.
-/
namespace Zakharov.Family
open Finset
open scoped Classical
variable {n : ℕ} {g : Family 4 n} {D : Base g 3}
    {Y : Configuration (Fin n) 3}

theorem Base.global_of_rational (D : Base g 3) {r : Row (Fin n)}
    (hr : Generated (fun i k => D.b k i) (fun _ => True) r) : g.Global r := by
  obtain ⟨m,c,hm,t,ht⟩ := hr
  apply saturated hm
  rw [show (fun i => m * r i) = _ from funext (fun i => ht i trivial)]
  exact D.affine t c

theorem model_row (hp : FourCover.Pulls D Y) (j : Fin 3) :
    g.Global (fun i => Y i j) := by
  apply D.global_of_rational
  apply D.free.reverse_generated (Y:=Y) hp
  exact ⟨1,0,one_ne_zero,fun k => if k=j then 1 else 0,fun i _ => by simp⟩

theorem model_affine (hp : FourCover.Pulls D Y) (v : Fin 3 → ℤ) :
    g.Global (fun i => ∑ j, v j*Y i j) := by
  apply D.global_of_rational
  apply D.free.reverse_generated (Y:=Y) hp
  exact ⟨1,0,one_ne_zero,v,fun i _ => by simp⟩

def CutRules (Y : Configuration (Fin n) 3) :=
    (∀ t : Cover.Ticket, t.good →
      #(univ.filter fun i => t.hit (Y i) = true) ≤ FourCover.cap t) ∧
    ∀ (v : Fin 3 → ℤ) (c : ℤ),
      let S := univ.filter fun i => (∑ j, v j * Y i j) = c
      (∃ i, (∑ j, v j * Y i j) ≠ c) → #S ≤ 9 ∧
        (#S = 9 → ∀ j, (3:ℤ) ∣ ∑ i ∈ S, Y i j)

theorem model_rules (h : SolidClassification) (hp : FourCover.Pulls D Y) :
    CutRules Y := by
  constructor
  · intro t ht
    have r := FourCover.flat ht hp
    have h2 : t.d ≤ 2 := (of_decide_eq_true ht).2
    rcases (show t.d = 0 ∨ t.d = 1 ∨ t.d = 2 by omega) with hd|hd|hd
    · simpa [FourCover.cap,hd,L_one] using recurs_le stable_one (by rwa [hd] at r)
    · simpa [FourCover.cap,hd,L_two] using recurs_le stable_two (by rwa [hd] at r)
    · simpa [FourCover.cap,hd] using (recurs_le stable_three (by rwa [hd] at r)).trans (three_eq h).le
  intro v c S away
  obtain ⟨j,hj⟩ := away
  by_cases hem : S.Nonempty
  · obtain ⟨i,hi⟩ := hem
    have hv := model_affine hp v
    have ne : ∑ k, v k * Y j k ≠ ∑ k, v k * Y i k := by
      rw [(mem_filter.mp hi).2]
      exact hj
    refine ⟨(recurs_le stable_three (g.level_recurs hv (i:=j) (k:=i) ne S c
      (fun _ ht => (mem_filter.mp ht).2))).trans (three_eq h).le,?_⟩
    intro size k
    exact level_nine_sum h hv (model_row hp k) (i:=j) (j:=i) ne c size
  · simp [not_nonempty_iff_eq_empty.mp hem]

theorem Tetra.Lift.rules {f : Family 5 n} {B : Base f 3} {P : Tetra B} {d : Face.I}
    (lift : P.Lift d) (h : SolidClassification) :
    let S := facet P.c d
    ∃ sites ∈ Ten.models, ∃ Y : Configuration (Fin (mass S)) 3,
      (∀ i, Y i ∈ sites) ∧ CutRules Y ∧
      ∃ g : Family 4 (mass S), ∃ D : Base g 3, FourCover.Pulls D Y ∧
      ∀ j : Face.I, g.Global (fun i => tetraCoord P.c (inc S i) j) := by
  obtain ⟨g,D,_,_,⟨sites,hs,Y,mem,hp⟩,hj⟩ := lift
  exact ⟨sites,hs,Y,mem,model_rules h (D:=D) hp,g,D,hp,
    fun j => D.global_of_rational (hj j)⟩

assert_kernel_only model_rules
assert_kernel_only Tetra.Lift.rules
end Zakharov.Family
