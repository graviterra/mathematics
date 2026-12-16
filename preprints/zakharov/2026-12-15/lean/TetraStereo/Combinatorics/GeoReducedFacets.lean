import TetraStereo.Combinatorics.GeoReducedRational
import TetraStereo.Combinatorics.GeoActualPlane

/-!
# Localizing a comparison at an edge or a unique face centre

When a comparison lives on exactly one facet, integrality and positivity
force its three remaining barycentric averages all to equal one. This
detects the needed patch even if the centre site is unoccupied.
-/
namespace Zakharov.Family.Tetra
open Finset Face
open scoped Classical
variable {n : ℕ} {f : Family 5 n} {B : Base f 3}

def facePoint (j k : I) : ℤ := if k = j then 0 else 1

def core (P : Tetra B) (j : I) := reduced (tetraCoord P.c) (facePoint j)

def active (P : Tetra B) (j : I) := ∃ w, Centred (tetraCoord P.c) (facePoint j) w

theorem core_gain (P : Tetra B) (hp : Cover.Pulls B P.coord) (j : I) (h : P.active j) :
    f.PatchGain B.b (P.core j) := by
  refine B.reduced_gain (tetraCoord P.c) (facePoint j) ?_ h
  intro l
  obtain ⟨m,c,hm,a,ha⟩ := P.all_coords hp l
  exact ⟨m,c,hm,a,fun i _ => ha i trivial⟩

theorem core_sub (P : Tetra B) (j : I) (i) (hi : P.core j i) : facet P.c j i := by
  obtain ⟨w,hw,t,rfl⟩ := hi
  have h := hw.2 j
  simp [facePoint] at h
  have nn (u) : 0 ≤ tetraCoord P.c (w.left u) j := Int.natCast_nonneg _
  have le := single_le_sum (s:=univ) (fun u _ => nn u) (mem_univ t)
  rw [h] at le
  unfold tetraCoord at le
  apply Fin.ext
  simp only [Fin.val_zero]
  omega

theorem core_gain_of_cover (P : Tetra B) (hp : Cover.Pulls B P.coord) (j : I)
    (h : P.active j) (all : ∀ i, facet P.c j i → P.core j i) :
    f.PatchGain B.b (facet P.c j) := by
  have he : facet P.c j = P.core j := funext fun i => propext ⟨all i,P.core_sub j i⟩
  rw [he]
  exact P.core_gain hp j h

theorem core_or_edge (P : Tetra B) (w : Comparison (Fin n))
    (hw : ∀ j, w.agrees (B.b j)) :
    (∃ j, Centred (tetraCoord P.c) (facePoint j) w) ∨
    ∃ j k, j ≠ k ∧ w.On (facet P.c j) ∧ w.On (facet P.c k) := by
  obtain ⟨j,hj⟩ := B.facet_cover P.c P.total P.forward w hw
  by_cases other : ∃ k, j ≠ k ∧ w.On (facet P.c k)
  · obtain ⟨k,ne,hk⟩ := other
    exact Or.inr ⟨j,k,ne,hj,hk⟩
  have ag (l) := (P.forward l).agrees (w:=w) (fun _ => trivial) hw
  have nn (l) (t) : 0 ≤ tetraCoord P.c (w.left t) l := Int.natCast_nonneg _
  have bound (l) : (w.len : ℤ) * facePoint j l ≤ ∑ t, tetraCoord P.c (w.left t) l := by
    by_cases eq : l = j
    · rw [facePoint,if_pos eq,mul_zero]
      exact sum_nonneg (fun t _ => nn l t)
    rw [facePoint,if_neg eq,mul_one]
    have no : ¬ w.On (facet P.c l) := fun h => other ⟨l,Ne.symm eq,h⟩
    unfold Comparison.On facet at no
    push_neg at no
    obtain ⟨t,ht⟩ := no
    have pos : 0 < tetraCoord P.c (w.left t) l := by unfold tetraCoord; omega
    have positive := sum_pos' (s:=univ) (fun t _ => nn l t) ⟨t,mem_univ _,pos⟩
    obtain ⟨z,hz⟩ := (ag l).integral
    change ∑ t, tetraCoord P.c (w.left t) l = (w.len:ℤ)*z at hz
    rw [hz] at positive ⊢
    have hz' := Int.add_one_le_of_lt (pos_of_mul_pos_right positive (Int.natCast_nonneg _))
    simpa using mul_le_mul_of_nonneg_left hz' (Int.natCast_nonneg w.len)
  refine Or.inl ⟨j,ag,fun l => ?_⟩
  by_contra ne
  have lt := sum_lt_sum (s:=univ) (fun k _ => bound k)
    ⟨l,mem_univ _,lt_of_le_of_ne (bound l) (Ne.symm ne)⟩
  have total (i) : ∑ k, tetraCoord P.c i k = 3 := by
    unfold tetraCoord
    exact_mod_cast P.total i
  have fp : ∑ k, facePoint j k = 3 := by fin_cases j <;> decide +kernel
  rw [← mul_sum,fp,sum_comm (f:=fun k t => tetraCoord P.c (w.left t) k)] at lt
  simp only [total,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at lt
  exact (lt_irrefl _) lt

assert_kernel_only core_gain
assert_kernel_only core_sub
assert_kernel_only core_gain_of_cover
assert_kernel_only core_or_edge
end Zakharov.Family.Tetra
