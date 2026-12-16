import TetraStereo.Combinatorics.LeapGermTest
import TetraStereo.Combinatorics.UniversalPoseRelaxRead

/-! # Direct realization in the common-normal reading language

The comparison using slot 1 is omitted on just the selected grid ring.
Every axis and every other signed carrier remains compulsory.
-/
namespace TetraStereo.Combinatorics.Universal.LeapGerm
open HexagonStrip Twist
open scoped InnerProductSpace
noncomputable section

variable {n : ℕ} {v : ℚ}

def site (k : Option (Fin n)) : Site (Option (Fin n) × Fin 8) :=
  ⟨(k,0),(k,1),(k,5),(k,6),(k,2),(k,7)⟩

def reading (k : Option (Fin n)) : Pose.Relax.Reading (Option (Fin n) × Fin 8) :=
  ⟨⟨site k,.Z⟩,121/225,4/9,true⟩

def positions (n : ℕ) (v : ℚ) (u : Option (Fin n) × Fin 8) : V :=
  lift (pose n v u.1 u.2)

theorem rays_eq (k : Option (Fin n)) (j : Fin 4) :
    (site k).normals .Z (positions n v) j = ray (pose n v k) j := by
  fin_cases j <;> rfl

theorem holds_iff (v : ℚ) (k : Option (Fin n)) (m : V) :
    (reading k).Holds (positions n v) m ↔
      ‖m‖^2 = 1 ∧ Axial (bond (pose n v k)) m ∧ ∀ j, Strict (ray (pose n v k) j) m := by
  have e : positions n v (site k).b - positions n v (site k).a = bond (pose n v k) := rfl
  simp only [reading,Pose.Relax.Reading.Holds,Pose.Relax.Accepts,e,rays_eq,if_true,
    Rat.cast_div,Rat.cast_ofNat,Axial,Strict]
  tauto

def Omit (v : ℚ) (i : Fin n) (m : V) : Prop :=
  ‖m‖^2 = 1 ∧ ∀ k : Option (Fin n),
    Axial (positions n v (site k).b - positions n v (site k).a) m ∧
    ∀ j : Fin 4, (k,j) ≠ (some i,1) → Strict ((site k).normals .Z (positions n v) j) m

theorem infeasible (hn : 3 ≤ n) (h : Window n v) :
    ¬ ∃ m : V, ∀ k : Option (Fin n), (reading k).Holds (positions n v) m := by
  rintro ⟨m,hh⟩
  obtain ⟨u,a,g⟩ := (holds_iff _ _ _).mp (hh none)
  change Axial (bond anchor) m at a
  have e : Strict (ray anchor 0) m := g 0
  rw [anchor_bond,anchor_iff] at a
  rw [anchor_ray,x_iff] at e
  apply impossible hn h ((unit_iff m).mp u) a.2 e
  intro i
  have q := ((holds_iff _ _ _).mp (hh (some i))).2.2 1
  rw [grid_ray,if_pos rfl,tilt_iff] at q
  exact q

theorem single_omission (hn : 3 ≤ n) (h : Window n v) (i : Fin n) :
    ∃ m : V, Omit v i m := by
  obtain ⟨P,s,z,x,t⟩ := omit_tilt hn h i
  refine ⟨direction P,(unit_iff _).mpr (by rw [rescale]; exact s.1),fun k => ?_⟩
  change Axial (bond (pose n v k)) _ ∧ _
  cases k with
  | none =>
    change Axial (bond anchor) _ ∧ _
    refine ⟨by rw [anchor_bond,anchor_iff,rescale,z]; norm_num,fun j _ => ?_⟩
    rw [rays_eq]
    change Strict (ray anchor j) _
    rw [anchor_ray,x_iff,rescale]
    exact x
  | some k =>
    rw [grid_bond]
    refine ⟨tangent_safe _ _ (by rw [rescale]; exact s),fun j ne => ?_⟩
    rw [rays_eq,grid_ray]
    split
    · next eq =>
        rw [tilt_iff,rescale]
        exact t k (fun e => ne (by rw [e,eq]))
    · rw [z_iff,rescale,z]; norm_num

/-- Every deletion witness fails the omitted strict test. The common
direction still satisfies the other slots and all axes. -/
theorem omitted_fails (hn : 3 ≤ n) (h : Window n v) (i : Fin n) {m : V}
    (hm : Omit v i m) : ¬ Strict ((site (some i)).normals .Z (positions n v) 1) m := by
  intro pass
  apply infeasible hn h
  refine ⟨m,fun k => (holds_iff _ _ _).mpr ⟨hm.1,(hm.2 k).1,fun j => ?_⟩⟩
  rw [← rays_eq]
  by_cases e : (k,j) = (some i,(1:Fin 4))
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact pass
  exact (hm.2 k).2 j e

assert_kernel_only holds_iff
assert_kernel_only infeasible
assert_kernel_only single_omission
assert_kernel_only omitted_fails
end
end TetraStereo.Combinatorics.Universal.LeapGerm
