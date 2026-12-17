import TetraStereo.Combinatorics.UniversalMolJointMotion
import Mathlib.FieldTheory.IntermediateField.Basic

/-!
# The field required for a lossless axial word

A single word chosen independently of the coefficient field works
over exactly the fields containing every squared separation and every
oriented volume. Relative to the squared separations, one signed volume
suffices, and its square already belongs to every field of the metric.
The decoded Cartesian coordinates may require further square roots.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Axis
open HexagonStrip HexagonCage
open scoped InnerProductSpace

variable {I : Type}

def Written (K : IntermediateField ℚ ℝ) (w : Word I ℝ) : Prop :=
  w.d ∈ K ∧ w.h ∈ K ∧ (∀ i, w.a i ∈ K) ∧ (∀ i, w.y i ∈ K) ∧ (∀ i, w.z i ∈ K)

variable {K : IntermediateField ℚ ℝ} {w : Word I ℝ} {p : I → V}

theorem Written.invariants (m : Written K w) (hd : 0 < w.d) (hh : 0 < w.h)
    (e : Proper p w.coords) :
    (∀ i j, ‖p i - p j‖^2 ∈ K) ∧ (∀ o i j l, volumeAt o p i j l ∈ K) := by
  obtain ⟨d,h,a,y,z⟩ := m
  constructor
  · intro i j
    rw [((sameShape_iff i _ _).mpr e).1,Word.coords,Word.coords,point_sub,
      ← real_inner_self_eq_norm_sq,point_dot hd hh]
    repeat' first | assumption | apply a | apply y | apply z | apply K.div_mem |
      apply K.add_mem | apply K.mul_mem | apply K.neg_mem
  intro o i j l
  rw [((sameShape_iff o _ _).mpr e).2]
  simp only [volumeAt,Word.coords,point_sub,point_det hd hh]
  simp [det,Matrix.cons_val_two]
  repeat' first | assumption | apply a | apply y | apply z | apply K.div_mem |
    apply K.add_mem | apply K.mul_mem | apply K.neg_mem

theorem metric_inner_mem (m : ∀ i j, ‖p i - p j‖^2 ∈ K) (i j k l : I) :
    ⟪p i - p j, p k - p l⟫_ℝ ∈ K := by
  have eq : ⟪p i - p j, p k - p l⟫_ℝ =
      (‖p i-p l‖^2 + ‖p j-p k‖^2 - ‖p i-p k‖^2 - ‖p j-p l‖^2) / 2 := by
    simp only [norm_sub_sq_real,inner_sub_left,inner_sub_right]
    ring
  rw [eq]
  exact K.div_mem (K.sub_mem (K.sub_mem (K.add_mem (m i l) (m j k)) (m i k)) (m j l))
    (by simp)

theorem volume_product_mem (m : ∀ i j, ‖p i - p j‖^2 ∈ K) (o i j l b r s t : I) :
    volumeAt o p i j l * volumeAt b p r s t ∈ K := by
  rw [volumeAt,volumeAt,HexagonOrbit.mixed_gram]
  repeat' first | apply metric_inner_mem m | apply K.add_mem | apply K.mul_mem | apply K.neg_mem

theorem one_volume (p : I → V) :
    ∃ v : ℝ, (v = 0 ∨ ∃ o i j l, v = volumeAt o p i j l) ∧
      ∀ K : IntermediateField ℚ ℝ, (∀ i j, ‖p i - p j‖^2 ∈ K) →
        v^2 ∈ K ∧ (v ∈ K ↔ ∀ o i j l, volumeAt o p i j l ∈ K) := by
  by_cases h : ∃ o i j l, volumeAt o p i j l ≠ 0
  · obtain ⟨o,i,j,l,ne⟩ := h
    refine ⟨_,.inr ⟨o,i,j,l,rfl⟩,fun K m => ⟨?_,?_,fun all => all o i j l⟩⟩
    · rw [sq]
      exact volume_product_mem m o i j l o i j l
    intro v b r s t
    simpa only [mul_div_cancel_right₀ _ ne] using K.div_mem (volume_product_mem m b r s t o i j l) v
  push Not at h
  exact ⟨0,.inl rfl,fun K _ => ⟨by simp,fun _ o i j l => by rw [h]; exact K.zero_mem,
    fun _ => K.zero_mem⟩⟩

assert_kernel_only Written.invariants
assert_kernel_only metric_inner_mem
assert_kernel_only volume_product_mem
assert_kernel_only one_volume

private theorem field_from_edge (r o : I) (ne : p r ≠ p o) :
    ∃ w : Word I ℝ, 0 < w.d ∧ 0 < w.h ∧ Proper p w.coords ∧
      ∀ K : IntermediateField ℚ ℝ, (∀ i j, ‖p i-p j‖^2 ∈ K) →
        (∀ b i j l, volumeAt b p i j l ∈ K) → Written K w := by
  let x := fun i => p i-p o
  let d := ‖x r‖^2
  let a := fun i => ⟪x r,x i⟫_ℝ
  let G := fun i j => g (x r) (x i) (x j)
  let H := fun i j => det (x r) (x i) (x j)
  have hd : 0 < d := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ne))
  have c : Coherent d G H := coherent (x r) x
  have e : Reads d a G H (x r) x := ⟨rfl,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  have gm (K : IntermediateField ℚ ℝ) (m : ∀ i j, ‖p i-p j‖^2 ∈ K) (i j : I) :
      G i j ∈ K := K.sub_mem (K.mul_mem (m r o) (metric_inner_mem m i o j o))
        (K.mul_mem (metric_inner_mem m r o i o) (metric_inner_mem m r o j o))
  by_cases pos : ∃ i, 0 < G i i
  · obtain ⟨t,ht⟩ := pos
    refine ⟨⟨d,G t t,a,G t,H t⟩,hd,ht,Reads.proper (p o) hd e ((c.row t ht).decode hd a),?_⟩
    exact fun K m v => ⟨m r o,gm K m t t,fun i => metric_inner_mem m r o i o,gm K m t,v o r t⟩
  push Not at pos
  have f : Factor d G H 1 (fun _ => 0) (fun _ => 0) := by
    refine ⟨one_pos,fun i j => ?_⟩
    simpa using c.flat hd i j (le_antisymm (pos i) (c.diag i))
  refine ⟨⟨d,1,a,fun _ => 0,fun _ => 0⟩,hd,one_pos,Reads.proper (p o) hd e (f.decode hd a),?_⟩
  exact fun K m _ => ⟨m r o,K.one_mem,fun i => metric_inner_mem m r o i o,
    fun _ => K.zero_mem,fun _ => K.zero_mem⟩

/-- A common encoding for every possible choice of coefficient field,
including empty, constant and collinear configurations. -/
theorem universal_word (p : I → V) :
    ∃ w : Word I ℝ, 0 < w.d ∧ 0 < w.h ∧ Proper p w.coords ∧
      ∀ K : IntermediateField ℚ ℝ, Written K w ↔
        (∀ i j, ‖p i-p j‖^2 ∈ K) ∧ (∀ o i j l, volumeAt o p i j l ∈ K) := by
  by_cases same : ∀ i j, p i = p j
  · let w : Word I ℝ := ⟨1,1,fun _ => 0,fun _ => 0,fun _ => 0⟩
    have eq : Proper p w.coords := by
      cases isEmpty_or_nonempty I
      · exact ⟨LinearIsometryEquiv.refl ℝ V,0,fun _ _ _ => rfl,fun i => isEmptyElim i⟩
      obtain ⟨o⟩ := ‹Nonempty I›
      apply (sameShape_iff o _ _).mp
      have z (i : I) : w.coords i = 0 := point_zero 1 1
      constructor
      · intro i j
        rw [same i j,z,z,sub_self,sub_self]
      intro i j k
      simp only [volumeAt,same i o,same j o,same k o,z,sub_self]
    exact ⟨w,one_pos,one_pos,eq,fun K => ⟨fun h => h.invariants one_pos one_pos eq,
      fun _ => ⟨K.one_mem,K.one_mem,fun _ => K.zero_mem,fun _ => K.zero_mem,fun _ => K.zero_mem⟩⟩⟩
  push Not at same
  obtain ⟨r,o,ne⟩ := same
  obtain ⟨w,hd,hh,e,over⟩ := field_from_edge r o ne
  exact ⟨w,hd,hh,e,fun K => ⟨fun h => h.invariants hd hh e,fun h => over K h.1 h.2⟩⟩

theorem written_iff (K : IntermediateField ℚ ℝ) (p : I → V) :
    (∃ w : Word I ℝ, 0 < w.d ∧ 0 < w.h ∧ Written K w ∧ Proper p w.coords) ↔
    (∀ i j, ‖p i - p j‖^2 ∈ K) ∧ (∀ o i j l, volumeAt o p i j l ∈ K) := by
  constructor
  · rintro ⟨w,hd,hh,m,e⟩
    exact m.invariants hd hh e
  intro h
  obtain ⟨w,hd,hh,e,b⟩ := universal_word p
  exact ⟨w,hd,hh,(b K).mpr h,e⟩

assert_kernel_only universal_word
assert_kernel_only written_iff

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Axis
