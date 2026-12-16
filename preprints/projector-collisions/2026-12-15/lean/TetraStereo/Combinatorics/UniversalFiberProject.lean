import TetraStereo.Combinatorics.UniversalFiberElim

/-! # Joint scalar reconstruction over the field of the measured squares -/
namespace TetraStereo.Combinatorics.Universal.Patch.Fiber.FM
open HexagonStrip

variable {n : ℕ}

def reduce : {n : ℕ} → List (Cut n) → List (Cut 0)
  | 0,L => L
  | _+1,L => reduce (project L)

def Region (L : List (Cut n)) (v : V) :=
  ∀ r ∈ reduce L, Rel r.strict 0 (r.form.val v)

theorem project_region (L : List (Cut (n+1))) (v : V) :
    Region L v ↔ Region (project L) v := by
  unfold Region
  rw [reduce]

theorem scale_iff (L : List (Cut n)) (v : V) {c : ℝ} (hc : c ≠ 0) :
    Region L (c • v) ↔ Region L v := by
  have pos := sq_pos_of_ne_zero hc
  simp only [Region,Form.hom]
  apply forall_congr'
  intro r
  apply forall_congr'
  intro _
  unfold Rel
  split
  · exact (mul_pos_iff_of_pos_left pos)
  exact (mul_nonneg_iff_of_pos_left pos)

theorem necessity (L : List (Cut n)) (v : V) (t : Fin n → ℝ) (h : Fits L v t) :
    Region L v := by
  induction n with
  | zero => simpa only [Region,reduce,Fits,Cut.value,Finset.univ_eq_empty,
      Finset.sum_empty,add_zero] using h
  | succ n ih =>
    have eq : Fin.cons (t 0) (fun i : Fin n => t i.succ) = t := by
      funext i
      exact Fin.cases (by simp) (fun j => by simp) i
    rw [project_region]
    exact ih (project L) _ (forward v _ (t 0) L (by rw [eq]; exact h))

theorem in_field (L : List (Cut n)) (v : V) (K : Subfield ℝ)
    (hf : ∀ r ∈ L, r.form.val v ∈ K) (h : Region L v) :
    ∃ t : Fin n → ℝ, (∀ i, t i ∈ K) ∧ Fits L v t := by
  induction n with
  | zero =>
    refine ⟨fun _ => 0,fun _ => K.zero_mem,?_⟩
    simpa only [Region,reduce,Fits,Cut.value,Finset.univ_eq_empty,Finset.sum_empty,add_zero] using h
  | succ n ih =>
    have he (r : Cut (n+1)) (hr : r ∈ L) : (edge r).form.val v ∈ K :=
      K.mul_mem (SubfieldClass.ratCast_mem K _) (hf r hr)
    have fields : ∀ r ∈ project L, r.form.val v ∈ K := by
      simp only [project,List.forall_mem_append,List.forall_mem_map,List.forall_mem_flatMap,
        positive,negative,List.mem_filter]
      exact ⟨fun r hr => hf r hr.1,fun r hr s hs =>
        K.add_mem (he s hs.1) (K.mul_mem (SubfieldClass.ratCast_mem K _) (he r hr.1))⟩
    obtain ⟨t,ht,fit⟩ := ih _ fields ((project_region L v).mp h)
    have hv : ∀ r ∈ L, (edge r).value v t ∈ K := fun r hr => K.add_mem (he r hr)
      (K.sum_mem fun i _ => K.mul_mem (SubfieldClass.ratCast_mem K _) (ht i))
    obtain ⟨x,hx,p⟩ := backward v t _ fit K hv
    exact ⟨Fin.cons x t,fun i => Fin.cases (by simpa) (fun j => by simpa using ht j) i,p⟩

theorem exact_iff (L : List (Cut n)) (v : V) :
    Region L v ↔ ∃ t, Fits L v t := by
  constructor
  · intro h
    obtain ⟨t,_,ht⟩ := in_field L v ⊤ (fun _ _ => trivial) h
    exact ⟨t,ht⟩
  exact fun ⟨t,ht⟩ => necessity L v t ht

assert_kernel_only scale_iff
assert_kernel_only necessity
assert_kernel_only in_field
assert_kernel_only exact_iff
end TetraStereo.Combinatorics.Universal.Patch.Fiber.FM
