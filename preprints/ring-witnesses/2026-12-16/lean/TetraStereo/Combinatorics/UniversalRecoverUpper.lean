import TetraStereo.Combinatorics.UniversalRecoverStride
import TetraStereo.Combinatorics.UniversalRecoverDistance

/-! # Error-tolerant schedules from full and partial coprime blocks -/
namespace TetraStereo.Combinatorics.Universal.Recover

namespace Reading
open Finset Sparse

variable {m p q n s d : ℕ}

def traceOf [NeZero p] (s : ℕ) (u : Fin p → Bool) (i : ℕ) := u (pos p (s*i))

theorem trace_word [NeZero p] (c : p.Coprime s) {u : Fin p → Bool}
    (v : ∃ i j, u i ≠ u j) : Word p (traceOf s u) := by
  have per (i : ℕ) : traceOf s u i = traceOf s u (i % p) := by
    unfold traceOf
    congr 1
    apply Fin.ext
    simp only [pos,Nat.mul_mod_mod]
  have both (b : Bool) : ∃ i ∈ range p, traceOf s u i = b := by
    obtain ⟨a,h⟩ : ∃ a, u a = b := by
      by_contra! h
      obtain ⟨a,l,ne⟩ := v
      have e := h a
      have f := h l
      cases b <;> cases hu : u a <;> cases hv : u l <;> simp_all
    obtain ⟨i,rfl⟩ := onto c a
    exact ⟨i.val,mem_range.mpr i.isLt,h⟩
  obtain ⟨i,hi,e⟩ := both true
  obtain ⟨j,hj,f⟩ := both false
  refine ⟨per,card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,e⟩⟩,?_⟩
  have sub : (range p).filter (fun i => traceOf s u i = true) ⊂ range p :=
    ⟨filter_subset _ _,fun h => by simpa [f] using (mem_filter.mp (h hj)).2⟩
  simpa [weight] using card_lt_card sub

theorem distance_id [NeZero p] [NeZero q] (u : Fin p → Bool) (v : Fin q → Bool) :
    (univ.filter (fun i => u (stride m s p i) ≠ v (stride m s q i))).card =
      mismatch m (traceOf s u) (traceOf s v) := by
  apply card_bij (fun i _ => i.val)
  · exact fun i h => mem_filter.mpr ⟨mem_range.mpr i.isLt,(mem_filter.mp h).2⟩
  · exact fun _ _ _ _ => Fin.ext
  intro i h
  obtain ⟨r,b⟩ := mem_filter.mp h
  exact ⟨⟨i,mem_range.mp r⟩,mem_filter.mpr ⟨mem_univ _,b⟩,rfl⟩

theorem crop [NeZero p] [NeZero q] (a : p.Coprime s) (b : q.Coprime s)
    (pq : p.Coprime q) (pn : p ∣ n) (qn : q ∣ n) (bound : d + (n-m) ≤ gap n p q) :
    Separates d (stride m s p) (stride m s q) := by
  intro u v hu hv
  rw [distance_id]
  have h := bound.trans (lower_gap pq pn qn (trace_word a hu) (trace_word b hv))
  let P (i : ℕ) := traceOf s u i ≠ traceOf s v i
  have sub : (range n).filter P ⊆ (range m).filter P ∪ (range n \ range m) := by
    intro i hi
    by_cases g : i ∈ range m
    · exact mem_union_left _ (mem_filter.mpr ⟨g,(mem_filter.mp hi).2⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_filter.mp hi).1,g⟩)
  have size : (range n \ range m).card = n-m := by
    rcases le_total m n with l|l
    · simp [card_sdiff_of_subset (range_mono l)]
    simp [sdiff_eq_empty_iff_subset.mpr (range_mono l),Nat.sub_eq_zero_of_le l]
  have z := h.trans ((card_le_card sub).trans (card_union_le _ _))
  rw [size] at z
  exact Nat.le_of_add_le_add_right z

theorem hidden_errors [NeZero p] [NeZero s] (a : p.Coprime s) (h : p*d ≤ m) :
    Separates d (stride m s p) (stride m s s) := by
  rintro u v ⟨i,j,ne⟩ _
  obtain ⟨b,nb⟩ : ∃ b, u b ≠ v (pos s 0) := by
    by_contra! h
    exact ne ((h i).trans (h j).symm)
  obtain ⟨r,rfl⟩ := onto a b
  have lt (l : ℕ) (hl : l ∈ range d) : r.val + p*l < m := by
    have e := Nat.mul_le_mul_left p (show l+1 ≤ d from mem_range.mp hl)
    rw [Nat.mul_add,Nat.mul_one] at e
    omega
  let f (l : Fin d) : Fin m := ⟨r.val+p*l.val,lt _ (mem_range.mpr l.isLt)⟩
  have inj : Function.Injective f := by
    intro x y e
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left (NeZero.pos p)
      (Nat.add_left_cancel (congrArg Fin.val e)))
  rw [← Fintype.card_fin d,← card_univ]
  apply card_le_card_of_injOn f _ inj.injOn
  intro l _
  change f l ∈ univ.filter (fun a => u (stride m s p a) ≠ v (stride m s s a))
  rw [mem_filter]
  refine ⟨mem_univ _,?_⟩
  have x : stride m s p (f l) = stride p s p r := by
    apply Fin.ext
    simp [stride,pos,f,Nat.mul_add,← mul_assoc,mul_right_comm s p]
  have y : stride m s s (f l) = pos s 0 := Fin.ext (by simp [stride,pos])
  rwa [x,y]

assert_kernel_only trace_word
assert_kernel_only distance_id
assert_kernel_only crop
assert_kernel_only hidden_errors
end Reading
end TetraStereo.Combinatorics.Universal.Recover
