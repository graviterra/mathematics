import TetraStereo.Combinatorics.ShortLastCenter
import TetraStereo.Combinatorics.SmallSpatialChart

/-! # Population bounds for rational flats of a bounded root at one prime -/
namespace Zakharov.Last
open Finset Family EmptySimplexPacking
open scoped Classical

variable {n t d r p : ℕ} [Fact p.Prime]

/-- Any integral affine coordinates of a support generated over the rationals
by r parameters can be recovered, on that support, from r modular parameters.
There is no assumption on the denominators or on the size of p. -/
theorem zero_test {S : Finset (Fin n)} (o : Fin S.card)
    (g : Fin S.card ≃ ↥S) (b : Fin t → Row (Fin n)) (v : Fin r → Row (Fin n))
    (h : ∀ l, Generated (fun i j => v j i) (fun i => i ∈ S) (b l)) :
    ∃ z : Fin r → Fin S.card → ZMod p, ∀ a : Fin p → Fin S.card,
      (∀ j, ∑ q, z j (a q) = 0) →
      ∀ l, ∑ q, (b l (g (a q)).val : ZMod p) = 0 := by
  obtain ⟨z,hz⟩ := axis_rows (p:=p) o (fun l i => b l (g i).val)
    (fun j i => v j (g i).val) (fun l => by
      obtain ⟨m,c,hm,u,hu⟩ := h l
      exact ⟨m,c,hm,u,fun i _ => hu _ (g i).property⟩)
  refine ⟨z,fun a ha l => ?_⟩
  obtain ⟨u,e⟩ := hz l
  simp only [fun q => e (a q),sum_add_distrib]
  rw [sum_comm]
  simp [← mul_sum,ha,nsmul_eq_mul]

theorem flat_prime {X : Fin n → Fin (t+d) → ZMod p} (hX : Hollow p X)
    {A : Matrix (Fin (t+1)) (Fin n) ℤ} (ha : Short.Rows 126 A) (hp : Short.cost 126 t < p)
    (hf : ∀ i, Short.affine X (A.row i))
    {b : Fin t → Row (Fin n)}
    (gen : ∀ j : Fin t, ∃ c : ℤ, ∃ a : Fin t → ℤ, ∀ i,
        A j.succ i = c + ∑ l, a l * b l i)
    (S : Finset (Fin n)) (v : Fin r → Row (Fin n))
    (h : ∀ l, Generated (fun i j => v j i) (fun i => i ∈ S) (b l)) :
    S.card ≤ weak p (d+r) := by
  by_cases he : S.card = 0
  · exact he.trans_le (Nat.zero_le _)
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hi := ShortMinors.independent_mod A _ ha.bound ha.independent
    ((Short.product 126 t).trans_lt hp)
  obtain ⟨Y,hy⟩ := many_fields (d:=t) (e:=d) X (fun j i => (A j.succ i : ZMod p))
    (fun j => hf j.succ) (fun c u e => by
      have hz := Fintype.linearIndependent_iff.mp hi (Fin.cons c u) (by
        funext i
        simpa [Fin.sum_univ_succ,sum_apply,Matrix.row,ha.one] using e i)
      exact ⟨hz 0,fun l => hz l.succ⟩)
  let g : Fin S.card ≃ ↥S := S.equivFin.symm
  let i (a : Fin S.card) := (g a).val
  obtain ⟨z,hz⟩ := zero_test (p:=p) ⟨0,Nat.pos_of_ne_zero he⟩ g b v h
  let u (a : Fin S.card) : Fin (d+r) → ZMod p := Fin.append (fun l => Y l (i a)) (fun l => z l a)
  apply (Short.wSizes_iff Fact.out).mp
  refine ⟨u,?_⟩
  intro a eq s w
  apply g.injective
  apply Subtype.ext
  apply hX (fun q => i (a q)) _ s w
  have hY (l : Fin d) : ∑ q, Y l (i (a q)) = 0 := by
    simpa [u,sum_apply] using congrFun eq (Fin.castAdd r l)
  have hv (l : Fin r) : ∑ q, z l (a q) = 0 := by
    simpa [u,sum_apply] using congrFun eq (Fin.natAdd d l)
  have hA (l : Fin t) : ∑ q, (A l.succ (i (a q)) : ZMod p) = 0 := by
    obtain ⟨c,m,e⟩ := gen l
    simp only [e,Int.cast_add,Int.cast_sum,Int.cast_mul,sum_add_distrib]
    rw [sum_comm]
    simp [i,← mul_sum,hz a hv,nsmul_eq_mul]
  funext l
  obtain ⟨u',c,w',ew⟩ := hy (fun i => X i l)
    ⟨0,fun j => if j = l then 1 else 0,fun i => by simp⟩
  simp only [sum_apply,Pi.zero_apply,ew,sum_add_distrib]
  rw [sum_comm, sum_comm (s := univ) (t := univ)
    (f := fun q j => w' j * (A j.succ (i (a q)) : ZMod p))]
  simp [← mul_sum,hA,hY,nsmul_eq_mul]

assert_kernel_only zero_test
assert_kernel_only flat_prime
end Zakharov.Last
