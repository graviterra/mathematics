import TetraStereo.Combinatorics.ShortTransportNormal

/-!
# Normalized witnesses below the product bound

In the product with a binary coordinate, the compressed four-dimensional
maximizer has a single unrestricted entry per label. Restriction to any
smaller cardinality retains that bound.
-/
namespace Zakharov.Transport
open EmptySimplexPacking Finset

private theorem bit (q : ℕ) :
    Hollow q (fun i : Fin 2 => fun _ : Fin 1 => (i.val : ZMod q)) := by
  obtain ⟨B,hB⟩ := binary_size q
  intro a h i j
  have hz : ∑ k, ((a k).val : ZMod q) = 0 := by
    simpa only [sum_apply,Pi.zero_apply] using congrFun h 0
  apply hB a _ i j
  funext t
  have he (i : Fin 2) : B i t = B 0 t + (i.val : ZMod q)*(B 1 t-B 0 t) := by
    fin_cases i <;> simp
  rw [sum_apply]
  rw [sum_congr rfl (fun k _ => he (a k))]
  rw [sum_add_distrib,← sum_mul,hz]
  simp [nsmul_eq_mul]

set_option exponentiation.threshold 2700 in
theorem normal_double {m r : ℕ} (lo : 43 ≤ m) (hi : m ≤ 126)
    (h : m ≤ 2 * L 4) (hr : m ≤ r) : Normal m r := by
  intro q _ hq _
  obtain ⟨A,hs,ha⟩ := Last.four_model
  have hx := hs.reduce ha (by decide) hq
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin m) ≤ Fintype.card (Fin 2 × Fin (L 4)) by simpa)
  let X (i : Fin m) := Fin.append (fun _ : Fin 1 => ((f i).1.val : ZMod q))
    (reduce q A (f i).2)
  have hollow : Hollow q X := by
    intro a h0 i j
    apply f.injective
    apply Prod.ext
    · apply bit q (fun k => (f (a k)).1) _ i j
      funext t
      simpa only [X,sum_apply,Pi.zero_apply,Fin.append_left] using congrFun h0 (Fin.castAdd 4 t)
    · apply hx (fun k => (f (a k)).2) _ i j
      funext t
      simpa only [X,sum_apply,Pi.zero_apply,Fin.append_right] using congrFun h0 (Fin.natAdd 1 t)
  let e := Fin.castLEEmb hr
  let u (i : Fin m) := reduce q A (f i).2 0
  apply of_hollow (u := Function.extend e u 0) hq (by omega) hi hollow
  intro i j
  change Fin (1+4) at j
  cases j using Fin.addCases (m:=1) (n:=4) with
  | left j =>
    have h1 : (f i).1.val ≤ 1 := by omega
    exact .inl ⟨(f i).1.val,h1.trans (Nat.one_le_pow 2685 2 (by decide)),by simp [X]⟩
  | right j =>
    change Fin (3+1) at j
    cases j using Fin.cases with
    | zero => exact .inr ⟨e i,by simp only [X,u,Fin.append_right,e.injective.extend_apply]⟩
    | succ j => exact .inl ⟨A (f i).2 j.succ,(hs.2 _ _).trans
        (Last.power (by decide : 894 ≤ 2685)),by simp [X,reduce]⟩

assert_kernel_only normal_double
#print axioms Zakharov.Transport.normal_double
end Zakharov.Transport
