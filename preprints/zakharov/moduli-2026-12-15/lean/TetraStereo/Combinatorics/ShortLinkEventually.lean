import TetraStereo.Combinatorics.ShortLinkCounts

/-!
# One comparison obstructs every sufficiently large modulus

Assign each signed term to an occurrence of its label on the left.
For n = q * len + t, occurrence i gets q + t * b i copies. This is
strictly positive once q dominates the bounded signed correction.
-/
namespace Zakharov.Link
open Finset EmptySimplexPacking

theorem comparison_eventually {ι : Type} {d : ℕ} {X : Configuration ι d}
    (w : Comparison ι) (hw : ∀ j, w.agrees (fun i => X i j)) :
    ∃ M : ℕ, ∀ n ≥ M, ¬ Hollow n (reduce n X) := by
  obtain ⟨i,j,ne⟩ := w.mixed
  have hl : 0 < w.len := Nat.zero_lt_of_lt i.isLt
  choose f hf using w.support
  let b (k : Fin w.len) : ℤ := ∑ s, if f s = k then w.coeff s else 0
  let B := ∑ k, (b k).natAbs
  refine ⟨(w.len*B+1)*w.len,fun n hn h => ?_⟩
  let q := n / w.len
  let t := n % w.len
  have hq : w.len*B+1 ≤ q := (Nat.le_div_iff_mul_le hl).mpr hn
  have ht : t ≤ w.len := (Nat.mod_lt n hl).le
  have div : (t : ℤ) + w.len * (q : ℤ) = n := by
    exact_mod_cast Nat.mod_add_div n w.len
  have pos (k) : 0 < (q:ℤ) + t*b k := by
    have bound : ((t:ℤ)*b k).natAbs ≤ w.len*B := by
      rw [Int.natAbs_mul,Int.natAbs_natCast]
      exact Nat.mul_le_mul ht (single_le_sum (f:=fun k => (b k).natAbs)
        (fun _ _ => Nat.zero_le _) (mem_univ k))
    omega
  let m (k) := ((q:ℤ) + t*b k).toNat
  have mp (k) : 0 < m k := by unfold m; have := pos k; omega
  have eval (u : ι → ℤ) (hu : w.agrees u) :
      ∑ k, (m k : ℤ)*u (w.left k) = (n:ℤ) * ∑ s, w.coeff s * u (w.right s) := by
    have collapse : ∑ k, b k * u (w.left k) = ∑ s, w.coeff s * u (w.right s) := by
      simp only [b,sum_mul,ite_mul,zero_mul]
      rw [sum_comm]
      simp [hf]
    simp only [m,Int.toNat_of_nonneg (pos _).le,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
    rw [collapse,hu]
    linear_combination (∑ s, w.coeff s * u (w.right s)) * div
  have total : ∑ k, m k = n := by
    have h1 := eval (fun _ => 1) (w.constant 1)
    simp only [mul_one,w.mass] at h1
    exact_mod_cast h1
  have hc : Fintype.card (Fin n) = Fintype.card (Σ k, Fin (m k)) := by
    simp [Fintype.card_sigma,total]
  let e := Fintype.equivOfCardEq hc
  let a (k) := w.left (e k).1
  have hz : ∑ k, reduce n X (a k) = 0 := by
    funext l
    have hz' : ((∑ k, (m k : ℤ) * X (w.left k) l : ℤ) : ZMod n) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨_,eval _ (hw l)⟩
    rw [sum_apply]
    calc
      _ = ∑ s : (Σ k, Fin (m k)), (X (w.left s.1) l : ZMod n) :=
        Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = _ := by simpa [Fintype.sum_sigma,nsmul_eq_mul] using hz'
  apply ne
  simpa [a] using h a hz (e.symm ⟨i,⟨0,mp i⟩⟩) (e.symm ⟨j,⟨0,mp j⟩⟩)

theorem unit_recurs {r d : ℕ} {X : Configuration (Fin r) d}
    (h : ∀ M : ℕ, ∃ n ≥ M, Hollow n (reduce n X)) : UnitConfig X := by
  intro w hw
  obtain ⟨M,stop⟩ := comparison_eventually w hw
  obtain ⟨n,hn,hX⟩ := h M
  exact stop n hn hX

assert_kernel_only comparison_eventually
assert_kernel_only unit_recurs
#print axioms Zakharov.Link.unit_recurs
end Zakharov.Link
