import TetraStereo.KernelOnly
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Field.ZMod

/-!
# Transfer through a single polynomial pivot

A nonzero reduced pivot and small integer resultants suffice. The guard G
is completely arbitrary. Geometric construction and height estimates are
separate from this algebraic statement.
-/

namespace Zakharov.PivotTransfer
open Polynomial
variable {p : ℕ} [Fact p.Prime]

private theorem factor {F : ℤ[X]} {u : ZMod p}
    (hn : F.map (Int.castRingHom (ZMod p)) ≠ 0)
    (he : (F.map (Int.castRingHom (ZMod p))).eval u = 0) :
    ∃ q : ℤ[X], q ∣ F ∧ Irreducible q ∧ q.natDegree ≠ 0 ∧
      (q.map (Int.castRingHom (ZMod p))).eval u = 0 := by
  induction F using WfDvdMonoid.induction_on_irreducible with
  | zero => simp at hn
  | unit f hf =>
    exact ((hf.map ((evalRingHom u).comp (mapRingHom (Int.castRingHom (ZMod p))))).ne_zero he).elim
  | mul a i _ hi ih =>
    rw [Polynomial.map_mul, eval_mul] at he
    rw [Polynomial.map_mul] at hn
    rcases mul_eq_zero.mp he with h|h
    · refine ⟨i, dvd_mul_right _ _, hi, ?_, h⟩
      intro h0
      have hi0 := eq_C_of_natDegree_eq_zero h0
      rw [hi0, map_C, eval_C] at h
      exact hn (by rw [hi0, map_C, h, C_0, zero_mul])
    · obtain ⟨q,hq,hqi,hqd,hqu⟩ := ih (right_ne_zero_of_mul hn) h
      exact ⟨q,hq.trans (dvd_mul_left _ _),hqi,hqd,hqu⟩

private theorem common {q f : ℤ[X]} {u : ZMod p}
    (hi : Irreducible q) (hd : q.natDegree ≠ 0)
    (hq : (q.map (Int.castRingHom (ZMod p))).eval u = 0)
    (hf : (f.map (Int.castRingHom (ZMod p))).eval u = 0)
    (hs : (q.resultant f).natAbs < p) :
    q.map (Int.castRingHom ℚ) ∣ f.map (Int.castRingHom ℚ) := by
  obtain ⟨a,b,_,_,e⟩ := exists_mul_add_mul_eq_C_resultant q f le_rfl le_rfl (Or.inl hd)
  have H := congrArg (fun g : ℤ[X] => (g.map (Int.castRingHom (ZMod p))).eval u) e
  have hz : ((q.resultant f : ℤ) : ZMod p) = 0 := by simpa [hq,hf] using H.symm
  have h0 : q.resultant f = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    ((CharP.intCast_eq_zero_iff (ZMod p) p _).mp hz) (by simpa using hs)
  have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  apply ((IsPrimitive.Int.irreducible_iff_irreducible_map_cast (hi.isPrimitive hd)).mp hi
    ).dvd_iff_not_isCoprime.mpr
  suffices resultant (q.map (Int.castRingHom ℚ)) (f.map (Int.castRingHom ℚ)) = 0 from
    (resultant_eq_zero_iff.mp this).2
  rw [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj,
      resultant_map_map,h0,map_zero]

theorem transfer {ι : Type*} (K : Type*) [Field K] [Algebra ℚ K] [IsAlgClosed K]
    (F : ι → ℤ[X]) (G : ℤ[X]) (u : ZMod p) (j : ι)
    (hn : (F j).map (Int.castRingHom (ZMod p)) ≠ 0)
    (he : ∀ i, ((F i).map (Int.castRingHom (ZMod p))).eval u = 0)
    (hg : (G.map (Int.castRingHom (ZMod p))).eval u ≠ 0)
    (hs : ∀ q : ℤ[X], q ∣ F j → Irreducible q → q.natDegree ≠ 0 →
      ∀ i, (q.resultant (F i)).natAbs < p) :
    ∃ t : K, (∀ i, aeval t ((F i).map (Int.castRingHom ℚ)) = 0) ∧
      aeval t (G.map (Int.castRingHom ℚ)) ≠ 0 := by
  obtain ⟨q,hq,hi,hd,hu⟩ := factor hn (he j)
  have hp := hi.isPrimitive hd
  have hQ := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hp).mp hi
  have hG : ¬ q ∣ G := by
    rintro ⟨r,rfl⟩
    exact hg (by rw [Polynomial.map_mul,eval_mul,hu,zero_mul])
  have hnG : G ≠ 0 := by rintro rfl; simp at hg
  have hc : IsCoprime (q.map (Int.castRingHom ℚ)) (G.primPart.map (Int.castRingHom ℚ)) :=
    hQ.coprime_iff_not_dvd.mpr (fun h => hG ((hp.dvd_primPart_iff_dvd hnG).mp
      ((IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ hp G.isPrimitive_primPart).mpr h)))
  have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  have hdeg : (q.map (Int.castRingHom ℚ)).degree ≠ 0 := by
    intro h
    exact hd (by rw [← natDegree_map_eq_of_injective hinj q, natDegree, h]; rfl)
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_eval₂_eq_zero (algebraMap ℚ K) _ hdeg
  change aeval t (q.map (Int.castRingHom ℚ)) = 0 at ht
  refine ⟨t,fun i => ?_,?_⟩
  · obtain ⟨r,hr⟩ := common hi hd hu (he i) (hs q hq hi hd i)
    rw [hr,map_mul,ht,zero_mul]
  · have hn' := (aeval_ne_zero_of_isCoprime hc t).resolve_left (not_not.mpr ht)
    have hcont : G.content ≠ 0 := by simpa [content_eq_zero_iff] using hnG
    rw [G.eq_C_content_mul_primPart, Polynomial.map_mul,map_C,map_mul,aeval_C]
    exact mul_ne_zero ((map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr
      ((map_ne_zero_iff _ hinj).mpr hcont)) hn'

assert_kernel_only transfer
#print axioms Zakharov.PivotTransfer.transfer
end Zakharov.PivotTransfer
