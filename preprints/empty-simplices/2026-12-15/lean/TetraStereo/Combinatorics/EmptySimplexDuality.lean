import TetraStereo.Combinatorics.EmptySimplexGeometry
import TetraStereo.Combinatorics.EmptySimplexContraction
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Module.ZMod

/-!
# Exact finite duality for arbitrary first-dilation gaps

An injective additive map from a product of t prime fields witnesses p-rank
at least t. Its image may live in a quotient with arbitrary exponent.
-/
namespace EmptySimplex
open Module Finset EmptySimplexPacking
abbrev Vec (p n : ℕ) := Fin n → ZMod p
variable {p n a d t r k : ℕ} [Fact p.Prime]

def RankAtLeast (S : Simplex n) (p t : ℕ) :=
  ∃ f : Vec p t →+ (Fin n → ZMod S.D), Function.Injective f ∧ ∀ z, f z ∈ S.H

def Possible (n a p t : ℕ) := ∃ S : Simplex n, Clear S a ∧ RankAtLeast S p t

theorem vector_exp (x : Vec p n) : p • x = 0 := by
  funext i
  simp [nsmul_eq_mul]

def testMap (v : Fin n → Vec p r) :
    Vec p n →ₗ[ZMod p] (ZMod p × Vec p r) where
  toFun c := (∑ i, c i, ∑ i, c i • v i)
  map_add' c e := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c e := by simp [smul_sum, smul_smul, mul_sum]

theorem safe_kernel {v : Fin n → Vec p r} (h : Safe p k v) :
    High (testMap v).ker.toAddSubgroup (k+1) := by
  intro c hc hn
  have he : (∑ i, c i, ∑ i, c i • v i) = ((0,0) : ZMod p × Vec p r) :=
    LinearMap.mem_ker.mp (show c ∈ (testMap v).ker from hc)
  have hs := Prod.mk.inj he
  obtain ⟨j,hj⟩ := height_integral hs.1
  rw [hj, Nat.mul_comm p]
  by_contra! bad
  have hjk := Nat.lt_of_mul_lt_mul_right bad
  have hz : (∑ i, (c i).val • v i) = 0 := by
    simp only [← Nat.cast_smul_eq_nsmul (R := ZMod p), ZMod.natCast_zmod_val]
    exact hs.2
  have hall := h j (by omega) (fun i ↦ (c i).val) (fun i ↦ (c i).val_lt)
    (hj.trans (Nat.mul_comm _ _)) hz
  exact hn (funext fun i ↦ (ZMod.val_eq_zero _).mp (hall i))


theorem pad_map (ht : t ≤ r) : ∃ f : Vec p t →+ Vec p r, Function.Injective f := by
  let f : Vec p t →+ Vec p r :=
    { toFun := fun z i ↦ if h : i.val < t then z ⟨i.val,h⟩ else 0
      map_zero' := by ext; simp
      map_add' := by
        intro x y
        funext i
        by_cases h : i.val < t <;> simp [h] }
  refine ⟨f, ?_⟩
  intro x y h
  funext i
  have g := congrFun h (Fin.castLE ht i)
  simpa [f, i.isLt] using g

theorem from_labels {v : Fin (d+1) → Vec p r}
    (h : Safe p k v) (hr : t + r ≤ d) : Possible (d+1) (k+1) p t := by
  let L := testMap v
  let S : Simplex (d+1) :=
    { D := p
      pos := (Fact.out : p.Prime).pos
      H := L.ker.toAddSubgroup
      degree := by
        intro c hc
        exact congrArg Prod.fst (LinearMap.mem_ker.mp (show c ∈ L.ker from hc)) }
  let m := finrank (ZMod p) L.ker
  have hm : t ≤ m := by
    have hrank := L.finrank_range_add_finrank_ker
    have hle := L.range.finrank_le
    rw [show finrank (ZMod p) (Vec p (d+1)) = d+1 by simp [Vec]] at hrank
    rw [show finrank (ZMod p) (ZMod p × Vec p r) = 1+r by simp [finrank_prod,Vec]] at hle
    unfold m
    omega
  obtain ⟨u,hu⟩ := pad_map (p := p) hm
  let e : Vec p m ≃ₗ[ZMod p] L.ker :=
    LinearEquiv.ofFinrankEq _ _ (by simp [Vec,m])
  let f := L.ker.subtype.toAddMonoidHom.comp (e.toAddEquiv.toAddMonoidHom.comp u)
  refine ⟨S, (clear_iff S _).mpr (safe_kernel h), f, ?_, ?_⟩
  · exact Subtype.val_injective.comp (e.injective.comp hu)
  · intro z
    exact (e (u z)).property

def tailMap : Vec p (d+1) →ₗ[ZMod p] Vec p d where
  toFun v i := v i.succ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem tail_ext {x y : Vec p (d+1)} (hx : ∑ i, x i = 0) (hy : ∑ i, y i = 0)
    (h : tailMap x = tailMap y) : x = y := by
  rw [Fin.sum_univ_succ] at hx hy
  have ht : (fun i : Fin d ↦ x i.succ) = fun i ↦ y i.succ := h
  rw [ht] at hx
  funext i
  cases i using Fin.cases with
  | zero => exact add_right_cancel (hx.trans hy.symm)
  | succ i => exact congrFun ht i

/-- Delete the dependent first coordinate and quotient by the shortened code. -/
theorem quotient_labels (f : Vec p t →+ Vec p (d+1)) (hf : Function.Injective f)
    (hs : ∀ z, ∑ i, f z i = 0) (hg : ∀ z, z ≠ 0 → (k+1)*p ≤ ∑ i,(f z i).val) :
    t ≤ d ∧ ∃ v : Fin (d+1) → Vec p (d-t), Safe p k v := by
  let g := (tailMap (d := d)).comp (f.toZModLinearMap p)
  have hin : Function.Injective g := fun x y he ↦ hf (tail_ext (hs x) (hs y) he)
  let K := g.range
  have rank : finrank (ZMod p) K = t := by
    simpa [Vec,K] using LinearMap.finrank_range_of_inj hin
  have qrank := K.finrank_quotient_add_finrank
  rw [rank, show finrank (ZMod p) (Vec p d) = d by simp [Vec]] at qrank
  let e : (Vec p d ⧸ K) ≃ₗ[ZMod p] Vec p (d-t) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [show finrank (ZMod p) (Vec p (d-t)) = d-t by simp [Vec]]; omega)
  let b (i : Fin (d+1)) : Vec p d := fun j ↦ if i = j.succ then 1 else 0
  let v := fun i ↦ e (K.mkQ (b i))
  refine ⟨by omega, v, ?_⟩
  intro j hj m hm ht hz
  let c : Vec p (d+1) := fun i ↦ ↑(m i)
  have hc : ∑ i, c i = 0 := by
    simp only [c,← Nat.cast_sum,ht,Nat.cast_mul,ZMod.natCast_self,mul_zero]
  have hmem : tailMap c ∈ K := by
    apply (Submodule.Quotient.mk_eq_zero K).mp
    apply e.injective
    rw [map_zero,← K.mkQ_apply]
    have he : tailMap c = ∑ i, m i • b i := by
      funext l
      simp [Finset.sum_apply,b,tailMap,c]
    simpa only [he,map_sum,map_nsmul,v] using hz
  obtain ⟨z,hz⟩ := LinearMap.mem_range.mp (show tailMap c ∈ g.range from hmem)
  have hc' : f z = c := tail_ext (hs z) hc hz
  have hzero : z = 0 := by
    by_contra hne
    have hl := hg z hne
    rw [hc'] at hl
    have hm' : ∀ i, (c i).val = m i := fun i ↦ ZMod.val_cast_of_lt (hm i)
    simp_rw [hm'] at hl
    rw [ht] at hl
    exact (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le hj)
      (Fact.out : p.Prime).pos)) hl
  intro i
  calc
    m i = (c i).val := (ZMod.val_cast_of_lt (hm i)).symm
    _ = 0 := by rw [← hc', hzero, map_zero]; simp

theorem to_labels (h : Possible (d+1) (k+1) p t) :
    t ≤ d ∧ ∃ v : Fin (d+1) → Vec p (d-t), Safe p k v := by
  obtain ⟨S,hs,f,hf,hm⟩ := h
  let g := descend f vector_exp
  have hg (z : Vec p t) (hz : z ≠ 0) : (k+1)*p ≤ ∑ i,(g z i).val :=
    descend_high hs f vector_exp hf hm hz
  have hi : Function.Injective g := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    by_contra hn
    have hpos := hg x hn
    rw [hx] at hpos
    have hv : (k+1)*p ≤ 0 := by simpa using hpos
    exact (Nat.not_le_of_lt (Nat.mul_pos (Nat.succ_pos k) (Fact.out : p.Prime).pos)) hv
  exact quotient_labels g hi (descend_degree f vector_exp hm) hg

theorem rank_iff_safe :
    Possible (d+1) (k+1) p t ↔ t ≤ d ∧ ∃ v : Fin (d+1) → Vec p (d-t), Safe p k v := by
  refine ⟨to_labels, ?_⟩
  rintro ⟨ht,v,hv⟩
  exact from_labels hv (by omega)

theorem all_layers_bound (h : Possible (d+1) (k+1) p t) :
    (d+1).choose k ≤ 4^(d-t) := by
  obtain ⟨_,v,hv⟩ := to_labels h
  obtain ⟨s,hs,hhol⟩ := packing
    (safe_clean (Fact.out : p.Prime).pos vector_exp hv le_rfl)
    (Fact.out : p.Prime).two_le vector_exp
  simpa only [Fintype.card_coe,hs] using Contraction.weak_bound hhol

assert_kernel_only safe_kernel
assert_kernel_only from_labels
assert_kernel_only quotient_labels
assert_kernel_only to_labels
assert_kernel_only rank_iff_safe
assert_kernel_only all_layers_bound

end EmptySimplex
