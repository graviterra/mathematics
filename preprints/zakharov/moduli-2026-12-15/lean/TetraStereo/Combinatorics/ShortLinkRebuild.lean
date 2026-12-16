import TetraStereo.Combinatorics.ShortLinkModel
import TetraStereo.Combinatorics.ShortLinkThrough

/-!
# Reconstructing a bounded integral witness on 48 labels

A small generating family for the rational kernel permits the same
choice of coordinates at all sufficiently rough moduli.
-/
namespace Zakharov.Link
open Short Last EmptySimplexPacking Finset
variable {I : Type} [Fintype I] {p : ℕ} [Fact p.Prime]

theorem rebuild (hp : 2^1048576 < p) {X : Fin 48 → Fin 5 → ZMod p}
    (hx : Hollow p X) {A : Matrix I (Fin 48) ℤ} (h : Equations X A)
    (F : Finset (Fin 48 → ℤ)) (hb : ∀ v ∈ F, ∀ j, (v j).natAbs ≤ 2^130000)
    (hs : Submodule.span ℚ ((fun v : Fin 48 → ℤ => fun j => (v j : ℚ)) ''
      (F : Set (Fin 48 → ℤ))) = LinearMap.ker (A.map (Int.castRingHom ℚ)).mulVecLin) :
    ∃ Y : Configuration (Fin 48) 5, (∀ i j, (Y i j).natAbs ≤ 2^130000) ∧
      UnitConfig Y ∧ ∀ n, Large n → Hollow n (reduce n Y) := by
  have keep := compatible_prime (A:=A) hp (by simp) h.1
  let B := A.map (Int.castRingHom ℚ)
  let U := LinearMap.ker B.mulVecLin
  have h1 : (fun _ => 1) ∈ U := by
    apply LinearMap.mem_ker.mpr
    funext i
    change ∑ j, B i j * 1 = 0
    simpa [B,Matrix.map_apply] using congrArg (Int.cast (R:=ℚ)) (h.2.1 i)
  have hd : Module.finrank ℚ U ≤ 6 := by
    have le := h.2.2.2
    rw [keep.1] at le
    have eq := B.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card] at eq
    change Fintype.card (Fin 48) ≤ Module.finrank ℚ (LinearMap.range B.mulVecLin) + 6 at le
    unfold U
    omega
  obtain ⟨Y,bd,gen⟩ := small_model U h1 hd F hb hs
  have tr : RowsTransfer X (fun i j => (Y i j : ℚ)) := by
    intro H _ f r hr ha
    obtain ⟨v,he,hv⟩ := (keep.2 H f r hr).mp (h.extend f r ha)
    have vu : v ∈ U := LinearMap.mem_ker.mpr (funext he)
    obtain ⟨c,u,hc⟩ := gen v vu
    exact ⟨c,u,fun i => (hv i).symm.trans (hc (f i))⟩
  obtain ⟨T,ht⟩ := prime_tree hx (by simp : Fintype.card (Fin 48) ≤ 126)
    (cost_lt (d:=4) le_rfl hp)
  have hy := T.unit Y (tr.fit T le_rfl id ht)
  refine ⟨Y,bd,hy,fun n hn => ?_⟩
  exact axes (d:=4) (a:=130000) (b:=130000) (fun i => bd i 0) (fun i j => bd i j.succ)
    hy le_rfl (lt_trans Nat.zero_lt_one hn.1)
    (fun q pr hq => (Last.power (by decide)).trans_lt (hn.2 q pr hq))

assert_kernel_only rebuild
end Zakharov.Link
