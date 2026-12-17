import TetraStereo.Combinatorics.RatioSupport

/-! # Two-slot duality turns coordinatewise multiplication into affine readings -/
namespace Zakharov.Ratio
open Finset EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {ι : Type} [Fintype ι] {p : ℕ} [Fact p.Prime]
  {v : ι → Space p 4} {q : Space p 4} {w h : ι → ZMod p}

theorem affine_of_low {d : ℤ} {f : Space p 4 → ZMod p} (hf : Low d f) (hd : d ≤ 1) :
    ∃ c : ZMod p, ∃ b : Space p 4, ∀ x, f x = c + read b x := by
  induction hf with
  | zero d => exact ⟨0,0,fun x => by simp [read]⟩
  | constant hd c => exact ⟨c,0,fun x => by simp [read]⟩
  | add _ _ ih jh =>
    obtain ⟨c,u,hu⟩ := ih hd
    obtain ⟨d,t,ht⟩ := jh hd
    exact ⟨c+d,u+t,fun x => by
      dsimp only
      rw [hu,ht]
      simp only [read,Pi.add_apply,add_mul,sum_add_distrib]
      ring⟩
  | @step d f i hf _ =>
    refine ⟨0,fun j => if j=i then f 0 else 0,fun x => ?_⟩
    dsimp only
    rw [(low_const hf (by omega) x 0).1]
    simp [read,mul_comm]

theorem two_slot (hv : Hollow p v) (kill : Kills v h 4) (full : ∀ i, h i ≠ 0)
    {u : ι → ZMod p} (ku : Kills v u 3) :
    ∃ c : ZMod p, ∃ a : Space p 4, ∀ i, h i * (c + read a (v i)) = u i := by
  let B := (shift v h)^[p-2] spike
  have hp := (Fact.out : p.Prime).two_le
  have off (i j : ι) (ne : i ≠ j) : B (v i + v j) = 0 := by
    unfold B
    rw [expand]
    apply sum_eq_zero
    intro t _
    suffices v i + v j + ∑ z, v (t z) ≠ 0 by rw [spike_off this,mul_zero]
    intro hz
    have hv' : Hollow (p-2+1+1) v := by rw [show p-2+1+1=p by omega]; exact hv
    let z : Fin (p-2+1+1) → ι := Fin.cons i (Fin.cons j t)
    have hs : ∑ k, v (z k) = 0 := by
      simpa only [z,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,←add_assoc] using hz
    exact ne (by simpa [z] using hv' z hs 0 (Fin.succ 0))
  have atLabel (a : ι → ZMod p) (i) : shift v a B (v i) = a i * B (v i + v i) := by
    unfold shift
    exact sum_eq_single_of_mem i (mem_univ _) fun j _ ne => by rw [off i j ne.symm,mul_zero]
  have onDiag (i) : h i * B (v i + v i) = 1 := by
    rw [←atLabel]
    have eq := diag hv h i
    rw [ZMod.pow_card_sub_one_eq_one (full i)] at eq
    rw [show p-1=p-2+1 by omega,Function.iterate_succ_apply'] at eq
    exact eq
  obtain ⟨c,a,ha⟩ := affine_of_low (degree_drop (low_iterate kill (p-2)) ku)
    (by ring_nf; omega)
  refine ⟨c,a,fun i => ?_⟩
  rw [←ha]
  change h i * shift v u B (v i) = u i
  rw [atLabel,mul_left_comm,onDiag,mul_one]

theorem Eval.action (hw : Eval v q w) (hv : Hollow p v)
    (kill : Kills v h 4) (full : ∀ i, h i ≠ 0) (b : Space p 4) :
    ∃ c : ZMod p, ∃ a : Space p 4, ∀ i, h i * (c + read a (v i)) =
        w i * (read b (v i) - read b q) := by
  apply two_slot hv kill full
  intro l hl
  have cell (j : Fin 4) : ∑ i, w i * ((b j * v i j - b j * q j) * mon l (v i)) = 0 := by
    have h1 := hw (j :: l) (by simp; omega)
    have h2 := hw l (by omega)
    simp only [mon,List.map_cons,List.prod_cons] at h1 h2 ⊢
    simp only [sub_mul,mul_sub,mul_assoc,mul_left_comm (w _) (b j),
      mul_left_comm (w _) (q j),sum_sub_distrib,←mul_sum,h1,h2,sub_self]
  simp only [read,←sum_sub_distrib,mul_assoc,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_eq_zero fun j _ => cell j

assert_kernel_only two_slot
assert_kernel_only Eval.action
end Zakharov.Ratio
