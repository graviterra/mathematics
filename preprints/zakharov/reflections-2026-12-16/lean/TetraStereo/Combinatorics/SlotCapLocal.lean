import TetraStereo.Combinatorics.RatioAction
import TetraStereo.Combinatorics.ThreeLayerCap

/-! # Exterior vertices of a four-dimensional array

A nonzero cubic coefficient at one protected label yields a nonsingular
diagonal at all protected labels. Fifteen quadratic readings and five
affine coefficients therefore suffice to encode arbitrary weights on
any subset of those labels. No protection is needed on the complement.
-/
namespace Zakharov.Lattice
open Finset EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ] {p : ℕ} {v : ι → Space p 4}
def Safe4 (v : ι → Space p 4) (i : ι) : Prop :=
  ∀ a : Fin p → ι, ∑ j, v (a j) = 0 → ∀ s, a s = i → ∀ t, a t = i

variable [Fact p.Prime]

theorem Safe4.diagonal {i : ι} (h : Safe4 v i) (w : ι → ZMod p) :
    (shift v w)^[p-1] spike (v i) = w i ^ (p-1) := by
  classical
  have force (k : ℕ) (hk : k+1=p) (t : Fin k → ι) (hz : v i + ∑ j, v (t j) = 0) :
      t = fun _ ↦ i := by
    have hv' : ∀ a : Fin (k+1) → ι, ∑ j, v (a j) = 0 → ∀ s, a s = i → ∀ r, a r = i := by
      rw [hk]; exact h
    have hs : ∑ j, v ((Fin.cons i t : Fin (k+1) → ι) j) = 0 := by
      simpa only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] using hz
    funext j
    simpa only [Fin.cons_succ] using hv' (Fin.cons i t) hs 0 (by simp) j.succ
  rw [expand, sum_eq_single (fun _ ↦ i)]
  · have h0 : v i + (p-1) • v i = 0 := by
      rw [← succ_nsmul', Nat.sub_add_cancel (Fact.out : p.Prime).pos]
      funext j
      simp [nsmul_eq_mul]
    simp only [Finset.sum_const, Finset.prod_const,card_univ,Fintype.card_fin,h0,spike_zero,mul_one]
  · intro t _ ne
    rw [spike_off (fun hz ↦ ne (force _ (Nat.sub_add_cancel (Fact.out : p.Prime).pos) t hz)),
      mul_zero]
  · simp

theorem Safe4.off {i j : ι} (h : Safe4 v i) (ne : i ≠ j) (w : ι → ZMod p) :
    (shift v w)^[p-2] spike (v i + v j) = 0 := by
  rw [expand]
  apply sum_eq_zero
  intro t _
  suffices v i + v j + ∑ z, v (t z) ≠ 0 by rw [spike_off this,mul_zero]
  intro hz
  have h₂ := (Fact.out : p.Prime).two_le
  have hv' : ∀ a : Fin (p-2+1+1) → ι, ∑ k, v (a k) = 0 →
      ∀ s, a s = i → ∀ r, a r = i := by
    rw [show p-2+1+1=p by omega]; exact h
  let z : Fin (p-2+1+1) → ι := Fin.cons i (Fin.cons j t)
  have hs : ∑ k, v (z k) = 0 := by
    simpa only [z,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,← add_assoc] using hz
  exact ne.symm (by simpa [z] using hv' z hs 0 (by simp [z]) (Fin.succ 0))

private abbrev QuadLayer := Sym (Option (Fin 4)) 2

private def q_read (v : ι → Space p 4) (w : ι → ZMod p) (q : QuadLayer) :=
  ∑ i, w i * (q.val.map (fun j => Option.elim j 1 (v i))).prod

private theorem q_diff {w t : ι → ZMod p} (he : q_read v w = q_read v t) :
    Kills v (w - t) 3 := by
  intro l hl
  let q : QuadLayer := ⟨(↑(l.map some) : Multiset (Option (Fin 4))) +
    Multiset.replicate (2-l.length) none, by simp; omega⟩
  have eq : ∑ i, w i * mon l (v i) = ∑ i, t i * mon l (v i) := by
    simpa [q,q_read,mon,List.map_map,Function.comp_def] using congrFun he q
  simp only [Pi.sub_apply,sub_mul,sum_sub_distrib,eq,sub_self]

theorem localize4 {w : ι → ZMod p} (kill : Kills v w 4)
    (a : κ ↪ ι) (safe : ∀ i, Safe4 v (a i)) (many : 20 < Fintype.card κ)
    {i : ι} (hi : Safe4 v i) : w i = 0 := by
  by_contra nz
  have hp := (Fact.out : p.Prime).two_le
  let B := (shift v w)^[p-2] spike
  let V := v ∘ a
  have non (j : κ) : B (V j + V j) ≠ 0 := by
    have eq := (low_const (low_iterate kill (p-1)) (by ring_nf; omega) (v (a j)) (v i)).1
    rw [hi.diagonal,show p-1=p-2+1 by omega,Function.iterate_succ_apply',shift] at eq
    rw [sum_eq_single_of_mem (a j) (mem_univ _) (fun k _ hk => by
      rw [(safe j).off hk.symm,mul_zero])] at eq
    intro e
    exact (pow_ne_zero _ nz) (eq.symm.trans (mul_eq_zero_of_right _ e))
  have diag (j : κ) (u : κ → ZMod p) :
      shift V u B (V j) = u j * B (V j + V j) := by
    unfold shift
    apply sum_eq_single_of_mem j (mem_univ _)
    intro k _ ne
    exact mul_eq_zero_of_right _ ((safe j).off (a.injective.ne ne.symm) w)
  let pick (x : QuadLayer → ZMod p) :=
    if e : ∃ u, q_read V u = x then Classical.choose e else 0
  have same (u : κ → ZMod p) : q_read V u = q_read V (pick (q_read V u)) := by
    have ex : ∃ t, q_read V t = q_read V u := ⟨u,rfl⟩
    simp only [pick,dif_pos ex]
    exact (Classical.choose_spec ex).symm
  choose c b hb using fun u => Ratio.affine_of_low
    (degree_drop (low_iterate kill (p-2)) (q_diff (same u))) (by ring_nf; omega)
  have inj : Function.Injective (fun u => (q_read V u,c u,b u)) := by
    intro u t e
    obtain ⟨m,r,s⟩ : q_read V u = q_read V t ∧ c u = c t ∧ b u = b t := by simpa using e
    funext j
    have eq := hb u (V j)
    rw [r,s,← hb t] at eq
    change shift V _ B _ = shift V _ B _ at eq
    rw [diag,diag,m] at eq
    exact sub_left_inj.mp (mul_right_cancel₀ (non j) eq)
  have le := Fintype.card_le_of_injective _ inj
  have num : Fintype.card QuadLayer = 15 := by
    unfold QuadLayer
    rw [Sym.card_sym_eq_choose,Fintype.card_option,Fintype.card_fin]
    decide
  simp only [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,num,ZMod.card,
    ←pow_succ',←pow_add] at le
  have lt := (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp le
  omega

assert_kernel_only localize4
#print axioms Zakharov.Lattice.localize4
end Zakharov.Lattice
