import TetraStereo.Combinatorics.ShortExactWide
import TetraStereo.Combinatorics.ShortExactBinary
import TetraStereo.Combinatorics.ShortExactSideChart

/-!
# A pinned three-level coordinate forces a binary splitting row

It survives saturation of the terminal rows, so a hollow line cannot
carry it. A wide plane would force one of its extreme levels to have
at most four labels. The residual two-level case gives the split.
-/
namespace Zakharov.Transport.Trio
open Finset Last Family Family.Plane
variable {n t q : ℕ} [Fact q.Prime]

theorem get_binary (hq : 2^1048576 < q) {Y : Fin n → Fin 4 → ZMod q}
    (hy : EmptySimplexPacking.Hollow q Y) {A : Matrix (Fin (t+1)) (Fin n) ℤ}
    (hr : Root Y A) (low : t ≤ 2) (x : Row (Fin n))
    (xm : (fun i => (x i : ℚ)) ∈ integralRows A) (lo : ∀ i, 0 ≤ x i ∧ x i ≤ 2)
    (xa : ∃ i, x i = 0) (xb : ∃ i, x i = 1) (xc : ∃ i, x i = 2)
    (sm : #(univ.filter fun i => x i = 1) ≤ 8 →
      5 ≤ #(univ.filter fun i => x i = 0) ∧ 5 ≤ #(univ.filter fun i => x i = 2))
    (big : 17 ≤ n) :
    ∃ R : Row (Fin n), (fun i => (R i : ℚ)) ∈ integralRows A ∧
      (∀ i, R i = 0 ∨ R i = 1) ∧
      ∀ a t : ℤ, (univ.filter (fun i => R i = a ∧ x i = t)).card ≤ 4 := by
  have lim := small_cost_prime hq (show t ≤ 6 by clear hq; omega)
  have h₂ := two (p:=q)
  obtain ⟨k,hk,b,full,ho,hm,gen⟩ := saturated_projection xa.choose hr.1 hr.2.1
  have hi : 2 ≤ k := by
    by_contra! small
    obtain ⟨l,i,j,_,vals⟩ := hollow_line xa.choose (by clear hq; omega) ho
    obtain rfl : k = 1 := by have := l.isLt; clear hq; omega
    obtain ⟨c,a,ha⟩ := gen x xm
    have two_val (r) : x r = x i ∨ x r = x j := by
      have h := vals r
      rw [show l = 0 from Subsingleton.elim _ _] at h
      simp only [ha,Fin.sum_univ_one]
      exact h.imp (fun e => by rw [e]) (fun e => by rw [e])
    obtain ⟨r,hr'⟩ := xa
    obtain ⟨s,hs⟩ := xb
    obtain ⟨u,hu⟩ := xc
    have := two_val r
    have := two_val s
    have := two_val u
    clear hq
    omega
  obtain rfl : t = 2 := by clear hq; omega
  obtain rfl : k = 2 := by clear hq; omega
  by_cases w : Wide (b 0) (b 1)
  case neg => exact binary hq hy hr b full hm w x xm xa xb xc
  have fiber (S : Finset (Fin n)) (z : Fin 2 → ℤ)
      (hz : ∀ i ∈ S, ∀ l, b l i = z l) : S.card ≤ 4 := by
    rw [← h₂]
    exact count_fiber (d:=2) hy hr.1 lim hr.2.2 gen S z hz
  have count : 4 < #(univ.image fun i l => b l i) := by
    have le := card_le_mul_card_image (f:=fun i l => b l i) univ 4 fun z _ =>
      fiber _ z fun i hi => congrFun (mem_filter.mp hi).2
    rw [card_univ,Fintype.card_fin] at le
    clear hq
    omega
  obtain ⟨u,v,fr,tri,_⟩ := classify b ho count w
  have fm : Form (b 0) (b 1) x := by
    obtain ⟨c,a,ha⟩ := gen x xm
    exact ⟨a 0,a 1,c,fun i => by rw [ha,Fin.sum_univ_two]; ring⟩
  exfalso
  refine wide_impossible tri ?_ (fm.comp fr.xform fr.yform) lo xa xc sm
  intro u v
  obtain ⟨a,c,r,eq⟩ := fr.xform
  obtain ⟨w,g,s,eq'⟩ := fr.yform
  apply fiber _ ![a*u+c*v+r,w*u+g*v+s]
  intro i hi l
  obtain ⟨hxi,hyi⟩ := (mem_filter.mp hi).2
  fin_cases l
  · change b 0 i = a*u+c*v+r
    rw [eq,hxi,hyi]
  · change b 1 i = w*u+g*v+s
    rw [eq',hxi,hyi]

assert_kernel_only get_binary
end Zakharov.Transport.Trio
