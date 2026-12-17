import TetraStereo.Combinatorics.TwoSite

/-! # Four-dimensional sections in the prime field

An equation for a maximal support can pick up additional vertices under
reduction. This causes no difficulty. Assign each covered vertex to the
first reduced equation on which it vanishes.
-/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n p : ℕ} {b : Fin 5 → Row (Fin n)} {F G H : Finset (Fin n)}
  {q r s : Fin 5 → ℤ}
variable [Fact p.Prime] {v : Fin n → Space p 5} {S : Finset (Fin n)}

def Section (v : Fin n → Space p 5) (f : Fin n → ZMod p) : Prop :=
  ∃ a : ZMod p, ∃ u : Space p 5, (∃ t, u t ≠ 0) ∧
    ∀ i, f i = a + ∑ j, u j * v i j

theorem section_of_peak [NeZero n] (ho : HollowImage b) (h : Peak b S) :
    ∃ f : Fin n → ZMod p, Section (cloud p b) f ∧ ∀ i ∈ S, f i = 0 := by
  obtain ⟨z,hz⟩ := h.1
  obtain ⟨u,ne,eq⟩ := normal (p:=p) ho hz
  let a := ∑ j, u j * (z j : ZMod p)
  refine ⟨fun i => -a + ∑ j, u j * (b j i : ZMod p),⟨-a,u,ne,fun i => rfl⟩,?_⟩
  intro i hi
  dsimp only
  rw [eq i hi]
  exact neg_add_cancel a

theorem Section.project {f : Fin n → ZMod p} (hf : Section v f)
    (hv : Hollow p v) (van : ∀ i ∈ S, f i = 0) :
    ∃ r : Fin 4 → Fin 5, Hollow p (fun i : ↥S => fun j => v i.val (r j)) := by
  obtain ⟨a,u,⟨k,hk⟩,eq⟩ := hf
  refine ⟨k.succAbove,?_⟩
  intro t ht i j
  apply Subtype.ext
  apply hv (fun l => (t l).val) _ i j
  have hz (s : Fin 4) : ∑ l, v (t l).val (k.succAbove s) = 0 := by
    simpa only [sum_apply,Pi.zero_apply] using congrFun ht s
  have sum0 (l) : ∑ j, u j * v (t l).val j = -a :=
    eq_neg_of_add_eq_zero_right ((eq _).symm.trans (van _ (t l).property))
  have dot : ∑ j, u j * (∑ l, v (t l).val j) = 0 := by
    simp only [mul_sum]
    rw [sum_comm]
    simp [sum0,nsmul_eq_mul]
  rw [Fin.sum_univ_succAbove _ k] at dot
  simp only [hz,mul_zero,sum_const_zero,add_zero] at dot
  funext l
  simp only [sum_apply,Pi.zero_apply]
  by_cases e : l = k
  · subst l
    exact (mul_eq_zero.mp dot).resolve_left hk
  obtain ⟨s,rfl⟩ := Fin.exists_succAbove_eq e
  exact hz s

theorem Section.mul {f w : Fin n → ZMod p} {d : ℤ} (hf : Section v f)
    (hw : Kills v w (d+1)) : Kills v (fun i => w i * f i) d := by
  obtain ⟨a,u,_,eq⟩ := hf
  intro l hl
  have ex (i) : w i * f i * mon l (v i) =
      a * (w i * mon l (v i)) + ∑ j, u j * (w i * mon (j::l) (v i)) := by
    rw [eq,mul_add,add_mul,mul_sum,sum_mul]
    simp only [mon,List.map_cons,List.prod_cons]
    ring_nf
  simp only [ex,sum_add_distrib,←mul_sum,hw l (by omega),mul_zero,zero_add]
  rw [sum_comm]
  exact sum_eq_zero fun j _ => by rw [←mul_sum,hw (j::l) (by simp;omega),mul_zero]

omit [Fact p.Prime] in
theorem kill_project {w : Fin n → ZMod p} {d : ℤ} (hw : Kills v w d)
    (hz : ∀ i, i ∉ S → w i = 0) (r : Fin 4 → Fin 5) :
    Kills (fun i : ↥S => fun j => v i.val (r j)) (fun i => w i.val) d := by
  intro l hl
  have eq := on_support S (fun i => w i * mon (l.map r) (v i))
    (fun i hi => by simp [hz i hi])
  simpa only [mon,List.map_map,Function.comp_def] using
    eq.trans (hw (l.map r) (by simpa using hl))

assert_kernel_only Section.project
assert_kernel_only Section.mul
assert_kernel_only kill_project
end Zakharov.Lattice
