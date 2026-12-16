import TetraStereo.Combinatorics.LatticeLocal

/-! # Coding a potential exterior coefficient by cubic and affine moments

A nonzero coefficient at one safe label forces the two-slot contraction
to be diagonal and nonsingular on every safe row. The restriction of
a vector of weights to those rows can then be recovered from only 62
field elements, regardless of how many other labels were added.
-/
namespace Zakharov.Lattice
open Finset EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {ι κ : Type} [Fintype ι] [Fintype κ] {p : ℕ}

abbrev CubeTests := Sym (Option (Fin 5)) 3

def cubics (v : ι → Space p 5) (w : ι → ZMod p) (l : CubeTests) :=
  ∑ i, w i * (l.val.map (fun j => Option.elim j 1 (v i))).prod

theorem cube_diff {v : ι → Space p 5} {w u : ι → ZMod p} (he : cubics v w = cubics v u) :
    Kills v (w - u) 4 := by
  intro l hl
  let t : CubeTests :=
    ⟨(↑(l.map some) : Multiset (Option (Fin 5))) +
      Multiset.replicate (3-l.length) none, by simp; omega⟩
  have h := congrFun he t
  simp [cubics,t,List.map_map,Function.comp_def] at h
  simp only [Pi.sub_apply,sub_mul,sum_sub_distrib,mon,h,sub_self]

theorem affine_five {d : ℤ} {f : Space p 5 → ZMod p} (hf : Low d f) (hd : d ≤ 1) :
    ∃ a : ZMod p × Space p 5, ∀ x, f x = a.1 + ∑ j, a.2 j * x j := by
  induction hf with
  | zero d => exact ⟨(0,0),fun x => by simp⟩
  | constant hd c => exact ⟨(c,0),fun x => by simp⟩
  | add _ _ ih jh =>
    obtain ⟨u,hu⟩ := ih hd
    obtain ⟨t,ht⟩ := jh hd
    refine ⟨u+t,fun x => ?_⟩
    dsimp only
    rw [hu,ht]
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,add_mul,sum_add_distrib]
    ring
  | @step d f i hf _ =>
    refine ⟨(0,fun j => if j=i then f 0 else 0),fun x => ?_⟩
    dsimp only
    rw [(low_const hf (by omega) x 0).1]
    simp [mul_comm]

variable [Fact p.Prime]

/-- A certificate that at most m extra label values suffice to determine
any cubic dependence vanishing outside a set. -/
def Defect (v : ι → Space p 5) (S : Finset ι) (m : ℕ) : Prop :=
  ∃ E : Finset ι, E.card ≤ m ∧ ∀ w : ι → ZMod p, Kills v w 4 →
    (∀ i, i ∉ S → w i = 0) → (∀ i ∈ E, w i = 0) → ∀ i, w i = 0

theorem defect_localize {V : κ → Space p 5} {v : ι → Space p 5} {S : Finset ι}
    {m : ℕ} (defect : Defect v S m) (big : 62 + m < Fintype.card ι)
    (a : ι ↪ κ) (matchV : ∀ i, v i = V (a i))
    (safe : ∀ i, i ∉ S → Safe V (a i)) {h : κ → ZMod p} (kill : Kills V h 5)
    {z : κ} (hz : Safe V z) : h z = 0 := by
  by_contra nz
  obtain ⟨E,le,det⟩ := defect
  have hp := (Fact.out : p.Prime).two_le
  have h5 : Kills V h (↑(5 : ℕ)) := kill
  let B := (shift V h)^[p-2] spike
  have non (i) (hi : i ∉ S) : B (v i + v i) ≠ 0 := by
    have eq := (low_const (low_iterate h5 (p-1)) (by ring_nf; omega) (V (a i)) (V z)).1
    rw [hz.diagonal,show p-1=p-2+1 by omega,Function.iterate_succ_apply',shift] at eq
    rw [sum_eq_single_of_mem (a i) (mem_univ _) (fun j _ hj => by
      rw [(safe i hi).off hj.symm,mul_zero])] at eq
    rw [matchV]
    intro e
    exact (pow_ne_zero _ nz) ((eq.symm.trans (by unfold B at e; rw [e,mul_zero])))
  have diag (i) (hi : i ∉ S) (w : ι → ZMod p) :
      shift v w B (v i) = w i * B (v i + v i) := by
    unfold shift
    apply sum_eq_single_of_mem i (mem_univ _)
    intro j _ hj
    rw [matchV,matchV]
    exact mul_eq_zero_of_right _ ((safe i hi).off (a.injective.ne hj.symm) h)
  let pick (t : CubeTests → ZMod p) :=
    if e : ∃ w, cubics v w = t then Classical.choose e else 0
  have same (w : ι → ZMod p) : cubics v w = cubics v (pick (cubics v w)) := by
    have ex : ∃ u, cubics v u = cubics v w := ⟨w,rfl⟩
    simp only [pick,dif_pos ex]
    exact (Classical.choose_spec ex).symm
  have code (w : ι → ZMod p) := affine_five
    (degree_drop (low_iterate h5 (p-2)) (cube_diff (same w))) (by ring_nf; omega)
  choose c hc using code
  have inj : Function.Injective (fun w => (cubics v w,c w,fun i : ↥E => w i.val)) := by
    intro w u eq
    obtain ⟨hm,hc',he⟩ : cubics v w = cubics v u ∧ c w = c u ∧
        (fun i : ↥E => w i.val) = (fun i : ↥E => u i.val) := by simpa using eq
    have off (i) (hi : i ∉ S) : (w-u) i = 0 := by
      have ha := hc w (v i)
      rw [hc', ← hc u (v i),diag i hi,diag i hi,hm] at ha
      exact sub_eq_zero.mpr (sub_left_inj.mp (mul_right_cancel₀ (non i hi) ha))
    funext i
    exact sub_eq_zero.mp (det _ (cube_diff hm) off
      (fun j hj => sub_eq_zero.mpr (congrFun he ⟨j,hj⟩)) i)
  have size := Fintype.card_le_of_injective _ inj
  have count : Fintype.card CubeTests = 56 := by
    unfold CubeTests
    rw [Sym.card_sym_eq_choose,Fintype.card_option,Fintype.card_fin]
    decide
  simp only [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,
    ZMod.card,count,←pow_succ',←pow_add] at size
  have := (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp size
  omega

assert_kernel_only defect_localize
end Zakharov.Lattice
