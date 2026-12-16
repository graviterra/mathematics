import TetraStereo.ZakharovEdel

/-!
# Two free arguments in dimension five

A direct proof of the five-dimensional bound from Wu and Peng,
using the translation filtration. A nontrivial quartic relation would
give a diagonal kernel of degree five. Encode a weighting by its
quadratic moments and a quadratic correction. These cost 21 entries each.
-/

namespace Zakharov.MomentFive
open EmptySimplex.Contraction EmptySimplexPacking Finset
variable {p n : ℕ}

abbrev Quad := Sym (Option (Fin 5)) 2

def ev (l : Quad) (x : Space p 5) : ZMod p :=
  (l.val.map (fun i ↦ Option.elim i 1 x)).prod

def pack (l : List (Fin 5)) (h : l.length ≤ 2) : Quad :=
  ⟨(↑(l.map some) : Multiset (Option (Fin 5))) +
    Multiset.replicate (2-l.length) none, by simp; omega⟩

theorem packed (l : List (Fin 5)) (h : l.length ≤ 2) (x : Space p 5) :
    ev (pack l h) x = mon l x := by
  simp [ev, pack, mon, List.map_map, Function.comp_def]

theorem writeLow {d : ℤ} {f : Space p 5 → ZMod p} (hf : Low d f)
    (l : List (Fin 5)) (hl : d + l.length ≤ 2) :
    ∃ a : Quad → ZMod p, ∀ x, mon l x * f x = ∑ q, a q * ev q x := by
  classical
  induction hf generalizing l with
  | zero => exact ⟨0, by simp⟩
  | constant hd c =>
    have h : l.length ≤ 2 := by omega
    refine ⟨fun q => if q = pack l h then c else 0, fun x => ?_⟩
    simp [packed,mul_comm]
  | add _ _ ih jh =>
    obtain ⟨a,ha⟩ := ih l hl
    obtain ⟨b,hb⟩ := jh l hl
    exact ⟨a+b, fun x => by simp only [mul_add,ha,hb,Pi.add_apply,add_mul,sum_add_distrib]⟩
  | @step d f i _ ih =>
    obtain ⟨a,ha⟩ := ih (i :: l) (by simp; omega)
    refine ⟨a, fun x => ?_⟩
    rw [← ha]
    simp only [mon,List.map_cons,List.prod_cons]
    ring

variable {v : Fin n → Space p 5}

def moments (v : Fin n → Space p 5) (w : Fin n → ZMod p) (q : Quad) :=
  ∑ i, w i * ev q (v i)

theorem diffKills {w u : Fin n → ZMod p} (he : moments v w = moments v u) :
    Kills v (w - u) 3 := by
  intro l hl
  have h := congrFun he (pack l (by omega))
  simp only [moments, packed] at h
  simp only [Pi.sub_apply,sub_mul,sum_sub_distrib,h,sub_self]

variable [Fact p.Prime]

/-- Rank at most 42 for a diagonal evaluation of a translated quintic. -/
theorem diagonal_bound {F : Space p 5 → ZMod p} {d : ℤ} (low : Low d F) (hd : d ≤ 5)
    (off : ∀ i j, i ≠ j → F (v i + v j) = 0)
    (onDiag : ∀ i, F (v i + v i) ≠ 0) : n ≤ 42 := by
  classical
  let pick : (Quad → ZMod p) → (Fin n → ZMod p) :=
    fun a => if h : ∃ w, moments v w = a then Classical.choose h else 0
  have picked (w : Fin n → ZMod p) : moments v (pick (moments v w)) = moments v w := by
    have h : ∃ u, moments v u = moments v w := ⟨w,rfl⟩
    simp only [pick,dif_pos h]
    exact Classical.choose_spec h
  have code (w : Fin n → ZMod p) : ∃ a : Quad → ZMod p, ∀ x,
      shift v (w - pick (moments v w)) F x = ∑ q, a q * ev q x := by
    obtain ⟨a,ha⟩ := writeLow (degree_drop low (diffKills (picked w).symm)) [] (by simp; omega)
    exact ⟨a, fun x => by simpa [mon] using ha x⟩
  choose c hc using code
  have diagValue (w : Fin n → ZMod p) (i) : shift v w F (v i) = w i * F (v i + v i) := by
    unfold shift
    exact sum_eq_single_of_mem i (mem_univ _) fun j _ h => by rw [off i j (Ne.symm h),mul_zero]
  have inj : Function.Injective (fun w => (moments v w,c w)) := by
    intro w u eq
    have h := congrArg Prod.fst eq
    have g := congrArg Prod.snd eq
    change moments v w = moments v u at h
    change c w = c u at g
    funext i
    have lhs := hc w (v i)
    rw [g, ← hc u (v i),diagValue,diagValue,h] at lhs
    exact sub_left_inj.mp (mul_right_cancel₀ (onDiag i) lhs)
  have le := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,ZMod.card,← pow_add] at le
  have l := (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp le
  have size : Fintype.card Quad = 21 := by
    unfold Quad
    rw [Sym.card_sym_eq_choose,Fintype.card_option,Fintype.card_fin]
    decide
  simpa only [size] using l


theorem contracted_off (hv : Hollow p v) (w : Fin n → ZMod p)
    (i j : Fin n) (ne : i ≠ j) :
    (shift v w)^[p-2] spike (v i + v j) = 0 := by
  rw [expand]
  apply sum_eq_zero
  intro t _
  suffices v i + v j + ∑ z, v (t z) ≠ 0 by rw [spike_off this,mul_zero]
  intro hz
  have h₂ := (Fact.out : p.Prime).two_le
  have hv' : Hollow (p-2+1+1) v := by rw [show p-2+1+1=p by omega]; exact hv
  let z : Fin (p-2+1+1) → Fin n := Fin.cons i (Fin.cons j t)
  have hs : ∑ k, v (z k) = 0 := by
    simpa only [z,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,← add_assoc] using hz
  exact ne (by simpa [z] using hv' z hs 0 (Fin.succ 0))

theorem relation_bound (hv : Hollow p v) {w : Fin n → ZMod p}
    (kill : Kills v w 5) (nz : w ≠ 0) : n ≤ 42 := by
  have h₂ := (Fact.out : p.Prime).two_le
  have h5 : Kills v w (↑(5 : ℕ)) := kill
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
  have hval (j : Fin n) : (shift v w)^[p-1] spike (v j) ≠ 0 := by
    have h := low_iterate h5 (p-1)
    have eq := (low_const h (by ring_nf; omega) (v j) (v i)).1
    rw [eq,diag hv]
    exact pow_ne_zero _ hi
  apply diagonal_bound (v := v) (low_iterate h5 (p-2)) _ (contracted_off hv w)
  · intro j hj
    apply hval j
    rw [show p-1=p-2+1 by omega, Function.iterate_succ_apply', shift]
    apply sum_eq_zero
    intro k _
    by_cases e : k = j
    · rw [e,hj,mul_zero]
    · rw [contracted_off hv w _ _ (Ne.symm e),mul_zero]
  · omega

theorem quartic_injection (hv : Hollow p v) (large : 42 < n) :
    Function.Injective (fun w : Fin n → ZMod p ↦
      fun l : Tests 5 ↦ ∑ i, w i * evalTest l (v i)) := by
  intro w w' eq
  have kill : Kills v (w - w') 5 := by
    intro l hl
    have hlt : l.length < 5 := by omega
    have he := congrFun eq (padded l hlt)
    simp only [eval_padded] at he
    simp only [Pi.sub_apply,sub_mul,sum_sub_distrib,he,sub_self]
  by_contra ne
  exact large.not_ge (relation_bound hv kill (sub_ne_zero.mpr ne))

theorem size (hv : Hollow p v) : n ≤ 126 := by
  by_cases large : 42 < n
  · have le := Fintype.card_le_of_injective _ (quartic_injection hv large)
    simp only [Fintype.card_fun,ZMod.card,Fintype.card_fin] at le
    have l := (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp le
    have ct : Fintype.card (Tests 5) = 126 := by
      unfold Tests
      rw [Sym.card_sym_eq_choose,Fintype.card_option,Fintype.card_fin]
      decide
    rwa [ct] at l
  · omega

omit [Fact p.Prime] in
theorem weak_bound_five (hp : p.Prime) : weak p 5 ≤ 126 := by
  letI := Fact.mk hp
  obtain ⟨_,X⟩ := weakAttained hp 5
  exact size X

theorem lattice_bound_five : L 5 ≤ 126 := by
  obtain ⟨B,hB⟩ := eventual_lower 5
  obtain ⟨q,hq,pr⟩ := Nat.exists_infinite_primes B
  exact (hB q hq pr).trans (weak_bound_five pr)

assert_kernel_only relation_bound
assert_kernel_only quartic_injection
assert_kernel_only weak_bound_five
assert_kernel_only lattice_bound_five
#print axioms Zakharov.MomentFive.lattice_bound_five
end Zakharov.MomentFive
