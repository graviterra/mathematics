import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two cuts obstruct diagonal reversals of a rational evaluation flag

Fix nonzero rational weights on the integers from zero through N−1. The 2k-dimensional
cut evaluates polynomials of degree below 2k with those weights. The
k-dimensional cut additionally imposes vanishing at the half-integers
k+1/2 through 2k−1/2. Every coordinate reversal with nonzero rational weights loses at least k
dimensions in total at these two cuts, provided N ≥ 4k+1.
-/
namespace Graviterra.WeightedReversal

noncomputable section
open Polynomial Finset Module

abbrev V (N : ℕ) := Fin N → ℚ

variable {N k : ℕ}

def pt (i : Fin N) : ℚ := i.val

def ev (a : V N) : ℚ[X] →ₗ[ℚ] V N where
  toFun p i := a i * p.eval (pt i)
  map_add' p q := by ext; simp [mul_add]
  map_smul' c p := by ext; simp [eval_smul, mul_left_comm]

def flag (k : ℕ) (a : V N) := (degreeLT ℚ k).map (ev a)

def scale (a : V N) (A : ℚ[X]) : V N := fun i => a i * A.eval (pt i)

def common (k : ℕ) (a b : V N) :=
  degreeLT ℚ k ⊓ (flag k b).comap (ev a)

theorem common_le (k : ℕ) (a b : V N) :
    common k a b ≤ degreeLT ℚ k := inf_le_left

instance (k : ℕ) (a b : V N) : FiniteDimensional ℚ (common k a b) :=
  Submodule.finiteDimensional_of_le (common_le k a b)

theorem intersection_le (k : ℕ) (a b : V N) :
    finrank ℚ ↥(flag k a ⊓ flag k b) ≤ finrank ℚ (common k a b) := by
  have he : (common k a b).map (ev a) = flag k a ⊓ flag k b := by
    ext x
    constructor
    · rintro ⟨p, ⟨hp, hq⟩, rfl⟩
      exact ⟨⟨p,hp,rfl⟩, hq⟩
    · rintro ⟨⟨p, hp, rfl⟩, hq⟩
      exact ⟨p, ⟨hp,hq⟩, rfl⟩
  rw [← he]
  exact Submodule.finrank_map_le _ _

theorem unisolvent (p q : ℚ[X]) (hp : p.degree < ↑N) (hq : q.degree < ↑N)
    (h : ∀ i : Fin N, p.eval (pt i) = q.eval (pt i)) : p = q := by
  have hi : Function.Injective (@pt N) := by
    intro i j he
    exact Fin.ext (Nat.cast_injective he)
  exact eq_of_degrees_lt_of_eval_index_eq univ hi.injOn (by simpa using hp) (by simpa using hq)
    (fun i _ => h i)

theorem mul_lt {m : ℕ} {A q : ℚ[X]} (hA : A.natDegree ≤ k) (hq : q ∈ degreeLT ℚ m)
    (hn : k + m ≤ N) : (A * q).degree < ↑N := by
  by_cases h : q = 0
  · simp [h]
  have hq' : q.natDegree < m := (natDegree_lt_iff_degree_lt h).mpr (mem_degreeLT.mp hq)
  apply degree_le_natDegree.trans_lt
  norm_cast
  exact natDegree_mul_le.trans_lt (by omega)

def node (k i : ℕ) : ℚ := (k : ℚ) + i + 1/2
def block (k : ℕ) := Lagrange.nodal (range k) (node k)

def reflect (N : ℕ) : ℚ[X] := C ((N : ℚ) - 1) - X

theorem reflect_le (N : ℕ) (p : ℚ[X]) :
    (p.comp (reflect N)).natDegree ≤ p.natDegree := by
  have hd : (reflect N).natDegree ≤ 1 := by
    exact natDegree_sub_le _ _ |>.trans (by rw [natDegree_C, natDegree_X]; decide)
  exact natDegree_comp_le.trans ((Nat.mul_le_mul_left _ hd).trans (by simp))

theorem opposite (hn : 4*k + 1 ≤ N) (i : ℕ) (hi : i ∈ range k) :
    ((block k).comp (reflect N)).eval (node k i) ≠ 0 := by
  rw [eval_comp]
  apply Lagrange.eval_nodal_not_at_node
  intro j hj
  have h : (2*k+i+j+2 : ℚ) < N := by
    have : 2*k+i+j+2 < N := by
      rw [mem_range] at hi hj
      omega
    exact_mod_cast this
  simp only [reflect, eval_sub, eval_C, eval_X, node]
  linarith

theorem separated {a b : V N} (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hn : 4*k + 1 ≤ N) :
    common k (scale a (block k)) (scale b ((block k).comp (reflect N))) ⊓
    common (2*k) a b = ⊥ := by
  let A := block k
  let B := (block k).comp (reflect N)
  have hA : A.natDegree ≤ k := by simp [A, block]
  have hB : B.natDegree ≤ k := (reflect_le N _).trans hA
  rw [eq_bot_iff]
  rintro p ⟨⟨hp,h1⟩,⟨_,h2⟩⟩
  obtain ⟨q,hq,he⟩ : ∃ q ∈ degreeLT ℚ k, ev (scale b B) q = ev (scale a A) p := h1
  obtain ⟨r,hr,he'⟩ : ∃ r ∈ degreeLT ℚ (2*k), ev b r = ev a p := h2
  have hid : B * q = A * r := by
    apply unisolvent (N := N) _ _ (mul_lt hB hq (by omega)) (mul_lt hA hr (by omega))
    intro i
    have hu : b i * B.eval (pt i) * q.eval (pt i) = a i * A.eval (pt i) * p.eval (pt i) :=
      congrFun he i
    have hv : b i * r.eval (pt i) = a i * p.eval (pt i) := congrFun he' i
    rw [eval_mul,eval_mul]
    apply mul_left_cancel₀ (hb i)
    rw [← mul_assoc, hu, mul_right_comm (a i), ← hv]
    ring
  have hzero : q = 0 := by
    have hi : Function.Injective (node k) := by
      intro i j h
      unfold node at h
      exact Nat.cast_injective (add_left_cancel (add_right_cancel h))
    apply eq_zero_of_degree_lt_of_eval_index_eq_zero (range k) hi.injOn
      (by simpa using mem_degreeLT.mp hq)
    intro i h
    have hm := congrArg (eval (node k i)) hid
    rw [eval_mul,eval_mul,show A.eval (node k i) = 0 from Lagrange.eval_nodal_at_node h,zero_mul]
      at hm
    exact (mul_eq_zero.mp hm).resolve_left (opposite hn i h)
  have rzero : r = 0 := by
    rw [hzero,mul_zero] at hid
    exact (mul_eq_zero.mp hid.symm).resolve_left Lagrange.nodal_ne_zero
  rw [rzero,map_zero] at he'
  change p = 0
  have hp' : p.degree < ↑N := mem_degreeLT.mp
    (degreeLT_mono (show k ≤ N by omega) hp)
  apply unisolvent _ _ hp' (by simp)
  intro i
  rw [eval_zero]
  exact (mul_eq_zero.mp (show a i * p.eval (pt i) = 0 from congrFun he'.symm i)).resolve_left (ha i)

theorem pair_bound {a b : V N} (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hn : 4*k + 1 ≤ N) :
    finrank ℚ ↥(flag k (scale a (block k)) ⊓ flag k (scale b ((block k).comp (reflect N)))) +
    finrank ℚ ↥(flag (2*k) a ⊓ flag (2*k) b) ≤ 2*k := by
  apply (Nat.add_le_add (intersection_le _ _ _) (intersection_le _ _ _)).trans
  rw [← Submodule.finrank_sup_add_finrank_inf_eq, separated ha hb hn,
    finrank_bot, add_zero]
  have he : finrank ℚ (degreeLT ℚ (2*k)) = 2*k := by
    simpa using (degreeLTEquiv ℚ (2*k)).finrank_eq
  apply le_trans _ he.le
  apply Submodule.finrank_mono
  exact sup_le ((common_le _ _ _).trans (degreeLT_mono (show k ≤ 2*k by omega))) (common_le _ _ _)

def flip (d : V N) : V N →ₗ[ℚ] V N where
  toFun a i := d i * a i.rev
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' _ _ := by ext; simp [mul_left_comm]

theorem reflected_pt (i : Fin N) : (reflect N).eval (pt i) = pt i.rev := by
  have h : (i.rev.val : ℚ) + 1 + i.val = N := by
    have h' : i.rev.val + 1 + i.val = N := by simp only [Fin.val_rev]; omega
    exact_mod_cast h'
  simp only [reflect,eval_sub,eval_C,eval_X,pt]
  linarith

theorem flip_le (k : ℕ) (a d : V N) :
    (flag k a).map (flip d) ≤ flag k (flip d a) := by
  rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  refine ⟨p.comp (reflect N), ?_, ?_⟩
  · by_cases hz : p = 0
    · simp [hz]
    apply mem_degreeLT.mpr
    apply degree_le_natDegree.trans_lt
    norm_cast
    exact (reflect_le N p).trans_lt ((natDegree_lt_iff_degree_lt hz).mpr (mem_degreeLT.mp hp))
  · ext i
    change d i * a i.rev * (p.comp (reflect N)).eval (pt i) =
      d i * (a i.rev * p.eval (pt i.rev))
    rw [eval_comp,reflected_pt,mul_assoc]

theorem flip_scale (a d : V N) (A : ℚ[X]) :
    flip d (scale a A) = scale (flip d a) (A.comp (reflect N)) := by
  ext i
  change d i * (a i.rev * A.eval (pt i.rev)) =
    d i * a i.rev * (A.comp (reflect N)).eval (pt i)
  rw [eval_comp,reflected_pt,mul_assoc]

theorem weighted_reversal {a d : V N} (ha : ∀ i, a i ≠ 0) (hd : ∀ i, d i ≠ 0)
    (hn : 4*k + 1 ≤ N) :
    let U := flag k (scale a (block k))
    let W := flag (2*k) a
    finrank ℚ ↥(U ⊓ U.map (flip d)) + finrank ℚ ↥(W ⊓ W.map (flip d)) ≤ 2*k := by
  have hb : ∀ i, flip d a i ≠ 0 := fun i => mul_ne_zero (hd i) (ha i.rev)
  apply le_trans _ (pair_bound ha hb hn)
  have he := flip_le k (scale a (block k)) d
  rw [flip_scale] at he
  exact Nat.add_le_add (Submodule.finrank_mono (inf_le_inf_left _ he))
    (Submodule.finrank_mono (inf_le_inf_left _ (flip_le (2*k) a d)))

#print axioms weighted_reversal

theorem flag_dim {a : V N} (ha : ∀ i, a i ≠ 0) (hk : k ≤ N) :
    finrank ℚ (flag k a) = k := by
  have hi : Function.Injective ((ev a).domRestrict (degreeLT ℚ k)) := by
    intro p q he
    apply Subtype.ext
    apply unisolvent (N := N) _ _ (mem_degreeLT.mp (degreeLT_mono hk p.property))
      (mem_degreeLT.mp (degreeLT_mono hk q.property))
    intro i
    exact mul_left_cancel₀ (ha i) (congrFun he i)
  have h := (LinearEquiv.ofInjective _ hi).finrank_eq
  rw [LinearMap.range_domRestrict] at h
  unfold flag
  rw [← h]
  simpa using (degreeLTEquiv ℚ k).finrank_eq

theorem nested (k : ℕ) (a : V N) :
    flag k (scale a (block k)) ≤ flag (2*k) a := by
  rintro _ ⟨p, hp, rfl⟩
  refine ⟨block k * p, mem_degreeLT.mpr (mul_lt (show (block k).natDegree ≤ k by
    simp [block]) hp (by omega)), ?_⟩
  ext i
  change a i * (block k * p).eval (pt i) =
    a i * (block k).eval (pt i) * p.eval (pt i)
  rw [eval_mul,mul_assoc]

theorem scale_nonzero (k : ℕ) {a : V N} (ha : ∀ i, a i ≠ 0) :
    ∀ i, scale a (block k) i ≠ 0 := by
  intro i
  apply mul_ne_zero (ha i)
  apply Lagrange.eval_nodal_not_at_node
  intro j _ h
  unfold node pt at h
  have h' : 2*i.val = 2*k + 2*j + 1 := by
    exact_mod_cast (show (2 : ℚ)*i.val = 2*k + 2*j + 1 by linarith)
  omega

/-- The sum of the two intersection codimensions is at least k,
uniformly over all nonzero diagonal weights. -/
theorem total_loss {a d : V N} (ha : ∀ i, a i ≠ 0) (hd : ∀ i, d i ≠ 0)
    (hn : 4*k + 1 ≤ N) :
    let U := flag k (scale a (block k))
    let W := flag (2*k) a
    k ≤ (finrank ℚ U - finrank ℚ ↥(U ⊓ U.map (flip d))) +
        (finrank ℚ W - finrank ℚ ↥(W ⊓ W.map (flip d))) := by
  have h := weighted_reversal ha hd hn
  dsimp only at h ⊢
  rw [flag_dim (scale_nonzero k ha) (by omega), flag_dim ha (show 2*k ≤ N by omega)]
  omega

#print axioms nested
#print axioms total_loss

end
end Graviterra.WeightedReversal
