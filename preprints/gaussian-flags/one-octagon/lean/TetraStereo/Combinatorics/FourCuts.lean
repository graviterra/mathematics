import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! The four directed losses on a binary frame and the exchange
    inequality for four commuting groups of disjoint swaps. -/
namespace Graviterra.FourCuts
open Module
noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
local notation "Space" => Submodule ℚ V
def loss (X Y : Space) := finrank ℚ X - finrank ℚ ↥(X ⊓ Y)

theorem grow (X Y : Space) :
    loss X Y = finrank ℚ ↥(X ⊔ Y) - finrank ℚ Y := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq X Y
  unfold loss
  omega

theorem left {A B C : Space} (h : A ≤ B) : loss A C ≤ loss B C := by
  rw [grow, grow]
  exact Nat.sub_le_sub_right (Submodule.finrank_mono (sup_le_sup h le_rfl)) _

theorem meet (A B C : Space) : loss A (B ⊓ C) ≤ loss A B + loss A C := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (A ⊓ B) (A ⊓ C)
  rw [show (A ⊓ B) ⊓ (A ⊓ C) = A ⊓ (B ⊓ C) from by
      rw [inf_assoc, inf_left_comm B A, ← inf_assoc, inf_idem]] at h
  have hh := Submodule.finrank_mono (show (A ⊓ B) ⊔ (A ⊓ C) ≤ A from
    sup_le inf_le_left inf_le_left)
  unfold loss
  omega
theorem triangle (A B C : Space) : loss A C ≤ loss A B + loss B C := by
  have h : loss (A ⊓ B) C ≤ loss B C := left inf_le_right
  have le := Submodule.finrank_mono (show (A ⊓ B) ⊓ C ≤ A ⊓ C from
    inf_le_inf inf_le_left le_rfl)
  unfold loss at h ⊢
  omega

private theorem cut (A B Z : Space) :
    loss (A ⊔ Z) ((A ⊓ B) ⊔ Z) ≤ loss A B := by
  have h : (A ⊓ B) ⊔ Z ≤ A ⊔ Z := sup_le_sup inf_le_left le_rfl
  have u := A.finrank_sup_add_finrank_inf_eq Z
  have v := (A ⊓ B).finrank_sup_add_finrank_inf_eq Z
  have w := Submodule.finrank_mono (show (A ⊓ B) ⊓ Z ≤ A ⊓ Z from
    inf_le_inf inf_le_left le_rfl)
  unfold loss
  rw [inf_eq_right.mpr h]
  omega

omit [FiniteDimensional ℚ V] in
private theorem separate {A B : Space} (h : Disjoint A B) {x y : V}
    (hx : x ∈ A) (hy : y ∈ A) (hs : x - y ∈ B) : x = y :=
  sub_eq_zero.mp (Submodule.disjoint_def.mp h _ (A.sub_mem hx hy) hs)

/-- The dimension bound needs only three of the outsider hypotheses.
The seven spaces need not have equal ranks. -/
theorem fourLoss (X Y Z D E F G : Space)
    (hy : Disjoint Y ((X ⊔ Z) ⊔ E)) (hx : Disjoint X ((Y ⊔ Z) ⊔ F))
    (hg : Disjoint G ((D ⊔ E) ⊔ F)) :
    finrank ℚ G ≤ loss G (D ⊔ Z) + loss G (E ⊔ Y) + loss G (F ⊔ X) + loss D (X ⊔ Y) := by
  let B := (D ⊓ (X ⊔ Y)) ⊔ Z
  have hz : G ⊓ ((B ⊓ (E ⊔ Y)) ⊓ (F ⊔ X)) = ⊥ := by
    apply eq_bot_iff.mpr
    rintro g ⟨hG,⟨⟨hB,hE⟩,hF⟩⟩
    obtain ⟨d,⟨hd,hd'⟩,z,hz,hdz⟩ := Submodule.mem_sup.mp hB
    obtain ⟨x,mx,y,my,hxy⟩ := Submodule.mem_sup.mp hd'
    obtain ⟨e,he,y',my',hey⟩ := Submodule.mem_sup.mp hE
    obtain ⟨f,hf,x',mx',hfx⟩ := Submodule.mem_sup.mp hF
    have h1 : y' = y := by
      apply separate hy my' my
      refine Submodule.mem_sup.mpr ⟨x+z,Submodule.mem_sup.mpr ⟨x,mx,z,hz,rfl⟩,
        -e,E.neg_mem he,?_⟩
      have eq : y' = g - e := by rw [←hey]; abel
      rw [eq,←hdz,←hxy]
      abel
    have h2 : x' = x := by
      apply separate hx mx' mx
      refine Submodule.mem_sup.mpr ⟨y+z,Submodule.mem_sup.mpr ⟨y,my,z,hz,rfl⟩,
        -f,F.neg_mem hf,?_⟩
      have eq : x' = g - f := by rw [←hfx]; abel
      rw [eq,←hdz,←hxy]
      abel
    have hsum : d + e + f = g + g := by
      have eq1 : e = g - y := by rw [←hey,h1]; abel
      have eq2 : f = g - x := by rw [←hfx,h2]; abel
      rw [eq1,eq2,←hxy]
      abel
    have zero : (2:ℚ) • g = 0 := by
      rw [two_smul]
      exact Submodule.disjoint_def.mp hg _ (G.add_mem hG hG)
        (Submodule.mem_sup.mpr ⟨d+e,Submodule.mem_sup.mpr ⟨d,hd,e,he,rfl⟩,f,hf,hsum⟩)
    exact (smul_eq_zero.mp zero).resolve_left (by decide)
  have a := meet G (B ⊓ (E ⊔ Y)) (F ⊔ X)
  have b := meet G B (E ⊔ Y)
  have c := triangle G (D ⊔ Z) B
  have d : loss (D ⊔ Z) B ≤ loss D (X ⊔ Y) := cut _ _ _
  have e : loss G ((B ⊓ (E ⊔ Y)) ⊓ (F ⊔ X)) = finrank ℚ G := by
    rw [loss,hz,finrank_bot,Nat.sub_zero]
  omega

section
variable {ι : Type*} [Fintype ι]

def cost (f : ι → ℝ) (a : Equiv.Perm ι) := ∑ i, (f i - f (a i))^2

/-- Pointwise nonnegative mixed differences express the monotonicity
    needed when adding a disjoint swap to an existing set of swaps. -/
theorem addSwap (f : ι → ℝ) (a b : Equiv.Perm ι)
    (comm : ∀ i, b (a i) = a (b i)) (hb : ∀ i, b (b i) = i)
    (same : ∀ i, 0 ≤ (f i - f (b i)) * (f (a i) - f (b (a i)))) :
    cost f a ≤ cost f (a * b) := by
  let d (i : ι) := (f i - f (a i))^2
  let e (i : ι) := (f i - f (a (b i)))^2
  have h (i : ι) : d i + d (b i) ≤ e i + e (b i) := by
    have hi := same i
    rw [comm] at hi
    dsimp [d,e]
    rw [hb]
    linarith
  have H := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Equiv.sum_comp b d,Equiv.sum_comp b e] at H
  change (∑ i, d i) ≤ ∑ i, e i
  linarith

theorem subadd (f : ι → ℝ) (a b : Equiv.Perm ι)
    (comm : ∀ i, b (a i) = a (b i)) (hb : ∀ i, b (b i) = i) :
    cost f (a * b) ≤ cost f a + cost f b := by
  let d (i : ι) := (f i - f (a i))^2
  let e (i : ι) := (f i - f (a (b i)))^2
  let c (i : ι) := (f i - f (b i))^2
  have h (i : ι) : e i + e (b i) ≤ d i + d (b i) + (c i + c (a i)) := by
    dsimp [d,e,c]
    rw [hb,comm]
    linarith [sq_nonneg (f i - f (a i) - f (b i) + f (a (b i)))]
  have H := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  simp only [Finset.sum_add_distrib,Equiv.sum_comp b d,Equiv.sum_comp b e,Equiv.sum_comp a c] at H
  change (∑ i, e i) ≤ (∑ i, d i) + ∑ i, c i
  linarith

theorem half (f : ι → ℝ) (a b c d : Equiv.Perm ι) (n D : ℝ) (hn : 0 < n)
    (hb : ∀ i, b (b i) = i) (hc : ∀ i, c (c i) = i) (hd : ∀ i, d (d i) = i)
    (cb : ∀ i, b (a i) = a (b i)) (cc : ∀ i, c ((a*b) i) = (a*b) (c i))
    (cd : ∀ i, d ((a*b*c) i) = (a*b*c) (d i))
    (full : cost f (a*b*c*d) = 2*n)
    (ha' : cost f a ≤ D*n) (hb' : cost f b ≤ D*n)
    (hc' : cost f c ≤ D*n) (hd' : cost f d ≤ D*n) : 1/2 ≤ D := by
  apply le_of_mul_le_mul_right _ hn
  linarith [subadd f a b cb hb,subadd f (a*b) c cc hc,subadd f (a*b*c) d cd hd]

#print axioms fourLoss
#print axioms addSwap
#print axioms half
end
end
end Graviterra.FourCuts
