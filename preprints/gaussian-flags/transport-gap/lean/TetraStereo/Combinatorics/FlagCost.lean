import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A common rational grid for a finite list of real levels

Two of the first 12^m + 1 integer multiples land in the same one of
12^m boxes of fractional parts. Subtracting gives simultaneous errors
strictly smaller than 1/12. The resulting integer labels are monotone
and retain every gap of at least one, even for negative levels.
-/
namespace Graviterra.Simultaneous
noncomputable section

private def bin (x : ℝ) : Fin 12 :=
  ⟨⌊12 * Int.fract x⌋₊, by
    apply (Nat.floor_lt (by linarith [Int.fract_nonneg x])).mpr
    norm_num
    linarith [Int.fract_lt_one x]⟩

private theorem bin_close (x y : ℝ) (h : bin x = bin y) :
    |Int.fract x - Int.fract y| < 1/12 := by
  have he : ⌊12 * Int.fract x⌋₊ = ⌊12 * Int.fract y⌋₊ := congrArg Fin.val h
  have hx := Nat.floor_le (show 0 ≤ 12 * Int.fract x by linarith [Int.fract_nonneg x])
  have hy := Nat.floor_le (show 0 ≤ 12 * Int.fract y by linarith [Int.fract_nonneg y])
  have hx' := Nat.lt_floor_add_one (12 * Int.fract x)
  have hy' := Nat.lt_floor_add_one (12 * Int.fract y)
  rw [he] at hx hx'
  rw [abs_lt]
  constructor <;> linarith

variable {ι : Type}

theorem preserve_order {x : ι → ℝ} {q : ℕ} {z : ι → ℤ}
    (hq : 1 ≤ q) (he : ∀ i, |(q : ℝ) * x i - (z i : ℝ)| < 1/12) :
    (∀ i j, x i ≤ x j → z i ≤ z j) ∧ (∀ i j, x i + 1 ≤ x j → z i < z j) := by
  have hq' : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have hq₀ : 0 ≤ (q : ℝ) := by linarith
  constructor
  · intro i j hij
    by_contra! hn
    have hz : (z j : ℝ) + 1 ≤ z i := by exact_mod_cast (show z j + 1 ≤ z i by omega)
    linarith [(abs_lt.mp (he i)).1, (abs_lt.mp (he j)).2, mul_le_mul_of_nonneg_left hij hq₀]
  · intro i j hij
    have hz : (z i : ℝ) < z j := by
      linarith [(abs_lt.mp (he i)).1, (abs_lt.mp (he j)).2, mul_le_mul_of_nonneg_left hij hq₀]
    exact_mod_cast hz

theorem approximate [Fintype ι] (x : ι → ℝ) :
    ∃ (q : ℕ) (z : ι → ℤ), 1 ≤ q ∧ q ≤ 12 ^ Fintype.card ι ∧
      (∀ i, |(q : ℝ) * x i - (z i : ℝ)| < 1/12) ∧
      (∀ i j, x i ≤ x j → z i ≤ z j) ∧ (∀ i j, x i + 1 ≤ x j → z i < z j) := by
  classical
  let N := 12 ^ Fintype.card ι
  let f (k : Fin (N+1)) (i : ι) := bin ((k.val : ℝ) * x i)
  have hcard : Fintype.card (ι → Fin 12) < Fintype.card (Fin (N+1)) := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    exact Nat.lt_succ_self _
  obtain ⟨a,b,hab,hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have pair : ∃ j k : Fin (N+1), k.val < j.val ∧ f j = f k := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨b,a,h,hf.symm⟩
    · exact ⟨a,b,h,hf⟩
  obtain ⟨j,k,hjk,hpair⟩ := pair
  let q := j.val - k.val
  let z (i : ι) := ⌊(j.val : ℝ)*x i⌋ - ⌊(k.val : ℝ)*x i⌋
  have hq : 1 ≤ q := by unfold q; omega
  have hu : q ≤ N := by unfold q; omega
  have he (i : ι) : |(q : ℝ) * x i - (z i : ℝ)| < 1/12 := by
    have eq : (q : ℝ) * x i - (z i : ℝ) =
        Int.fract ((j.val : ℝ)*x i) - Int.fract ((k.val : ℝ)*x i) := by
      unfold Int.fract q z
      rw [Nat.cast_sub hjk.le,Int.cast_sub]
      ring
    rw [eq]
    exact bin_close _ _ (congrFun hpair i)
  exact ⟨q,z,hq,hu,he,preserve_order hq he⟩

#print axioms preserve_order
#print axioms approximate

/-- A common integer translation makes the labels natural and puts
them all in the same finite interval. -/
theorem natural [Fintype ι] (x : ι → ℝ) :
    ∃ (q L : ℕ) (z : ι → ℕ), 1 ≤ q ∧ q ≤ 12 ^ Fintype.card ι ∧
      (∀ i, z i ≤ 2*L) ∧ (∀ i, |(q : ℝ) * x i + L - z i| < 1/12) ∧
      (∀ i j, x i ≤ x j → z i ≤ z j) ∧ (∀ i j, x i + 1 ≤ x j → z i < z j) := by
  obtain ⟨q,w,hq,hq',he,hm,hs⟩ := approximate x
  let L := Finset.univ.sup (fun i => (w i).natAbs)
  let z (i : ι) := (w i + L).toNat
  have hb (i : ι) : (w i).natAbs ≤ L :=
    Finset.le_sup (f := fun j => (w j).natAbs) (Finset.mem_univ i)
  have hz (i : ι) : (z i : ℤ) = w i + L := by
    unfold z
    have := hb i
    omega
  refine ⟨q,L,z,hq,hq',?_,?_,?_,?_⟩
  · intro i
    have := hb i
    have := hz i
    omega
  · intro i
    have hc : (z i : ℝ) = (w i : ℝ) + L := by exact_mod_cast hz i
    rw [hc,add_sub_add_right_eq_sub]
    exact he i
  · intro i j hij
    have := hm i j hij
    have hi := hz i
    have hj := hz j
    omega
  · intro i j hij
    have := hs i j hij
    have hi := hz i
    have hj := hz j
    omega

#print axioms natural
end
end Graviterra.Simultaneous

/-!
# How unitriangular changes of splitting leak through upper cuts

All quantities are ordinary dimensions over the rationals. No law of the
scores or statistical independence is required.
-/

namespace Graviterra.TransportLeak
open Module
noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
variable {ι κ : Type*}
local notation "Space" => Submodule ℚ V
local notation "Op" => V →ₗ[ℚ] V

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

private theorem finite_join (A : ι → Space) (s : Finset ι) :
    finrank ℚ ↥(s.sup A) ≤ ∑ i ∈ s, finrank ℚ (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sup_insert,Finset.sum_insert hi]
    have h := Submodule.finrank_sup_add_finrank_inf_eq (A i) (s.sup A)
    omega

theorem join [Fintype ι] (A : ι → Space) :
    finrank ℚ ↥(⨆ i, A i) ≤ ∑ i, finrank ℚ (A i) := by
  have e : (⨆ i, A i) = Finset.univ.sup A :=
    le_antisymm (iSup_le fun i => Finset.le_sup (f:=A) (Finset.mem_univ i))
      (Finset.sup_le fun i _ => le_iSup A i)
  rw [e]
  exact finite_join _ _

def rk (U : Op) := finrank ℚ (LinearMap.range U)
def leak (U : Op) (F : Space) := loss (F.map U) F

theorem grade (U : Op) (F H : Space) (hf : H ≤ F)
    (ht : Disjoint (H.map (U - LinearMap.id)) F) :
    finrank ℚ (H.map (U - LinearMap.id)) ≤ leak U F := by
  have le : H.map (U - LinearMap.id) ≤ F.map U ⊔ F := by
    rintro _ ⟨x, hx, rfl⟩
    change U x - x ∈ F.map U ⊔ F
    exact (F.map U ⊔ F).sub_mem (Submodule.mem_sup_left ⟨x,hf hx,rfl⟩)
      (Submodule.mem_sup_right (hf hx))
  have h := left (C:=F) le
  rw [loss,ht.eq_bot,finrank_bot,Nat.sub_zero,grow,sup_assoc,sup_idem] at h
  rw [leak, grow]
  exact h

theorem rank_pieces [Fintype ι] (U : Op) (H : ι → Space)
    (span : (⨆ i, H i) = ⊤) :
    rk U ≤ ∑ i, finrank ℚ ((H i).map U) := by
  rw [rk,← Submodule.map_top,← span,Submodule.map_iSup]
  exact join _

/-- A unitriangular operator has identity diagonal and can only move each
grade into the lower grades. The displayed disjointness is sufficient. -/
theorem one_flag [Fintype ι] (U : Op) (F H : ι → Space)
    (span : (⨆ i, H i) = ⊤) (adapt : ∀ i, H i ≤ F i)
    (strict : ∀ i, Disjoint ((H i).map (U - LinearMap.id)) (F i)) :
    rk (U - LinearMap.id) ≤ ∑ i, leak U (F i) :=
  (rank_pieces _ _ span).trans (Finset.sum_le_sum fun i _ =>
    grade U (F i) (H i) (adapt i) (strict i))

theorem two_flags [Fintype ι] [Fintype κ] (U : Op)
    (F : ι → Space) (G : κ → Space) (H : ι → κ → Space)
    (span : (⨆ i, ⨆ j, H i j) = ⊤) (adapt : ∀ i j, H i j ≤ F i ⊓ G j)
    (strict : ∀ i j, Disjoint ((H i j).map (U - LinearMap.id)) (F i ⊓ G j)) :
    rk (U - LinearMap.id) ≤
      Fintype.card κ * (∑ i, leak U (F i)) + Fintype.card ι * (∑ j, leak U (G j)) := by
  have h : ∀ i j, leak U (F i ⊓ G j) ≤ leak U (F i) + leak U (G j) := by
    intro i j
    exact (meet _ _ _).trans (Nat.add_le_add
      (left (Submodule.map_mono inf_le_left)) (left (Submodule.map_mono inf_le_right)))
  have q := one_flag U (fun z : ι × κ => F z.1 ⊓ G z.2)
    (fun z => H z.1 z.2) (by rw [iSup_prod]; exact span)
    (fun z => adapt _ _) (fun z => strict _ _)
  refine q.trans ((Finset.sum_le_sum (fun z _ => h z.1 z.2)).trans ?_)
  rw [Fintype.sum_prod_type]
  simp [Finset.sum_add_distrib,Finset.mul_sum]


/-- With a lower flag indexed immediately before and at each grade,
it suffices that the grades span and U−I strictly lowers lower cuts. -/
theorem triangular [Fintype ι] (U : Op) (F H Hprev : ι → Space)
    (span : (⨆ i, F i ⊓ H i) = ⊤)
    (disj : ∀ i, Disjoint (Hprev i) (F i))
    (lower : ∀ i x, x ∈ H i → U x - x ∈ Hprev i) :
    rk (U - LinearMap.id) ≤ ∑ i, leak U (F i) := by
  apply one_flag U _ _ span (fun _ => inf_le_left)
  intro i
  apply (disj i).mono_left
  rintro _ ⟨x,hx,rfl⟩
  exact lower i x hx.2

omit [FiniteDimensional ℚ V] in
/-- A unipotent operator fixing a vector under its square already
fixes that vector in characteristic zero. -/
theorem fixed_square (Z : Module.End ℚ V)
    (nil : ∃ n : ℕ, (Z - 1)^n = 0) (v : V) (h : Z (Z v) = v) :
    Z v = v := by
  let w := Z v - v
  have e : (Z - 1) w = (-2 : ℚ) • w := by
    change Z (Z v - v) - (Z v - v) = (-2 : ℚ) • (Z v - v)
    rw [map_sub,h,neg_smul,two_smul]
    abel
  have hn : ∀ n : ℕ, ((Z - 1)^n) w = (-2 : ℚ)^n • w := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',Module.End.mul_apply,ih,map_smul,e,← mul_smul,← pow_succ]
  obtain ⟨n,he⟩ := nil
  have hz := hn n
  rw [he,LinearMap.zero_apply] at hz
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz.symm).resolve_left
    (pow_ne_zero _ (by decide)))

theorem rk_kernel (M : Op) : rk M + finrank ℚ (LinearMap.ker M) = finrank ℚ V :=
  LinearMap.finrank_range_add_finrank_ker M

theorem rank_square (Z : Module.End ℚ V) (nil : ∃ n : ℕ, (Z - 1)^n = 0) :
    rk (Z^2 - 1) = rk (Z - 1) := by
  have e : LinearMap.ker (Z^2 - 1) = LinearMap.ker (Z - 1) := by
    ext v
    rw [LinearMap.mem_ker,LinearMap.mem_ker,pow_two]
    change Z (Z v) - v = 0 ↔ Z v - v = 0
    rw [sub_eq_zero,sub_eq_zero]
    exact ⟨fixed_square Z nil v,fun h => by rw [h,h]⟩
  have a := rk_kernel (Z^2 - 1)
  rw [e] at a
  exact Nat.add_right_cancel (a.trans (rk_kernel _).symm)

private theorem rk_three (M N L Q : Op)
    (h : (LinearMap.ker M ⊓ LinearMap.ker N) ⊓ LinearMap.ker L ≤ LinearMap.ker Q) :
    rk Q ≤ rk M + rk N + rk L := by
  let K := LinearMap.ker M ⊓ LinearMap.ker N
  have a := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker M) (LinearMap.ker N)
  have b := Submodule.finrank_sup_add_finrank_inf_eq K (LinearMap.ker L)
  have c := Submodule.finrank_le (LinearMap.ker M ⊔ LinearMap.ker N)
  have d := Submodule.finrank_le (K ⊔ LinearMap.ker L)
  have e := Submodule.finrank_mono h
  have m := rk_kernel M
  have n := rk_kernel N
  have l := rk_kernel L
  have q := rk_kernel Q
  unfold K at b d
  omega


private theorem perturbed_piece (U W : Op) (F L K : Space)
    (sub : K ≤ L) (disj : Disjoint F K)
    (lower : ∀ x ∈ L, U x ∈ L)
    (strict : ∀ x ∈ L, W x - x ∈ K) :
    finrank ℚ ((F ⊓ L).map (U - LinearMap.id)) +
      finrank ℚ ↥(LinearMap.range (U - W) ⊓ K) ≤
      leak U F + finrank ℚ ↥(LinearMap.range (U - W) ⊓ L) := by
  let D := (F ⊓ L).map (U - LinearMap.id)
  let E := LinearMap.range (U - W)
  have h₁ : D ≤ F.map U ⊔ F := by
    rintro _ ⟨x,hx,rfl⟩
    change U x - x ∈ F.map U ⊔ F
    exact (F.map U ⊔ F).sub_mem (Submodule.mem_sup_left ⟨x,hx.1,rfl⟩)
      (Submodule.mem_sup_right hx.1)
  have h₂ := left (C:=F) h₁
  rw [grow (F.map U ⊔ F),sup_assoc,sup_idem,← grow] at h₂
  have h₃ : (D ⊓ F) ⊔ K ≤ (E ⊓ L) ⊔ K := by
    refine sup_le ?_ le_sup_right
    rintro _ ⟨⟨x,hx,rfl⟩,_⟩
    have a : U x - W x ∈ E ⊓ L :=
      ⟨⟨x,rfl⟩,L.sub_mem (lower x hx.2)
        (by simpa using L.add_mem (sub (strict x hx.2)) hx.2)⟩
    exact Submodule.mem_sup.mpr ⟨_,a,_,strict x hx.2,sub_add_sub_cancel _ _ _⟩
  have h₄ := Submodule.finrank_mono h₃
  have h₅ := Submodule.finrank_sup_add_finrank_inf_eq (D ⊓ F) K
  rw [(disj.mono_left (show D ⊓ F ≤ F from inf_le_right)).eq_bot,finrank_bot] at h₅
  have h₆ := Submodule.finrank_sup_add_finrank_inf_eq (E ⊓ L) K
  rw [inf_assoc,inf_eq_right.mpr sub] at h₆
  change finrank ℚ D + finrank ℚ ↥(E ⊓ K) ≤ loss (F.map U) F + finrank ℚ ↥(E ⊓ L)
  unfold loss at h₂ ⊢
  omega

/-- The rank cost of a perturbation of a strictly lowering map is paid once,
regardless of the number of cuts. Here H i is the lower flag before bin i,
and F i is the upper flag including that bin. -/
theorem perturbed (U W : Op) (F H : ℕ → Space) (n : ℕ)
    (span : (Finset.range n).sup (fun i => F i ⊓ H (i+1)) = ⊤)
    (sub : ∀ i < n, H i ≤ H (i+1))
    (disj : ∀ i < n, Disjoint (F i) (H i))
    (lower : ∀ i < n, ∀ x ∈ H (i+1), U x ∈ H (i+1))
    (strict : ∀ i < n, ∀ x ∈ H (i+1), W x - x ∈ H i) :
    rk (U - LinearMap.id) ≤ (∑ i ∈ Finset.range n, leak U (F i)) + rk (U - W) := by
  let D := fun i => (F i ⊓ H (i+1)).map (U - LinearMap.id)
  let E := LinearMap.range (U - W)
  have aux : ∀ k ≤ n, (∑ i ∈ Finset.range k, finrank ℚ (D i)) ≤
      (∑ i ∈ Finset.range k, leak U (F i)) + finrank ℚ ↥(E ⊓ H k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have a := ih (by omega)
      have b := perturbed_piece U W (F k) (H (k+1)) (H k)
        (sub k hk) (disj k hk) (lower k hk) (strict k hk)
      rw [Finset.sum_range_succ,Finset.sum_range_succ]
      unfold E at a ⊢
      unfold D at a ⊢
      omega
  have le : rk (U - LinearMap.id) ≤ finrank ℚ ↥((Finset.range n).sup D) := by
    apply Submodule.finrank_mono
    rw [← Submodule.map_top,← span,Finset.sup_eq_iSup, Finset.sup_eq_iSup]
    simp only [Submodule.map_iSup,D]
    exact le_rfl
  exact le.trans ((finite_join D _).trans ((aux n le_rfl).trans
    (Nat.add_le_add_left (Submodule.finrank_mono (show E ⊓ H n ≤ E from inf_le_left)) _)))


/-- For A = YX, B = XY take D = T⁻¹ Z, P = A⁻¹ T B and R = B⁻¹ Z A.
Only B must be surjective. -/
theorem words (A B Z T D P R : Module.End ℚ V)
    (surj : Function.Surjective B) (nil : ∃ n : ℕ, (Z - 1)^n = 0)
    (hd : ∀ x, T (D x) = Z x) (hp : ∀ x, A (P x) = T (B x))
    (hr : ∀ x, B (R x) = Z (A x)) :
    rk (Z - 1) ≤ rk (P - 1) + rk (R - 1) + rk (D - 1) := by
  have hb := LinearMap.range_eq_top.mpr surj
  have e (L : Op) : rk (L.comp B) = rk L := by
    rw [rk,rk,LinearMap.range_comp_of_range_eq_top L hb]
  rw [← e (Z - 1), ← e (D - 1)]
  apply rk_three
  rintro x ⟨⟨hx,hy⟩,hz⟩
  change P x - x = 0 at hx
  change R x - x = 0 at hy
  change D (B x) - B x = 0 at hz
  change Z (B x) - B x = 0
  apply sub_eq_zero.mpr
  apply fixed_square Z nil
  rw [← hd (B x),sub_eq_zero.mp hz,← hp,sub_eq_zero.mp hx,← hr,sub_eq_zero.mp hy]

theorem replace (A B D U W : Module.End ℚ V)
    (inj : Function.Injective A) (eq : ∀ x, D (B x) = B x → A (U x) = A (W x)) :
    rk (U - W) ≤ rk (D - 1) := by
  let L := (D - 1).comp B
  have h : LinearMap.ker L ≤ LinearMap.ker (U - W) := by
    intro x hx
    change D (B x) - B x = 0 at hx
    change U x - W x = 0
    exact sub_eq_zero.mpr (inj (eq x (sub_eq_zero.mp hx)))
  have le := Submodule.finrank_mono h
  have a := rk_kernel L
  have b := rk_kernel (U - W)
  have c : rk L ≤ rk (D - 1) :=
    Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
  omega


/-- A finite splitting used to compare a lower-triangular map with a
strictly unitriangular approximation in a common lower flag. -/
structure FilterPair (U W : Module.End ℚ V) (F H : ℕ → Space) (n : ℕ) : Prop where
  span : (Finset.range n).sup (fun i => F i ⊓ H (i+1)) = ⊤
  sub : ∀ i < n, H i ≤ H (i+1)
  disj : ∀ i < n, Disjoint (F i) (H i)
  lower : ∀ i < n, ∀ x ∈ H (i+1), U x ∈ H (i+1)
  strict : ∀ i < n, ∀ x ∈ H (i+1), W x - x ∈ H i

def total (U : Module.End ℚ V) (F : ℕ → Space) (n : ℕ) :=
  ∑ i ∈ Finset.range n, leak U (F i)

theorem FilterPair.bound {U W : Module.End ℚ V} {F H : ℕ → Space} {n : ℕ}
    (h : FilterPair U W F H n) :
    rk (U - 1) ≤ total U F n + rk (U - W) :=
  perturbed U W F H n h.span h.sub h.disj h.lower h.strict

/-- For A = YX and B = XY the two corrected comparisons use Z in place
of T and T in place of Z, respectively. The same discrepancy D pays
for both corrections. The three flag systems can have different sizes. -/
theorem transport (A B Z T D P R P' R' : Module.End ℚ V)
    (ia : Function.Injective A) (ib : Function.Injective B)
    (nil : ∃ n : ℕ, (Z - 1)^n = 0)
    (hd : ∀ x, T (D x) = Z x)
    (hp : ∀ x, A (P x) = T (B x)) (hp' : ∀ x, A (P' x) = Z (B x))
    (hr : ∀ x, B (R x) = Z (A x)) (hr' : ∀ x, B (R' x) = T (A x))
    {F G K H I J : ℕ → Space} {f g k : ℕ}
    (p : FilterPair P P' F H f) (r : FilterPair R R' G I g) (d : FilterPair D D K J k) :
    rk (Z - 1) ≤ total P F f + total R G g + 3 * total D K k := by
  have pb := replace A B D P P' ia (fun x hx => by rw [hp,hp',← hd (B x),hx])
  have rb := replace B A D R R' ib (fun x hx => by rw [hr,hr',← hd (A x),hx])
  have db := d.bound
  have z : rk (0 : Module.End ℚ V) = 0 := by rw [rk,LinearMap.range_zero,finrank_bot]
  rw [sub_self,z] at db
  have a := words A B Z T D P R (LinearMap.injective_iff_surjective.mp ib) nil hd hp hr
  have b := p.bound
  have c := r.bound
  omega

/-- Any single cut moved by Z witnesses a lower bound on the transport cost. -/
theorem movement (Z : Module.End ℚ V) (F : Space) : leak Z F ≤ rk (Z - 1) := by
  let E := LinearMap.range (Z - 1)
  have h : F.map Z ≤ E ⊔ F := by
    rintro _ ⟨x,hx,rfl⟩
    exact Submodule.mem_sup.mpr ⟨Z x - x,⟨x,rfl⟩,x,hx,sub_add_cancel _ _⟩
  have he := left (C:=F) h
  rw [grow (E ⊔ F),sup_assoc,sup_idem,← grow] at he
  exact he.trans (Nat.sub_le _ _)


/-- The explicit comparison words in the four automorphisms.
F and G control the two orders, K controls the two direct lifts.
The comparison assumes Z unipotent and the stated spanning, nesting,
disjointness and triangularity conditions for each pair of flags. -/
theorem transport_XY (X Y Z T : V ≃ₗ[ℚ] V)
    (nil : ∃ n : ℕ, (Z.toLinearMap - 1)^n = 0)
    {F G K H I J : ℕ → Space} {f g k : ℕ} (M : Space) :
    let A := Y * X
    let B := X * Y
    let D := (T⁻¹ * Z).toLinearMap
    let P := (A⁻¹ * T * B).toLinearMap
    let R := (B⁻¹ * Z * A).toLinearMap
    let P' := (A⁻¹ * Z * B).toLinearMap
    let R' := (B⁻¹ * T * A).toLinearMap
    FilterPair P P' F H f → FilterPair R R' G I g → FilterPair D D K J k →
    leak Z.toLinearMap M ≤ total P F f + total R G g + 3 * total D K k := by
  intro A B D P R P' R' p r d
  refine (movement _ _).trans (transport A.toLinearMap B.toLinearMap Z.toLinearMap
    T.toLinearMap D P R P' R' A.injective B.injective nil ?_ ?_ ?_ ?_ ?_ p r d)
  all_goals intro x; simp [D,P,P',R,R']


/-- Containment of each image on the associated graded space gives a
dimension inequality, even if the two original spaces are incomparable. -/
theorem compare_layers (H : ℕ → Space) (n : ℕ) (C D : Space)
    (h0 : H 0 = ⊥) (hn : H n = ⊤) (sub : ∀ i < n, H i ≤ H (i+1))
    (contain : ∀ i < n, C ⊓ H (i+1) ≤ (D ⊓ H (i+1)) ⊔ H i) :
    finrank ℚ C ≤ finrank ℚ D := by
  have aux : ∀ i ≤ n, finrank ℚ ↥(C ⊓ H i) ≤ finrank ℚ ↥(D ⊓ H i) := by
    intro i
    induction i with
    | zero => intro _; rw [h0,inf_bot_eq,inf_bot_eq]
    | succ i ih =>
      intro hi
      have le := left (C:=H i) (contain i hi)
      rw [grow ((D ⊓ H (i+1)) ⊔ H i),sup_assoc,sup_idem,← grow] at le
      unfold loss at le
      rw [inf_assoc,inf_assoc,inf_eq_right.mpr (sub i hi)] at le
      have a := ih (by omega)
      have b := Submodule.finrank_mono (inf_le_inf_left D (sub i hi))
      omega
  have le := aux n le_rfl
  rw [hn, inf_top_eq, inf_top_eq] at le
  exact le

/-- A cut admits projection onto the i-th grade along the preceding
lower cut. The grades need not be one-dimensional. -/
def adapted (H G : ℕ → Space) (n : ℕ) (C : Space) : Prop :=
  ∀ i < n, C ⊓ H (i+1) ≤ H i ⊔ (C ⊓ G i)

omit [FiniteDimensional ℚ V] in
private theorem same_grade (H G : Space) (disj : Disjoint H G)
    {x y u v : V} (h : y - x ∈ H)
    (hx : x - u ∈ H) (hy : y - v ∈ H) (hu : u ∈ G) (hv : v ∈ G) : v = u := by
  have e : v - u = (y - x) + (x - u) - (y - v) := by abel
  have h₁ : v - u ∈ H := by rw [e]; exact H.sub_mem (H.add_mem h hx) hy
  have h₂ : v - u ∈ G := G.sub_mem hv hu
  exact sub_eq_zero.mp (Submodule.disjoint_def.mp disj _ h₁ h₂)

omit [FiniteDimensional ℚ V] in
theorem associated_graded (U : Op) (A B : Space) (H G : ℕ → Space) (n : ℕ)
    (split : ∀ i < n, H (i+1) = H i ⊔ G i)
    (disj : ∀ i < n, Disjoint (H i) (G i))
    (strict : ∀ i < n, ∀ x ∈ H (i+1), U x - x ∈ H i)
    (ha : adapted H G n (A.map U)) (hb : adapted H G n B) :
    ∀ i < n, (A ⊓ B) ⊓ H (i+1) ≤ ((A.map U ⊓ B) ⊓ H (i+1)) ⊔ H i := by
  intro i hi x hx
  have sub : H i ≤ H (i+1) := by rw [split i hi]; exact le_sup_left
  have ge : G i ≤ H (i+1) := by rw [split i hi]; exact le_sup_right
  have hd := strict i hi x hx.2
  have hx' : U x ∈ H (i+1) := by simpa using (H (i+1)).add_mem (sub hd) hx.2
  have a : U x ∈ A.map U ⊓ H (i+1) := ⟨⟨x,hx.1.1,rfl⟩,hx'⟩
  have b : x ∈ B ⊓ H (i+1) := ⟨hx.1.2,hx.2⟩
  obtain ⟨y,hy,v,⟨hav,hv⟩,ey⟩ := Submodule.mem_sup.mp (ha i hi a)
  obtain ⟨z,hz,u,⟨hbu,hu⟩,ez⟩ := Submodule.mem_sup.mp (hb i hi b)
  have hvu : v = u := same_grade _ _ (disj i hi) hd
    (by rw [← ez,add_sub_cancel_right]; exact hz)
    (by rw [← ey,add_sub_cancel_right]; exact hy) hu hv
  rw [hvu] at hav
  exact Submodule.mem_sup.mpr ⟨u,⟨⟨hav,hbu⟩,ge hu⟩,z,hz,(add_comm u z).trans ez⟩

/-- Passing to a common splitting by a map inducing the identity on every
lower quotient cannot increase directed rank loss. Only the target cuts
U(A) and B have to respect the common grading. -/
theorem transport_loss (U : Op) (A B : Space) (H G : ℕ → Space) (n : ℕ)
    (h0 : H 0 = ⊥) (hn : H n = ⊤)
    (split : ∀ i < n, H (i+1) = H i ⊔ G i)
    (disj : ∀ i < n, Disjoint (H i) (G i))
    (strict : ∀ i < n, ∀ x ∈ H (i+1), U x - x ∈ H i)
    (ha : adapted H G n (A.map U)) (hb : adapted H G n B) :
    loss (A.map U) B ≤ loss A B := by
  have sub : ∀ i < n, H i ≤ H (i+1) := by
    intro i hi
    rw [split i hi]
    exact le_sup_left
  have le := compare_layers H n _ _ h0 hn sub (associated_graded U A B H G n split disj strict ha hb)
  have hm := Submodule.finrank_map_le U A
  unfold loss
  omega


theorem triangle (A B C : Space) : loss A C ≤ loss A B + loss B C := by
  have h : loss (A ⊓ B) C ≤ loss B C := left inf_le_right
  have le := Submodule.finrank_mono (show (A ⊓ B) ⊓ C ≤ A ⊓ C from
    inf_le_inf inf_le_left le_rfl)
  unfold loss at h ⊢
  omega

omit [FiniteDimensional ℚ V] in
theorem map_loss (U : V ≃ₗ[ℚ] V) (A B : Space) :
    loss (A.map U.toLinearMap) (B.map U.toLinearMap) = loss A B := by
  rw [loss,← Submodule.map_inf U.toLinearMap U.injective,
    U.finrank_map_eq, U.finrank_map_eq]
  rfl

/-- A loss estimate for moving any third cut. For M=A the right side
reduces to the ordinary symmetric rank distance between A and B. -/
theorem transport_leak (U : V ≃ₗ[ℚ] V) (A B M : Space) (H G : ℕ → Space) (n : ℕ)
    (h0 : H 0 = ⊥) (hn : H n = ⊤)
    (split : ∀ i < n, H (i+1) = H i ⊔ G i)
    (disj : ∀ i < n, Disjoint (H i) (G i))
    (strict : ∀ i < n, ∀ x ∈ H (i+1), U x - x ∈ H i)
    (ha : adapted H G n (A.map U.toLinearMap)) (hb : adapted H G n B) :
    leak U.toLinearMap M ≤ loss M A + loss A B + loss B M := by
  apply (triangle (M.map U.toLinearMap) B M).trans
  apply Nat.add_le_add_right
  apply (triangle _ (A.map U.toLinearMap) _).trans
  exact Nat.add_le_add (map_loss U M A).le
    (transport_loss U.toLinearMap A B H G n h0 hn split disj strict ha hb)


/-- With an invertible change of splitting, symmetric rank distance
also contracts. -/
theorem transport_distance (U : V ≃ₗ[ℚ] V) (A B : Space) (H G : ℕ → Space) (n : ℕ)
    (h0 : H 0 = ⊥) (hn : H n = ⊤)
    (split : ∀ i < n, H (i+1) = H i ⊔ G i)
    (disj : ∀ i < n, Disjoint (H i) (G i))
    (strict : ∀ i < n, ∀ x ∈ H (i+1), U x - x ∈ H i)
    (ha : adapted H G n (A.map U.toLinearMap)) (hb : adapted H G n B) :
    loss (A.map U.toLinearMap) B + loss B (A.map U.toLinearMap) ≤
      loss A B + loss B A := by
  have sub : ∀ i < n, H i ≤ H (i+1) := by
    intro i hi
    rw [split i hi]
    exact le_sup_left
  have le := compare_layers H n _ _ h0 hn sub
    (associated_graded U.toLinearMap A B H G n split disj strict ha hb)
  apply Nat.add_le_add (transport_loss U.toLinearMap A B H G n h0 hn split disj strict ha hb)
  rw [loss,loss,inf_comm B (A.map _),inf_comm B A]
  exact Nat.sub_le_sub_left le _

#print axioms triangle
#print axioms map_loss
#print axioms transport_leak
#print axioms transport_distance
#print axioms one_flag
#print axioms two_flags
#print axioms triangular
#print axioms rank_square
#print axioms perturbed
#print axioms transport
#print axioms movement
#print axioms transport_XY
#print axioms compare_layers
#print axioms associated_graded
#print axioms transport_loss

/-!
## From the individual triangular actions to the three comparison words
-/

structure Layers (F H : ℕ → Space) (n : ℕ) : Prop where
  span : (Finset.range n).sup (fun i => F i ⊓ H (i+1)) = ⊤
  sub : ∀ i < n, H i ≤ H (i+1)
  disj : ∀ i < n, Disjoint (F i) (H i)
  zero : H 0 = ⊥
  top : H n = ⊤

def Lower (U : V ≃ₗ[ℚ] V) (H : ℕ → Space) (n : ℕ) : Prop :=
  ∀ i ≤ n, ∀ x ∈ H i, U x ∈ H i

def Strict (U : V ≃ₗ[ℚ] V) (H : ℕ → Space) (n : ℕ) : Prop :=
  ∀ i < n, ∀ x ∈ H (i+1), U x - x ∈ H i

section Triangular
variable {F H : ℕ → Submodule ℚ V} {n : ℕ} {X Y Z T : V ≃ₗ[ℚ] V}

omit [FiniteDimensional ℚ V] in
theorem Strict.lower (sx : Strict X H n) (lay : Layers F H n) : Lower X H n := by
  intro i hi x hx
  cases i with
  | zero =>
    rw [lay.zero] at hx ⊢
    change x = 0 at hx
    change X x = 0
    rw [hx,map_zero]
  | succ i => simpa using (H (i+1)).add_mem (lay.sub i hi (sx i hi x hx)) hx

omit [FiniteDimensional ℚ V] in
theorem Lower.mul (sx : Lower X H n) (sy : Lower Y H n) : Lower (X*Y) H n := by
  intro i hi x hx
  exact sx i hi _ (sy i hi x hx)

theorem Lower.inv (sx : Lower X H n) : Lower X⁻¹ H n := by
  intro i hi x hx
  have le : (H i).map X.toLinearMap ≤ H i := by
    rintro _ ⟨y,hy,rfl⟩
    exact sx i hi y hy
  have eq := Submodule.eq_of_le_of_finrank_eq le (X.finrank_map_eq (H i))
  obtain ⟨y,hy,he⟩ := (show x ∈ (H i).map X.toLinearMap by rw [eq]; exact hx)
  change X y = x at he
  rw [← he]
  simpa using hy

omit [FiniteDimensional ℚ V] in
theorem nil_of_strict (lay : Layers F H n) (sz : Strict Z H n) :
    ∃ m : ℕ, (Z.toLinearMap - 1)^m = 0 := by
  let N := Z.toLinearMap - 1
  have aux : ∀ i ≤ n, ∀ x ∈ H i, (N^i) x = 0 := by
    intro i
    induction i with
    | zero =>
      intro _ x hx
      rw [lay.zero] at hx
      change x = 0 at hx
      rw [hx,map_zero]
    | succ i ih =>
      intro hi x hx
      rw [pow_succ,Module.End.mul_apply]
      exact ih (by omega) _ (sz i hi x hx)
  refine ⟨n,?_⟩
  apply LinearMap.ext
  intro x
  exact aux n le_rfl x (by rw [lay.top]; exact Submodule.mem_top)

private theorem strict_quotient (lx : Lower X H n)
    (e : ∀ i < n, ∀ x ∈ H (i+1), Y x - X x ∈ H i) :
    Strict (X⁻¹ * Y) H n := by
  intro i hi x hx
  have a := lx.inv i (Nat.le_of_lt hi) _ (e i hi x hx)
  simpa using a

theorem word_pair (lay : Layers F H n) (sx : Strict X H n) (ly : Lower Y H n)
    (sz : Strict Z H n) (lt : Lower T H n) :
    FilterPair ((Y*X)⁻¹*T*(X*Y)).toLinearMap ((Y*X)⁻¹*Z*(X*Y)).toLinearMap F H n := by
  have lx := sx.lower lay
  have a := ly.mul lx
  have b := lx.mul ly
  have p := (a.inv.mul lt).mul b
  have s : Strict ((Y*X)⁻¹ * (Z * (X*Y))) H n := by
    apply strict_quotient a
    intro i hi x hx
    have u := sz i hi _ (b (i+1) hi x hx)
    have v := sx i hi (Y x) (ly (i+1) hi x hx)
    have w := ly i (Nat.le_of_lt hi) _ (sx i hi x hx)
    rw [map_sub] at w
    change Z (X (Y x)) - X (Y x) ∈ H i at u
    change Z (X (Y x)) - Y (X x) ∈ H i
    have eq : Z (X (Y x)) - Y (X x) =
        (Z (X (Y x)) - X (Y x)) + (X (Y x) - Y x) - (Y (X x) - Y x) := by abel
    rw [eq]
    exact (H i).sub_mem ((H i).add_mem u v) w
  rw [← mul_assoc] at s
  exact ⟨lay.span,lay.sub,lay.disj,fun i hi => p (i+1) hi,s⟩

theorem single_pair (lay : Layers F H n) (st : Strict T H n) (sz : Strict Z H n) :
    FilterPair (T⁻¹*Z).toLinearMap (T⁻¹*Z).toLinearMap F H n := by
  have s : Strict (T⁻¹ * Z) H n := by
    apply strict_quotient (st.lower lay)
    intro i hi x hx
    simpa only [sub_sub_sub_cancel_right] using (H i).sub_mem (sz i hi x hx) (st i hi x hx)
  exact ⟨lay.span,lay.sub,lay.disj,fun i hi => s.lower lay (i+1) hi,s⟩


omit [FiniteDimensional ℚ V] in
/-- An operator strictly lowering one axis and preserving the other
strictly lowers their sum. The input is a single basis for the two axes.
There is no assumption on the dimensions of the score spaces. -/
theorem strict_add {α : Type*} {G J : ℕ → Submodule ℚ V} {m : ℕ}
    (b : Basis α ℚ V) (x y : α → ℕ)
    (hx : ∀ a, x a < n) (hy : ∀ a, y a < m)
    (hc : ∀ k, H k = Submodule.span ℚ (b '' {a | x a < k}))
    (gc : ∀ k, G k = Submodule.span ℚ (b '' {a | y a < k}))
    (jc : ∀ k, J k = Submodule.span ℚ (b '' {a | x a + y a < k}))
    (sx : Strict X H n) (lx : Lower X G m) (l : ℕ) : Strict X J l := by
  intro k _
  let N := X.toLinearMap - LinearMap.id
  change J (k+1) ≤ (J k).comap N
  rw [jc,Submodule.span_le]
  rintro _ ⟨a,ha,rfl⟩
  change x a + y a < k+1 at ha
  have u : b a ∈ H (x a + 1) := by
    rw [hc]
    exact Submodule.subset_span ⟨a,Nat.lt_succ_self _,rfl⟩
  have v : b a ∈ G (y a + 1) := by
    rw [gc]
    exact Submodule.subset_span ⟨a,Nat.lt_succ_self _,rfl⟩
  have r := sx _ (hx a) (b a) u
  have s := (G (y a + 1)).sub_mem (lx _ (hy a) _ v) v
  rw [hc,Basis.mem_span_image] at r
  rw [gc,Basis.mem_span_image] at s
  change X (b a) - b a ∈ J k
  rw [jc,Basis.mem_span_image]
  intro c h
  have h₁ : x c < x a := r h
  have h₂ : y c < y a + 1 := s h
  change x c + y c < k
  omega

end Triangular
#print axioms nil_of_strict
#print axioms word_pair
#print axioms single_pair
#print axioms strict_add

omit [FiniteDimensional ℚ V] in
private theorem grade_projection (H G : Space) (hd : Disjoint H G) :
    ∃ P : Op, (∀ x ∈ H, P x = x) ∧ (∀ x ∈ G, P x = 0) := by
  let f := G.mkQ.comp H.subtype
  have hk : LinearMap.ker f = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have h : (x : V) ∈ G := by
      rw [← G.ker_mkQ]; exact hx
    change x = 0
    exact Subtype.ext (Submodule.disjoint_def.mp hd _ x.property h)
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective hk
  refine ⟨H.subtype.comp (g.comp G.mkQ), ?_, ?_⟩
  · intro x hx
    exact congrArg H.subtype (LinearMap.congr_fun hg ⟨x,hx⟩)
  · intro x hx
    have he : G.mkQ x = 0 := by
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ]; exact hx
    simp [LinearMap.comp_apply,he]

omit [FiniteDimensional ℚ V] in
private theorem partial_transport (H G G' : ℕ → Space) (n : ℕ)
    (split : ∀ i < n, H (i+1) = H i ⊔ G i)
    (split' : ∀ i < n, H (i+1) = H i ⊔ G' i)
    (disj : ∀ i < n, Disjoint (H i) (G i))
    (disj' : ∀ i < n, Disjoint (H i) (G' i)) :
    ∃ U : Op, ∀ i < n, ∀ x ∈ G i, U x ∈ G' i ∧ U x - x ∈ H i := by
  induction n with
  | zero => exact ⟨LinearMap.id, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨U,hU⟩ := ih (fun i hi => split i (by omega))
      (fun i hi => split' i (by omega)) (fun i hi => disj i (by omega))
      (fun i hi => disj' i (by omega))
    obtain ⟨P,hP,hz⟩ := grade_projection _ _ (disj n (Nat.lt_succ_self n))
    obtain ⟨Q,hQ,hz'⟩ := grade_projection _ _ (disj' n (Nat.lt_succ_self n))
    refine ⟨U.comp P + (LinearMap.id - Q), ?_⟩
    intro i hi x hx
    change U (P x) + (x - Q x) ∈ G' i ∧ U (P x) + (x - Q x) - x ∈ H i
    by_cases he : i = n
    · subst i
      have hm : x ∈ H (n+1) := by rw [split n (Nat.lt_succ_self n)]; exact Submodule.mem_sup_right hx
      rw [split' n (Nat.lt_succ_self n)] at hm
      obtain ⟨y,hy,z,hz₂,he⟩ := Submodule.mem_sup.mp hm
      rw [hz x hx,map_zero,zero_add,← he,map_add,hQ y hy,hz' z hz₂,add_zero,
        add_sub_cancel_left]
      exact ⟨hz₂, by rw [show z - (y + z) = -y by abel]; exact (H n).neg_mem hy⟩
    · have aux : ∀ k ≤ n, i < k → G i ≤ H k := by
        intro k
        induction k with
        | zero => omega
        | succ k hk =>
          intro h₁ h₂
          rw [split k (by omega)]
          rcases eq_or_ne i k with rfl | hne
          · exact le_sup_right
          · exact (hk (by omega) (by omega)).trans le_sup_left
      have hh := aux n le_rfl (by omega) hx
      rw [hP x hh,hQ x hh,sub_self,add_zero]
      exact hU i (by omega) x hx

/-- A change of splitting transports each grade by the identity on its
lower quotient. Any subspace adapted to both splittings is preserved
by this same transport. -/
theorem canonical_transport (H G G' : ℕ → Space) (n : ℕ)
    (h0 : H 0 = ⊥) (hn : H n = ⊤)
    (split : ∀ i < n, H (i+1) = H i ⊔ G i)
    (split' : ∀ i < n, H (i+1) = H i ⊔ G' i)
    (disj : ∀ i < n, Disjoint (H i) (G i))
    (disj' : ∀ i < n, Disjoint (H i) (G' i)) :
    ∃ u : V ≃ₗ[ℚ] V,
      (∀ i < n, ∀ x ∈ H (i+1), u x - x ∈ H i) ∧
      (∀ i < n, (G i).map u.toLinearMap = G' i) ∧
      ∀ A : Space, adapted H G n A → adapted H G' n A → A.map u.toLinearMap = A := by
  obtain ⟨U,hU⟩ := partial_transport H G G' n split split' disj disj'
  have preserve : ∀ i ≤ n, ∀ x ∈ H i, U x ∈ H i := by
    intro i
    induction i with
    | zero => intro hi x hx; rw [h0] at hx ⊢; rw [show x = 0 from hx,map_zero]; exact Submodule.zero_mem _
    | succ i ih =>
      intro hi x hx
      rw [split i hi] at hx
      obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
      rw [map_add,split' i hi]
      exact Submodule.add_mem_sup (ih (by omega) y hy) (hU i hi z hz).1
  have strict : ∀ i < n, ∀ x ∈ H (i+1), U x - x ∈ H i := by
    intro i hi x hx
    rw [split i hi] at hx
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add,show U y + U z - (y + z) = (U y - y) + (U z - z) by abel]
    exact (H i).add_mem ((H i).sub_mem (preserve i (by omega) y hy) hy) (hU i hi z hz).2
  have inj : Function.Injective U := by
    rw [← LinearMap.ker_eq_bot,eq_bot_iff]
    intro x hx
    have aux : ∀ i ≤ n, x ∈ H i → x = 0 := by
      intro i
      induction i with
      | zero => intro _ hh; rw [h0] at hh; exact hh
      | succ i ih =>
        intro hi hh
        have h := strict i hi x hh
        rw [LinearMap.mem_ker.mp hx,zero_sub] at h
        exact ih (by omega) ((H i).neg_mem_iff.mp h)
    exact aux n le_rfl (by rw [hn]; exact Submodule.mem_top)
  let u := LinearEquiv.ofBijective U ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩
  refine ⟨u,strict,?_,?_⟩
  · intro i hi
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨x,hx,rfl⟩
      exact (hU i hi x hx).1
    · rw [u.finrank_map_eq]
      have h := Submodule.finrank_sup_add_finrank_inf_eq (H i) (G i)
      have h' := Submodule.finrank_sup_add_finrank_inf_eq (H i) (G' i)
      rw [← split i hi,(disj i hi).eq_bot,finrank_bot] at h
      rw [← split' i hi,(disj' i hi).eq_bot,finrank_bot] at h'
      omega
  · intro A ha hb
    apply Submodule.eq_of_le_of_finrank_eq _ (u.finrank_map_eq A)
    rintro _ ⟨x,hx,rfl⟩
    have aux : ∀ i ≤ n, ∀ y ∈ A ⊓ H i, U y ∈ A := by
      intro i
      induction i with
      | zero =>
        rintro _ y ⟨_,hy⟩
        rw [h0] at hy
        rw [show y = 0 from hy,map_zero]
        exact A.zero_mem
      | succ i ih =>
        intro hi y hy
        obtain ⟨z,hz,t,⟨ht,htg⟩,he⟩ := Submodule.mem_sup.mp (ha i hi hy)
        obtain ⟨w,hw,v,⟨hv,hvg⟩,he'⟩ := Submodule.mem_sup.mp (hb i hi hy)
        have hz' : z ∈ A := by
          rw [← show y - t = z by rw [← he,add_sub_cancel_right]]
          exact A.sub_mem hy.1 ht
        have htv : v = U t := same_grade _ _ (disj' i hi) (x:=t) (y:=y)
          (by rw [← he,add_sub_cancel_right]; exact hz)
          (by rw [← neg_sub]; exact (H i).neg_mem (hU i hi t htg).2)
          (by rw [← he',add_sub_cancel_right]; exact hw) (hU i hi t htg).1 hvg
        rw [← he,map_add,← htv]
        exact A.add_mem (ih (by omega) z ⟨hz',hz⟩) hv
    exact aux n le_rfl x ⟨hx,by rw [hn]; exact Submodule.mem_top⟩

#print axioms canonical_transport

omit [FiniteDimensional ℚ V] in
/-- The quotient and grade conditions determine the change of splitting
uniquely, even before imposing preservation of any extra marking. -/
theorem canonical_transport_unique (H G G' : ℕ → Space) (n : ℕ)
    (h0 : H 0 = ⊥) (hn : H n = ⊤)
    (split : ∀ i < n, H (i+1) = H i ⊔ G i)
    (disj' : ∀ i < n, Disjoint (H i) (G' i))
    (u v : V ≃ₗ[ℚ] V)
    (hu : ∀ i < n, ∀ x ∈ H (i+1), u x - x ∈ H i)
    (hv : ∀ i < n, ∀ x ∈ H (i+1), v x - x ∈ H i)
    (hgu : ∀ i < n, (G i).map u.toLinearMap = G' i)
    (hgv : ∀ i < n, (G i).map v.toLinearMap = G' i) :
    u = v := by
  have aux : ∀ i ≤ n, ∀ x ∈ H i, u x = v x := by
    intro i
    induction i with
    | zero =>
      intro _ x hx
      rw [h0] at hx
      rw [show x = 0 from hx,map_zero,map_zero]
    | succ i ih =>
      intro hi x hx
      rw [split i hi] at hx
      obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
      have hz' : z ∈ H (i+1) := by rw [split i hi]; exact Submodule.mem_sup_right hz
      rw [map_add,map_add,ih (by omega) y hy]
      congr 1
      apply sub_eq_zero.mp
      apply Submodule.disjoint_def.mp (disj' i hi)
      · simpa using (H i).sub_mem (hu i hi z hz') (hv i hi z hz')
      · exact (G' i).sub_mem (by rw [← hgu i hi]; exact ⟨z,hz,rfl⟩)
          (by rw [← hgv i hi]; exact ⟨z,hz,rfl⟩)
  exact LinearEquiv.ext fun x => aux n le_rfl x (by rw [hn]; exact Submodule.mem_top)

#print axioms canonical_transport_unique
end
end Graviterra.TransportLeak

/-!
# Directed rank loss contracts under addition of integer flags

A finite prefix suffices. The boundary term at the last threshold has
a favorable sign. Neither independence nor a common splitting of three
flags is needed.
-/
namespace Graviterra.FlagCost
noncomputable section
open Module Finset
variable {V : Type*} [AddCommGroup V] [Module ℚ V]
local notation "Space" => Submodule ℚ V
local notation "Seq" => ℕ → Space

def conv (F G : Seq) : Seq
  | 0 => F 0 ⊓ G 0
  | k+1 => (F (k+1) ⊓ G 0) ⊔ conv F (fun j => G (j+1)) k

theorem contains (F G : Seq) (k : ℕ) : F k ⊓ G 0 ≤ conv F G k := by
  cases k <;> simp [conv]

theorem below {F G : Seq} (hg : Antitone G) (k : ℕ) : conv F G k ≤ G 0 := by
  induction k generalizing G with
  | zero => exact inf_le_right
  | succ k ih =>
    rw [conv]
    exact sup_le inf_le_right ((ih (G:=fun j => G (j+1))
      (fun _ _ h => hg (Nat.succ_le_succ h))).trans (hg (by omega)))

theorem universal {F G : Seq} {k : ℕ} {U : Space} :
    conv F G k ≤ U ↔ ∀ i j, i+j = k → F i ⊓ G j ≤ U := by
  induction k generalizing G with
  | zero =>
    simp only [conv,Nat.add_eq_zero_iff]
    constructor
    · rintro h i j ⟨rfl,rfl⟩; exact h
    · exact fun h => h 0 0 ⟨rfl,rfl⟩
  | succ k ih =>
    rw [conv,sup_le_iff,ih]
    constructor
    · rintro ⟨h,h'⟩ i (_|j) e
      · rw [Nat.add_zero] at e; subst i; exact h
      · exact h' _ _ (by omega)
    · intro h
      exact ⟨h _ _ (by omega),fun i j e => h i (j+1) (by omega)⟩

theorem swap (F G : Seq) : conv F G = conv G F := by
  funext k
  have h (F G : Seq) : conv F G k ≤ conv G F k := by
    apply universal.mpr
    intro i j e
    rw [inf_comm]
    exact universal.mp (le_refl (conv G F k)) _ _ (by omega)
  exact le_antisymm (h F G) (h G F)

theorem lower {F G U : Seq} (h : U ≤ F) : conv U G ≤ conv F G :=
  fun k => universal.mpr fun i j e =>
    (inf_le_inf_right _ (h i)).trans (universal.mp (le_refl (conv F G k)) i j e)

theorem down {F G : Seq} (hf : Antitone F) (hg : Antitone G) :
    Antitone (conv F G) := by
  apply antitone_nat_of_succ_le
  intro k
  apply universal.mpr
  intro i j h
  cases j with
  | zero =>
    exact (inf_le_inf_right _ (hf (show k ≤ i by omega))).trans (contains F G k)
  | succ j =>
    exact (inf_le_inf_left _ (hg (Nat.le_succ j))).trans
      (universal.mp (le_refl (conv F G k)) i j (by omega))

variable [FiniteDimensional ℚ V]
def dim (X : Space) : ℤ := finrank ℚ X
def rest (G : Seq) : Seq := fun k => G (k+1)
omit [FiniteDimensional ℚ V] in
theorem tail_down {G : Seq} (hg : Antitone G) : Antitone (rest G) :=
  fun _ _ h => hg (Nat.succ_le_succ h)

theorem dim_conv {F G : Seq} (hf : Antitone F) (hg : Antitone G) (k : ℕ) :
    dim (conv F G (k+1)) = dim (F (k+1) ⊓ G 0) - dim (F (k+1) ⊓ G 1)
      + dim (conv F (rest G) k) := by
  have e : (F (k+1) ⊓ G 0) ⊓ conv F (rest G) k = F (k+1) ⊓ G 1 :=
    le_antisymm (le_inf (inf_le_left.trans inf_le_left)
      (inf_le_right.trans (below (tail_down hg) k))) (le_inf
          (inf_le_inf_left _ (hg (by omega)))
          ((inf_le_inf_right _ (hf (Nat.le_succ k))).trans (contains F (rest G) k)))
  have h := Submodule.finrank_sup_add_finrank_inf_eq (F (k+1) ⊓ G 0) (conv F (rest G) k)
  rw [e] at h
  rw [conv]
  unfold dim
  unfold rest at *
  omega


def w (F : Seq) (n : ℕ) := ∑ k ∈ range n, dim (F k)
def cap (F : Seq) (U : Space) : Seq := fun i => F i ⊓ U

theorem mono {A B : Space} (h : A ≤ B) : dim A ≤ dim B := by
  unfold dim
  exact_mod_cast Submodule.finrank_mono h

theorem recursion {F G : Seq} (hf : Antitone F) (hg : Antitone G) (n : ℕ) :
    w (conv F G) (n+1) =
      w (cap F (G 0)) (n+1) - w (cap F (G 1)) (n+1)
      + dim (F 0 ⊓ G 1) + w (conv F (rest G)) n := by
  unfold w
  rw [sum_range_succ',sum_range_succ',sum_range_succ']
  have z : conv F G 0 = F 0 ⊓ G 0 := rfl
  simp only [z,dim_conv hf hg,cap,sum_add_distrib,sum_sub_distrib]
  ring

theorem comparison {F U G : Seq} (hf : Antitone F) (hu : Antitone U) (hg : Antitone G)
    (le : U ≤ F) (he : F 0 = U 0) (n : ℕ) :
    w (conv F G) n - w (conv U G) n ≤ w (cap F (G 0)) n - w (cap U (G 0)) n := by
  induction n generalizing G with
  | zero => simp [w]
  | succ n ih =>
    rw [recursion hf hg,recursion hu hg,he]
    have h := ih (tail_down hg)
    change _ ≤ w (cap F (G 1)) n - w (cap U (G 1)) n at h
    have a : dim (cap U (G 1) n) ≤ dim (cap F (G 1) n) :=
      mono (inf_le_inf_right _ (le n))
    have b (H : Seq) : w H (n+1) = w H n + dim (H n) := sum_range_succ _ _
    rw [b (cap F (G 1)),b (cap U (G 1))]
    linarith

def cost (n : ℕ) (F G : Seq) := w F n - w (F ⊓ G) n

theorem w_mono {F G : Seq} (le : F ≤ G) (n : ℕ) : w F n ≤ w G n :=
  sum_le_sum fun i _ => mono (le i)

theorem contract {F U G : Seq} (hf : Antitone F) (hu : Antitone U) (hg : Antitone G)
    (he : F 0 = U 0) (hz : G 0 = ⊤) (n : ℕ) :
    cost n (conv F G) (conv U G) ≤ cost n F U := by
  have h := comparison hf (hu:=show Antitone (F ⊓ U) from
    fun _ _ a => inf_le_inf (hf a) (hu a)) hg inf_le_left
      (by simp [he]) n
  have a : ∀ A : Seq, cap A (G 0) = A :=
    fun A => by funext k; rw [cap,hz,inf_top_eq]
  rw [a,a] at h
  have b : conv (F ⊓ U) G ≤ conv F G ⊓ conv U G :=
    le_inf (lower inf_le_left) (lower inf_le_right)
  exact (sub_le_sub le_rfl (w_mono b n)).trans h

#print axioms contract


def loss (A B : Space) := dim A - dim (A ⊓ B)

theorem nonneg (A B : Space) : 0 ≤ loss A B :=
  sub_nonneg.mpr (mono inf_le_left)

theorem triangle (A B C : Space) : loss A C ≤ loss A B + loss B C := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (A ⊓ B) (B ⊓ C)
  have x := Submodule.finrank_mono (show (A ⊓ B) ⊔ (B ⊓ C) ≤ B from sup_le inf_le_right inf_le_left)
  have y := Submodule.finrank_mono (show (A ⊓ B) ⊓ (B ⊓ C) ≤ A ⊓ C from
    le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right))
  unfold loss dim
  omega

omit [FiniteDimensional ℚ V] in
theorem sum_loss (n : ℕ) (F U : Seq) : cost n F U = ∑ k ∈ range n, loss (F k) (U k) := by
  simp only [loss,sum_sub_distrib,cost,w,Pi.inf_apply]

theorem cost_triangle (n : ℕ) (F U G : Seq) :
    cost n F G ≤ cost n F U + cost n U G := by
  rw [sum_loss,sum_loss,sum_loss,← sum_add_distrib]
  exact sum_le_sum (fun _ _ => triangle _ _ _)

theorem drop_le (n a : ℕ) (F G : Seq) :
    cost n (fun i => F (a+i)) (fun i => G (a+i)) ≤ cost (a+n) F G := by
  rw [sum_loss,sum_loss,sum_range_add]
  exact le_add_of_nonneg_left (sum_nonneg fun _ _ => nonneg _ _)

structure Flag (V : Type*) [AddCommGroup V] [Module ℚ V] where
  cut : ℕ → Submodule ℚ V
  first : cut 0 = ⊤
  dec : Antitone cut

namespace Flag
variable {F G X Y H : Flag V} {d e : ℤ}
def add (F G : Flag V) : Flag V :=
  ⟨conv F.cut G.cut,by simp [conv,F.first,G.first],down F.dec G.dec⟩

def Near (d : ℤ) (F G : Flag V) : Prop := ∀ n, cost n F.cut G.cut ≤ d

omit [FiniteDimensional ℚ V] in
theorem same (F : Flag V) : Near 0 F F := fun _ => by simp [cost]

theorem Near.tri (a : Near d F G) (b : Near e G H) : Near (d+e) F H :=
  fun n => (cost_triangle n _ _ _).trans (add_le_add (a n) (b n))

theorem Near.plus (x : Near d F X) (y : Near e G Y) :
    Near (d+e) (F.add G) (X.add Y) := by
  intro n
  apply (cost_triangle n _ (conv X.cut G.cut) _).trans
  apply add_le_add
  · exact (contract F.dec X.dec G.dec (F.first.trans X.first.symm) G.first n).trans (x n)
  · change cost n (conv X.cut G.cut) (conv X.cut Y.cut) ≤ e
    rw [swap X.cut G.cut,swap X.cut Y.cut]
    exact (contract G.dec Y.dec X.dec (G.first.trans Y.first.symm) X.first n).trans (y n)

local notation "Iso" => V ≃ₗ[ℚ] V

def move (u : Iso) (F : Flag V) : Flag V :=
  ⟨fun k => (F.cut k).map u.toLinearMap, by simp [F.first],
    fun _ _ h => Submodule.map_mono (F.dec h)⟩

omit [FiniteDimensional ℚ V] in
theorem ext {A B : Flag V} (h : A.cut = B.cut) : A = B := by
  cases A; cases B; congr

omit [FiniteDimensional ℚ V] in
theorem move_mul (u v : Iso) (F : Flag V) : move (u*v) F = move u (move v F) := by
  apply ext
  funext k
  simp only [move,← Submodule.map_comp]
  rfl

omit [FiniteDimensional ℚ V] in
theorem move_add (u : Iso) (F G : Flag V) : move u (F.add G) = (move u F).add (move u G) := by
  have aux (A B : Seq) (k : ℕ) :
      (conv A B k).map u.toLinearMap =
        conv (fun i => (A i).map u.toLinearMap) (fun i => (B i).map u.toLinearMap) k := by
    induction k generalizing B with
    | zero => simp only [conv, Submodule.map_inf _ u.injective]
    | succ k ih =>
      rw [conv,conv,Submodule.map_sup,Submodule.map_inf _ u.injective,ih]
  exact ext (funext (aux F.cut G.cut))

omit [FiniteDimensional ℚ V] in
theorem dim_map (A : Space) (u : Iso) : dim (A.map u.toLinearMap) = dim A := by
  unfold dim
  rw [LinearEquiv.finrank_map_eq]

omit [FiniteDimensional ℚ V] in
theorem isometry (u : Iso) (F G : Flag V) (n : ℕ) :
    cost n (move u F).cut (move u G).cut = cost n F.cut G.cut := by
  rw [sum_loss,sum_loss]
  apply sum_congr rfl
  intro i _
  simp only [loss,move,← Submodule.map_inf _ u.injective,dim_map]

omit [FiniteDimensional ℚ V] in
theorem Near.move (h : Near d F G) (u : Iso) :
    Near d (Flag.move u F) (Flag.move u G) := fun n => (isometry u F G n).trans_le (h n)

#print axioms Near.plus
#print axioms isometry
end Flag

abbrev Slot (V : Type*) [AddCommGroup V] [Module ℚ V] := Fin (finrank ℚ V)
def cells (b : Basis (Slot V) ℚ V) (s : Set (Slot V)) : Space :=
  Submodule.span ℚ (b '' s)

omit [FiniteDimensional ℚ V] in
theorem cells_mono {b : Basis (Slot V) ℚ V} {s t : Set (Slot V)} (h : s ⊆ t) :
    cells b s ≤ cells b t :=
  Submodule.span_mono (Set.image_mono h)

omit [FiniteDimensional ℚ V] in
theorem cells_join (b : Basis (Slot V) ℚ V) (s t : Set (Slot V)) :
    cells b (s ∪ t) = cells b s ⊔ cells b t := by
  unfold cells
  rw [Set.image_union, Submodule.span_union]

omit [FiniteDimensional ℚ V] in
theorem cells_meet (b : Basis (Slot V) ℚ V) (s t : Set (Slot V)) :
    cells b (s ∩ t) = cells b s ⊓ cells b t := by
  ext m
  simp only [Submodule.mem_inf,cells, Basis.mem_span_image,Set.subset_inter_iff]
omit [FiniteDimensional ℚ V] in
theorem dim_cells (b : Basis (Slot V) ℚ V) (s : Finset (Slot V)) :
    dim (cells b ↑s) = (s.card : ℤ) := by
  have h := finrank_span_eq_card (b.linearIndependent.comp
    (fun i : (↥s) => i.val) Subtype.val_injective)
  have e : Set.range (b ∘ fun i : (↥s) => i.val) = b '' (s : Set _) := by ext z; simp
  rw [e,Fintype.card_coe] at h
  unfold dim cells
  exact_mod_cast h

def Reads (F : Flag V) (b : Basis (Slot V) ℚ V) (x : Slot V → ℕ) :=
  ∀ k, F.cut k = cells b {i | k ≤ x i}

section Coordinates
omit [FiniteDimensional ℚ V]
variable {F G : Flag V} {b : Basis (Slot V) ℚ V} {x y : Slot V → ℕ}

theorem Reads.add (hf : Reads F b x) (hg : Reads G b y) : Reads (F.add G) b (x+y) := by
  intro k
  apply le_antisymm
  · apply universal.mpr
    intro i j e
    rw [hf,hg,← cells_meet]
    apply cells_mono
    intro a ha
    exact e ▸ Nat.add_le_add ha.1 ha.2
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    change k ≤ x i + y i at hi
    let s := min k (x i)
    let t := k-s
    have h : F.cut s ⊓ G.cut t ≤ (F.add G).cut k :=
      universal.mp (le_refl (conv F.cut G.cut k)) s t (by unfold t s; omega)
    apply h
    rw [hf,hg,← cells_meet]
    exact Submodule.subset_span ⟨i,⟨show s ≤ x i from min_le_right _ _,show t ≤ y i by unfold t s; omega⟩,rfl⟩

theorem Reads.move (hf : Reads F b x) (u : V ≃ₗ[ℚ] V) :
    Reads (Flag.move u F) (b.map u) x := by
  intro k
  simp only [Flag.move,hf k,cells,Submodule.map_span]
  rw [Set.image_image]
  rfl

end Coordinates

omit [FiniteDimensional ℚ V] in
theorem loss_cells (b : Basis (Slot V) ℚ V) (x y : Slot V → ℕ) (k : ℕ) :
    loss (cells b {i | k ≤ x i}) (cells b {i | k ≤ y i}) =
    ∑ i, if k ≤ x i ∧ y i < k then (1:ℤ) else 0 := by
  let s := univ.filter fun i => k ≤ x i
  let t := univ.filter fun i => k ≤ y i
  have e : {i | k ≤ x i} = (s:Set _) := by ext; simp [s]
  have f : {i | k ≤ y i} = (t:Set _) := by ext; simp [t]
  rw [loss,← cells_meet,e,f,← Finset.coe_inter,dim_cells,dim_cells,← sum_filter,sum_const,
    nsmul_eq_mul,mul_one]
  have c := card_sdiff_add_card_inter s t
  have he : univ.filter (fun i => k ≤ x i ∧ y i < k) = s \ t := by
    ext; simp [s,t]
  rw [he]
  omega

theorem count (n x y : ℕ) :
    (∑ k ∈ range n, if k ≤ x ∧ y < k then (1:ℤ) else 0) ≤ ((x:ℤ)-y)^2 := by
  have h (m : ℕ) : (∑ k ∈ range m, if k ≤ x ∧ y < k then (1:ℤ) else 0) =
      ((min m (x+1) - (y+1):ℕ):ℤ) := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ,ih]; split <;> omega
  rw [h]
  have a : (x:ℤ)-y ≤ ((x:ℤ)-y)^2 := by
    have b : 0 ≤ ((x:ℤ)-y) * ((x:ℤ)-y-1) := by
      by_cases z : (x:ℤ) ≤ y
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · exact mul_nonneg (by omega) (by omega)
    linarith
  have := sq_nonneg ((x:ℤ)-y)
  omega

def Compare (d : ℤ) (F G : Flag V) :=
  ∃ (b : Basis (Slot V) ℚ V) (x y : Slot V → ℕ), Reads F b x ∧ Reads G b y ∧
    ∑ i, ((x i:ℤ)-y i)^2 ≤ d

omit [FiniteDimensional ℚ V] in
theorem Compare.bound {F G : Flag V} {d : ℤ} (h : Compare d F G) : Flag.Near d F G := by
  obtain ⟨b,x,y,hf,hg,hd⟩ := h
  intro n
  rw [sum_loss]
  unfold Reads at hf hg
  simp only [hf,hg,loss_cells]
  rw [sum_comm]
  exact le_trans (sum_le_sum fun _ _ => count _ _ _) hd

#print axioms Reads.add
#print axioms Compare.bound


namespace Flag
local notation "Iso" => V ≃ₗ[ℚ] V
structure Within (d : ℤ) (A B : Flag V) : Prop where
  toNear : Near d A B
  back : Near d B A

variable {A B : Flag V} {d : ℤ}

omit [FiniteDimensional ℚ V] in
theorem compare_reverse (h : Compare d A B) : Compare d B A := by
  obtain ⟨b,x,y,hx,hy,hd⟩ := h
  refine ⟨b,y,x,hy,hx,le_trans (le_of_eq ?_) hd⟩
  exact sum_congr rfl fun _ _ => by ring

omit [FiniteDimensional ℚ V] in
theorem w_move (u : Iso) (A : Flag V) (n : ℕ) : w (move u A).cut n = w A.cut n :=
  sum_congr rfl fun _ _ => dim_map _ _

theorem projected (u : Iso) (h : Compare d A B) (L M : Seq) (m : ℕ)
    (zero : L 0 = ⊥) (last : L m = ⊤)
    (split : ∀ i < m, L (i+1) = L i ⊔ M i)
    (disj : ∀ i < m, Disjoint (L i) (M i))
    (strict : ∀ i < m, ∀ x ∈ L (i+1), u x - x ∈ L i)
    (ha : ∀ k, TransportLeak.adapted L M m ((move u A).cut k))
    (hb : ∀ k, TransportLeak.adapted L M m (B.cut k)) :
    Within d (move u A) B := by
  have aux (n : ℕ) : cost n (move u A).cut B.cut ≤ cost n A.cut B.cut := by
    rw [sum_loss,sum_loss]
    apply sum_le_sum
    intro i _
    have r := TransportLeak.transport_loss u.toLinearMap (A.cut i) (B.cut i)
      L M m zero last split disj strict (ha i) (hb i)
    have h₁ := Submodule.finrank_mono (show A.cut i ⊓ B.cut i ≤ A.cut i from inf_le_left)
    unfold TransportLeak.loss at r
    simp only [loss,dim,move]
    omega
  refine ⟨fun n => (aux n).trans (h.bound n),?_⟩
  intro n
  apply le_trans _ ((compare_reverse h).bound n)
  have y := aux n
  unfold cost at *
  rw [w_move] at y
  rw [inf_comm,inf_comm B.cut A.cut]
  linarith

end Flag


namespace Flag
local notation "Iso" => V ≃ₗ[ℚ] V

/-- In a frame, a total plus the opposite scores on the other two
axes gives the requested singleton score up to a constant. -/
def Decode (H X Y A : Flag V) (a : ℕ) : Prop :=
  ∃ (b : Basis (Slot V) ℚ V) (h x y s : Slot V → ℕ),
    Reads H b h ∧ Reads X b x ∧ Reads Y b y ∧ Reads A b s ∧
      ∀ i, h i+x i+y i = a+s i

omit [FiniteDimensional ℚ V] in
theorem decoded {H X Y A : Flag V} {a : ℕ} (r : Decode H X Y A a) (k : ℕ) :
    ((H.add X).add Y).cut (a+k) = A.cut k := by
  obtain ⟨b,h,x,y,s,hh,hx,hy,hs,eq⟩ := r
  rw [((hh.add hx).add hy) _,hs k]
  congr 1
  ext i
  simp only [Set.mem_setOf_eq,Pi.add_apply,eq,add_le_add_iff_left]

/-- The two frame totals may use different splittings. The transport
and the target decomposition share the indicated lower flag. -/
def Test (d : ℤ) (u : Iso) (X Y A X' B : Flag V) : Prop :=
  ∃ (H H' : Flag V) (L M : Seq) (m a : ℕ),
    Compare d H H' ∧ Decode H X Y A a ∧ Decode H' X' Y B a ∧
    L 0 = ⊥ ∧ L m = ⊤ ∧
    (∀ i < m, L (i+1) = L i ⊔ M i) ∧
    (∀ i < m, Disjoint (L i) (M i)) ∧
    (∀ i < m, ∀ v ∈ L (i+1), u v - v ∈ L i) ∧
    (∀ k, TransportLeak.adapted L M m ((move u H).cut k)) ∧
    (∀ k, TransportLeak.adapted L M m (H'.cut k))

theorem transfer {u : Iso} {X Y A X' B : Flag V} {d : ℤ}
    (h : Test d u X Y A X' B) (mx : move u X = X') (my : move u Y = Y) :
    Within d (move u A) B := by
  obtain ⟨H,H',L,M,m,a,c,s,t,z,l,h1,h2,h3,h4,h5⟩ := h
  have b := projected u c L M m z l h1 h2 h3 h4 h5
  have f := (b.toNear.plus (same X')).plus (same Y)
  have g := (b.back.plus (same X')).plus (same Y)
  simp only [add_zero] at f g
  let S := ((move u H).add X').add Y
  let T := (H'.add X').add Y
  have r : (fun i => S.cut (a+i)) = (move u A).cut := by
    unfold S
    rw [← mx,← move_add]
    have e : ((move u (H.add X)).add Y) = move u ((H.add X).add Y) := by
      rw [move_add u (H.add X) Y,my]
    rw [e]
    funext i
    simp only [move,decoded s]
  have r' : (fun i => T.cut (a+i)) = B.cut := funext (decoded t)
  constructor
  · intro n
    have q := drop_le n a S.cut T.cut
    rw [r,r'] at q
    exact q.trans (f _)
  · intro n
    have q := drop_le n a T.cut S.cut
    rw [r,r'] at q
    exact q.trans (g _)

#print axioms transfer
end Flag


namespace Flag
local notation "Iso" => V ≃ₗ[ℚ] V
theorem total_eq (u : Iso) (F : Flag V) (n : ℕ) :
    (TransportLeak.total u.toLinearMap F.cut n : ℤ) =
      cost n (move u F).cut F.cut := by
  unfold TransportLeak.total
  rw [Nat.cast_sum,sum_loss]
  apply sum_congr rfl
  intro i _
  unfold TransportLeak.leak TransportLeak.loss
  rw [Nat.cast_sub (Submodule.finrank_mono inf_le_left)]
  rfl

theorem charge {u v : Iso} {F : Flag V} {e : ℤ} (h : Near e (move u F) (move v F))
    (n : ℕ) : (TransportLeak.total (v⁻¹ * u).toLinearMap F.cut n : ℤ) ≤ e := by
  rw [total_eq,← isometry v,← move_mul,mul_inv_cancel_left]
  exact h n

/-- Names in the positive and dual Fano diagrams. -/
structure Points (V : Type*) [AddCommGroup V] [Module ℚ V] where
  p : Flag V
  q : Flag V
  d : Flag V
  e : Flag V
  f : Flag V
  g : Flag V
  r' : Flag V
  q' : Flag V
  d' : Flag V
  e' : Flag V
  f' : Flag V
  g' : Flag V

structure Square (s : Points V) (X Y Z T : Iso) (d : ℤ) : Prop where
  xp : move X s.p = s.d
  xr : move X s.r' = s.r'
  xf : move X s.f = s.f
  yr : move Y s.r' = s.f'
  yp : move Y s.p = s.p
  yd : move Y s.d' = s.d'
  zp : move Z s.p = s.e
  zq : move Z s.q = s.q
  zf : move Z s.f = s.f
  tr : move T s.r' = s.e'
  tq : move T s.q' = s.q'
  td : move T s.d' = s.d'
  xcross : Test d X s.p s.f s.f' s.d s.g'
  ycross : Test d Y s.r' s.d' s.d s.f' s.g
  zcross : Test d Z s.p s.f s.f' s.e s.g'
  tcross : Test d T s.r' s.d' s.d s.e' s.g
  zdual : Test d Z s.p s.q s.r' s.e s.e'
  tdual : Test d T s.r' s.q' s.p s.e' s.e

theorem paths {s : Points V} {X Y Z T : Iso} {d : ℤ} (sq : Square s X Y Z T d) :
    Near (d+d) (move (T * (X*Y)) s.p) (move (Y*X) s.p) ∧
    Near (d+d) (move (Z * (Y*X)) s.r') (move (X*Y) s.r') ∧
    Near (d+d) (move Z (s.p.add s.r')) (move T (s.p.add s.r')) := by
  rw [move_mul,move_mul,move_mul,move_mul,move_mul,move_mul,
    sq.yp,sq.xp,sq.xr,sq.yr,move_add,move_add,sq.zp,sq.tr]
  refine ⟨?_,?_,?_⟩
  · exact (transfer sq.tcross sq.tr sq.td).toNear.tri (transfer sq.ycross sq.yr sq.yd).back
  · exact (transfer sq.zcross sq.zp sq.zf).toNear.tri (transfer sq.xcross sq.xp sq.xf).back
  · exact (transfer sq.tdual sq.tr sq.tq).back.plus (transfer sq.zdual sq.zp sq.zq).toNear

theorem bridge {s : Points V} {X Y Z T : Iso} {d : ℤ} (sq : Square s X Y Z T d)
    (nil : ∃ n : ℕ, (Z.toLinearMap - 1)^n = 0)
    {H I J : Seq} {f g k : ℕ}
    (p : TransportLeak.FilterPair (((Y*X)⁻¹*T*(X*Y)).toLinearMap)
      (((Y*X)⁻¹*Z*(X*Y)).toLinearMap) s.p.cut H f)
    (r : TransportLeak.FilterPair (((X*Y)⁻¹*Z*(Y*X)).toLinearMap)
      (((X*Y)⁻¹*T*(Y*X)).toLinearMap) s.r'.cut I g)
    (h : TransportLeak.FilterPair (T⁻¹*Z).toLinearMap (T⁻¹*Z).toLinearMap
      (s.p.add s.r').cut J k) (M : Space) :
    (TransportLeak.leak Z.toLinearMap M : ℤ) ≤ 10*d := by
  obtain ⟨a,b,c⟩ := paths sq
  have ha := charge a f
  have hb := charge b g
  have hc := charge c k
  rw [← mul_assoc] at ha hb
  have ht := TransportLeak.transport_XY X Y Z T nil M p r h
  omega

#print axioms paths
#print axioms bridge
end Flag


namespace Flag
open TransportLeak
local notation "Iso" => V ≃ₗ[ℚ] V
def grade (F : Flag V) (H : Seq) : Seq := fun i => F.cut i ⊓ H (i+1)

def Axis (F : Flag V) (H : Seq) (n : ℕ) : Prop :=
  ∃ (b : Basis (Slot V) ℚ V) (x : Slot V → ℕ), Reads F b x ∧
    (∀ i, x i < n) ∧ ∀ k, H k = cells b {i | x i < k}

def Fits (F : Flag V) (H : Seq) (n : ℕ) (A : Seq) : Prop :=
  ∀ k, adapted H (grade F H) n (A k)

omit [FiniteDimensional ℚ V] in
theorem fits_basis {F : Flag V} {H : ℕ → Submodule ℚ V} {n : ℕ} {b : Basis (Slot V) ℚ V}
    {x : Slot V → ℕ} (hf : Reads F b x) (hl : ∀ k, H k = cells b {i | x i < k})
    {A : Seq} (ha : ∀ k, ∃ S, A k = cells b S) : Fits F H n A := by
  intro k i _
  obtain ⟨S,hs⟩ := ha k
  rw [grade,hs,hl,hl,hf,← cells_meet,← cells_meet,← cells_meet,← cells_join]
  apply cells_mono
  rintro j ⟨a,b⟩
  rcases lt_or_ge (x j) i with h|h
  · exact Or.inl h
  exact Or.inr ⟨a,h,b⟩

variable {F G : Flag V} {H : ℕ → Submodule ℚ V} {n : ℕ}
omit [FiniteDimensional ℚ V] in
theorem Axis.split (hf : Axis F H n) :
    H 0 = ⊥ ∧ H n = ⊤ ∧ (∀ i < n, H i ≤ H (i+1)) ∧
      (∀ i < n, H (i+1) = H i ⊔ grade F H i) ∧
      (∀ i < n, Disjoint (H i) (grade F H i)) ∧ (∀ i < n, Disjoint (F.cut i) (H i)) := by
  obtain ⟨b,x,hx,hn,hl⟩ := hf
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [hl]
    simp [cells]
  · rw [hl,show {i | x i < n} = Set.univ from Set.eq_univ_of_forall hn]
    simp [cells,b.span_eq]
  · intro i _
    rw [hl,hl]
    exact cells_mono fun _ h => Nat.lt_succ_of_lt h
  · intro i _
    rw [grade,hx,hl,hl,← cells_meet,← cells_join]
    congr 1
    ext
    simp only [Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_union]
    omega
  · intro i _
    apply Disjoint.mono_right (show grade F H i ≤ F.cut i from inf_le_left)
    rw [disjoint_iff,hx,hl,← cells_meet]
    have e : {j | x j < i} ∩ {j | i ≤ x j} = ∅ := by ext; simp
    rw [e]
    simp [cells]
  · intro i _
    rw [disjoint_iff,hx,hl,← cells_meet]
    have e : {j | i ≤ x j} ∩ {j | x j < i} = ∅ := by ext; simp
    rw [e]
    simp [cells]

omit [FiniteDimensional ℚ V] in
theorem Axis.whole (hf : Axis F H n) : (range n).sup (grade F H) = ⊤ := by
  obtain ⟨b,x,hx,hn,hl⟩ := hf
  apply top_unique
  rw [← F.first,hx]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,_,rfl⟩
  apply (Finset.le_sup (f:=grade F H) (mem_range.mpr (hn i)) :
    grade F H (x i) ≤ (range n).sup (grade F H))
  rw [grade,hx,hl,← cells_meet]
  exact Submodule.subset_span ⟨i,⟨show x i ≤ x i from le_rfl,show x i < x i+1 from Nat.lt_succ_self _⟩,rfl⟩

omit [FiniteDimensional ℚ V] in
theorem Axis.mapped (hf : Axis F H n) (u : Iso)
    (maps : ∀ j < n, (grade F H j).map u.toLinearMap = grade G H j) (k : ℕ) :
    (move u F).cut k ≤ G.cut k := by
  obtain ⟨b,x,hx,hn,hl⟩ := hf
  change (F.cut k).map u.toLinearMap ≤ G.cut k
  rw [hx,cells,Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨i,hi,rfl⟩,rfl⟩
  apply (show grade G H (x i) ≤ G.cut k from inf_le_left.trans (G.dec hi))
  rw [← maps _ (hn i)]
  refine ⟨b i,?_,rfl⟩
  rw [grade,hx,hl,← cells_meet]
  exact Submodule.subset_span ⟨i,⟨show x i ≤ x i from le_rfl,show x i < x i+1 from Nat.lt_succ_self _⟩,rfl⟩

end Flag


namespace Flag
open TransportLeak
local notation "Iso" => V ≃ₗ[ℚ] V
variable {F G : Flag V} {H I : ℕ → Submodule ℚ V} {n m : ℕ}

omit [FiniteDimensional ℚ V] in
theorem Axis.layers (h : Axis F H n) : Layers F.cut H n := by
  obtain ⟨a,b,c,_,_,f⟩ := h.split
  exact ⟨h.whole,c,f,a,b⟩

def under (b : Basis (Slot V) ℚ V) (x : Slot V → ℕ) (k : ℕ) := cells b {i | x i < k}

def Joint (F G : Flag V) (H I : Seq) (n m : ℕ) : Prop :=
  ∃ (b : Basis (Slot V) ℚ V) (x y : Slot V → ℕ),
    Reads F b x ∧ Reads G b y ∧ (∀ j, x j < n) ∧ (∀ j, y j < m) ∧
    H = under b x ∧ I = under b y

omit [FiniteDimensional ℚ V] in
theorem drifts {b : Basis (Slot V) ℚ V} {x y : Slot V → ℕ}
    (hx : ∀ j, x j < n) (hy : ∀ j, y j < m)
    {u : Iso} (s : Strict u (under b x) n) (l : Lower u (under b y) m) :
    Strict u (under b (x+y)) (n+m) := by
  intro k _ v hv
  let L : V →ₗ[ℚ] V := u.toLinearMap - 1
  have h : under b (x+y) (k+1) ≤ (under b (x+y) k).comap L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    change x j + y j < k+1 at hj
    have ax : b j ∈ under b x (x j+1) :=
      Submodule.subset_span ⟨j,show x j < x j+1 by omega,rfl⟩
    have ay : b j ∈ under b y (y j+1) :=
      Submodule.subset_span ⟨j,show y j < y j+1 by omega,rfl⟩
    have a := s _ (hx j) _ ax
    have c := (under b y (y j+1)).sub_mem (l _ (hy j) _ ay) ay
    have sub : under b x (x j) ⊓ under b y (y j+1) ≤ under b (x+y) k := by
      rw [under,under,← cells_meet]
      apply cells_mono
      rintro i ⟨hi,hj'⟩
      change x i < x j at hi
      change y i < y j+1 at hj'
      change x i + y i < k
      omega
    exact sub (show u (b j) - b j ∈ _ from ⟨a,c⟩)
  exact h hv

theorem joint_pair (j : Joint F G H I n m) {Z T : Iso}
    (z : Strict Z H n) (z' : Lower Z I m)
    (t : Strict T I m) (t' : Lower T H n) :
    ∃ J, FilterPair (T⁻¹*Z).toLinearMap (T⁻¹*Z).toLinearMap (F.add G).cut J (n+m) := by
  obtain ⟨b,x,y,hx,hy,bx,by',rfl,rfl⟩ := j
  have a : Axis (F.add G) (under b (x+y)) (n+m) :=
    ⟨b,x+y,hx.add hy,fun i => Nat.add_lt_add (bx i) (by' i),fun _ => rfl⟩
  have h := drifts by' bx t t'
  rw [add_comm y x,add_comm m n] at h
  exact ⟨_,single_pair a.layers h (drifts bx by' z z')⟩

#print axioms joint_pair
end Flag


namespace Flag
open TransportLeak
local notation "Iso" => V ≃ₗ[ℚ] V
variable {F G : Flag V} {H : ℕ → Submodule ℚ V} {n : ℕ}

/-- These data involve only simultaneous splittings of given flags.
The transport is constructed from them. -/
structure Change (F G : Flag V) (H : Seq) (n : ℕ) (u : Iso) : Prop where
  strict : Strict u H n
  lower : Lower u H n
  maps : ∀ i < n, (grade F H i).map u.toLinearMap = grade G H i
  axis : move u F = G
  fixed : ∀ A : Seq, Fits F H n A → Fits G H n A → ∀ k, (A k).map u.toLinearMap = A k

theorem build (a : Axis F H n) (b : Axis G H n) : ∃ u, Change F G H n u := by
  obtain ⟨z,l,_,s,d,_⟩ := a.split
  obtain ⟨_,_,_,s',d',_⟩ := b.split
  obtain ⟨u,h,m,p⟩ := canonical_transport H _ _ n z l s s' d d'
  have h' : Strict u H n := h
  refine ⟨u,h',h'.lower a.layers,m,?_,fun A x y k => p _ (x k) (y k)⟩
  have rev (i : ℕ) (hi : i < n) :
      (grade G H i).map u.symm.toLinearMap = grade F H i := by
    rw [← m i hi,← Submodule.map_comp]
    simp
  apply ext
  funext i
  apply le_antisymm (a.mapped u m i)
  intro x hx
  exact ⟨u.symm x,b.mapped u.symm rev i ⟨x,hx,rfl⟩,u.apply_symm_apply x⟩

def Shared (F G : Flag V) (H : Seq) (n : ℕ) (A : Seq) :=
  Fits F H n A ∧ Fits G H n A

variable {u : V ≃ₗ[ℚ] V}
omit [FiniteDimensional ℚ V] in
theorem Change.kept (c : Change F G H n u) {A : Flag V}
    (h : Shared F G H n A.cut) : move u A = A :=
  ext (funext (c.fixed _ h.1 h.2))

omit [FiniteDimensional ℚ V] in
theorem Change.other (c : Change F G H n u) {A : ℕ → Submodule ℚ V}
    (h : Shared F G H n A) (m : ℕ) : Lower u A m := by
  intro i _ x hx
  have eq := c.fixed A h.1 h.2 i
  exact eq ▸ (show u x ∈ (A i).map u.toLinearMap from ⟨x,hx,rfl⟩)

theorem Change.carries (c : Change F G H n u) {A : ℕ → Submodule ℚ V}
    (h : Fits F H n A) : Fits G H n (fun k => (A k).map u.toLinearMap) := by
  intro k i hi
  have eq (j : ℕ) (hj : j ≤ n) : (H j).map u.toLinearMap = H j := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨x,hx,rfl⟩
      exact c.lower j hj _ hx
    exact LinearEquiv.finrank_map_eq u _
  have w := Submodule.map_mono (f:=u.toLinearMap) (h k i hi)
  rw [Submodule.map_inf _ u.injective,Submodule.map_sup,Submodule.map_inf _ u.injective,
    eq (i+1) hi,eq i (by omega),c.maps i hi] at w
  exact w

def Trial (d : ℤ) (F G : Flag V) (H : Seq) (n : ℕ) (Y A B : Flag V) :=
  ∃ (R S : Flag V) (a : ℕ), Compare d R S ∧ Decode R F Y A a ∧ Decode S G Y B a ∧
    Fits F H n R.cut ∧ Fits G H n S.cut

theorem Change.trial (c : Change F G H n u) (b : Axis G H n)
    {d : ℤ} {Y A B : Flag V} (h : Trial d F G H n Y A B) : Test d u F Y A G B := by
  obtain ⟨R,S,m,e,p,q,h₁,h₂⟩ := h
  obtain ⟨z,l,_,s,g,_⟩ := b.split
  exact ⟨R,S,H,grade G H,n,m,e,p,q,z,l,s,g,c.strict,c.carries h₁,h₂⟩

#print axioms build
#print axioms Change.trial
end Flag


namespace Flag
open TransportLeak

/-- Six signed comparisons and the simultaneous splittings they use.
No transport maps, word estimates, or independence laws are assumed. -/
structure Diagram (s : Points V) (H I : Seq) (n m : ℕ) (d : ℤ) : Prop where
  p : Axis s.p H n
  pd : Axis s.d H n
  pe : Axis s.e H n
  r : Axis s.r' I m
  rf : Axis s.f' I m
  re : Axis s.e' I m
  joint : Joint s.p s.r' H I n m
  xi : Shared s.p s.d H n I
  zi : Shared s.p s.e H n I
  yh : Shared s.r' s.f' I m H
  th : Shared s.r' s.e' I m H
  xr : Shared s.p s.d H n s.r'.cut
  xf : Shared s.p s.d H n s.f.cut
  yp : Shared s.r' s.f' I m s.p.cut
  yd : Shared s.r' s.f' I m s.d'.cut
  zq : Shared s.p s.e H n s.q.cut
  zf : Shared s.p s.e H n s.f.cut
  tq : Shared s.r' s.e' I m s.q'.cut
  td : Shared s.r' s.e' I m s.d'.cut
  xcross : Trial d s.p s.d H n s.f s.f' s.g'
  ycross : Trial d s.r' s.f' I m s.d' s.d s.g
  zcross : Trial d s.p s.e H n s.f s.f' s.g'
  tcross : Trial d s.r' s.e' I m s.d' s.d s.g
  zdual : Trial d s.p s.e H n s.q s.r' s.e'
  tdual : Trial d s.r' s.e' I m s.q' s.p s.e

variable {s : Points V} {H I : ℕ → Submodule ℚ V} {n m : ℕ} {d : ℤ}

/-- A rank obstruction for every threshold, without independence. -/
theorem integer_obstruction (a : Diagram s H I n m d) (k : ℕ) :
    dim (s.e.cut k) = dim (s.p.cut k) ∧
    dim (s.p.cut k) - dim (s.e.cut k ⊓ s.p.cut k) ≤ 10*d := by
  obtain ⟨X,x⟩ := build a.p a.pd
  obtain ⟨Y,y⟩ := build a.r a.rf
  obtain ⟨Z,z⟩ := build a.p a.pe
  obtain ⟨T,t⟩ := build a.r a.re
  have sq : Square s X Y Z T d :=
    ⟨x.axis,x.kept a.xr,x.kept a.xf,y.axis,y.kept a.yp,y.kept a.yd,
     z.axis,z.kept a.zq,z.kept a.zf,t.axis,t.kept a.tq,t.kept a.td,
     x.trial a.pd a.xcross,y.trial a.rf a.ycross,z.trial a.pe a.zcross,
     t.trial a.re a.tcross,z.trial a.pe a.zdual,t.trial a.re a.tdual⟩
  have P := word_pair a.p.layers x.strict (y.other a.yh n) z.strict (t.other a.th n)
  have R := word_pair a.r.layers y.strict (x.other a.xi m) t.strict (z.other a.zi m)
  obtain ⟨J,h⟩ := joint_pair a.joint z.strict (z.other a.zi m) t.strict (t.other a.th n)
  have ht := bridge sq (nil_of_strict a.p.layers z.strict) P R h (s.p.cut k)
  change (TransportLeak.loss ((move Z s.p).cut k) (s.p.cut k) : ℤ) ≤ _ at ht
  rw [z.axis,TransportLeak.loss,Nat.cast_sub (Submodule.finrank_mono inf_le_left)] at ht
  have he : dim (s.e.cut k) = dim (s.p.cut k) := by rw [← z.axis]; exact dim_map _ _
  exact ⟨he,by rw [← he]; exact ht⟩

theorem zero_rigid (a : Diagram s H I n m 0) : s.e = s.p := by
  apply ext
  funext k
  obtain ⟨h,g⟩ := integer_obstruction a k
  have w := mono (show s.e.cut k ⊓ s.p.cut k ≤ s.p.cut k from inf_le_right)
  have l : dim (s.e.cut k ⊓ s.p.cut k) = dim (s.e.cut k) := by omega
  have r := l.trans h
  unfold dim at l r
  exact (Submodule.eq_of_le_of_finrank_eq inf_le_left (Int.ofNat_inj.mp l)).symm.trans
    (Submodule.eq_of_le_of_finrank_eq inf_le_right (Int.ofNat_inj.mp r))

/-- The independence input is just the product law at a single cut. -/
theorem product_bound (a : Diagram s H I n m d) (k : ℕ)
    (h : (finrank ℚ V : ℤ) * dim (s.e.cut k ⊓ s.p.cut k) =
      dim (s.e.cut k) * dim (s.p.cut k)) :
    dim (s.p.cut k) * ((finrank ℚ V : ℤ) - dim (s.p.cut k)) ≤
      10*(finrank ℚ V : ℤ)*d := by
  obtain ⟨he,hg⟩ := integer_obstruction a k
  rw [he] at h
  have pos : (0 : ℤ) ≤ finrank ℚ V := Int.natCast_nonneg _
  linarith only [h,mul_le_mul_of_nonneg_left hg pos]

theorem half_bound (a : Diagram s H I n m d) (k : ℕ)
    (h : 2 * dim (s.p.cut k) = (finrank ℚ V : ℤ))
    (j : 4 * dim (s.e.cut k ⊓ s.p.cut k) = (finrank ℚ V : ℤ)) :
    (finrank ℚ V : ℤ) ≤ 40*d := by
  have := (integer_obstruction a k).2
  omega

#print axioms integer_obstruction
#print axioms zero_rigid
#print axioms product_bound
#print axioms half_bound
end Flag

/-! # Arbitrary finite sets of real scores -/
namespace RealScores
open Flag
variable {ι : Type} {x : ι → ℝ} {q : ℝ} {L : ℕ} {z : ι → ℕ}
structure Grid (x : ι → ℝ) (q : ℝ) (L : ℕ) (z : ι → ℕ) : Prop where
  pos : 0 ≤ q
  cap : ∀ i, z i ≤ 2*L
  err : ∀ i, |q*x i + L - z i| < 1/12
  mono : ∀ i j, x i ≤ x j → z i ≤ z j

structure Row (ι : Type) where
  f : ι
  y : ι
  a : ι

def score (x : ι → ℝ) (i : Row ι) := x i.a - x i.f - x i.y
def mark (z : ι → ℕ) (L : ℕ) (i : Row ι) := 4*L + z i.a - z i.f - z i.y

theorem identity (g : Grid x q L z) (i : Row ι) :
    mark z L i + z i.f + z i.y = 4*L + z i.a := by
  unfold mark
  have a := g.cap i.f
  have b := g.cap i.y
  omega

theorem quarter (g : Grid x q L z) (i : Row ι) :
    |q*score x i + 3*L - mark z L i| < 1/4 := by
  have h : (mark z L i:ℝ) + z i.f + z i.y = 4*L + z i.a := by exact_mod_cast identity g i
  have a := abs_lt.mp (g.err i.a)
  have f := abs_lt.mp (g.err i.f)
  have y := abs_lt.mp (g.err i.y)
  unfold score
  apply abs_lt.mpr
  constructor <;> linarith

theorem ordered (g : Grid x q L z) {i j : Row ι} (a : score x i ≤ score x j) :
    mark z L i ≤ mark z L j := by
  by_contra! h
  have m : (mark z L j:ℝ) + 1 ≤ mark z L i := by exact_mod_cast h
  have le := mul_le_mul_of_nonneg_left a g.pos
  linarith [abs_lt.mp (quarter g i),abs_lt.mp (quarter g j)]

theorem stable (g : Grid x q L z) (i j : Row ι) :
    ((mark z L i:ℝ) - mark z L j)^2 ≤ 4*q^2 * (score x i - score x j)^2 := by
  have p := abs_lt.mp (quarter g i)
  have t := abs_lt.mp (quarter g j)
  rw [show 4*q^2 * (score x i - score x j)^2 =
    (2*q*(score x i - score x j))^2 by ring]
  apply sq_le_sq.mpr
  rcases lt_trichotomy (mark z L i) (mark z L j) with h|h|h
  · have m : (mark z L i:ℝ) + 1 ≤ mark z L j := by exact_mod_cast h
    rw [abs_of_nonpos (show (mark z L i:ℝ) - mark z L j ≤ 0 by linarith)]
    apply le_trans _ (neg_le_abs _)
    linarith
  · rw [h,sub_self,abs_zero]
    exact abs_nonneg _
  · have m : (mark z L j:ℝ) + 1 ≤ mark z L i := by exact_mod_cast h
    rw [abs_of_nonneg (show 0 ≤ (mark z L i:ℝ) - mark z L j by linarith)]
    apply le_trans _ (le_abs_self _)
    linarith

def Upper {α : Type} (f : α → ℝ) (U : Set α) :=
  ∀ i j, i ∈ U → f i ≤ f j → j ∈ U
abbrev Marking (ι : Type) (V : Type*) [AddCommGroup V] [Module ℚ V] :=
  Set ι → Submodule ℚ V
local notation "B" => Basis (Slot V) ℚ V

def UpperRead (x : ι → ℝ) (F : Marking ι V) (b : B) (f : Slot V → ι) : Prop :=
  ∀ U, Upper x U → F U = cells b (f ⁻¹' U)
def LowerRead (x : ι → ℝ) (H : Marking ι V) (b : B) (f : Slot V → ι) : Prop :=
  ∀ U, Upper x U → H U = cells b (f ⁻¹' Uᶜ)
def topSet (z : ι → ℕ) (k : ℕ) := {i | k ≤ z i}
theorem Grid.upper (g : Grid x q L z) (k : ℕ) : Upper x (topSet z k) :=
  fun i j h le => le_trans h (g.mono i j le)
def low (H : Marking ι V) (z : ι → ℕ) : Seq := fun k => H (topSet z k)

variable {F Y A H : Marking ι V} {b : Basis (Slot V) ℚ V} {f : Slot V → ι}
omit [FiniteDimensional ℚ V] in
theorem LowerRead.read (h : LowerRead x H b f) (g : Grid x q L z) :
    low H z = under b (z ∘ f) := by
  funext k
  rw [low,h _ (g.upper k)]
  simp [under,Set.preimage,topSet,Set.compl_def]

def scored (b : B) (w : Slot V → ℕ) : Flag V where
  cut k := cells b {i | k ≤ w i}
  first := by simp [cells,b.span_eq]
  dec _ _ h := cells_mono fun _ a => le_trans h a

def Reg (F : Marking ι V) (z : ι → ℕ) (P : Flag V) :=
  ∀ k, P.cut k = F (topSet z k)

omit [FiniteDimensional ℚ V] in
theorem UpperRead.read (h : UpperRead x F b f) (g : Grid x q L z) {P : Flag V}
    (r : Reg F z P) : Reads P b (z ∘ f) := fun k => (r k).trans (h _ (g.upper k))

omit [FiniteDimensional ℚ V] in
theorem UpperRead.exists_reg (h : UpperRead x F b f) (g : Grid x q L z) :
    ∃ P : Flag V, Reg F z P :=
  ⟨scored b (z ∘ f),fun k => (h _ (g.upper k)).symm⟩

variable {P Q U : Flag V}
def Side (x : ι → ℝ) (F H Y A : Marking ι V) (b : B) (w : Slot V → Row ι) :=
  ∃ c : B, UpperRead x F c (fun i => (w i).f) ∧ LowerRead x H c (fun i => (w i).f) ∧
    UpperRead x Y c (fun i => (w i).y) ∧ UpperRead x A c (fun i => (w i).a) ∧
    ∀ J, Upper (score x ∘ w) J → cells c J = cells b J

omit [FiniteDimensional ℚ V] in
theorem Side.read {w : Slot V → Row ι} (h : Side x F H Y A b w)
    (g : Grid x q L z) (p : Reg F z P) (y : Reg Y z Q) (a : Reg A z U) :
    Decode (scored b (mark z L ∘ w)) P Q U (4*L) ∧
    Fits P (low H z) (2*L+1) (scored b (mark z L ∘ w)).cut := by
  obtain ⟨c,hf,hl,hy,ha,hb⟩ := h
  have hr : Reads (scored b (mark z L ∘ w)) c (mark z L ∘ w) :=
    fun k => (hb _ (fun i j hi e => le_trans hi (ordered g e))).symm
  refine ⟨⟨c,_,_,_,_,hr,hf.read g p,hy.read g y,ha.read g a,fun i => identity g (w i)⟩,?_⟩
  exact fits_basis (hf.read g p) (fun k => congrFun (hl.read g) k) (fun k => ⟨_,hr k⟩)

#print axioms ordered
#print axioms stable
#print axioms Side.read

def Match (x : ι → ℝ) (D : ℝ) (F G H Y A C : Marking ι V) : Prop :=
  ∃ (b : B) (u v : Slot V → Row ι), Side x F H Y A b u ∧ Side x G H Y C b v ∧
    ∑ i, (score x (u i) - score x (v i))^2 ≤ D

variable {G C I : Marking ι V} {R S : Flag V} {D : ℝ}

omit [FiniteDimensional ℚ V] in
theorem Match.trial (h : Match x D F G H Y A C) (g : Grid x q L z)
    (p : Reg F z P) (r : Reg G z R) (y : Reg Y z Q) (a : Reg A z U) (s : Reg C z S) :
    Trial ⌊4 * q^2 * D⌋ P R (low H z) (2*L+1) Q U S := by
  obtain ⟨b,u,v,l,t,hD⟩ := h
  obtain ⟨lu,lt'⟩ := l.read g p y a
  obtain ⟨ru,rt⟩ := t.read g r y s
  refine ⟨_,_,_,⟨b,mark z L ∘ u,mark z L ∘ v,fun _ => rfl,fun _ => rfl,?_⟩,lu,ru,lt',rt⟩
  apply Int.le_floor.mpr
  push_cast
  apply le_trans _ (mul_le_mul_of_nonneg_left hD (by positivity : (0:ℝ) ≤ 4*q^2))
  rw [mul_sum]
  exact sum_le_sum (fun i _ => stable g _ _)

def Attached (x : ι → ℝ) (F H A : Marking ι V) :=
  ∃ (b : B) (f : Slot V → ι), UpperRead x F b f ∧ LowerRead x H b f ∧
    ∀ J, Upper x J → ∃ K, A J = cells b K
def Common (x : ι → ℝ) (F G H A : Marking ι V) :=
  Attached x F H A ∧ Attached x G H A

omit [FiniteDimensional ℚ V] in
theorem Attached.fits (h : Attached x F H A) (g : Grid x q L z) (p : Reg F z P) :
    Fits P (low H z) (2*L+1) (low A z) := by
  obtain ⟨b,f,u,l,c⟩ := h
  exact fits_basis (u.read g p) (fun k => congrFun (l.read g) k) (fun k => c _ (g.upper k))

omit [FiniteDimensional ℚ V] in
theorem Common.keep (h : Common x F G H A) (g : Grid x q L z)
    (p : Reg F z P) (r : Reg G z R) :
    Shared P R (low H z) (2*L+1) (low A z) :=
  ⟨h.1.fits g p,h.2.fits g r⟩

omit [FiniteDimensional ℚ V] in
theorem Common.keepFlag (h : Common x F G H A) (g : Grid x q L z)
    (p : Reg F z P) (r : Reg G z R) (a : Reg A z U) :
    Shared P R (low H z) (2*L+1) U.cut := by
  rw [show U.cut = low A z from funext a]
  exact h.keep g p r

omit [FiniteDimensional ℚ V] in
theorem Attached.axis (h : Attached x F H A) (g : Grid x q L z) (p : Reg F z P) :
    Axis P (low H z) (2*L+1) := by
  obtain ⟨b,f,u,l,-⟩ := h
  exact ⟨b,_,u.read g p,fun i => Nat.lt_succ_of_le (g.cap (f i)),fun k => congrFun (l.read g) k⟩

def Together (x : ι → ℝ) (F G H I : Marking ι V) :=
  ∃ (b : B) (u v : Slot V → ι), UpperRead x F b u ∧ LowerRead x H b u ∧
    UpperRead x G b v ∧ LowerRead x I b v

omit [FiniteDimensional ℚ V] in
theorem Together.joint (h : Together x F G H I) (g : Grid x q L z)
    (p : Reg F z P) (r : Reg G z R) :
    Joint P R (low H z) (low I z) (2*L+1) (2*L+1) := by
  obtain ⟨b,u,v,f',h',g',i'⟩ := h
  exact ⟨b,_,_,f'.read g p,g'.read g r,fun i => Nat.lt_succ_of_le (g.cap (u i)),
    fun i => Nat.lt_succ_of_le (g.cap (v i)),h'.read g,i'.read g⟩

#print axioms Match.trial

def Given (x : ι → ℝ) (A : Marking ι V) := ∃ (b : B) (u : Slot V → ι), UpperRead x A b u

omit [FiniteDimensional ℚ V] in
theorem Given.get (h : Given x A) (g : Grid x q L z) :
    ∃ P : Flag V, Reg A z P := by
  obtain ⟨_,_,b⟩ := h
  exact b.exists_reg g

structure Data (ι : Type) (V : Type*) [AddCommGroup V] [Module ℚ V] (x : ι → ℝ) where
  p : Marking ι V
  q' : Marking ι V
  d : Marking ι V
  e : Marking ι V
  f : Marking ι V
  g : Marking ι V
  r' : Marking ι V
  q : Marking ι V
  d' : Marking ι V
  e' : Marking ι V
  f' : Marking ι V
  g' : Marking ι V
  hp : Given x p
  hq' : Given x q'
  hd : Given x d
  he : Given x e
  hf : Given x f
  hg : Given x g
  hr' : Given x r'
  hq : Given x q
  hd' : Given x d'
  he' : Given x e'
  hf' : Given x f'
  hg' : Given x g'

/-- Actual real frame comparisons, with simultaneous splittings.
There is no supplied integer model, regrading or transport hypothesis. -/
structure Board (s : Data ι V x) (H I : Marking ι V) (D : ℝ) : Prop where
  joint : Together x s.p s.r' H I
  xi : Common x s.p s.d H I
  zi : Common x s.p s.e H I
  yh : Common x s.r' s.f' I H
  th : Common x s.r' s.e' I H
  xr : Common x s.p s.d H s.r'
  xf : Common x s.p s.d H s.f
  yp : Common x s.r' s.f' I s.p
  yd : Common x s.r' s.f' I s.d'
  zq : Common x s.p s.e H s.q
  zf : Common x s.p s.e H s.f
  tq : Common x s.r' s.e' I s.q'
  td : Common x s.r' s.e' I s.d'
  xcross : Match x D s.p s.d H s.f s.f' s.g'
  ycross : Match x D s.r' s.f' I s.d' s.d s.g
  zcross : Match x D s.p s.e H s.f s.f' s.g'
  tcross : Match x D s.r' s.e' I s.d' s.d s.g
  zdual : Match x D s.p s.e H s.q s.r' s.e'
  tdual : Match x D s.r' s.e' I s.q' s.p s.e

variable {s : Data ι V x}

omit [FiniteDimensional ℚ V] in
theorem Board.reduce (h : Board s H I D) (g : Grid x q L z) :
    ∃ t : Points V, Diagram t (low H z) (low I z) (2*L+1) (2*L+1) ⌊4*q^2*D⌋ ∧
      Reg s.p z t.p ∧ Reg s.e z t.e := by
  obtain ⟨wp,bp⟩ := s.hp.get g
  obtain ⟨wq',bq'⟩ := s.hq'.get g
  obtain ⟨wd,bd⟩ := s.hd.get g
  obtain ⟨we,be⟩ := s.he.get g
  obtain ⟨wf,bf⟩ := s.hf.get g
  obtain ⟨wg,bg⟩ := s.hg.get g
  obtain ⟨wr',br'⟩ := s.hr'.get g
  obtain ⟨wq,bq⟩ := s.hq.get g
  obtain ⟨wd',bd'⟩ := s.hd'.get g
  obtain ⟨we',be'⟩ := s.he'.get g
  obtain ⟨wf',bf'⟩ := s.hf'.get g
  obtain ⟨wg',bg'⟩ := s.hg'.get g
  refine ⟨⟨wp,wq,wd,we,wf,wg,wr',wq',wd',we',wf',wg'⟩,?_,bp,be⟩
  exact ⟨h.xi.1.axis g bp,h.xi.2.axis g bd,h.zi.2.axis g be,
    h.yh.1.axis g br',h.yh.2.axis g bf',h.th.2.axis g be',h.joint.joint g bp br',
    h.xi.keep g bp bd,
    h.zi.keep g bp be,
    h.yh.keep g br' bf',
    h.th.keep g br' be',
    h.xr.keepFlag g bp bd br',
    h.xf.keepFlag g bp bd bf,
    h.yp.keepFlag g br' bf' bp,
    h.yd.keepFlag g br' bf' bd',
    h.zq.keepFlag g bp be bq,
    h.zf.keepFlag g bp be bf,
    h.tq.keepFlag g br' be' bq',
    h.td.keepFlag g br' be' bd',
    h.xcross.trial g bp bd bf bf' bg',
    h.ycross.trial g br' bf' bd' bd bg,
    h.zcross.trial g bp be bf bf' bg',
    h.tcross.trial g br' be' bd' bd bg,
    h.zdual.trial g bp be bq br' be',
    h.tdual.trial g br' be' bq' bp be⟩
#print axioms Board.reduce
open scoped Classical

variable [Fintype ι]

/-- Separate any two distinct levels. Other levels are allowed to coalesce. -/
theorem separate {i j : ι} (h : x i < x j) :
    ∃ (q : ℝ) (L : ℕ) (z : ι → ℕ), Grid x q L z ∧ z i < z j ∧
      q * (x j - x i) ≤ (12:ℝ) ^ Fintype.card ι := by
  let a := x j - x i
  have ha : 0 < a := sub_pos.mpr h
  obtain ⟨r,l,w,_,b,c,e,m,t⟩ := Simultaneous.natural (fun k => x k / a)
  have he : x i / a + 1 ≤ x j / a := by
    rw [← div_self ha.ne',← add_div,show x i + a = x j by unfold a; ring]
  refine ⟨r/a,l,w,⟨by positivity,c,?_,fun u v le => m _ _ (div_le_div_of_nonneg_right le ha.le)⟩,
    t i j he,?_⟩
  · intro k
    rw [div_mul_eq_mul_div,mul_div_assoc]
    exact e k
  · change (r:ℝ)/a*a ≤ _
    rw [div_mul_cancel₀ _ ha.ne']
    exact_mod_cast b

omit [Fintype ι] in
theorem Board.estimate (h : Board s H I D) (g : Grid x q L z) (k : ℕ) :
    (loss (s.p (topSet z k)) (s.e (topSet z k)) : ℝ) ≤ 40*q^2*D := by
  obtain ⟨t,r,p,e⟩ := h.reduce g
  have a := (integer_obstruction r k).2
  rw [p k,e k,inf_comm] at a
  have b : (loss (s.p (topSet z k)) (s.e (topSet z k)) : ℝ) ≤
      10 * (⌊4*q^2*D⌋ : ℤ) := by unfold loss; exact_mod_cast a
  linarith [Int.floor_le (4*q^2*D)]

omit [Fintype ι] in
omit [FiniteDimensional ℚ V] in
theorem Board.nonneg (h : Board s H I D) : 0 ≤ D := by
  obtain ⟨_,_,_,_,_,e⟩ := h.xcross
  exact le_trans (sum_nonneg fun _ _ => sq_nonneg _) e

def errorFactor (ι : Type) [Fintype ι] := 40*((12:ℝ) ^ Fintype.card ι)^2

theorem Board.crossing (h : Board s H I D) {i j : ι} (lt : x i < x j) :
    ∃ U : Set ι, Upper x U ∧ i ∉ U ∧ j ∈ U ∧
      (loss (s.p U) (s.e U) : ℝ) * (x i - x j)^2 ≤ errorFactor ι * D := by
  obtain ⟨q,l,w,g,hi,cap⟩ := separate lt
  refine ⟨topSet w (w j),g.upper _,not_le.mpr hi,show w j ≤ w j from le_rfl,?_⟩
  have hn := h.nonneg
  have hq := g.pos
  have a := sq_le_sq₀ (mul_nonneg hq (sub_nonneg.mpr lt.le)) (by positivity) |>.mpr cap
  apply le_trans (mul_le_mul_of_nonneg_right (h.estimate g (w j)) (sq_nonneg _))
  unfold errorFactor
  convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a (show (0:ℝ) ≤ 40 by norm_num)) hn using 1
  ring

/-- Full finite product law at matching thresholds. The outside mass
is written as its own sum so zero-probability levels need no exception. -/

def ProductCuts (s : Data ι V x) (p : ι → ℝ) : Prop :=
  ∀ U : Set ι, Upper x U →
    (loss (s.p U) (s.e U) : ℝ) = finrank ℚ V *
      (∑ i, if i ∈ U then 0 else p i) * (∑ j, if j ∈ U then p j else 0)

variable {p : ι → ℝ}

theorem Board.pair (h : Board s H I D) (m : ∀ i, 0 ≤ p i) (c : ProductCuts s p)
    (i j : ι) (lt : x i < x j) :
    (finrank ℚ V:ℝ)*p i*p j*(x i - x j)^2 ≤ errorFactor ι * D := by
  classical
  obtain ⟨U,r,hi,hj,a⟩ := h.crossing lt
  rw [c U r] at a
  have f : p i ≤ ∑ k, if k ∈ U then 0 else p k := by
    have b := single_le_sum (f:=fun k => if k ∈ U then 0 else p k)
      (fun k _ => by dsimp only; split <;> simp [m]) (mem_univ i)
    simpa [hi] using b
  have t : p j ≤ ∑ k, if k ∈ U then p k else 0 := by
    have b := single_le_sum (f:=fun k => if k ∈ U then p k else 0)
      (fun k _ => by dsimp only; split <;> simp [m]) (mem_univ j)
    simpa [hj] using b
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left f (Nat.cast_nonneg _)) t (m j)
      (mul_nonneg (Nat.cast_nonneg _) ((m i).trans f))) (sq_nonneg _)) a

#print axioms separate
#print axioms Board.estimate
#print axioms Board.crossing
#print axioms Board.pair

theorem Board.allPairs (h : Board s H I D) (m : ∀ i, 0 ≤ p i) (c : ProductCuts s p)
    (i j : ι) :
    (finrank ℚ V:ℝ)*p i*p j*(x i - x j)^2 ≤ errorFactor ι * D := by
  rcases lt_trichotomy (x i) (x j) with a|a|a
  · exact h.pair m c i j a
  · rw [a,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact mul_nonneg (by unfold errorFactor; positivity) h.nonneg
  · convert h.pair m c j i a using 1
    ring

def variance (x p : ι → ℝ) :=
  (∑ i, p i * (x i)^2) - (∑ i, p i * x i)^2

theorem variance_sum (x p : ι → ℝ) (t : ∑ i, p i = 1) (N : ℝ) :
    (∑ i, ∑ j, N*p i*p j*(x i-x j)^2) = 2*N*variance x p := by
  have e (i j : ι) : N*p i*p j*(x i-x j)^2 =
      N*(p i*x i^2)*p j - (2*N)*(p i*x i)*(p j*x j) + N*p i*(p j*x j^2) := by ring
  simp_rw [e,sum_add_distrib,sum_sub_distrib,← mul_sum,t,mul_one]
  unfold variance
  simp only [← sum_mul,← mul_sum,t]
  ring

/-- Dimension-free when the alphabet size and variance are fixed. D bounds
each *unnormalized* squared cost. No minimum spacing or atom mass is needed. -/
theorem Board.variance_bound (h : Board s H I D) (m : ∀ i, 0 ≤ p i)
    (t : ∑ i, p i = 1) (c : ProductCuts s p) :
    (finrank ℚ V:ℝ)*variance x p ≤
      20 * (Fintype.card ι:ℝ)^2 * ((12:ℝ)^Fintype.card ι)^2 * D := by
  have b := sum_le_sum (s:=univ) (fun i _ =>
    sum_le_sum (s:=univ) (fun j _ => h.allPairs m c i j))
  rw [variance_sum x p t] at b
  simp only [sum_const,card_univ,nsmul_eq_mul,errorFactor] at b
  linarith

theorem Board.normalized (h : Board s H I D) (m : ∀ i, 0 ≤ p i)
    (t : ∑ i, p i = 1) (c : ProductCuts s p) (v : variance x p = 1)
    (N : 0 < finrank ℚ V) : 0 < D := by
  have b := h.variance_bound m t c
  rw [v,mul_one] at b
  by_contra! d
  have hb := b.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) d)
  exact (not_le.mpr (show (0:ℝ) < finrank ℚ V by exact_mod_cast N)) hb

#print axioms variance_sum
#print axioms Board.variance_bound
#print axioms Board.normalized
end RealScores
end
end Graviterra.FlagCost

/-!
# Tensor products of finite centered comparison errors

The uniform average is taken over the actual dependent product of the
finite slot spaces. Different comparisons may use different splittings.
-/

namespace Graviterra.TensorGap
open Finset
noncomputable section

variable {α I : Type*}

def avg [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ x, f x) / (Fintype.card α : ℝ)

def mse [Fintype α] (f : α → ℝ) : ℝ := avg (fun x => (f x)^2)

theorem mse_nonneg [Fintype α] (f : α → ℝ) : 0 ≤ mse f :=
  div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

theorem avg_one [Fintype α] [Nonempty α] : avg (fun _ : α => (1 : ℝ)) = 1 := by
  have h : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [avg,h]

theorem avg_mul [Fintype α] (a : ℝ) (f : α → ℝ) :
    avg (fun x => a * f x) = a * avg f := by
  rw [avg,avg,← mul_sum,mul_div_assoc]

theorem mse_mul [Fintype α] (a : ℝ) (f : α → ℝ) :
    mse (fun x => a * f x) = a^2 * mse f := by
  simp only [mse,mul_pow]
  exact avg_mul _ _

theorem avg_sum [Fintype α] [Fintype I] (f : α → I → ℝ) :
    avg (fun x => ∑ i, f x i) = ∑ i, avg (fun x => f x i) := by
  unfold avg
  rw [sum_comm,Finset.sum_div]

variable [Fintype I] [DecidableEq I]
variable {Ω : I → Type*} [∀ i, Fintype (Ω i)]

theorem avg_prod (f : ∀ i, Ω i → ℝ) :
    avg (fun x : ∀ i, Ω i => ∏ i, f i (x i)) = ∏ i, avg (f i) := by
  unfold avg
  rw [← Fintype.prod_sum,Fintype.card_pi,Nat.cast_prod,Finset.prod_div_distrib]

omit [∀ i, Fintype (Ω i)] in
private theorem one_factor (f : ∀ i, Ω i → ℝ) (i : I) (x : ∀ j, Ω j) :
    (∏ j, if j = i then f j (x j) else 1) = f i (x i) := by
  simp

/-- Off the diagonal the centered factor at i kills the entire product. -/
theorem cross_zero (f : ∀ i, Ω i → ℝ) {i j : I} (hne : i ≠ j) (hi : avg (f i) = 0) :
    avg (fun x : ∀ k, Ω k => f i (x i) * f j (x j)) = 0 := by
  let g := fun (k : I) (a : Ω k) =>
    (if k = i then f k a else 1) * (if k = j then f k a else 1)
  have e (x : ∀ k, Ω k) : f i (x i) * f j (x j) = ∏ k, g k (x k) := by
    unfold g
    rw [prod_mul_distrib,one_factor,one_factor]
  simp_rw [e]
  rw [avg_prod]
  apply prod_eq_zero (mem_univ i)
  simpa only [g,if_pos rfl,if_neg hne,mul_one] using hi

variable [∀ i, Nonempty (Ω i)]

theorem coordinate (f : ∀ i, Ω i → ℝ) (i : I) :
    avg (fun x : ∀ j, Ω j => f i (x i)) = avg (f i) := by
  let g := fun (k : I) (a : Ω k) => if k = i then f k a else 1
  have e (x : ∀ j, Ω j) : f i (x i) = ∏ k, g k (x k) := (one_factor _ _ _).symm
  simp_rw [e]
  rw [avg_prod,prod_eq_single i]
  · simp [g]
  · intro j _ hji
    simp only [g,if_neg hji,avg_one]
  · simp

theorem mse_sum (f : ∀ i, Ω i → ℝ) (center : ∀ i, avg (f i) = 0) :
    mse (fun x : ∀ i, Ω i => ∑ i, f i (x i)) = ∑ i, mse (f i) := by
  unfold mse
  simp_rw [pow_two, Fintype.sum_mul_sum]
  rw [avg_sum]
  apply sum_congr rfl
  intro i _
  rw [avg_sum, sum_eq_single i]
  · exact coordinate (fun j a => f j a * f j a) i
  · exact fun j _ hji => cross_zero f (Ne.symm hji) (center i)
  · simp

theorem weighted (w : I → ℝ) (f : ∀ i, Ω i → ℝ) (center : ∀ i, avg (f i) = 0) :
    mse (fun x : ∀ i, Ω i => ∑ i, w i * f i (x i)) =
      ∑ i, (w i)^2 * mse (f i) := by
  rw [mse_sum (fun i a => w i * f i a)]
  · exact sum_congr rfl fun i _ => mse_mul (w i) (f i)
  · intro i
    rw [avg_mul,center,mul_zero]


/-- One obstruction per block is enough. The witnessing comparison may
change with the block, and the pairing slots may also vary by comparison. -/
theorem tensor_gap {C : Type*} [Fintype C] [Nonempty C]
    {S : C → I → Type*} [∀ c i, Fintype (S c i)] [∀ c i, Nonempty (S c i)]
    (w barrier : I → ℝ) (f : ∀ c i, S c i → ℝ)
    (center : ∀ c i, avg (f c i) = 0)
    (gap : ∀ i, ∃ c, barrier i ≤ mse (f c i)) :
    ∃ c, (∑ i, (w i)^2 * barrier i) / (Fintype.card C : ℝ) ≤
      mse (fun x : ∀ i, S c i => ∑ i, w i * f c i (x i)) := by
  let q := fun c => mse (fun x : ∀ i, S c i => ∑ i, w i * f c i (x i))
  have a : (∑ i, (w i)^2 * barrier i) ≤ ∑ c, q c := by
    have e (c : C) : q c = ∑ i, (w i)^2 * mse (f c i) :=
      weighted w (f c) (center c)
    simp_rw [e]
    rw [sum_comm]
    apply sum_le_sum
    intro i _
    obtain ⟨c,hc⟩ := gap i
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact hc.trans (single_le_sum (f:=fun c => mse (f c i))
      (fun _ _ => mse_nonneg _) (mem_univ c))
  obtain ⟨c,_,hc⟩ := exists_max_image univ q univ_nonempty
  refine ⟨c,(div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr ?_⟩
  have h := sum_le_sum hc
  refine a.trans (h.trans ?_)
  change (∑ _ : C, q c) ≤ q c * Fintype.card C
  simp [mul_comm]

theorem six {S : Fin 6 → I → Type*} [∀ c i, Fintype (S c i)] [∀ c i, Nonempty (S c i)]
    (w barrier : I → ℝ) (f : ∀ c i, S c i → ℝ)
    (center : ∀ c i, avg (f c i) = 0)
    (gap : ∀ i, ∃ c, barrier i ≤ mse (f c i)) :
    ∃ c, (∑ i, (w i)^2 * barrier i) / 6 ≤
      mse (fun x : ∀ i, S c i => ∑ i, w i * f c i (x i)) := by
  simpa only [Fintype.card_fin,Nat.cast_ofNat] using tensor_gap w barrier f center gap

/-- For a spacing-squared-over-forty obstruction in every block, the
worst comparison of the product pays at least the weighted sum over 240. -/
theorem spacing {S : Fin 6 → I → Type*} [∀ c i, Fintype (S c i)] [∀ c i, Nonempty (S c i)]
    (w h : I → ℝ) (f : ∀ c i, S c i → ℝ)
    (center : ∀ c i, avg (f c i) = 0)
    (gap : ∀ i, ∃ c, (h i)^2 / 40 ≤ mse (f c i)) :
    ∃ c, (∑ i, (w i * h i)^2) / 240 ≤
      mse (fun x : ∀ i, S c i => ∑ i, w i * f c i (x i)) := by
  obtain ⟨c,hc⟩ := six w (fun i => (h i)^2 / 40) f center gap
  refine ⟨c,le_trans (le_of_eq ?_) hc⟩
  rw [sum_div,sum_div]
  apply sum_congr rfl
  intro i _
  ring

#print axioms avg_prod
#print axioms cross_zero
#print axioms weighted
#print axioms tensor_gap
#print axioms six
#print axioms spacing
end
end Graviterra.TensorGap

namespace Graviterra.FlagCost.RealScores
open Graviterra.TensorGap Finset Module
noncomputable section

def penalty (k : ℕ) : ℝ := 20 * (k:ℝ)^2 * ((12:ℝ)^k)^2

/-- Every block may have a different rational space and a different score law.
The comparison arrays must bound the six costs after normalization by dimension. -/
inductive Block {S : Fin 6 → Type} [∀ c, Fintype (S c)] (k : ℕ) (v : ℝ)
    (f : ∀ c, S c → ℝ) : Prop where
  | mk {W ι : Type} [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W] [Fintype ι]
      {x p : ι → ℝ} {s : Data ι W x} {H I : Marking ι W}
      (size : Fintype.card ι ≤ k) (dim : 0 < finrank ℚ W)
      (prob : ∀ i, 0 ≤ p i) (mass : ∑ i, p i = 1) (var : variance x p = v)
      (law : ProductCuts s p)
      (frames : ∀ d : ℝ, (∀ c, mse (f c) ≤ d) → Board s H I (finrank ℚ W * d))

theorem Block.witness {S : Fin 6 → Type} [∀ c, Fintype (S c)] {k : ℕ} {v : ℝ}
    {f : ∀ c, S c → ℝ} (h : Block k v f) (pos : 0 < k) :
    ∃ c, v / penalty k ≤ mse (f c) := by
  obtain ⟨c,_,e⟩ := exists_max_image univ (fun i => mse (f i)) univ_nonempty
  refine ⟨c, (div_le_iff₀ (show 0 < penalty k by unfold penalty; positivity)).mpr ?_⟩
  cases h with
  | @mk W ι _ _ _ _ x p s H I size dim prob mass var law frames =>
    have b := (frames _ (fun j => e j (mem_univ _))).variance_bound prob mass law
    rw [var] at b
    have le : penalty (Fintype.card ι) ≤ penalty k := by
      have sc : (Fintype.card ι:ℝ) ≤ k := by exact_mod_cast size
      have pp : (12:ℝ)^Fintype.card ι ≤ (12:ℝ)^k :=
        pow_le_pow_right₀ (by norm_num) size
      unfold penalty
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) sc _) (by norm_num))
        (pow_le_pow_left₀ (by positivity) pp _) (by positivity) (by positivity)
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < finrank ℚ W by exact_mod_cast dim)
    apply b.trans
    have step := mul_le_mul_of_nonneg_right le
      (mul_nonneg (Nat.cast_nonneg (finrank ℚ W)) (mse_nonneg (f c)))
    unfold penalty at *
    linarith only [step]

/-- A product with bounded score alphabet in each independent block
cannot dilute all six centered discrepancies at fixed total variance. -/
theorem tensor_bound {J : Type} [Fintype J] [DecidableEq J] {S : Fin 6 → J → Type}
    [∀ c i, Fintype (S c i)] [∀ c i, Nonempty (S c i)]
    (k : ℕ) (pos : 0 < k) (v w : J → ℝ) (f : ∀ c i, S c i → ℝ)
    (center : ∀ c i, avg (f c i) = 0)
    (stages : ∀ i, Block (S:=fun c => S c i) k (v i) (fun c => f c i)) :
    ∃ c, (∑ i, (w i)^2 * v i) / (6 * penalty k) ≤
      mse (fun x : ∀ i, S c i => ∑ i, w i * f c i (x i)) := by
  obtain ⟨c,hc⟩ := six w (fun i => v i / penalty k) f center
    (fun i => (stages i).witness pos)
  refine ⟨c,le_trans (le_of_eq ?_) hc⟩
  simp only [← mul_div_assoc,← sum_div]
  ring

#print axioms Block.witness
#print axioms tensor_bound
end
end Graviterra.FlagCost.RealScores
