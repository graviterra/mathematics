import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Logic.Equiv.Option
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.Integer
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.FieldSimp

/-! Realizing the seven-reading space by functions, allowing arbitrary
pointwise corrections. F is any filter extending the tail filter. -/
open Filter
open scoped nonZeroDivisors
noncomputable section
namespace Graviterra.SmallImage

def Light (F : Filter ℕ) (scale count : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, ∀ᶠ n in F, count n ^ k ≤ scale n

variable {F : Filter ℕ} {b x y z : ℕ → ℕ}

lemma Light.mono (h : Light F b x) (e : ∀ i, y i ≤ x i) : Light F b y := by
  intro k
  filter_upwards [h k] with i hi
  exact (Nat.pow_le_pow_left (e i) k).trans hi

lemma Light.mul (hx : Light F b x) (hy : Light F b y) :
    Light F b (fun i => x i * y i) := by
  intro k
  filter_upwards [hx (k+k),hy (k+k)] with i hi hj
  rcases le_total (x i) (y i) with h|h
  · rw [mul_pow]
    rw [pow_add] at hj
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h k)).trans hj
  · rw [mul_pow]
    rw [pow_add] at hi
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h k)).trans hi

def count {O E : Type} (f : O → E) := Nat.card (Set.range f)

section Finite
variable {O E B C : Type} [Finite O]

lemma combine (f : O → E) (g : O → B) (p : E → B → C) :
    count (fun w => p (f w) (g w)) ≤ count f * count g := by
  classical
  let t : Set.range (fun w => p (f w) (g w)) → O :=
    fun v => Classical.choose v.property
  let a : O → Set.range f × Set.range g := fun w => (⟨_,w,rfl⟩, ⟨_,w,rfl⟩)
  have h : Function.Injective (a ∘ t) := by
    intro v v' he
    apply Subtype.ext
    have e : p (f (t v)) (g (t v)) = p (f (t v')) (g (t v')) :=
      congrArg (fun w : Set.range f × Set.range g => p w.1.val w.2.val) he
    exact (Classical.choose_spec v.property).symm.trans (e.trans (Classical.choose_spec v'.property))
  unfold count
  rw [← Nat.card_prod]
  exact Nat.card_le_card_of_injective _ h

lemma post (f : O → E) (p : E → B) : count (p ∘ f) ≤ count f := by
  let t : Set.range (p ∘ f) → O := fun v => Classical.choose v.property
  let a : O → Set.range f := fun w => ⟨_,w,rfl⟩
  apply Nat.card_le_card_of_injective (a ∘ t)
  intro v v' he
  apply Subtype.ext
  exact (Classical.choose_spec v.property).symm.trans
    ((congrArg (fun x : Set.range f => p x.val) he).trans (Classical.choose_spec v'.property))

variable [AddCommGroup E] [Finite E]

lemma kernelCount (f : O → E) (A : E →+ E) :
    count f ≤ count (A ∘ f) * Nat.card A.ker := by
  classical
  let r : E → E := fun v => if h : ∃ u, A u = v then Classical.choose h else 0
  have hr (v : E) : A (r (A v)) = A v := by
    have h : ∃ u, A u = A v := ⟨v, rfl⟩
    simp only [r, dif_pos h, Classical.choose_spec h]
  let j : Set.range f → Set.range (A ∘ f) × A.ker := fun v =>
    (⟨A v.val,by obtain ⟨w,hw⟩ := v.property; exact ⟨w, congrArg A hw⟩⟩,
     ⟨v.val - r (A v.val), by simp [hr]⟩)
  unfold count
  rw [← Nat.card_prod]
  apply Nat.card_le_card_of_injective j
  intro v w e
  apply Subtype.ext
  have h : A v.val = A w.val := congrArg (fun x => x.1.val) e
  have g : v.val - r (A v.val) = w.val - r (A w.val) := congrArg (fun x => x.2.val) e
  rw [h] at g
  exact sub_left_inj.mp g

lemma correctRange (f : O → E) (A : E →+ E) :
    ∃ g : O → E, count (fun w => f w - A (g w)) ≤ Nat.card A.ker := by
  classical
  let q := QuotientAddGroup.mk' A.range
  let s := Function.surjInv (QuotientAddGroup.mk'_surjective A.range)
  have hs : ∀ w, f w - s (q (f w)) ∈ A.range := by
    intro w
    rw [← QuotientAddGroup.eq_zero_iff]
    change q _ = 0
    rw [map_sub, show q (s (q (f w))) = _ from Function.surjInv_eq _ _, sub_self]
  choose g hg using hs
  refine ⟨g, ?_⟩
  have e : (fun w => f w - A (g w)) = s ∘ q ∘ f := by ext w; simp [hg]
  rw [e]
  apply (post (q ∘ f) s).trans
  apply (Nat.card_le_card_of_injective _ (@Subtype.val_injective _ (Set.range (q ∘ f)))).trans
  exact le_of_eq (AddSubgroup.index_range (f := A))
end Finite

section Group
variable (F : Filter ℕ) (b : ℕ → ℕ) (pos : ∀ n, 1 ≤ b n) (O E : ℕ → Type)
  [∀ i, Finite (O i)] [∀ i, AddCommGroup (E i)] [∀ i, Finite (E i)]

abbrev Raw := ∀ i, O i → E i

include pos in
def negligible : AddSubgroup (Raw O E) where
  carrier := { f | Light F b (fun i => count (f i)) }
  zero_mem' := by
    intro k
    filter_upwards with i
    have h : count ((0 : Raw O E) i) ≤ 1 := by
      unfold count
      rw [← show Nat.card Unit = 1 by simp]
      apply Nat.card_le_card_of_injective (fun _ => ())
      intro v w _
      obtain ⟨x,h⟩ := v.property
      obtain ⟨y,h₂⟩ := w.property
      exact Subtype.ext (h.symm.trans h₂)
    exact (Nat.pow_le_pow_left h k).trans (by simpa using pos i)
  add_mem' := by
    intro f g hf hg
    exact (Light.mul hf hg).mono (fun i => combine (f i) (g i) (· + ·))
  neg_mem' := by
    intro f hf
    exact Light.mono hf (fun i => post (f i) Neg.neg)


abbrev Space := (Raw O E) ⧸ (negligible F b pos O E)
def SmallKernels : Prop :=
  ∀ k : ℕ, k ≠ 0 → Light F b (fun i => Nat.card (nsmulAddMonoidHom k : E i →+ E i).ker)

variable {F b E O}
theorem scale_bijective (h : SmallKernels F b E) (k : ℕ) (hk : k ≠ 0) :
    Function.Bijective (fun v : Space F b pos O E => k • v) := by
  let q := QuotientAddGroup.mk' (negligible F b pos O E)
  have zero : ∀ v : Space F b pos O E, k • v = 0 → v = 0 := by
    intro v
    obtain ⟨f,rfl⟩ := QuotientAddGroup.mk'_surjective (negligible F b pos O E) v
    intro he
    rw [← map_nsmul] at he
    have he' : Light F b (fun i => count ((nsmulAddMonoidHom k) ∘ f i)) :=
      (QuotientAddGroup.eq_zero_iff _).mp he
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    exact (he'.mul (h k hk)).mono (fun i => kernelCount (f i) (nsmulAddMonoidHom k))
  constructor
  · intro a a' he
    change k • a = k • a' at he
    apply sub_eq_zero.mp
    apply zero
    exact (map_sub (nsmulAddMonoidHom k) a a').trans (sub_eq_zero.mpr he)
  · intro v
    obtain ⟨f,rfl⟩ := QuotientAddGroup.mk'_surjective (negligible F b pos O E) v
    choose g hg using (fun i => correctRange (f i) (nsmulAddMonoidHom k))
    refine ⟨q g, ?_⟩
    change k • q g = q f
    rw [← map_nsmul]
    apply Eq.symm
    rw [← sub_eq_zero, ← map_sub]
    exact (QuotientAddGroup.eq_zero_iff _).mpr ((h k hk).mono hg)

theorem scalar_bijective (h : SmallKernels F b E) (k : ℤ) (hk : k ≠ 0) :
    Function.Bijective (fun v : Space F b pos O E => k • v) := by
  cases k with
  | ofNat n =>
    simpa using scale_bijective (O := O) pos h n (by simpa using hk)
  | negSucc n =>
    have g := (Equiv.neg (Space F b pos O E)).bijective.comp
      (scale_bijective (O := O) pos h (n+1) (by omega))
    change Function.Bijective (fun v : Space F b pos O E => -((n+1 : ℕ) : ℤ) • v)
    simpa only [neg_smul, natCast_zsmul,Function.comp_def,Equiv.neg_apply] using g

/-- The action of ℤ extends to a genuine rational vector space. -/
def rational (h : SmallKernels F b E) : Module ℚ (Space F b pos O E) := by
  let W := Space F b pos O E
  letI : IsLocalizedModule ℤ⁰ (.id : W →ₗ[ℤ] W) := {
    map_units := by
      intro k
      rw [Module.End.isUnit_iff]
      exact scalar_bijective pos h k (nonZeroDivisors.ne_zero k.property)
    surj := fun m => ⟨(m,1), one_smul ℤ m⟩
    exists_of_eq := fun e => ⟨1, congrArg _ e⟩ }
  exact IsLocalizedModule.module ℤ⁰ (.id : W →ₗ[ℤ] W)

end Group

section Concrete
abbrev Stage (I : ℕ → Type) (n : ℕ) := I n → ZMod (2^n)
variable (I : ℕ → Type) [∀ i, Finite (I i)]

lemma kernel_bound (n k : ℕ) (hk : k ≠ 0) :
    Nat.card (nsmulAddMonoidHom k : Stage I n →+ Stage I n).ker ≤ k ^ Nat.card (I n) := by
  let j : (nsmulAddMonoidHom k : Stage I n →+ Stage I n).ker →
      (I n → (nsmulAddMonoidHom k : ZMod (2^n) →+ ZMod (2^n)).ker) :=
    fun v t => ⟨v.val t, congrFun (show k • v.val = (0 : Stage I n) from v.property) t⟩
  have inj : Function.Injective j := by
    intro v w e
    exact Subtype.ext (funext fun t => congrArg Subtype.val (congrFun e t))
  apply (Nat.card_le_card_of_injective _ inj).trans
  rw [Nat.card_fun, IsAddCyclic.card_nsmulAddMonoidHom_ker]
  exact Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.pos_of_ne_zero hk) (Nat.gcd_dvd_right _ k)) _

abbrev size (n : ℕ) := Nat.card (Stage I n)

lemma size_pos (n : ℕ) : 1 ≤ size I n := Nat.card_pos

theorem kernels (hF : F ≤ atTop) : SmallKernels F (size I) (Stage I) := by
  intro k hk j
  filter_upwards [hF (eventually_ge_atTop (k^j))] with n hn
  apply (Nat.pow_le_pow_left (kernel_bound I n k hk) j).trans
  unfold size Stage
  rw [Nat.card_fun, Nat.card_zmod, ← pow_mul, Nat.mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (hn.trans Nat.lt_two_pow_self.le) _

variable (O : ℕ → Type) [∀ n, Finite (O n)]
abbrev RationalSpace (F : Filter ℕ) := Space F (size I) (size_pos I) O (Stage I)
def moduleRat (hF : F ≤ atTop) : Module ℚ (RationalSpace I O F) :=
  rational (size_pos I) (kernels I hF)
end Concrete

section Hats
variable {O E : ℕ → Type} [∀ i, Finite (O i)] [∀ i, AddCommGroup (E i)] [∀ i, Finite (E i)]
variable (pos : ∀ i, 1 ≤ b i)

def pointwise (U : ∀ i, AddSubgroup (E i)) : AddSubgroup (Raw O E) where
  carrier := {f | ∀ i w, f i w ∈ U i}
  zero_mem' := fun i _ => (U i).zero_mem
  add_mem' := fun hf hg i w => (U i).add_mem (hf i w) (hg i w)
  neg_mem' := fun hf i w => (U i).neg_mem (hf i w)

abbrev project (F : Filter ℕ) (O E : ℕ → Type) [∀ i, Finite (O i)]
    [∀ i, AddCommGroup (E i)] := QuotientAddGroup.mk' (negligible F b pos O E)

def imageGroup (F : Filter ℕ) (O : ℕ → Type) [∀ i, Finite (O i)]
    (U : ∀ i, AddSubgroup (E i)) : AddSubgroup (Space F b pos O E) :=
  (pointwise U).map (project pos F O E)

lemma subKernel (A : Type) [AddCommGroup A] [Finite A] (U : AddSubgroup A) (k : ℕ) :
    Nat.card (nsmulAddMonoidHom k : U →+ U).ker ≤ Nat.card (nsmulAddMonoidHom k : A →+ A).ker := by
  let j : (nsmulAddMonoidHom k : U →+ U).ker → (nsmulAddMonoidHom k : A →+ A).ker :=
    fun x => ⟨x.val.val, congrArg Subtype.val (show k • x.val = 0 from x.property)⟩
  apply Nat.card_le_card_of_injective j
  intro v w e
  have h : v.val.val = w.val.val := congrArg (fun z => z.val) e
  exact Subtype.ext (Subtype.ext h)

lemma divide (h : SmallKernels F b E) (U : ∀ i, AddSubgroup (E i))
    (k : ℕ) (hk : k ≠ 0) (v : Space F b pos O E) (hv : v ∈ imageGroup pos F O U) :
    ∃ y ∈ imageGroup pos F O U, k • y = v := by
  obtain ⟨f,hf,rfl⟩ := hv
  let a : ∀ i, O i → U i := fun i w => ⟨_, hf i w⟩
  choose g hg using (fun i => correctRange (a i) (nsmulAddMonoidHom k))
  let d : Raw O E := fun i w => (g i w).val
  refine ⟨project pos F O E d, ⟨d, fun i w => (g i w).property, rfl⟩, ?_⟩
  rw [← map_nsmul]
  apply Eq.symm
  rw [← sub_eq_zero, ← map_sub]
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  apply (h k hk).mono
  exact fun i => (post (fun w => a i w - (nsmulAddMonoidHom k) (g i w))
    (U i).subtype).trans ((hg i).trans (subKernel _ (U i) k))

/-- Every stagewise subgroup gives a rational subspace in the same ambient space. -/
def hat (h : SmallKernels F b E) (O : ℕ → Type) [∀ i, Finite (O i)]
    (U : ∀ i, AddSubgroup (E i)) :
    letI := rational (O := O) pos h
    Submodule ℚ (Space F b pos O E) := by
  letI := rational (O := O) pos h
  refine { (imageGroup pos F O U) with smul_mem' := ?_ }
  intro q v hv
  obtain ⟨y,hy,he⟩ := divide pos h U q.den q.den_ne_zero (q.num • v)
    ((imageGroup pos F O U).zsmul_mem hv _)
  have eq : q • v = y := by
    apply (scale_bijective pos h q.den q.den_ne_zero).1
    change q.den • (q • v) = q.den • y
    rw [he, ← Nat.cast_smul_eq_nsmul ℚ,smul_smul,Rat.den_mul_eq_num,Int.cast_smul_eq_zsmul]
  rw [eq]
  exact hy


/-- A subgroup representative can be corrected into its intersection with another
subgroup, paying at most one value per attained coset of the second. -/
lemma repair {A X : Type} [AddCommGroup A] [Finite X] (U V : AddSubgroup A)
    (f : X → A) (hf : ∀ w, f w ∈ U) :
    ∃ g : X → A, (∀ w, g w ∈ U ⊓ V) ∧
      count (f - g) ≤ count (QuotientAddGroup.mk' V ∘ f) := by
  let q := QuotientAddGroup.mk' V
  let r := Function.surjInv (show Function.Surjective (Set.rangeFactorization (q ∘ f)) from Set.rangeFactorization_surjective)
  let s := Set.rangeFactorization (q ∘ f)
  let g := fun w => f w - f (r (s w))
  refine ⟨g,fun w => ⟨U.sub_mem (hf _) (hf _),?_⟩,?_⟩
  · have he : q (f (r (s w))) = q (f w) := congrArg Subtype.val
      (show s (r (s w)) = s w from Function.surjInv_eq _ _)
    change g w ∈ V
    rw [← QuotientAddGroup.eq_zero_iff]
    change q (f w - f (r (s w))) = 0
    rw [map_sub,he,sub_self]
  · have eq : f - g = f ∘ r ∘ s := by ext; simp [g]
    rw [eq]
    apply (post s (f ∘ r)).trans
    exact Nat.card_le_card_of_injective _ (@Subtype.val_injective _ (Set.range s))

variable (U V : ∀ i, AddSubgroup (E i))

omit [∀ i, Finite (E i)] in
lemma cosets (f : Raw O E) :
    project pos F O E f ∈ imageGroup pos F O V ↔
    Light F b (fun i => count (QuotientAddGroup.mk' (V i) ∘ f i)) := by
  constructor
  · rintro ⟨g,hg,he⟩
    have small : Light F b (fun i => count ((f-g) i)) := by
      change f-g ∈ negligible F b pos O E
      apply (QuotientAddGroup.eq_zero_iff _).mp
      change project pos F O E (f-g) = 0
      rw [map_sub,he,sub_self]
    apply small.mono
    intro i
    have eq : QuotientAddGroup.mk' (V i) ∘ f i = QuotientAddGroup.mk' (V i) ∘ (f-g) i := by
      ext w
      have hw : QuotientAddGroup.mk' (V i) (g i w) = 0 :=
        (QuotientAddGroup.eq_zero_iff _).mpr (hg i w)
      simp only [Function.comp_apply,Pi.sub_apply,map_sub,hw,sub_zero]
    rw [eq]
    exact post _ _
  · intro h
    choose g hg he using (fun i => repair ⊤ (V i) (f i) (fun _ => trivial))
    refine ⟨g,fun i w => (hg i w).2,?_⟩
    apply Eq.symm
    rw [← sub_eq_zero,← map_sub]
    exact (QuotientAddGroup.eq_zero_iff _).mpr (h.mono he)

omit [∀ i, Finite (E i)] in
lemma meet :
    imageGroup pos F O (fun i => U i ⊓ V i) = imageGroup pos F O U ⊓ imageGroup pos F O V := by
  ext v
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact ⟨⟨f,fun i w => (hf i w).1,rfl⟩,⟨f,fun i w => (hf i w).2,rfl⟩⟩
  · rintro ⟨⟨f,hf,rfl⟩, hv⟩
    choose g hg he using (fun i => repair (U i) (V i) (f i) (hf i))
    refine ⟨g,hg,?_⟩
    apply Eq.symm
    rw [← sub_eq_zero,← map_sub]
    exact (QuotientAddGroup.eq_zero_iff _).mpr (((cosets pos V f).mp hv).mono he)

omit [∀ i, Finite (E i)] in
lemma join :
    imageGroup pos F O (fun i => U i ⊔ V i) = imageGroup pos F O U ⊔ imageGroup pos F O V := by
  ext v
  rw [AddSubgroup.mem_sup]
  constructor
  · rintro ⟨f,hf,rfl⟩
    choose g hg t ht he using (fun i w => AddSubgroup.mem_sup.mp (hf i w))
    refine ⟨_,⟨g,hg,rfl⟩,_,⟨t,ht,rfl⟩,?_⟩
    rw [← map_add,show g+t=f by exact funext fun i => funext (he i)]
  · rintro ⟨_,⟨g,hg,rfl⟩,_,⟨t,ht,rfl⟩,rfl⟩
    exact ⟨g+t,fun i w => AddSubgroup.mem_sup.mpr ⟨_,hg i w,_,ht i w,rfl⟩,map_add _ _ _⟩

/-- The exact number of cosets of V met by U. -/
def seen {A : Type} [AddCommGroup A] (U V : AddSubgroup A) :=
  count (QuotientAddGroup.mk' V ∘ (U.subtype : U →+ A))

lemma ontoCount {X Y Z : Type} (f : X → Y) (q : Y → Z) (h : Function.Surjective f) :
    count (q ∘ f) = count q := by
  unfold count
  rw [Set.range_comp, h.range_eq, Set.image_univ]

lemma inclusion (many : ∀ᶠ i in F, ∃ e : O i → U i, Function.Surjective e) :
    imageGroup pos F O U ≤ imageGroup pos F O V ↔ Light F b (fun i => seen (U i) (V i)) := by
  classical
  constructor
  · intro h
    let a (i : ℕ) := ∃ e : O i → U i, Function.Surjective e
    let g : ∀ i, O i → U i := fun i => if hi : a i then Classical.choose hi else 0
    let f : Raw O E := fun i => (U i).subtype ∘ g i
    have hl := (cosets pos V f).mp (h ⟨f, fun i w => (g i w).property, rfl⟩)
    intro k
    filter_upwards [many,hl k] with i hi hi'
    have surj : Function.Surjective (g i) := by
      rw [show g i = _ from dif_pos (show a i from hi)]
      exact Classical.choose_spec hi
    simpa only [seen, ← ontoCount (g i) (QuotientAddGroup.mk' (V i) ∘ (U i).subtype) surj] using hi'
  · rintro h _ ⟨f,hf,rfl⟩
    apply (cosets pos V f).mpr
    apply h.mono
    intro i
    let g : O i → U i := fun w => ⟨_,hf i w⟩
    let q := QuotientAddGroup.mk' (V i) ∘ (U i).subtype
    have sub : Set.range (q ∘ g) ⊆ Set.range q := by
      rintro _ ⟨w,rfl⟩
      exact ⟨g w,rfl⟩
    exact Nat.card_le_card_of_injective (Set.inclusion sub) (Set.inclusion_injective sub)


section Maps
variable {B : ℕ → Type} [∀ i, AddCommGroup (B i)] (A : ∀ i, E i →+ B i)

def act : Raw O E →+ Raw O B where
  toFun f := fun i w => A i (f i w)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

def descend (F : Filter ℕ) (O : ℕ → Type) [∀ i, Finite (O i)] :
    Space F b pos O E →+ Space F b pos O B :=
  QuotientAddGroup.map _ _ (act A) fun f hf => Light.mono hf (fun i => post (f i) (A i))

omit [∀ i, Finite (E i)] in
lemma direct :
    (imageGroup pos F O U).map (descend pos A F O) =
    imageGroup pos F O (fun i => (U i).map (A i)) := by
  ext v
  constructor
  · rintro ⟨_,⟨f,hf,rfl⟩,rfl⟩
    exact ⟨act A f,fun i w => ⟨_,hf i w,rfl⟩,rfl⟩
  · rintro ⟨g,hg,rfl⟩
    choose f hf he using (fun i w => (show ∃ z ∈ U i, A i z = g i w from hg i w))
    exact ⟨_,⟨f,hf,rfl⟩,congrArg (project pos F O B) (show act A f = g from
      funext fun i => funext (he i))⟩

omit [∀ i, Finite (E i)] in
lemma inverse (W : ∀ i, AddSubgroup (B i)) :
    (imageGroup pos F O W).comap (descend pos A F O) =
    imageGroup pos F O (fun i => (W i).comap (A i)) := by
  ext v
  obtain ⟨f,rfl⟩ := QuotientAddGroup.mk'_surjective (negligible F b pos O E) v
  change project pos F O B (act A f) ∈ imageGroup pos F O W ↔
    project pos F O E f ∈ imageGroup pos F O _
  constructor
  · rw [cosets,cosets]
    intro h
    apply h.mono
    intro i
    let q := QuotientAddGroup.mk' ((W i).comap (A i))
    let r := QuotientAddGroup.mk' (W i)
    let g := r ∘ A i ∘ f i
    let s := Function.surjInv (show Function.Surjective (Set.rangeFactorization g) from
        Set.rangeFactorization_surjective)
    let t := Set.rangeFactorization g
    have e : q ∘ f i = (q ∘ f i ∘ s) ∘ t := by
      ext w
      have he : r (A i (f i (s (t w)))) = r (A i (f i w)) :=
        congrArg Subtype.val (show t (s (t w)) = t w from Function.surjInv_eq _ _)
      change q (f i w) = q (f i (s (t w)))
      rw [← sub_eq_zero, ← map_sub]
      apply (QuotientAddGroup.eq_zero_iff _).mpr
      change A i _ ∈ W i
      rw [← QuotientAddGroup.eq_zero_iff]
      change r (A i _) = 0
      rw [map_sub,map_sub,he,sub_self]
    change count (q ∘ f i) ≤ count g
    rw [e]
    exact (post t (q ∘ f i ∘ s)).trans
      (Nat.card_le_card_of_injective _ (@Subtype.val_injective _ (Set.range t)))
  · rintro ⟨g,hg,he⟩
    exact ⟨act A g,hg,congrArg (descend pos A F O) he⟩
end Maps
end Hats
section Rank
open Topology

def rate (x b : ℕ) : ℝ := Real.log x / Real.log b

lemma pow_iff (x b k : ℕ) (hx : 0 < x) (hb : 1 < b) :
    x^k ≤ b ↔ k * rate x b ≤ 1 := by
  have hl : 0 < Real.log b := Real.log_pos (by exact_mod_cast hb)
  unfold rate
  rw [← mul_div_assoc, div_le_iff₀ hl, one_mul, ← Real.log_pow,
    Real.log_le_log_iff (by positivity) (by positivity)]
  exact_mod_cast Iff.rfl

theorem light_iff (hx : ∀ n, 0 < x n) (hb : ∀ᶠ n in F, 1 < b n) :
    Light F b x ↔ Tendsto (fun n => rate (x n) (b n)) F (𝓝 0) := by
  constructor
  · intro h
    refine tendsto_order.mpr ⟨fun c hc => ?_,fun c hc => ?_⟩
    · filter_upwards [hb] with n hn
      exact hc.trans_le (div_nonneg (Real.log_nonneg (by exact_mod_cast hx n))
        (Real.log_nonneg (by exact_mod_cast hn.le)))
    · obtain ⟨j,hj⟩ := exists_nat_one_div_lt hc
      filter_upwards [hb,h (j+1)] with n hn h'
      apply lt_of_le_of_lt _ hj
      rw [le_div_iff₀ (by positivity),mul_comm]
      simpa only [Nat.cast_add,Nat.cast_one] using (pow_iff _ _ _ (hx n) hn).mp h'
  · intro h k
    have hm := (tendsto_const_nhds (x := (k : ℝ))).mul h
    filter_upwards [hb,hm.eventually (gt_mem_nhds (show (k : ℝ)*0 < 1 by simp))] with n hn hh
    exact (pow_iff _ _ _ (hx n) hn).mpr (le_of_lt hh)

variable {O E : ℕ → Type} [∀ i, Finite (O i)] [∀ i, AddCommGroup (E i)] [∀ i, Finite (E i)]
variable (pos : ∀ i, 1 ≤ b i)

lemma cardBound {A : Type} [AddCommGroup A] [Finite A] (U V : AddSubgroup A) :
    Nat.card U ≤ seen U V * Nat.card V := by
  let q := QuotientAddGroup.mk' V
  let t := q ∘ U.subtype
  let s := Set.rangeFactorization t
  let r := Function.surjInv (show Function.Surjective s from Set.rangeFactorization_surjective)
  have ok (w : U) : w.val - (r (s w)).val ∈ V := by
    rw [← QuotientAddGroup.eq_zero_iff]
    change q _ = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (congrArg Subtype.val (show s (r (s w)) = s w from
      Function.surjInv_eq _ _)).symm
  let j : U → Set.range t × V := fun w => (s w,⟨_,ok w⟩)
  unfold seen count
  rw [← Nat.card_prod]
  apply Nat.card_le_card_of_injective j
  intro v w e
  have h : s v = s w := congrArg Prod.fst e
  have h' : v.val - (r (s v)).val = w.val - (r (s w)).val := congrArg (fun u => u.2.val) e
  rw [h] at h'
  exact Subtype.ext (sub_left_inj.mp h')

theorem rank_mono [F.NeBot] (U V : ∀ i, AddSubgroup (E i))
    (hb : ∀ᶠ n in F, 1 < b n)
    (many : ∀ᶠ i in F, ∃ e : O i → U i, Function.Surjective e)
    (h : imageGroup pos F O U ≤ imageGroup pos F O V)
    {u v : ℝ} (hu : Tendsto (fun i => rate (Nat.card (U i)) (b i)) F (𝓝 u))
    (hv : Tendsto (fun i => rate (Nat.card (V i)) (b i)) F (𝓝 v)) : u ≤ v := by
  have he := (inclusion pos U V many).mp h
  have ht := (light_iff (fun i => show 0 < seen (U i) (V i) from Nat.card_pos) hb).mp he
  rw [← zero_add v]
  apply le_of_tendsto_of_tendsto hu (ht.add hv)
  filter_upwards [hb] with i hi
  simp only [rate,← add_div]
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast hi.le))
  have hs : 0 < seen (U i) (V i) := Nat.card_pos
  have hv' : 0 < Nat.card (V i) := Nat.card_pos
  rw [← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by exact_mod_cast (show 0 < Nat.card (U i) from Nat.card_pos))
    (by exact_mod_cast cardBound (U i) (V i))


/-- Fixed finite arities have bounded normalized length. -/
theorem exists_rank (F : Ultrafilter ℕ) (a : ℕ) (hb : ∀ᶠ n in (F : Filter ℕ), 1 < b n)
    (hsize : ∀ n, Nat.card (E n) ≤ b n ^ a)
    (U : ∀ i, AddSubgroup (E i)) :
    ∃ v ∈ Set.Icc (0:ℝ) a, Tendsto (fun i => rate (Nat.card (U i)) (b i)) F (𝓝 v) := by
  let f := fun i => rate (Nat.card (U i)) (b i)
  apply isCompact_Icc.ultrafilter_le_nhds' (F.map f)
  change ∀ᶠ i in (F : Filter ℕ), f i ∈ Set.Icc (0:ℝ) a
  filter_upwards [hb] with i hi
  have hu : 0 < Nat.card (U i) := Nat.card_pos
  have hl : 0 < Real.log (b i) := Real.log_pos (by exact_mod_cast hi)
  constructor
  · exact div_nonneg (Real.log_nonneg (by exact_mod_cast hu)) hl.le
  · unfold f rate
    rw [div_le_iff₀ hl, ← Real.log_pow]
    have h := (Nat.card_le_card_of_injective _ (U i).subtype_injective).trans (hsize i)
    exact Real.log_le_log (by exact_mod_cast hu) (by exact_mod_cast h)

theorem torsion_rate (h : SmallKernels F b E) (hb : ∀ᶠ n in F, 1 < b n)
    (m : ℤ) (hm : m ≠ 0) :
    Tendsto (fun n => rate (Nat.card {x : E n // m • x = 0}) (b n)) F (𝓝 0) := by
  have hk := h m.natAbs (Int.natAbs_ne_zero.mpr hm)
  have he : (fun n => Nat.card {x : E n // m • x = 0}) =
      fun n => Nat.card (nsmulAddMonoidHom m.natAbs : E n →+ E n).ker := by
    ext n
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight (fun x => by
      change m • x = 0 ↔ m.natAbs • x = 0
      cases m <;> simp)
  simp_rw [show ∀ n, Nat.card {x : E n // m • x = 0} = _ from congrFun he]
  exact (light_iff (fun i => Nat.card_pos) hb).mp hk

end Rank
end Graviterra.SmallImage
end

/-! # A complete metric on the distinguished subspaces -/
noncomputable section
namespace Graviterra.SmallImage.RankMetric
open Filter Topology

/-- The cosets attained by U modulo V have equal sized fibres. -/
theorem count_split {A : Type} [AddCommGroup A] (U V : AddSubgroup A) :
    Nat.card U = seen U V * Nat.card (U ⊓ V : AddSubgroup A) := by
  let f := QuotientAddGroup.mk' V ∘ U.subtype
  let q := Set.rangeFactorization f
  let r := Function.surjInv (show Function.Surjective q from Set.rangeFactorization_surjective)
  have section_eq (y : Set.range f) : q (r y) = y := Function.surjInv_eq _ _
  have diff (x : U) : x.val - (r (q x)).val ∈ U ⊓ V := by
    refine ⟨U.sub_mem x.2 (r _).2, ?_⟩
    change x.val - (r (q x)).val ∈ V
    rw [← QuotientAddGroup.eq_zero_iff]
    change QuotientAddGroup.mk' V _ = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (congrArg Subtype.val (section_eq (q x))).symm
  let p := fun y : Set.range f × (U ⊓ V : AddSubgroup A) =>
    (⟨y.2.val + (r y.1).val, U.add_mem y.2.2.1 (r _).2⟩ : U)
  have hp (y : Set.range f × (U ⊓ V : AddSubgroup A)) : q (p y) = y.1 := by
    apply Subtype.ext
    change QuotientAddGroup.mk' V (y.2.val + (r y.1).val) = y.1.val
    rw [map_add, show QuotientAddGroup.mk' V y.2.val = 0 from
      (QuotientAddGroup.eq_zero_iff _).mpr y.2.2.2, zero_add]
    exact congrArg Subtype.val (section_eq _)
  unfold seen count
  rw [← Nat.card_prod]
  apply Nat.card_congr
  refine { toFun := fun x => (q x, ⟨_,diff x⟩)
           invFun := p
           left_inv := fun _ => Subtype.ext (sub_add_cancel _ _)
           right_inv := ?_ }
  intro y
  refine Prod.ext (hp y) (Subtype.ext ?_)
  change y.2.val + (r y.1).val - (r (q (p y))).val = y.2.val
  rw [hp, add_sub_cancel_right]

variable {E O : ℕ → Type} [∀ n, AddCommGroup (E n)] [∀ n, Finite (E n)]
    [∀ n, Finite (O n)]

abbrev Family (E : ℕ → Type) [∀ n, AddCommGroup (E n)] := ∀ n, AddSubgroup (E n)

/-- Bounded arity, enough sample points to see each stage, and an
ultrafilter extending the tail filter. -/
structure Data (O E : ℕ → Type) [∀ n, AddCommGroup (E n)] where
  F : Ultrafilter ℕ
  tail : (F : Filter ℕ) ≤ atTop
  b : ℕ → ℕ
  pos : ∀ n, 1 ≤ b n
  gt : ∀ᶠ n in (F : Filter ℕ), 1 < b n
  a : ℕ
  bound : ∀ n, Nat.card (E n) ≤ b n ^ a
  many : ∀ U : Family E, ∀ᶠ n in (F : Filter ℕ), ∃ e : O n → U n, Function.Surjective e

variable (D : Data O E)

def rank (U : Family E) : ℝ := (exists_rank D.F D.a D.gt D.bound U).choose

omit [∀ n, Finite (O n)] in
theorem limit_rank (U : Family E) :
    Tendsto (fun i => rate (Nat.card (U i)) (D.b i)) D.F (𝓝 (rank D U)) :=
  (exists_rank D.F D.a D.gt D.bound U).choose_spec.2

def group (U : Family E) := imageGroup D.pos D.F O U

def loss (U V : Family E) : ℝ := rank D U - rank D (U ⊓ V)

omit [∀ n, Finite (O n)] in
theorem limit_loss (U V : Family E) :
    Tendsto (fun n => rate (seen (U n) (V n)) (D.b n)) D.F (𝓝 (loss D U V)) := by
  apply ((limit_rank D U).sub (limit_rank D (U ⊓ V))).congr
  intro n
  have h₁ : (seen (U n) (V n) : ℝ) ≠ 0 := by
    exact_mod_cast (show 0 < seen (U n) (V n) from Nat.card_pos).ne'
  have h₂ : (Nat.card (U n ⊓ V n : AddSubgroup (E n)) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.card_pos.ne'
  simp only [rate, Pi.inf_apply, count_split (U n) (V n), Nat.cast_mul,
    Real.log_mul h₁ h₂, add_div, add_sub_cancel_right]

theorem loss_zero (U V : Family E) : loss D U V = 0 ↔ group D U ≤ group D V := by
  unfold group
  rw [inclusion D.pos U V (D.many U), light_iff (fun i =>
    show 0 < seen (U i) (V i) from Nat.card_pos) D.gt]
  exact ⟨fun h => h ▸ limit_loss D U V, fun h => tendsto_nhds_unique (limit_loss D U V) h⟩

theorem rank_le {U V : Family E} (h : group D U ≤ group D V) : rank D U ≤ rank D V :=
  rank_mono D.pos U V D.gt (D.many U) h (limit_rank D U) (limit_rank D V)

omit [∀ n, Finite (E n)] in
theorem group_mono {U V : Family E} (h : U ≤ V) : group D U ≤ group D V := by
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨f, fun n w => h n (hf n w), rfl⟩

theorem loss_nonneg (U V : Family E) : 0 ≤ loss D U V :=
  sub_nonneg.mpr (rank_le D (group_mono D inf_le_left))

omit [∀ n, Finite (O n)] in
theorem loss_mono {U V : Family E} (h : U ≤ V) (W : Family E) :
    loss D U W ≤ loss D V W := by
  apply le_of_tendsto_of_tendsto (limit_loss D U W) (limit_loss D V W)
  filter_upwards [D.gt] with n hn
  have sub : Set.range (QuotientAddGroup.mk' (W n) ∘ (U n).subtype) ⊆
      Set.range (QuotientAddGroup.mk' (W n) ∘ (V n).subtype) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨_, h n x.2⟩, rfl⟩
  have hc : seen (U n) (W n) ≤ seen (V n) (W n) :=
    Nat.card_le_card_of_injective _ (Set.inclusion_injective sub)
  have hp : 0 < seen (U n) (W n) := Nat.card_pos
  exact div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast hp)
    (by exact_mod_cast hc)) (Real.log_nonneg (by exact_mod_cast hn.le))

theorem triangle (U V W : Family E) : loss D U W ≤ loss D U V + loss D V W := by
  have hn : rank D ((U ⊓ V) ⊓ W) ≤ rank D (U ⊓ W) :=
    rank_le D (group_mono D (inf_le_inf_right _ inf_le_left))
  have h := loss_mono D (U := U ⊓ V) inf_le_right W
  unfold loss at *
  linarith

def gap (U V : Family E) : ℝ := loss D U V + loss D V U

theorem gap_zero (U V : Family E) : gap D U V = 0 ↔ group D U = group D V := by
  unfold gap
  rw [add_eq_zero_iff_of_nonneg (loss_nonneg D U V) (loss_nonneg D V U),
      loss_zero, loss_zero, ← le_antisymm_iff]

theorem gap_triangle (U V W : Family E) : gap D U W ≤ gap D U V + gap D V W := by
  unfold gap
  linarith [triangle D U V W, triangle D W V U]

/-- Points remember only their realized subgroup, with no choice of stage
representatives kept as data. -/
@[ext] structure Point where
  val : AddSubgroup (Space D.F D.b D.pos O E)
  exists_rep : ∃ U, group D U = val

def point (U : Family E) : Point D := ⟨group D U,U,rfl⟩

variable {D}

def rep (x : Point D) := x.exists_rep.choose
omit [∀ n, Finite (E n)] in
theorem rep_val (x : Point D) : group D (rep x) = x.val := x.exists_rep.choose_spec

instance rankMetric : MetricSpace (Point D) where
  dist x y := gap D (rep x) (rep y)
  dist_self x := (gap_zero D _ _).mpr rfl
  dist_comm _ _ := add_comm _ _
  dist_triangle _ _ _ := gap_triangle D _ _ _
  eq_of_dist_eq_zero := by
    intro x y h
    apply Point.ext
    rw [← rep_val x, ← rep_val y]
    exact (gap_zero D _ _).mp h

variable (D)
theorem point_dist (U V : Family E) : dist (point D U) (point D V) = gap D U V := by
  let X := rep (point D U)
  let Y := rep (point D V)
  have hx : gap D X U = 0 := (gap_zero D X U).mpr (rep_val (point D U))
  have hy : gap D V Y = 0 := (gap_zero D V Y).mpr (rep_val (point D V)).symm
  have hx' : gap D U X = 0 := (gap_zero D U X).mpr (rep_val (point D U)).symm
  have hy' : gap D Y V = 0 := (gap_zero D Y V).mpr (rep_val (point D V))
  change gap D X Y = _
  linarith [gap_triangle D X U Y, gap_triangle D U V Y,
    gap_triangle D U X V, gap_triangle D X Y V]

def localGap (n : ℕ) (U V : AddSubgroup (E n)) :=
  rate (seen U V) (D.b n) + rate (seen V U) (D.b n)

theorem distance_limit (U V : Family E) :
    Tendsto (fun n => localGap D n (U n) (V n)) D.F (𝓝 (dist (point D U) (point D V))) := by
  rw [point_dist]
  exact (limit_loss D U V).add (limit_loss D V U)

/- At every stage choose an initial segment on which distances to its final term
are approximated. The length tends to infinity along the filter. -/
omit [∀ n, Finite (E n)] [∀ n, Finite (O n)] in
theorem approximate (d : ℕ → ℕ → ℕ → ℝ) (l : ℕ → ℕ → ℝ)
    (hd : ∀ i j, Tendsto (fun n => d n i j) D.F (𝓝 (l i j))) :
    ∃ k : ℕ → ℕ, Tendsto k D.F atTop ∧ ∀ n i, i < k n →
      d n i (k n) < l i (k n) + 1 / ((k n : ℝ)+1) := by
  classical
  let Good := fun n r => ∀ i : Fin r,
    d n i r < l i r + 1 / ((r : ℝ)+1)
  let k := fun n => Nat.findGreatest (Good n) n
  have hg (r : ℕ) : ∀ᶠ n in (D.F : Filter ℕ), Good n r := by
    apply eventually_all.mpr
    intro i
    exact (hd i r).eventually (gt_mem_nhds (lt_add_of_pos_right _ Nat.one_div_pos_of_nat))
  refine ⟨k, tendsto_atTop.2 (fun r => ?_), ?_⟩
  · filter_upwards [hg r, D.tail (eventually_ge_atTop r)] with n h h'
    exact Nat.le_findGreatest h' h
  · intro n i hi
    have hk : Good n (k n) := Nat.findGreatest_spec (Nat.zero_le _) (fun i => Fin.elim0 i)
    exact hk ⟨i,hi⟩

omit [∀ n, Finite (E n)] in
theorem point_rep (x : Point D) : point D (rep x) = x := Point.ext (rep_val x)

/-- The entire collection of realized subgroups is complete. This proof
chooses the representative at stage n from the Cauchy sequence itself. -/
theorem complete : CompleteSpace (Point D) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  let U := fun i => rep (u i)
  let ds := fun n i j => localGap D n (U i n) (U j n)
  have hd (i j) : Tendsto (fun n => ds n i j) D.F (𝓝 (dist (u i) (u j))) := by
    simpa only [U, point_rep] using distance_limit D (U i) (U j)
  obtain ⟨k,hk,happrox⟩ := approximate D ds (fun i j => dist (u i) (u j)) hd
  let V := fun n => U (k n) n
  refine ⟨point D V, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  have he : 0 < ε / 3 := by positivity
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hu (ε/3) he
  obtain ⟨M,hM⟩ := exists_nat_one_div_lt he
  filter_upwards [eventually_ge_atTop N] with i hi
  have hdist := distance_limit D (U i) V
  rw [show point D (U i) = u i from point_rep D _] at hdist
  suffices h : dist (u i) (point D V) ≤ ε/3 + ε/3 by linarith
  apply le_of_tendsto hdist
  filter_upwards [hk.eventually (eventually_gt_atTop i), hk.eventually (eventually_ge_atTop M)]
    with n hn hm
  have h' : 1 / ((k n : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
  exact (happrox n i hn).le.trans (add_le_add (hN i hi (k n) (by omega)).le (h'.trans hM.le))

#print axioms count_split
#print axioms loss_zero
#print axioms triangle
#print axioms point_dist
#print axioms complete
end Graviterra.SmallImage.RankMetric
end

/-! # Monotone limits among the realized subgroups -/
noncomputable section
namespace Graviterra.SmallImage.RankMetric
open Filter Topology

variable {E O : ℕ → Type} [∀ n, AddCommGroup (E n)] [∀ n, Finite (E n)]
    [∀ n, Finite (O n)] {D : Data O E}

instance pointOrder : PartialOrder (Point D) :=
  PartialOrder.lift Point.val (fun _ _ h => Point.ext h)

/-- The intrinsic dimension of the realized subgroup. -/
def dimension (x : Point D) : ℝ := rank D (rep x)

theorem dimension_bounds (x : Point D) : dimension x ∈ Set.Icc (0 : ℝ) D.a :=
  (exists_rank D.F D.a D.gt D.bound (rep x)).choose_spec.1

theorem dimension_mono : Monotone (dimension (D := D)) := by
  intro x y h
  exact rank_le D (by rw [rep_val, rep_val]; exact h)

theorem le_iff_dist (x y : Point D) :
    x ≤ y ↔ dist x y = dimension y - dimension x := by
  have e : x ≤ y ↔ loss D (rep x) (rep y) = 0 := by
    rw [loss_zero, rep_val, rep_val]
    rfl
  rw [e]
  change _ ↔ gap D (rep x) (rep y) = rank D (rep y) - rank D (rep x)
  unfold gap loss
  rw [inf_comm (rep y) (rep x)]
  constructor <;> intro h <;> linarith

theorem dimension_dist (x y : Point D) : dist (dimension x) (dimension y) ≤ dist x y := by
  have h := loss_nonneg D (rep x) (rep y)
  have h' := loss_nonneg D (rep y) (rep x)
  rw [Real.dist_eq]
  change _ ≤ gap D (rep x) (rep y)
  unfold gap dimension
  unfold loss at *
  rw [inf_comm (rep y) (rep x)] at *
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem dimension_tendsto {u : ℕ → Point D} {x : Point D} (h : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun i => dimension (u i)) atTop (𝓝 (dimension x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Metric.tendsto_nhds.mp h ε hε] with i hi
  exact lt_of_le_of_lt (dimension_dist _ _) hi

theorem closed_le {u v : ℕ → Point D} {x y : Point D}
    (hx : Tendsto u atTop (𝓝 x)) (hy : Tendsto v atTop (𝓝 y))
    (h : ∀ᶠ i in atTop, u i ≤ v i) : x ≤ y := by
  rw [le_iff_dist]
  apply tendsto_nhds_unique_of_eventuallyEq (hx.dist hy)
    ((dimension_tendsto hy).sub (dimension_tendsto hx))
  exact h.mono fun i hi => (le_iff_dist _ _).mp hi

theorem chain_limit (u : ℕ → Point D) (h : ∀ i j, u i ≤ u j ∨ u j ≤ u i)
    {r : ℝ} (hr : Tendsto (fun i => dimension (u i)) atTop (𝓝 r)) :
    ∃ x, Tendsto u atTop (𝓝 x) ∧ dimension x = r := by
  have hc : CauchySeq u := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hr.cauchySeq ε hε
    refine ⟨N, fun i hi j hj => ?_⟩
    have e : ∀ x y : Point D, x ≤ y → dist x y = dist (dimension x) (dimension y) := by
      intro x y hxy
      rw [(le_iff_dist _ _).mp hxy, dist_comm (dimension x), Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (dimension_mono hxy))]
    rcases h i j with h'|h'
    · rw [e _ _ h']
      exact hN i hi j hj
    · rw [dist_comm, e _ _ h']
      exact hN j hj i hi
  letI := complete D
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨x,hx,tendsto_nhds_unique (dimension_tendsto hx) hr⟩

/-- Increasing sequences have least upper bounds in the represented lattice,
obtained by metric convergence with no loss of rank. -/
theorem increasing (u : ℕ → Point D) (h : Monotone u) :
    ∃ x, IsLUB (Set.range u) x ∧ Tendsto u atTop (𝓝 x) ∧
      dimension x = ⨆ i, dimension (u i) := by
  have hs : BddAbove (Set.range fun i => dimension (u i)) := by
    refine ⟨(D.a : ℝ), ?_⟩
    rintro _ ⟨i,rfl⟩
    exact (dimension_bounds _).2
  have c : ∀ i j, u i ≤ u j ∨ u j ≤ u i := fun i j =>
    (le_total i j).imp (fun hij => h hij) (fun hji => h hji)
  obtain ⟨x,hx,he⟩ := chain_limit u c (tendsto_atTop_ciSup (dimension_mono.comp h) hs)
  refine ⟨x,⟨?_,?_⟩,hx,he⟩
  · rintro _ ⟨i,rfl⟩
    exact closed_le tendsto_const_nhds hx ((eventually_ge_atTop i).mono fun _ hij => h hij)
  · intro y hy
    exact closed_le hx tendsto_const_nhds (Eventually.of_forall fun i => hy (Set.mem_range_self i))

/-- Decreasing sequences have greatest lower bounds with the infimum rank. -/
theorem decreasing (u : ℕ → Point D) (h : Antitone u) :
    ∃ x, IsGLB (Set.range u) x ∧ Tendsto u atTop (𝓝 x) ∧
      dimension x = ⨅ i, dimension (u i) := by
  have hs : BddBelow (Set.range fun i => dimension (u i)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨i,rfl⟩
    exact (dimension_bounds _).1
  have c : ∀ i j, u i ≤ u j ∨ u j ≤ u i := fun i j =>
    (le_total j i).imp (fun hji => h hji) (fun hij => h hij)
  obtain ⟨x,hx,he⟩ := chain_limit u c (tendsto_atTop_ciInf (dimension_mono.comp_antitone h) hs)
  refine ⟨x,⟨?_,?_⟩,hx,he⟩
  · rintro _ ⟨i,rfl⟩
    exact closed_le hx tendsto_const_nhds ((eventually_ge_atTop i).mono fun _ hij => h hij)
  · intro y hy
    exact closed_le tendsto_const_nhds hx (Eventually.of_forall fun i => hy (Set.mem_range_self i))

#print axioms dimension_dist
#print axioms closed_le
#print axioms increasing
#print axioms decreasing
end Graviterra.SmallImage.RankMetric
end

/-! # Modularity, rank-nullity and metric estimates -/
noncomputable section
namespace Graviterra.SmallImage.RankMetric
open Filter Topology

section Stages
variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

theorem seen_sum (U V : AddSubgroup A) : seen (U ⊔ V) V = seen U V := by
  let q := QuotientAddGroup.mk' V
  have e : Set.range (q ∘ (U ⊔ V).subtype) = Set.range (q ∘ U.subtype) := by
    ext y
    constructor
    · rintro ⟨⟨x,hx⟩,rfl⟩
      obtain ⟨u,hu,v,hv,rfl⟩ := AddSubgroup.mem_sup.mp hx
      refine ⟨⟨u,hu⟩,?_⟩
      change q u = q (u+v)
      rw [map_add, show q v = 0 from (QuotientAddGroup.eq_zero_iff _).mpr hv, add_zero]
    · rintro ⟨⟨x,hx⟩,rfl⟩
      exact ⟨⟨x,(show U ≤ U ⊔ V from le_sup_left) hx⟩,rfl⟩
  exact congrArg (fun S : Set (A ⧸ V) => Nat.card ↥S) e

/-- A maps the cosets attained in U modulo the preimage of V bijectively
onto the cosets attained in its image modulo V. -/
theorem seen_map (f : A →+ B) (U : AddSubgroup A) (V : AddSubgroup B) :
    seen (U.map f) V = seen U (V.comap f) := by
  let q := QuotientAddGroup.mk' (V.comap f)
  let r := QuotientAddGroup.mk' V
  let g := QuotientAddGroup.map (V.comap f) V f le_rfl
  let j : Set.range (q ∘ U.subtype) → Set.range (r ∘ (U.map f).subtype) :=
    fun x => ⟨g x.val,by
      obtain ⟨a,ha⟩ := x.property
      exact ⟨⟨f a,⟨_,a.property,rfl⟩⟩,congrArg g ha⟩⟩
  symm
  apply Nat.card_congr
  apply Equiv.ofBijective j
  constructor
  · rintro ⟨_,⟨x,rfl⟩⟩ ⟨_,⟨y,rfl⟩⟩ he
    have e : r (f x.val) = r (f y.val) := congrArg (fun u => u.val) he
    apply Subtype.ext
    change q x.val = q y.val
    rw [← sub_eq_zero, ← map_sub]
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    change f (x.val-y.val) ∈ V
    rw [← QuotientAddGroup.eq_zero_iff]
    change r (f _) = 0
    rw [map_sub,map_sub,e,sub_self]
  · rintro ⟨_,⟨⟨_,⟨x,hx,rfl⟩⟩,rfl⟩⟩
    exact ⟨⟨_,⟨x,hx⟩,rfl⟩,rfl⟩
end Stages

variable {E O Z : ℕ → Type} [∀ n, AddCommGroup (E n)] [∀ n, Finite (E n)]
    [∀ n, Finite (O n)] [∀ n, AddCommGroup (Z n)] [∀ n, Finite (Z n)]
    (D : Data O E)

omit [∀ n, Finite (O n)] in
theorem sum_loss (U V : Family E) : loss D (U ⊔ V) V = loss D U V := by
  apply tendsto_nhds_unique_of_eventuallyEq (limit_loss D (U ⊔ V) V) (limit_loss D U V)
  exact Eventually.of_forall fun n => congrArg (fun k => rate k (D.b n)) (seen_sum (U n) (V n))

omit [∀ n, Finite (O n)] in
theorem modular (U V : Family E) :
    rank D (U ⊔ V) + rank D (U ⊓ V) = rank D U + rank D V := by
  have h := sum_loss D U V
  unfold loss at h
  rw [inf_eq_right.mpr le_sup_right] at h
  linarith

theorem dim_point (U : Family E) : dimension (point D U) = rank D U := by
  have e : group D (rep (point D U)) = group D U := rep_val (point D U)
  exact le_antisymm (rank_le D e.le) (rank_le D e.ge)

omit [∀ n, Finite (O n)] in
theorem rank_nullity (G : Data O Z) (hf : G.F = D.F) (hb : G.b = D.b)
    (f : ∀ n, E n →+ Z n) (U : Family E) (V : Family Z) :
    loss G ((fun n => (U n).map (f n)) ⊔ V) V =
      loss D U (fun n => (V n).comap (f n)) := by
  rw [sum_loss]
  have h := limit_loss G (fun n => (U n).map (f n)) V
  rw [hf, hb] at h
  apply tendsto_nhds_unique_of_eventuallyEq h (limit_loss D U (fun n => (V n).comap (f n)))
  exact Eventually.of_forall fun n =>
    congrArg (fun k => rate k (D.b n)) (seen_map (f n) (U n) (V n))

theorem loss_anti {V W : Family E} (h : V ≤ W) (U : Family E) :
    loss D U W ≤ loss D U V := by
  have e : loss D V W = 0 := by simp only [loss,inf_eq_left.mpr h,sub_self]
  exact (triangle D U V W).trans (by rw [e,add_zero])

omit [∀ n, Finite (O n)] in
theorem meet_gap (U V W : Family E) : gap D (U ⊓ W) (V ⊓ W) ≤ gap D U V := by
  have e (A B : Family E) : loss D (A ⊓ W) (B ⊓ W) ≤ loss D A B := by
    have h := loss_mono D (show A ⊓ W ≤ A from inf_le_left) B
    have q : (A ⊓ W) ⊓ (B ⊓ W) = (A ⊓ W) ⊓ B := by
      rw [inf_comm B W,← inf_assoc,inf_right_idem]
    unfold loss
    rw [q]
    exact h
  exact add_le_add (e U V) (e V U)

theorem join_gap (U V W : Family E) : gap D (U ⊔ W) (V ⊔ W) ≤ gap D U V := by
  have e (A B : Family E) : loss D (A ⊔ W) (B ⊔ W) ≤ loss D A B := by
    rw [← sum_loss, sup_assoc,sup_eq_right.mpr (show W ≤ B ⊔ W from le_sup_right),sum_loss]
    exact loss_anti D le_sup_left A
  exact add_le_add (e U V) (e V U)

theorem image_gap (G : Data O Z) (hf : G.F = D.F) (hb : G.b = D.b)
    (f : ∀ n, E n →+ Z n) (U V : Family E) :
    gap G (fun n => (U n).map (f n)) (fun n => (V n).map (f n)) ≤ gap D U V := by
  have e (A B : Family E) :
      loss G (fun n => (A n).map (f n)) (fun n => (B n).map (f n)) ≤ loss D A B := by
    rw [← sum_loss, rank_nullity D G hf hb f A]
    exact loss_anti D (fun n => AddSubgroup.le_comap_map (f n) (B n)) A
  exact add_le_add (e U V) (e V U)

omit [∀ n, Finite (O n)] in
theorem preimage_gap (G : Data O Z) (hf : G.F = D.F) (hb : G.b = D.b)
    (f : ∀ n, E n →+ Z n) (U V : Family Z) :
    gap D (fun n => (U n).comap (f n)) (fun n => (V n).comap (f n)) ≤ gap G U V := by
  have e (A B : Family Z) :
      loss D (fun n => (A n).comap (f n)) (fun n => (B n).comap (f n)) ≤ loss G A B := by
    rw [← rank_nullity D G hf hb f _ B, sum_loss]
    exact loss_mono G (fun n => AddSubgroup.map_comap_le (f n) (A n)) B
  exact add_le_add (e U V) (e V U)

omit [∀ n, Finite (O n)] in
theorem mass_one (h : ∀ n, D.b n = Nat.card (E n)) : rank D ⊤ = 1 := by
  apply tendsto_nhds_unique_of_eventuallyEq (limit_rank D ⊤) tendsto_const_nhds
  filter_upwards [D.gt] with n hn
  have e : Nat.card ((⊤ : Family E) n) = D.b n := by
    rw [h]
    exact Nat.card_congr (AddSubgroup.topEquiv).toEquiv
  change rate _ _ = 1
  unfold rate
  rw [e]
  exact div_self (Real.log_pos (by exact_mod_cast hn)).ne'

theorem dimension_strict {x y : Point D} (h : x < y) : dimension x < dimension y := by
  have hp := dist_pos.mpr h.ne
  rw [(le_iff_dist _ _).mp h.le] at hp
  exact sub_pos.mp hp

#print axioms modular
#print axioms dim_point
#print axioms rank_nullity
#print axioms meet_gap
#print axioms join_gap
#print axioms image_gap
#print axioms preimage_gap
#print axioms mass_one
#print axioms dimension_strict
end Graviterra.SmallImage.RankMetric
end

/-! Hamming and weighted cuts on exterior monomials over finite rings of
increasing depth. All tensor maps are specified by their entries. Each slot
is a triple of exterior inclusion bits. The elementary shear and its inverse
are explicit. General changes of frame in the weighted theorem are required
to have compatible one-slot matrices with a witnessed right inverse.

The central binomial estimate is restated here so that the module can be
checked without any local imports. All logarithmic gaps refer to actual
finite intersections, and the transfer theorems concern maps identifying
differences of negligible image.
-/
namespace Graviterra.Exterior
open Finset Filter Topology

abbrev R (n : ℕ) := ZMod (2^n)
abbrev Slot := Bool × Bool × Bool
abbrev Word (m : ℕ) := Fin m → Slot
abbrev Space (n m : ℕ) := Word m → R n
abbrev Transfer (n : ℕ) := Slot → Slot → R n

variable {n m : ℕ}

def occ (x : Word m) : Finset (Fin m) := univ.filter fun i => (x i).1

def splitWord (m : ℕ) : Word m ≃ Finset (Fin m) × (Fin m → Bool × Bool) where
  toFun x := (occ x, fun i => (x i).2)
  invFun w i := (decide (i ∈ w.1), w.2 i)
  left_inv x := by funext i; simp [occ]
  right_inv w := by ext <;> simp [occ]

theorem shell (m j : ℕ) :
    ∑ x : Word m, (if (occ x).card = j then 1 else 0 : ℕ) = m.choose j * 4^m := by
  let g := fun w : Finset (Fin m) × (Fin m → Bool × Bool) =>
    (if w.1.card = j then 1 else 0 : ℕ)
  change ∑ x, g (splitWord m x) = _
  rw [Equiv.sum_comp (splitWord m), Fintype.sum_prod_type]
  change (∑ x : Finset (Fin m), ∑ _y : Fin m → Bool × Bool, if x.card = j then (1:ℕ) else 0) = _
  rw [sum_comm]
  have h : univ.filter (fun s : Finset (Fin m) => s.card = j) =
      (univ : Finset (Fin m)).powersetCard j := by
    ext; simp
  simp_rw [← sum_filter (p := fun s : Finset (Fin m) => s.card = j), h, sum_const, card_powersetCard]
  simp [mul_comm, show (2:ℕ)*2=4 by decide]

/-- In exterior basis coordinates, a tensor power has this matrix. -/
def entry (A : Transfer n) (x y : Word m) : R n := ∏ i, A (x i) (y i)

def act (A : Transfer n) (v : Space n m) : Space n m :=
  fun x => ∑ y, entry A x y * v y

def Upper (k : ℕ) (v : Space n m) : Prop := ∀ x, (occ x).card < k → v x = 0

def low (k : ℕ) (v : Space n m) : Space n m :=
  fun x => if (occ x).card < k then v x else 0

/-- Each coefficient that loses one occupied slot is even. -/
def EvenDrop (A : Transfer n) : Prop :=
  ∀ x y, x.1 = false → y.1 = true → 2 ∣ A x y

theorem entryDiv (A : Transfer n) (h : EvenDrop A) (x y : Word m) :
    (2 : R n) ^ ((occ y).card - (occ x).card) ∣ entry A x y := by
  have d : (occ y).card - (occ x).card ≤ (occ y \ occ x).card := by
    apply Nat.sub_le_iff_le_add.mpr
    exact card_le_card_sdiff_add_card
  have h₁ : (∏ _i ∈ occ y \ occ x, (2 : R n)) ∣
      ∏ i ∈ occ y \ occ x, A (x i) (y i) := by
    apply prod_dvd_prod_of_dvd
    intro i hi
    simp [occ] at hi
    exact h _ _ hi.2 hi.1
  rw [prod_const] at h₁
  apply (pow_dvd_pow (2 : R n) d).trans
  exact h₁.trans ⟨∏ i ∈ univ \ (occ y \ occ x), A (x i) (y i),
    by rw [mul_comm, prod_sdiff (subset_univ _)]; rfl⟩

theorem outputDiv (A : Transfer n) (h : EvenDrop A) (k : ℕ)
    (v : Space n m) (hv : Upper k v) (x : Word m) :
    (2 : R n) ^ (k - (occ x).card) ∣ act A v x := by
  apply dvd_sum
  intro y _
  by_cases h' : (occ y).card < k
  · simp [hv y h']
  · exact ((pow_dvd_pow _ (Nat.sub_le_sub_right (le_of_not_gt h') _)).trans
      (entryDiv A h x y)).mul_right _

def payload (n j : ℕ) : Finset (R n) :=
  (range (2^(n-j))).image (fun a : ℕ => (2 : R n)^j * a)

theorem payload_mem (j : ℕ) (z : R n) (hz : (2 : R n)^j ∣ z) :
    z ∈ payload n j := by
  obtain ⟨y,rfl⟩ := hz
  let b := 2^(n-j)
  refine mem_image.mpr ⟨y.val % b, mem_range.mpr (Nat.mod_lt _ (by dsimp [b]; positivity)), ?_⟩
  have zero : (2 : R n)^n = 0 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (2^n)
  have kill : (2 : R n)^j * b = 0 := by
    dsimp [b]
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
    exact zero_dvd_iff.mp (zero ▸ (pow_dvd_pow (2 : R n)
      (show n ≤ j + (n-j) by omega)))
  calc
    _ = (2 : R n)^j * ((y.val % b + b*(y.val/b) : ℕ) : R n) := by
      rw [Nat.cast_add, Nat.cast_mul, mul_add, ← mul_assoc _ (b : R n), kill, zero_mul, add_zero]
    _ = _ := by rw [Nat.mod_add_div, ZMod.natCast_zmod_val]

def bits (n k r : ℕ) := if r < k then n - (k-r) else 0

theorem costBound (A : Transfer n) (h : EvenDrop A) (k : ℕ)
    (D : Finset (Space n m)) (hd : ∀ v ∈ D, Upper k v) :
    (D.image (low k ∘ act A)).card ≤ 2^(∑ x : Word m, bits n k (occ x).card) := by
  let P : Word m → Finset (R n) := fun x =>
    if (occ x).card < k then payload n (k-(occ x).card) else {0}
  have sub : D.image (low k ∘ act A) ⊆ Fintype.piFinset P := by
    intro y hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    refine Fintype.mem_piFinset.mpr fun x => ?_
    by_cases ht : (occ x).card < k
    · simpa only [Function.comp_apply, low, P, if_pos ht] using
        payload_mem _ _ (outputDiv A h k v (hd v hv) x)
    · simp [P,low,ht]
  apply (card_le_card sub).trans
  rw [Fintype.card_piFinset, ← prod_pow_eq_pow_sum]
  apply prod_le_prod (fun _ _ => Nat.zero_le _)
  intro x _
  by_cases ht : (occ x).card < k
  · simp only [P,bits,if_pos ht,payload]
    exact card_image_le.trans_eq (card_range _)
  · simp [P,bits,ht]

/-- An elementary estimate for the largest binomial mass in 2h slots. -/
theorem central (h : ℕ) :
    (2*h+1) * (h.centralBinom)^2 ≤ 16^h := by
  induction h with
  | zero => simp
  | succ h ih =>
    apply le_of_mul_le_mul_left _ (show 0 < (h+1)^2 by positivity)
    calc
      _ = (2*h+3) * ((h+1)*(h+1).centralBinom)^2 := by ring
      _ = (4*((2*h+3)*(2*h+1))) * ((2*h+1)*h.centralBinom^2) := by
        rw [Nat.succ_mul_centralBinom_succ]
        ring
      _ ≤ (16*(h+1)^2) * (16^h) := by
        apply Nat.mul_le_mul _ ih
        nlinarith
      _ = _ := by ring

/-- For N=n, m=2 n⁴ the uniform symmetric rank cost bounded by
(n−1) times any individual bin mass is at most 1/n. -/
theorem scaledBin (n k : ℕ) :
    n * ((n-1) * Nat.choose (2*n^4) k) ≤ 2^(2*n^4) := by
  have bound : n*(n-1) ≤ n^2 := by
    rw [sq]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  rw [← mul_assoc]
  calc
    _ ≤ n^2 * (n^4).centralBinom :=
      Nat.mul_le_mul bound (Nat.choose_le_centralBinom k _)
    _ ≤ 2^(2*n^4) := by
      have hs : (n^2 * (n^4).centralBinom)^2 ≤ (2^(2*n^4))^2 := by
        calc
          _ = n^4 * (n^4).centralBinom^2 := by ring
          _ ≤ (2*n^4+1) * (n^4).centralBinom^2 := Nat.mul_le_mul_right _ (by omega)
          _ ≤ 16^(n^4) := central _
          _ = (2^(2*n^4))^2 := by rw [pow_mul, ← pow_mul, Nat.mul_comm (n^4), pow_mul]; rfl
      by_contra! h
      exact (not_lt_of_ge hs) (Nat.pow_lt_pow_left h (by decide))


theorem bits_sum (k : ℕ) (x : Word m) (n : ℕ) :
    bits n k (occ x).card ≤
    ∑ i ∈ range n, i * (if (occ x).card = k-(n-i) then 1 else 0) := by
  by_cases h : (occ x).card < k ∧ k - (occ x).card < n
  · let j := n - (k-(occ x).card)
    have hj : j ∈ range n := mem_range.mpr (by dsimp [j]; omega)
    have heq : (occ x).card = k-(n-j) := by dsimp [j]; omega
    calc
      _ = j * (if (occ x).card = k-(n-j) then 1 else 0) := by
        simp [bits, h.1, heq.symm,j]
      _ ≤ _ := single_le_sum (f := fun i => i *
        (if (occ x).card = k-(n-i) then 1 else 0)) (fun _ _ => Nat.zero_le _) hj
  · have hz : bits n k (occ x).card = 0 := by unfold bits; split <;> omega
    rw [hz]
    exact Nat.zero_le _

/-- Twice the total number of bits in the quotient-coordinate encoding
is at most the slot-space rank, independent of the threshold. -/
theorem stripBits (n k : ℕ) :
    2 * (∑ x : Word (2*n^4), bits n k (occ x).card) ≤ 8^(2*n^4) := by
  let m := 2*n^4
  have h : (∑ x : Word m, bits n k (occ x).card) ≤
      (∑ i ∈ range n, i) * ((n^4).centralBinom * 4^m) := by
    calc
      _ ≤ ∑ x : Word m, ∑ i ∈ range n, i * (if (occ x).card = k-(n-i) then 1 else 0) :=
        sum_le_sum fun x _ => bits_sum k x n
      _ = ∑ i ∈ range n, i * (m.choose (k-(n-i)) * 4^m) := by
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        rw [← mul_sum, shell]
      _ ≤ _ := by
        rw [sum_mul]
        apply sum_le_sum
        intro i _
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.choose_le_centralBinom _ _))
  have hn : n * ((n-1) * (n^4).centralBinom) ≤ 2^m :=
    scaledBin n (n^4)
  calc
    _ ≤ 2 * ((∑ i ∈ range n, i) * ((n^4).centralBinom * 4^m)) := Nat.mul_le_mul_left 2 h
    _ = (n * ((n-1) * (n^4).centralBinom)) * 4^m := by
      rw [← mul_assoc, mul_comm 2, sum_range_id_mul_two]; ring
    _ ≤ 2^m * 4^m := Nat.mul_le_mul_right _ hn
    _ = _ := by rw [← mul_pow]; rfl

/-- Actual count of low-row values after tensor substitution. -/
theorem quotientCard (A : Transfer n) (h : EvenDrop A) (k : ℕ)
    (D : Finset (Space n (2*n^4))) (hd : ∀ v ∈ D, Upper k v) :
    ((D.image (low k ∘ act A)).card)^2 ≤ 2^(8^(2*n^4)) := by
  have H := costBound A h k D hd
  refine (Nat.pow_le_pow_left H 2).trans ?_
  rw [← pow_mul, mul_comm _ 2]
  exact Nat.pow_le_pow_right (by decide) (stripBits n k)

def columns (n m k : ℕ) : Finset (Space n m) :=
  univ.filter (fun v => ∀ x, (occ x).card < k → v x = 0)

theorem mem_columns {k : ℕ} (v : Space n m) : v ∈ columns n m k ↔ Upper k v := by
  simp [columns,Upper]

def moved (A : Transfer n) (m k : ℕ) : Finset (Space n m) :=
  (columns n m k).image (act A)

theorem moved_sub {A : Transfer n} {k : ℕ} {v w : Space n m} (hv : v ∈ moved A m k)
    (hw : w ∈ moved A m k) : v - w ∈ moved A m k := by
  obtain ⟨v',hv',rfl⟩ := mem_image.mp hv
  obtain ⟨w',hw',rfl⟩ := mem_image.mp hw
  refine mem_image.mpr ⟨v' - w', (mem_columns _).mpr ?_, ?_⟩
  · intro x hx
    rw [Pi.sub_apply, (mem_columns _).mp hv' x hx, (mem_columns _).mp hw' x hx, sub_self]
  · funext x
    simp [act,mul_sub,sum_sub_distrib]

/-- The number of cosets equals the number of attained low projections.
Only the upper bound on the size of the source is needed. -/
theorem quotientBound (A : Transfer n) (m k : ℕ) :
    (moved A m k).card ≤ ((moved A m k).image (low k)).card *
        (moved A m k ∩ columns n m k).card := by
  let U := moved A m k
  have ex : ∀ z : Space n m, ∃ b : Space n m, z ∈ U.image (low k) →
      b ∈ U ∧ low k b = z := by
    intro z
    by_cases h : z ∈ U.image (low k)
    · obtain ⟨b,hb,hq⟩ := mem_image.mp h
      exact ⟨b,fun _ => ⟨hb,hq⟩⟩
    · exact ⟨0,fun hz => (h hz).elim⟩
  choose r hr using ex
  rw [← card_product]
  apply card_le_card_of_injOn (fun y => (low k y, y - r (low k y)))
  · intro v hv
    have hq : low k v ∈ U.image (low k) := mem_image_of_mem _ hv
    obtain ⟨hu,he⟩ := hr _ hq
    refine mem_product.mpr ⟨hq, mem_inter.mpr ⟨moved_sub hv hu, (mem_columns _).mpr ?_⟩⟩
    intro x hx
    have eq := congrFun he x
    simp only [low, if_pos hx] at eq
    exact sub_eq_zero.mpr eq.symm
  · intro v _ w _ h
    obtain ⟨he,hd⟩ := Prod.mk.inj h
    rw [he] at hd
    exact sub_left_inj.mp hd

/-- Integer cardinal inequality for actual intersection of subspaces. -/
theorem intersectionBound (A : Transfer n) (h : EvenDrop A) (k : ℕ) :
    (moved A (2*n^4) k).card^2 ≤ 2^(8^(2*n^4)) *
      (moved A (2*n^4) k ∩ columns n (2*n^4) k).card^2 := by
  refine (Nat.pow_le_pow_left (quotientBound A (2*n^4) k) 2).trans ?_
  rw [mul_pow]
  apply Nat.mul_le_mul_right
  unfold moved
  rw [image_image]
  exact quotientCard A h k _ (fun _ hv => (mem_columns _).mp hv)

/-- The elementary exterior shear replaces the first generator v by v+t*f,
where f is the second generator. Its off-diagonal part transfers (v, no f) to
(no v, f), leaving the third bit unchanged. -/
def nil (x y : Slot) (t : R n) : R n :=
  if x.1 = false ∧ x.2.1 = true ∧ y.1 = true ∧ y.2.1 = false ∧ x.2.2 = y.2.2
  then t else 0

def shear (t : R n) : Transfer n := fun x y =>
  (if x = y then 1 else 0) + nil x y t

theorem shearEven (t : R n) (h : 2 ∣ t) : EvenDrop (shear t) := by
  intro x y hx hy
  have ne : x ≠ y := fun eq => by subst y; simp [hx] at hy
  simp only [shear, if_neg ne, zero_add, nil]
  split
  · exact h
  · exact dvd_zero _

theorem nilSquare (x z y : Slot) (a b : R n) :
    nil x z a * nil z y b = 0 := by
  by_cases h : z.1 = true
  · simp [nil,h]
  · simp [nil,h]

theorem shearCancel (x y : Slot) (t : R n) :
    ∑ z, shear (-t) x z * shear t z y = if x = y then 1 else 0 := by
  simp only [shear, add_mul, mul_add, nilSquare, add_zero, sum_add_distrib,
    ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero, Fintype.sum_ite_eq,
    Fintype.sum_ite_eq']
  simp [nil,add_assoc]
  split <;> simp

theorem entryCancel (x y : Word m) (t : R n) :
    ∑ z, entry (shear (-t)) x z * entry (shear t) z y = if x = y then 1 else 0 := by
  simp only [entry, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i z => shear (-t) (x i) z * shear t z (y i))]
  simp_rw [shearCancel]
  split
  · subst y; simp
  · rename_i h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (if_neg hi)

theorem actCancel (v : Space n m) (t : R n) :
    act (shear (-t)) (act (shear t) v) = v := by
  funext x
  simp only [act, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul, entryCancel]
  simp

theorem movedCard (t : R n) (m k : ℕ) :
    (moved (shear t) m k).card = (columns n m k).card := by
  exact card_image_of_injective _ (Function.LeftInverse.injective
    (f := act (m := m) (shear t)) (g := act (shear (-t))) (fun v => actCancel v t))

/-- The actual symmetric rank loss is the sum of the two logarithmic
indices of the intersection, divided by the full ambient log cardinality. -/
noncomputable def gap (n m : ℕ) (C D : Finset (Space n m)) : ℝ :=
  (Real.log C.card + Real.log D.card - 2*Real.log (D ∩ C).card) /
    (n * ((8^m : ℕ) : ℝ) * Real.log 2)

theorem zero_mem (n m k : ℕ) (t : R n) :
    0 ∈ moved (shear t) m k ∩ columns n m k := by
  have hc : (0 : Space n m) ∈ columns n m k := by simp [columns]
  exact mem_inter.mpr ⟨mem_image.mpr ⟨0,hc,by ext; simp [act]⟩,hc⟩

theorem gapBound (k : ℕ) (t : R n) (h : 2 ∣ t) (hn : 0 < n) :
    let m := 2*n^4
    0 ≤ gap n m (columns n m k) (moved (shear t) m k) ∧
    gap n m (columns n m k) (moved (shear t) m k) ≤ 1/(n:ℝ) := by
  let m := 2*n^4
  let C := columns n m k
  let D := moved (shear t) m k
  have hi : 0 < (D ∩ C).card := card_pos.mpr ⟨0,zero_mem n m k t⟩
  have hle : (D ∩ C).card ≤ D.card := card_le_card inter_subset_left
  have hd := hi.trans_le hle
  have he : C.card = D.card := (movedCard t m k).symm
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have H : (D.card : ℝ)^2 ≤ (2:ℝ)^(8^m) * ((D ∩ C).card:ℝ)^2 :=
    by exact_mod_cast intersectionBound _ (shearEven t h) k
  have hl := Real.log_le_log (by positivity) H
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_pow, Nat.cast_ofNat] at hl
  change 0 ≤ gap n m C D ∧ gap n m C D ≤ _
  unfold gap
  rw [he]
  constructor
  · exact div_nonneg (by
      have hl' := Real.log_le_log (show 0 < ((D ∩ C).card:ℝ) by positivity)
        (show ((D ∩ C).card:ℝ) ≤ D.card by exact_mod_cast hle)
      linarith) (by positivity)
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rw [one_mul, mul_assoc, mul_comm _ (n:ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem gapTendsToZero (k : ℕ → ℕ) (t : ∀ n, R n) (h : ∀ n, 2 ∣ t n) :
    Tendsto (fun n => gap n (2*n^4) (columns n (2*n^4) (k n))
      (moved (shear (t n)) (2*n^4) (k n))) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    tendsto_one_div_atTop_nhds_zero_nat ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn using (gapBound (k n) _ (h n) hn).1
  · filter_upwards [eventually_gt_atTop 0] with n hn using (gapBound (k n) _ (h n) hn).2

/-- No hypotheses on the threshold sequence or on a one-slot matrix.
In the basis v=(-1,-1,1), f=(0,1,-1), r=(0,0,1), TG sends v to v+2f. -/
theorem seventhGap (k : ℕ → ℕ) :
    Tendsto (fun n => gap n (2*n^4) (columns n (2*n^4) (k n))
      (moved (shear (2 : R n)) (2*n^4) (k n))) atTop (𝓝 0) :=
  gapTendsToZero k _ (fun _ => dvd_refl _)

/-! The following formulation connects directly to the small-image quotient. -/

section Corrections

variable {Ω : Type}

theorem lowBound (A : Transfer n) (h : EvenDrop A) (k : ℕ)
    (f : Ω → Space n (2*n^4)) (hf : ∀ w, f w ∈ moved A (2*n^4) k) :
    (Nat.card (Set.range (low k ∘ f)))^2 ≤ 2^(8^(2*n^4)) := by
  let U := (moved A (2*n^4) k).image (low k)
  let j : Set.range (low k ∘ f) → ↥U := fun y => ⟨y.val,by
    obtain ⟨w, hw⟩ := y.property
    rw [← hw]
    exact mem_image_of_mem _ (hf w)⟩
  have hj : Function.Injective j := fun _ _ hh => Subtype.ext (congrArg (fun z : ↥U => z.val) hh)
  have bound : Nat.card (Set.range (low k ∘ f)) ≤ U.card := by
    simpa using Nat.card_le_card_of_injective j hj
  apply (Nat.pow_le_pow_left bound 2).trans
  unfold U moved
  rw [image_image]
  exact quotientCard A h k _ (fun _ hv => (mem_columns _).mp hv)

theorem correctForward (A : Transfer n) (h : EvenDrop A) (k : ℕ)
    (f : Ω → Space n (2*n^4)) (hf : ∀ w, f w ∈ moved A (2*n^4) k) :
    ∃ g : Ω → Space n (2*n^4), (∀ w, g w ∈ columns n (2*n^4) k) ∧
      (Nat.card (Set.range (f-g)))^2 ≤ 2^(8^(2*n^4)) := by
  refine ⟨f - low k ∘ f, fun w => ?_, ?_⟩
  · apply (mem_columns _).mpr
    intro x hx
    simp [low,hx]
  · rw [sub_sub_cancel]
    exact lowBound A h k f hf

theorem correctBackward (t : R n) (h : 2 ∣ t) (k : ℕ)
    (f : Ω → Space n (2*n^4)) (hf : ∀ w, f w ∈ columns n (2*n^4) k) :
    ∃ g : Ω → Space n (2*n^4), (∀ w, g w ∈ moved (shear t) (2*n^4) k) ∧
      (Nat.card (Set.range (f-g)))^2 ≤ 2^(8^(2*n^4)) := by
  let f' := act (shear (-t)) ∘ f
  obtain ⟨g,hg,hcost⟩ := correctForward (shear (-t)) (shearEven _ (dvd_neg.mpr h))
    k f' (fun w => mem_image_of_mem _ (hf w))
  let g' := act (shear t) ∘ g
  refine ⟨g',fun w => mem_image_of_mem _ (hg w),?_⟩
  have cancel (w : Ω) : act (shear (-t)) ((f - g') w) = (f' - g) w := by
    have sub (x y : Space n (2*n^4)) : act (shear (-t)) (x-y) =
        act (shear (-t)) x - act (shear (-t)) y := by
      ext; simp [act,mul_sub,sum_sub_distrib]
    simp only [Pi.sub_apply, sub, f',g',Function.comp_apply,actCancel]
  let j : Set.range (f - g') → Set.range (f' - g) := fun y =>
    ⟨act (shear (-t)) y.val, by
      obtain ⟨w, hw⟩ := y.property
      exact ⟨w, hw ▸ (cancel w).symm⟩⟩
  have hj : Function.Injective j := by
    intro x y heq
    have e := congrArg (fun z => act (shear (- -t)) z.val) heq
    simp only [j,actCancel] at e
    exact Subtype.ext e
  exact (Nat.pow_le_pow_left (Nat.card_le_card_of_injective j hj) 2).trans hcost

theorem ambient (n m : ℕ) : Nat.card (Space n m) = 2^(n*8^m) := by
  rw [Nat.card_eq_fintype_card]
  simp only [Space,Word,Slot,R,Fintype.card_fun, ZMod.card, Fintype.card_prod,
    Fintype.card_bool,Fintype.card_fin,pow_mul]

/-- From the size of one correction, obtain a bound for all fixed powers
relative to the exact ambient module. -/
theorem smallError {x j n : ℕ} (hj : j ≤ n) (hx : x^2 ≤ 2^(8^(2*n^4))) :
    x^j ≤ Nat.card (Space n (2*n^4)) := by
  rw [ambient, Nat.mul_comm n (8^_), pow_mul]
  exact (Nat.pow_le_pow_left (show x ≤ 2^(8^(2*n^4)) by nlinarith) j).trans (Nat.pow_le_pow_right (by positivity) hj)

end Corrections

abbrev Stage (n : ℕ) := Space n (2*n^4)

/-- Lift functions with values in one cut to functions with values in the
other, at a cost negligible in every fixed power of the range count. -/
def CanTransfer (F : Filter ℕ) (C D : ∀ n, Finset (Stage n)) : Prop :=
  ∀ (Ω : ℕ → Type) (f : ∀ n, Ω n → Stage n), (∀ n w, f n w ∈ C n) →
    ∃ g : ∀ n, Ω n → Stage n, (∀ n w, g n w ∈ D n) ∧
      ∀ j : ℕ, ∀ᶠ n in F, (Nat.card (Set.range (f n - g n)))^j ≤ Nat.card (Stage n)

theorem seventhTransfer (F : Filter ℕ) (hF : F ≤ atTop) (k : ℕ → ℕ) :
    let C := fun n => columns n (2*n^4) (k n)
    let D := fun n => moved (shear (2 : R n)) (2*n^4) (k n)
    CanTransfer F C D ∧ CanTransfer F D C := by
  dsimp only
  constructor
  · intro Ω f hf
    choose g hg he using (fun n => correctBackward (2 : R n) (dvd_refl _) (k n) (f n) (hf n))
    refine ⟨g,hg,fun j => ?_⟩
    filter_upwards [hF (eventually_ge_atTop j)] with n hn
    exact smallError hn (he n)
  · intro Ω f hf
    choose g hg he using (fun n => correctForward _ (shearEven (2 : R n) (dvd_refl _))
      (k n) (f n) (hf n))
    refine ⟨g,hg,fun j => ?_⟩
    filter_upwards [hF (eventually_ge_atTop j)] with n hn
    exact smallError hn (he n)

/-- Equality of both cuts in any quotient identifying differences of
negligible image. The map need not be surjective. -/
theorem seventhEqual (F : Filter ℕ) (hF : F ≤ atTop) (k : ℕ → ℕ)
    {Z : Type} (Ω : ℕ → Type) (q : (∀ n, Ω n → Stage n) → Z)
    (hq : ∀ f g : ∀ n, Ω n → Stage n, (∀ j : ℕ, ∀ᶠ n in F,
      (Nat.card (Set.range (f n - g n)))^j ≤ Nat.card (Stage n)) → q f = q g) :
    q '' {f | ∀ n w, f n w ∈ columns n (2*n^4) (k n)} =
    q '' {f | ∀ n w, f n w ∈ moved (shear (2 : R n)) (2*n^4) (k n)} := by
  have h := seventhTransfer F hF k
  ext z
  constructor
  · rintro ⟨f,hf,rfl⟩
    obtain ⟨g,hg,he⟩ := h.1 Ω f hf
    exact ⟨g,hg,(hq f g he).symm⟩
  · rintro ⟨f,hf,rfl⟩
    obtain ⟨g,hg,he⟩ := h.2 Ω f hf
    exact ⟨g,hg,(hq f g he).symm⟩


/-- Additive subgroups, with membership definitionally the finite cut tests. -/
def columnsSubgroup (n m k : ℕ) : AddSubgroup (Space n m) where
  carrier := {v | v ∈ columns n m k}
  zero_mem' := by change 0 ∈ columns n m k; simp [columns]
  add_mem' := by
    intro v w hv hw
    apply (mem_columns _).mpr
    intro x hx
    simp [((mem_columns v).mp hv) x hx, ((mem_columns w).mp hw) x hx]
  neg_mem' := by
    intro v hv
    apply (mem_columns _).mpr
    intro x hx
    simp [((mem_columns v).mp hv) x hx]

def movedSubgroup (n m k : ℕ) : AddSubgroup (Space n m) where
  carrier := {v | v ∈ moved (shear (2 : R n)) m k}
  zero_mem' := (mem_inter.mp (zero_mem n m k 2)).1
  add_mem' := by
    intro v w hv hw
    have hw' := moved_sub ((mem_inter.mp (zero_mem n m k 2)).1) (v := 0) (w := w) hw
    rw [zero_sub] at hw'
    have hv' := moved_sub (v := v) hv hw'
    rw [sub_neg_eq_add] at hv'
    exact hv'
  neg_mem' := by
    intro v hv
    have hv' := moved_sub ((mem_inter.mp (zero_mem n m k 2)).1) (v := 0) (w := v) hv
    rw [zero_sub] at hv'
    exact hv'


/-! Arbitrary weighted flags. After normalizing the largest absolute
coefficient there is a relabelling for which the first bit contributes one unit
and the entire slot has width at most three. -/
section Weighted

def Normalized (w : Slot → ℝ) : Prop :=
  (∃ e : Slot ≃ Slot, ∀ b, w (e (true,b)) = w (e (false,b)) + 1) ∧ ∀ x y, w y ≤ w x + 3

noncomputable def score (w : Slot → ℝ) (x : Word m) := ∑ i, w (x i)

theorem score_split (w : Slot → ℝ) (hw : ∀ b, w (true,b) = w (false,b) + 1) (x : Word m) :
    score w x = (∑ i, w (false,(x i).2)) + (occ x).card := by
  have h (i : Fin m) : w (x i) = w (false,(x i).2) + (if (x i).1 then 1 else 0) := by
    cases e : x i with
    | mk b z => cases b <;> simp [hw]
  simp only [score, h, sum_add_distrib, occ, sum_boole]

noncomputable def band (w : Slot → ℝ) (t : ℝ) (d m : ℕ) :=
  univ.filter fun x : Word m => score w x < t ∧ t ≤ score w x + d

theorem slice (n k d : ℕ) :
    ∑ s : Finset (Fin (2*n^4)),
      (if s.card < k ∧ k ≤ s.card + d then 1 else 0 : ℕ) ≤ d * (n^4).centralBinom := by
  let m := 2*n^4
  calc
    _ ≤ ∑ s : Finset (Fin m), ∑ j ∈ range d, (if s.card = k-(j+1) then 1 else 0 : ℕ) := by
      apply sum_le_sum
      intro s _
      split
      · rename_i h
        let j := k-s.card-1
        have hj : j ∈ range d := mem_range.mpr (by dsimp [j]; omega)
        have he : s.card = k-(j+1) := by dsimp [j]; omega
        apply le_trans _ (single_le_sum (f := fun i => if s.card = k-(i+1) then 1 else 0)
          (fun _ _ => Nat.zero_le _) hj)
        simp [he]
      · exact Nat.zero_le _
    _ ≤ ∑ _j ∈ range d, (n^4).centralBinom := by
      rw [sum_comm]
      apply sum_le_sum
      intro j _
      have h : univ.filter (fun s : Finset (Fin m) => s.card = k-(j+1)) =
          (univ : Finset (Fin m)).powersetCard (k-(j+1)) := by ext; simp
      rw [← sum_filter, h,sum_const,card_powersetCard]
      simpa using Nat.choose_le_centralBinom (k-(j+1)) (n^4)
    _ = _ := by simp

theorem measureBandPositive (w : Slot → ℝ) (hw : ∀ b, w (true,b) = w (false,b) + 1) (t : ℝ) (n d : ℕ) :
    (band w t d (2*n^4)).card ≤ d * (n^4).centralBinom * 4^(2*n^4) := by
  let m := 2*n^4
  let k := fun b : Fin m → Bool × Bool => ⌈t - ∑ i, w (false,b i)⌉₊
  let g := fun z : Finset (Fin m) × (Fin m → Bool × Bool) =>
    (if z.1.card < k z.2 ∧ k z.2 ≤ z.1.card + d then 1 else 0 : ℕ)
  have eq : (band w t d m).card = ∑ x : Word m, g (splitWord m x) := by
    simp only [band,card_filter]
    apply sum_congr rfl
    intro x _
    dsimp [g,k,splitWord]
    refine if_congr ?_ rfl rfl
    rw [score_split w hw, Nat.lt_ceil,Nat.ceil_le, Nat.cast_add]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  rw [eq,Equiv.sum_comp (splitWord m),Fintype.sum_prod_type,sum_comm]
  apply le_trans (b := ∑ _b : Fin m → Bool × Bool, d * (n^4).centralBinom)
  · exact sum_le_sum fun b _ => slice n (k b) d
  · simp [mul_comm,show (2:ℕ)*2 = 4 by decide,m]


theorem measureBand (w : Slot → ℝ) (hw : Normalized w) (t : ℝ) (n d : ℕ) :
    (band w t d (2*n^4)).card ≤ d * (n^4).centralBinom * 4^(2*n^4) := by
  obtain ⟨e,he⟩ := hw.1
  apply le_trans _ (measureBandPositive (w ∘ e) he t n d)
  apply card_le_card_of_injOn (fun x => e.symm ∘ x)
  · intro x hx
    have eq : score (w ∘ e) (e.symm ∘ x) = score w x := by simp [score]
    simp only [Finset.mem_coe,band,mem_filter,mem_univ,true_and,eq] at hx ⊢
    exact hx
  · intro x _ y _ h
    exact funext fun i => e.symm.injective (congrFun h i)
/-- Applicable both to changes congruent to the identity and to adapted
basis changes that are block upper triangular modulo two. -/
def Compatible (w : Slot → ℝ) (A : Transfer n) :=
  ∀ x y, w x < w y → 2 ∣ A x y

theorem noFarDrop (w : Slot → ℝ) (hw : Normalized w)
    (A : Transfer n) (ha : Compatible w A) (x y : Word m)
    (he : entry A x y ≠ 0) : score w y ≤ score w x + ↑(3*(n-1) : ℕ) := by
  let D := univ.filter fun i => w (x i) < w (y i)
  have hd : D.card < n := by
    by_contra! hz
    have z : (∏ _i ∈ D, (2 : R n)) ∣ ∏ i ∈ D, A (x i) (y i) :=
      prod_dvd_prod_of_dvd _ _ fun i hi => ha _ _ (mem_filter.mp hi).2
    rw [prod_const] at z
    have z' : (2 : R n)^n ∣ entry A x y :=
      ((pow_dvd_pow _ hz).trans z).trans ⟨∏ i ∈ univ \ D, A (x i) (y i),
        by rw [mul_comm, prod_sdiff (subset_univ _)]; rfl⟩
    have zero : (2 : R n)^n = 0 := by
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self (2^n)
    rw [zero,zero_dvd_iff] at z'
    exact he z'
  calc
    _ ≤ ∑ i, (w (x i) + 3 * (if w (x i) < w (y i) then 1 else 0 : ℝ)) := by
      apply sum_le_sum
      intro i _
      split
      · simpa using hw.2 (x i) (y i)
      · rename_i h
        simpa using le_of_not_gt h
    _ = score w x + 3 * (D.card : ℝ) := by
      simp only [sum_add_distrib,← mul_sum,sum_boole,score,D]
    _ ≤ _ := by
      rw [Nat.cast_mul,Nat.cast_ofNat]
      exact add_le_add_right (mul_le_mul_of_nonneg_left
        (by exact_mod_cast (show D.card ≤ n-1 by omega)) (by norm_num)) _

noncomputable def weighted (w : Slot → ℝ) (t : ℝ) (n m : ℕ) : AddSubgroup (Space n m) where
  carrier := {v | ∀ x, score w x < t → v x = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {v u} hv hu x h => by simp [hv x h, hu x h]
  neg_mem' := fun {v} hv x h => by simp [hv x h]

theorem bandCost (w : Slot → ℝ) (hw : Normalized w) (t : ℝ) (n : ℕ)
    {j : ℕ} (hj : 3*j ≤ n) :
    j * (band w t (3*(n-1)) (2*n^4)).card ≤ 8^(2*n^4) := by
  calc
    _ ≤ j * (3*(n-1) * (n^4).centralBinom * 4^(2*n^4)) :=
      Nat.mul_le_mul_left _ (measureBand w hw t n _)
    _ = 3*j * ((n-1) * (n^4).centralBinom) * 4^(2*n^4) := by ring
    _ ≤ 2^(2*n^4) * 4^(2*n^4) := Nat.mul_le_mul_right _
      ((Nat.mul_le_mul_right _ hj).trans (scaledBin n (n^4)))
    _ = _ := by rw [← mul_pow]; rfl


def inversePair (A B : Transfer n) : Prop :=
  ∀ x y, ∑ z, A x z * B z y = if x = y then 1 else 0

theorem inverseOnPowers (A B : Transfer n) (h : inversePair A B) (v : Space n m) :
    act A (act B v) = v := by
  have he (x y : Word m) :
      ∑ z, entry A x z * entry B z y = if x = y then 1 else 0 := by
    simp only [entry, ← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i z => A (x i) z * B z (y i))]
    unfold inversePair at h
    simp_rw [h]
    split
    · subst y; simp
    · rename_i h'
      obtain ⟨i,hi⟩ := Function.ne_iff.mp h'
      exact prod_eq_zero (mem_univ i) (if_neg hi)
  funext x
  simp only [act,mul_sum,← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul,he]
  simp

def actHom (A : Transfer n) (m : ℕ) : Space n m →+ Space n m where
  toFun := act A
  map_zero' := by ext; simp [act]
  map_add' := by intro _ _; ext; simp [act,mul_add,sum_add_distrib]

noncomputable def adapted (w : Slot → ℝ) (t : ℝ) (A : Transfer n) (m : ℕ) :=
  (weighted w t n m).map (actHom A m)

theorem weightedForward (w : Slot → ℝ) (hw : Normalized w) (t : ℝ)
    (A : Transfer n) (ha : Compatible w A) {Ω : Type} (f : Ω → Stage n)
    (hf : ∀ u, f u ∈ adapted w t A (2*n^4)) :
    ∃ g : Ω → Stage n, (∀ u, g u ∈ weighted w t n (2*n^4)) ∧
    ∀ j : ℕ, 3*j ≤ n → (Nat.card (Set.range (f-g)))^j ≤ Nat.card (Stage n) := by
  let m := 2*n^4
  let d := 3*(n-1)
  let B := band w t d m
  let g : Ω → Stage n := fun u x => if score w x < t then 0 else f u x
  refine ⟨g, fun u x h => if_pos h, fun j hj => ?_⟩
  have vanishes (u : Ω) (x : Word m) (hx : x ∉ B) : (f - g) u x = 0 := by
    by_cases hl : score w x < t
    · simp only [g,Pi.sub_apply,hl,if_true,sub_zero]
      obtain ⟨v,hv,he⟩ := hf u
      rw [← he]
      change (∑ y, entry A x y * v y) = 0
      apply sum_eq_zero
      intro y _
      by_cases hz : entry A x y = 0
      · simp [hz]
      have hy := noFarDrop w hw A ha x y hz
      have lt : score w x + ↑d < t := lt_of_not_ge
        (fun hm => hx (mem_filter.mpr ⟨mem_univ _,hl,hm⟩))
      rw [hv _ (hy.trans_lt lt),mul_zero]
    · simp [g,hl]
  let restrict : Set.range (f-g) → (↥B → R n) := fun y x => y.val x.val
  have inj : Function.Injective restrict := by
    rintro ⟨_,⟨u,rfl⟩⟩ ⟨_,⟨v,rfl⟩⟩ heq
    apply Subtype.ext
    funext x
    by_cases hx : x ∈ B
    · exact congrFun heq ⟨x,hx⟩
    · exact (vanishes _ _ hx).trans (vanishes _ _ hx).symm
  apply (Nat.pow_le_pow_left (Nat.card_le_card_of_injective _ inj) j).trans
  unfold Stage R
  rw [ambient,Nat.card_fun,Nat.card_zmod,← pow_mul,← pow_mul]
  simp only [Nat.card_eq_fintype_card,Fintype.card_coe]
  rw [mul_comm B.card]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left n (bandCost w hw t n hj))


theorem weightedBackward (w : Slot → ℝ) (hw : Normalized w) (t : ℝ)
    (A B : Transfer n) (hb : Compatible w B) (hab : inversePair A B)
    {Ω : Type} (f : Ω → Stage n) (hf : ∀ u, f u ∈ weighted w t n (2*n^4)) :
    ∃ g : Ω → Stage n, (∀ u, g u ∈ adapted w t A (2*n^4)) ∧
    ∀ j : ℕ, 3*j ≤ n → (Nat.card (Set.range (f-g)))^j ≤ Nat.card (Stage n) := by
  let m := 2*n^4
  let f' := act B ∘ f
  obtain ⟨g,hg,he⟩ := weightedForward w hw t B hb f'
    (fun u => ⟨f u,hf u,rfl⟩)
  refine ⟨act A ∘ g,fun u => ⟨g u,hg u,rfl⟩, fun j hj => ?_⟩
  have e (u : Ω) : act A ((f'-g) u) = (f - act A ∘ g) u := by
    change actHom A m (f' u - g u) = _
    rw [map_sub]
    change act A (act B (f u)) - act A (g u) = _
    rw [inverseOnPowers A B hab]
    rfl
  let p : Set.range (f'-g) → Set.range (f - act A ∘ g) := fun x =>
    ⟨act A x.val, by
      obtain ⟨u,hu⟩ := x.property
      rw [← hu, e]
      exact ⟨u,rfl⟩⟩
  have hp : Function.Surjective p := by
    rintro ⟨_,⟨u,rfl⟩⟩
    exact ⟨⟨(f'-g) u,⟨u,rfl⟩⟩,Subtype.ext (e u)⟩
  exact (Nat.pow_le_pow_left (Nat.card_le_card_of_surjective _ hp) j).trans (he j hj)

/-- The weighted lift estimate in quotient form. The weights, cut and
one-slot changes may vary at each stage. All that matters is that a drop
in score has even coefficient in each direction. -/
theorem weightedEqual (F : Filter ℕ) (hF : F ≤ atTop)
    (w : ℕ → Slot → ℝ) (hw : ∀ n, Normalized (w n)) (t : ℕ → ℝ)
    (A B : ∀ n, Transfer n) (ha : ∀ n, Compatible (w n) (A n))
    (hb : ∀ n, Compatible (w n) (B n)) (hab : ∀ n, inversePair (A n) (B n))
    {Z : Type} (Ω : ℕ → Type) (q : (∀ n, Ω n → Stage n) → Z)
    (hq : ∀ f g : ∀ n, Ω n → Stage n, (∀ j : ℕ, ∀ᶠ n in F,
      (Nat.card (Set.range (f n - g n)))^j ≤ Nat.card (Stage n)) → q f = q g) :
    q '' {f | ∀ n u, f n u ∈ weighted (w n) (t n) n (2*n^4)} =
    q '' {f | ∀ n u, f n u ∈ adapted (w n) (t n) (A n) (2*n^4)} := by
  ext z
  constructor
  · rintro ⟨f,hf,rfl⟩
    choose g hg he using (fun n => weightedBackward _ (hw n) (t n) _ _ (hb n)
      (hab n) (f n) (hf n))
    refine ⟨g,hg,(hq f g (fun j => ?_)).symm⟩
    filter_upwards [hF (eventually_ge_atTop (3*j))] with n hn using he n j hn
  · rintro ⟨f,hf,rfl⟩
    choose g hg he using (fun n => weightedForward _ (hw n) (t n) _ (ha n) (f n) (hf n))
    refine ⟨g,hg,(hq f g (fun j => ?_)).symm⟩
    filter_upwards [hF (eventually_ge_atTop (3*j))] with n hn using he n j hn

end Weighted

/-! Direct sums indexed by any finite set. For the regular representation
the index set is the group of 168 invertible binary frames. -/
section RegularAction

abbrev Regular (H : Type) (n : ℕ) := (H × Word (2*n^4)) → R n

def blocks {H : Type} (C : H → AddSubgroup (Stage n)) : AddSubgroup (Regular H n) where
  carrier := {f | ∀ h, (fun x => f (h,x)) ∈ C h}
  zero_mem' := fun h => (C h).zero_mem
  add_mem' := fun {_ _} hf hg h => (C h).add_mem (hf h) (hg h)
  neg_mem' := fun {_} hf h => (C h).neg_mem (hf h)

noncomputable def regularWeighted (H : Type) (w : H → Slot → ℝ) (t : H → ℝ) (n : ℕ) :=
  blocks fun h => weighted (w h) (t h) n (2*n^4)

noncomputable def regularAdapted (H : Type) (w : H → Slot → ℝ) (t : H → ℝ) (n : ℕ)
    (A : H → Transfer n) := blocks fun h => adapted (w h) (t h) (A h) (2*n^4)

def left {H : Type} [Group H] (g : H) (n : ℕ) : Regular H n ≃+ Regular H n where
  toFun f hx := f (g⁻¹ * hx.1,hx.2)
  invFun f hx := f (g * hx.1,hx.2)
  left_inv f := by ext; simp
  right_inv f := by ext; simp
  map_add' f f' := rfl

theorem left_mul {H : Type} [Group H] (g h : H) (f : Regular H n) :
    left (g*h) n f = left g n (left h n f) := by
  funext x
  change f ((g*h)⁻¹ * x.1,x.2) = f (h⁻¹ * (g⁻¹ * x.1),x.2)
  rw [mul_inv_rev,mul_assoc]

theorem left_blocks {H : Type} [Group H] (g : H) (C : H → AddSubgroup (Stage n))
    (f : Regular H n) : left g n f ∈ blocks (fun h => C (g⁻¹ * h)) ↔ f ∈ blocks C := by
  constructor
  · intro hf h
    have h' := hf (g*h)
    change (fun x => f (g⁻¹ * (g*h),x)) ∈ C (g⁻¹ * (g*h)) at h'
    simpa using h'
  · intro hf h
    exact hf (g⁻¹ * h)

theorem jointTransfer {H Ω : Type} [Fintype H] {C D : H → AddSubgroup (Stage n)}
    (tr : ∀ h (f : Ω → Stage n), (∀ u, f u ∈ C h) →
      ∃ g : Ω → Stage n, (∀ u, g u ∈ D h) ∧
      ∀ j : ℕ, 3*j ≤ n → Nat.card (Set.range (f-g)) ^ j ≤ Nat.card (Stage n))
    (f : Ω → Regular H n) (hf : ∀ u, f u ∈ blocks C) :
    ∃ g : Ω → Regular H n, (∀ u, g u ∈ blocks D) ∧
    ∀ j : ℕ, 3*j ≤ n → Nat.card (Set.range (f-g)) ^ j ≤ Nat.card (Regular H n) := by
  let p : H → Ω → Stage n := fun h u x => f u (h,x)
  choose q hq he using fun h => tr h (p h) (fun u => hf u h)
  let g : Ω → Regular H n := fun u hx => q hx.1 u hx.2
  refine ⟨g,fun u h => hq h u,fun j hj => ?_⟩
  let r : Set.range (f-g) → (∀ h, Set.range (p h - q h)) := fun y h =>
    ⟨fun x => y.val (h,x), by
      obtain ⟨u,hu⟩ := y.property
      rw [← hu]
      exact ⟨u,rfl⟩⟩
  have inj : Function.Injective r := by
    intro a b heq
    apply Subtype.ext
    funext hx
    exact congrFun (congrArg Subtype.val (congrFun heq hx.1)) hx.2
  apply (Nat.pow_le_pow_left (Nat.card_le_card_of_injective r inj) j).trans
  rw [Nat.card_pi,← Finset.prod_pow]
  apply le_trans (b := ∏ _h : H, Nat.card (Stage n))
  · exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun h _ => he h j hj)
  · rw [prod_const,card_univ]
    unfold Stage Regular Space
    rw [Nat.card_fun (α := H × Word (2*n^4)),Nat.card_fun (α := Word (2*n^4)),
      Nat.card_prod H, Nat.card_eq_fintype_card (α := H),
      Nat.mul_comm (Fintype.card H),pow_mul]


/-- Simultaneous equality of lifts in the regular direct sum, where each
summand can have a different threshold, score and adapted change of frame.
The same quotient map is used before and after all changes. -/
theorem regularEqual (H : Type) [Fintype H] (F : Filter ℕ) (hF : F ≤ atTop)
    (w : ℕ → H → Slot → ℝ) (hw : ∀ n h, Normalized (w n h)) (t : ℕ → H → ℝ)
    (A B : ∀ n, H → Transfer n) (ha : ∀ n h, Compatible (w n h) (A n h))
    (hb : ∀ n h, Compatible (w n h) (B n h))
    (hab : ∀ n h, inversePair (A n h) (B n h))
    {Z : Type} (Ω : ℕ → Type) (q : (∀ n, Ω n → Regular H n) → Z)
    (hq : ∀ f g : ∀ n, Ω n → Regular H n, (∀ j : ℕ, ∀ᶠ n in F,
      (Nat.card (Set.range (f n - g n)))^j ≤ Nat.card (Regular H n)) → q f = q g) :
    q '' {f | ∀ n u, f n u ∈ regularWeighted H (w n) (t n) n} =
    q '' {f | ∀ n u, f n u ∈ regularAdapted H (w n) (t n) n (A n)} := by
  ext z
  constructor
  · rintro ⟨f,hf,rfl⟩
    choose g hg he using (fun n => jointTransfer (fun h =>
      weightedBackward _ (hw n h) (t n h) _ _ (hb n h) (hab n h)) (f n) (hf n))
    refine ⟨g,hg,(hq f g (fun j => ?_)).symm⟩
    filter_upwards [hF (eventually_ge_atTop (3*j))] with n hn using he n j hn
  · rintro ⟨f,hf,rfl⟩
    choose g hg he using (fun n => jointTransfer (fun h =>
      weightedForward _ (hw n h) (t n h) _ (ha n h)) (f n) (hf n))
    refine ⟨g,hg,(hq f g (fun j => ?_)).symm⟩
    filter_upwards [hF (eventually_ge_atTop (3*j))] with n hn using he n j hn

end RegularAction
end Graviterra.Exterior

#print axioms Graviterra.Exterior.seventhGap
#print axioms Graviterra.Exterior.seventhEqual
#print axioms Graviterra.Exterior.weightedEqual
#print axioms Graviterra.Exterior.left_mul
#print axioms Graviterra.Exterior.left_blocks
#print axioms Graviterra.Exterior.regularEqual

namespace Graviterra.SevenModel
open Filter SmallImage Exterior
abbrev Index (n : ℕ) := Word (2*n^4)

set_option maxHeartbeats 800000 in
/-- Both paths give one and the same rational subspace, for every threshold sequence. -/
theorem seventhHat (F : Filter ℕ) (hF : F ≤ atTop) (k : ℕ → ℕ)
    (O : ℕ → Type) [∀ n, Finite (O n)] :
    letI := moduleRat Index O hF
    hat (size_pos Index) (kernels Index hF) O (fun n => columnsSubgroup n (2*n^4) (k n)) =
    hat (size_pos Index) (kernels Index hF) O (fun n => movedSubgroup n (2*n^4) (k n)) := by
  letI := moduleRat Index O hF
  let q := project (size_pos Index) F O (SmallImage.Stage Index)
  apply SetLike.coe_injective
  apply seventhEqual F hF k O q
  intro f g h
  rw [← sub_eq_zero, ← map_sub]
  exact (QuotientAddGroup.eq_zero_iff _).mpr h

abbrev Copies (H : Type) (n : ℕ) := H × Index n

set_option maxHeartbeats 800000 in
/-- Simultaneous weighted adaptation on any finite set of summands. -/
theorem regularHat (H : Type) [Fintype H] (F : Filter ℕ) (hF : F ≤ atTop)
    (w : ℕ → H → Slot → ℝ) (hw : ∀ n h, Normalized (w n h)) (t : ℕ → H → ℝ)
    (A B : ∀ n, H → Transfer n) (ha : ∀ n h, Compatible (w n h) (A n h))
    (hb : ∀ n h, Compatible (w n h) (B n h))
    (hab : ∀ n h, inversePair (A n h) (B n h))
    (O : ℕ → Type) [∀ n, Finite (O n)] :
    letI := moduleRat (Copies H) O hF
    hat (size_pos (Copies H)) (kernels (Copies H) hF) O
      (fun n => regularWeighted H (w n) (t n) n) =
    hat (size_pos (Copies H)) (kernels (Copies H) hF) O
      (fun n => regularAdapted H (w n) (t n) n (A n)) := by
  letI := moduleRat (Copies H) O hF
  let q := project (size_pos (Copies H)) F O (SmallImage.Stage (Copies H))
  apply SetLike.coe_injective
  apply regularEqual H F hF w hw t A B ha hb hab O q
  intro f g h
  rw [← sub_eq_zero, ← map_sub]
  exact (QuotientAddGroup.eq_zero_iff _).mpr h

#print axioms SmallImage.scale_bijective
#print axioms SmallImage.moduleRat
#print axioms SmallImage.hat
#print axioms SmallImage.meet
#print axioms SmallImage.join
#print axioms SmallImage.direct
#print axioms SmallImage.inverse
#print axioms SmallImage.inclusion
#print axioms SmallImage.light_iff
#print axioms SmallImage.rank_mono
#print axioms SmallImage.exists_rank
#print axioms SmallImage.torsion_rate
#print axioms seventhHat
#print axioms regularHat
end Graviterra.SevenModel

namespace Graviterra.SevenModel
open Filter SmallImage Exterior
noncomputable section
section General
variable {H P : Type} [Group H] [MulAction H P] [Finite H]
    (F : Filter ℕ) (O : ℕ → Type) [∀ n, Finite (O n)]

def frameCut (C : ∀ n, P → AddSubgroup (Exterior.Stage n)) (i : P) (n : ℕ) :=
  blocks fun h : H => C n (h⁻¹ • i)

def frame (C : ∀ n, P → AddSubgroup (Exterior.Stage n)) (i : P) :=
  imageGroup (size_pos (Copies H)) F O (frameCut (H := H) C i)

def shift (g : H) := descend (size_pos (Copies H))
  (fun n => (left g n).toAddMonoidHom) F O

theorem equivariant (g : H) (C : ∀ n, P → AddSubgroup (Exterior.Stage n)) (i : P) :
    (frame (H := H) F O C i).map (shift F O g) = frame (H := H) F O C (g • i) := by
  unfold frame shift
  rw [direct]
  congr 1
  funext n
  have e : frameCut (H := H) C (g • i) n =
      blocks (fun h : H => C n ((g⁻¹ * h)⁻¹ • i)) := by
    simp [frameCut,mul_smul]
  rw [e]
  ext v
  obtain ⟨u,rfl⟩ := (left g n).surjective v
  rw [left_blocks g (fun h : H => C n (h⁻¹ • i))]
  constructor
  · rintro ⟨w,hw,he⟩
    exact (left g n).injective he ▸ hw
  · exact fun hu => ⟨u,hu,rfl⟩

end General
abbrev Binary := ZMod 2 × ZMod 2 × ZMod 2
abbrev Sym := Binary ≃ₗ[ZMod 2] Binary
local instance : Finite Sym := Finite.of_injective (fun e : Sym => (e : Binary → Binary)) (fun _ _ h => LinearEquiv.ext (congrFun h))

def T : Sym where
  toFun v := (v.1,v.2.2,v.2.1)
  invFun v := (v.1,v.2.2,v.2.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def addQ (v : Binary) : Binary := (v.1,v.1 + v.2.1,v.2.2)
lemma addQ_inv : Function.LeftInverse addQ addQ := by
  rintro ⟨x,y,z⟩
  have h : x+x=0 := by rw [← two_mul, show (2 : ZMod 2) = 0 by decide,zero_mul]
  simp [addQ,← add_assoc,h]

def X : Sym where
  toFun := addQ
  invFun := addQ
  left_inv := addQ_inv
  right_inv := addQ_inv
  map_add' := by intros; simp [addQ,add_add_add_comm]
  map_smul' := by intros; simp [addQ,mul_add]

def p : Binary := (1,0,0)
theorem binary_eq : T • (X • (T • (X • p))) = X • (T • (X • p)) := by
  change T (X (T (X p))) = X (T (X p))
  simp [p,T,X,addQ]

/-- The regular summands turn relabelling into an exact operator action on
the realized subgroups. This part is independent of how the local cuts are chosen. -/
theorem TG (F : Filter ℕ) (O : ℕ → Type) [∀ n, Finite (O n)]
    (C : ∀ n, Binary → AddSubgroup (Exterior.Stage n)) :
    let P := frame (H := Sym) F O C p
    let G := ((P.map (shift F O X)).map (shift F O T)).map (shift F O X)
    G.map (shift F O T) = G := by
  dsimp only
  rw [equivariant,equivariant,equivariant,equivariant,binary_eq]
#print axioms equivariant
#print axioms TG
end
end Graviterra.SevenModel

noncomputable section
namespace Graviterra.Exterior
open Filter Finset
variable {n m : ℕ}

def compose (A B : Transfer n) : Transfer n := fun x y => ∑ z, A x z * B z y
theorem action_compose (A B : Transfer n) (v : Space n m) :
    act A (act B v) = act (compose A B) v := by
  have he (x y : Word m) :
      ∑ z, entry A x z * entry B z y = entry (compose A B) x y := by
    simp only [entry, ← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i z => A (x i) z * B z (y i))]
    rfl
  funext x
  simp only [act,mul_sum,← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul,he]

theorem chart_formula (A B C : Transfer n) (h : inversePair A B)
    (w : Slot → ℝ) (t : ℝ) :
    (adapted w t (compose B C) m).map (actHom A m) = adapted w t C m := by
  unfold adapted
  rw [AddSubgroup.map_map]
  have eq : (actHom A m).comp (actHom (compose B C) m) = actHom C m := by
    apply AddMonoidHom.ext
    intro v
    exact (show act A (act (compose B C) v) = act C v by
      rw [← action_compose, inverseOnPowers A B h])
  rw [eq]

theorem opposite (A B C D : Transfer n) (h : inversePair B A) (g : inversePair C D) :
    inversePair (compose B C) (compose D A) := by
  intro x y
  have u (z : Slot) : ∑ i, C z i * compose D A i y = A z y := by
    simp only [compose,mul_sum,← mul_assoc]
    rw [sum_comm]
    unfold inversePair at g
    simp_rw [← sum_mul,g]
    simp
  change (∑ z, (∑ i, B x i * C i z) * compose D A z y) = _
  simp only [sum_mul,mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum,u]
  exact h x y

/-- Two individually chosen lifts are interchangeable in any fixed finite
construction as soon as both relative matrices respect the binary score. -/
theorem chart_equivalence (F : Filter ℕ) (hF : F ≤ atTop)
    (O : ℕ → Type) [∀ i, Finite (O i)]
    (w : ℕ → Slot → ℝ) (hw : ∀ i, Normalized (w i)) (t : ℕ → ℝ)
    (A B C D : ∀ i, Transfer i)
    (hab : ∀ i, inversePair (A i) (B i)) (hba : ∀ i, inversePair (B i) (A i))
    (hcd : ∀ i, inversePair (C i) (D i))
    (hbc : ∀ i, Compatible (w i) (compose (B i) (C i)))
    (hda : ∀ i, Compatible (w i) (compose (D i) (A i))) :
    let p := SmallImage.size_pos Graviterra.SevenModel.Index
    SmallImage.imageGroup p F O (fun i => adapted (w i) (t i) (A i) (2*i^4)) =
    SmallImage.imageGroup p F O (fun i => adapted (w i) (t i) (C i) (2*i^4)) := by
  intro p
  let q := SmallImage.project p F O Stage
  have e : SmallImage.imageGroup p F O (fun i => weighted (w i) (t i) i (2*i^4)) =
      SmallImage.imageGroup p F O
        (fun i => adapted (w i) (t i) (compose (B i) (C i)) (2*i^4)) := by
    apply SetLike.coe_injective
    apply weightedEqual F hF w hw t _ _ hbc hda
      (fun i => opposite _ _ _ _ (hba i) (hcd i)) O q
    intro f g h
    rw [← sub_eq_zero,← map_sub]
    exact (QuotientAddGroup.eq_zero_iff _).mpr h
  have eq := congrArg (fun U => AddSubgroup.map (SmallImage.descend p
    (fun i => actHom (A i) (2*i^4)) F O) U) e
  dsimp only at eq
  rw [SmallImage.direct,SmallImage.direct] at eq
  simp_rw [chart_formula _ _ _ (hab _)] at eq
  exact eq

#print axioms chart_equivalence
end Graviterra.Exterior
end

namespace Graviterra.Exterior
open Finset
variable {n : ℕ}
abbrev Binary := Matrix Slot Slot (ZMod 2)
abbrev Frame := Matrix (Fin 3) (Fin 3) (ZMod 2)
abbrev Mat (n : ℕ) := Matrix Slot Slot (R n)

def red (hn : 0 < n) : Mat n →+* Binary :=
  (ZMod.castHom (dvd_pow_self 2 hn.ne') (ZMod 2)).mapMatrix

def lift (n : ℕ) (a : Binary) : Mat n := Matrix.of fun i j => ((a i j).val : R n)

theorem red_lift (hn : 0 < n) (a : Binary) : red hn (lift n a) = a := by
  ext i j
  change ZMod.castHom (dvd_pow_self 2 hn.ne') (ZMod 2) (((a i j).val : R n)) = _
  rw [map_natCast,ZMod.natCast_zmod_val]

theorem red_zero (hn : 0 < n) {A : Mat n} {i j : Slot} (h : red hn A i j = 0) :
    (2 : R n) ∣ A i j := by
  have hw : ((A i j).val : ZMod 2) = 0 := by
    change ZMod.castHom (dvd_pow_self 2 hn.ne') (ZMod 2) (A i j) = 0 at h
    rw [← ZMod.natCast_zmod_val (A i j), map_natCast] at h
    exact h
  obtain ⟨b,hb⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hw
  refine ⟨b,?_⟩
  rw [← ZMod.natCast_zmod_val (A i j),hb,Nat.cast_mul,Nat.cast_ofNat]

theorem red_nil (hn : 0 < n) (D : Mat n) (hd : red hn D = 0) : D ^ n = 0 := by
  have p (k : ℕ) (i j : Slot) : (2 : R n)^k ∣ (D^k) i j := by
    induction k generalizing i j with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ D, Matrix.mul_apply]
      apply dvd_sum
      intro l _
      exact mul_dvd_mul (ih i l) (red_zero hn (by rw [hd];rfl))
  ext i j
  have zero : (2 : R n)^n = 0 := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self (2^n)
  have h := p n i j
  rw [zero,zero_dvd_iff] at h
  exact h

theorem lift_inverse (hn : 0 < n) (a b : Binary) (H : a*b = 1) (K : b*a = 1)
    (A : Mat n) (ha : red hn A = a) :
    ∃ B : Mat n, A*B = 1 ∧ red hn B = b := by
  let D := 1 - A * lift n b
  have hD : red hn D = 0 := by simp [D,ha,red_lift,H]
  let B := lift n b * ∑ i ∈ range n, D^i
  have e : A * B = 1 := by
    have e' : A * lift n b = 1 - D := (sub_sub_cancel _ _).symm
    unfold B
    rw [← mul_assoc, e', mul_neg_geom_sum, red_nil hn D hD, sub_zero]
  refine ⟨B,e,?_⟩
  have eq := congrArg (red hn) e
  rw [map_mul,ha,map_one] at eq
  exact calc
    _ = (b*a) * red hn B := by rw [K,one_mul]
    _ = _ := by rw [mul_assoc,eq,mul_one]


/-- A singleton stores its occupied index and a pair stores its missing
index. The empty and full monomials have no index. -/
def slotCode : Slot ≃ Bool × Option (Fin 3) where
  toFun
    | (false,false,false) => (false,none)
    | (true,false,false) => (false,some 0)
    | (false,true,false) => (false,some 1)
    | (false,false,true) => (false,some 2)
    | (true,true,true) => (true,none)
    | (false,true,true) => (true,some 0)
    | (true,false,true) => (true,some 1)
    | (true,true,false) => (true,some 2)
  invFun
    | (false,none) => (false,false,false)
    | (false,some 0) => (true,false,false)
    | (false,some 1) => (false,true,false)
    | (false,some 2) => (false,false,true)
    | (true,none) => (true,true,true)
    | (true,some 0) => (false,true,true)
    | (true,some 1) => (true,false,true)
    | (true,some 2) => (true,true,false)
  left_inv := by decide
  right_inv := by decide

def block (g : Frame) : Option (Fin 3) → Option (Fin 3) → ZMod 2
  | none, none => 1
  | some i, some j => g i j
  | _, _ => 0

def exterior (g h : Frame) : Binary := Matrix.of fun x y =>
  if (slotCode x).1 = (slotCode y).1 then
    block (if (slotCode x).1 then h.transpose else g) (slotCode x).2 (slotCode y).2
  else 0

theorem block_comp (g h : Frame) (x y : Option (Fin 3)) :
    ∑ z, block g x z * block h z y = block (g*h) x y := by
  rw [Fintype.sum_option]
  cases x <;> cases y <;> simp [block, Matrix.mul_apply]

theorem exterior_comp (g h c d : Frame) :
    exterior g h * exterior c d = exterior (g*c) (d*h) := by
  ext x y
  rw [Matrix.mul_apply]
  let f := fun z : Bool × Option (Fin 3) =>
    (if (slotCode x).1 = z.1 then
      block (if (slotCode x).1 then h.transpose else g) (slotCode x).2 z.2 else 0) *
    (if z.1 = (slotCode y).1 then
      block (if z.1 then d.transpose else c) z.2 (slotCode y).2 else 0)
  change ∑ z, f (slotCode z) = _
  rw [Equiv.sum_comp slotCode,Fintype.sum_prod_type,Fintype.sum_bool]
  unfold f exterior
  simp only [Matrix.of_apply]
  generalize slotCode x = a
  generalize slotCode y = b
  rcases a with ⟨_|_,i⟩ <;> rcases b with ⟨_|_,j⟩ <;>
    simp [-Fintype.sum_option,block_comp, Matrix.transpose_mul]

theorem exterior_one : exterior 1 1 = 1 := by
  ext x y
  rw [Matrix.one_apply]
  have eq : (if x=y then (1:ZMod 2) else 0) =
      if slotCode x = slotCode y then 1 else 0 := by simp
  rw [eq]
  simp only [exterior, Matrix.of_apply]
  generalize slotCode x = a
  generalize slotCode y = b
  rcases a with ⟨_|_,_|i⟩ <;> rcases b with ⟨_|_,_|j⟩ <;>
    simp [block, Matrix.one_apply,eq_comm]

theorem exterior_mul (g h : Frame) (gh : g*h = 1) : exterior g h * exterior h g = 1 := by
  rw [exterior_comp,gh,exterior_one]
def Respects (w : Slot → ℝ) (a : Binary) := ∀ i j, w i < w j → a i j = 0

theorem lift_frame (hn : 0 < n) (g h : Frame) (gh : g*h = 1) (hg : h*g = 1)
    (w : Slot → ℝ) (hw : Respects w (exterior g h)) (hw' : Respects w (exterior h g))
    (A : Mat n) (ha : red hn A = exterior g h) :
    ∃ B : Mat n, red hn B = exterior h g ∧ inversePair A B ∧
      Compatible w A ∧ Compatible w B := by
  obtain ⟨B,hb,hred⟩ := lift_inverse hn _ _ (exterior_mul _ _ gh) (exterior_mul _ _ hg) A ha
  refine ⟨B,hred,?_,fun i j hij => red_zero hn (by rw [ha]; exact hw _ _ hij),
    fun i j hij => red_zero hn (by rw [hred]; exact hw' _ _ hij)⟩
  intro x y
  rw [← Matrix.mul_apply, hb, Matrix.one_apply]

end Graviterra.Exterior
#print axioms Graviterra.Exterior.lift_frame

namespace Graviterra.Exterior
open Filter
variable {n : ℕ}

lemma inverse_available (a b : Frame) (hab : a*b = 1) (hba : b*a = 1)
    (A : ∀ n, Mat n) (hA : ∀ n (hn : 0 < n), red hn (A n) = exterior a b) (i : ℕ) :
    ∃ B : Mat i, inversePair (A i) B ∧ inversePair B (A i) ∧
      ∀ hi : 0 < i, red hi B = exterior b a := by
  by_cases hi : 0 < i
  · obtain ⟨B,hb,he⟩ := lift_inverse hi _ _ (exterior_mul _ _ hab)
      (exterior_mul _ _ hba) (A i) (hA i hi)
    have h : B * A i = 1 := by
      have inj : Function.Injective (fun z : Mat i => B*z) := by
        intro x y hxy
        simpa only [← mul_assoc,hb,one_mul] using congrArg (fun z => A i * z) hxy
      obtain ⟨z,hz⟩ := Finite.surjective_of_injective inj 1
      change B * z = 1 at hz
      have eq : A i = z := by
        calc
          _ = A i * (B*z) := by rw [hz,mul_one]
          _ = z := by rw [← mul_assoc,hb,one_mul]
      rw [eq,hz]
    refine ⟨B,?_,?_,fun _ => he⟩
    · intro x y
      rw [← Matrix.mul_apply,hb,Matrix.one_apply]
    · intro x y
      rw [← Matrix.mul_apply,h,Matrix.one_apply]
  · have : i = 0 := by omega
    subst i
    haveI : Subsingleton (R 0) := inferInstanceAs (Subsingleton (ZMod 1))
    exact ⟨0,fun _ _ => Subsingleton.elim _ _,fun _ _ => Subsingleton.elim _ _,fun h => (hi h).elim⟩

/-- Only the residues of the relative frames need to respect a cut. The
two lifted matrices may be chosen independently, at every stage. -/
theorem chart_binary (F : Filter ℕ) (hF : F ≤ atTop)
    (O : ℕ → Type) [∀ i, Finite (O i)]
    (w : Slot → ℝ) (hw : Normalized w) (t : ℕ → ℝ)
    (a b c d : Frame) (ab : a*b = 1) (ba : b*a = 1) (cd : c*d = 1) (dc : d*c = 1)
    (A C : ∀ n, Mat n)
    (hA : ∀ n (hn : 0 < n), red hn (A n) = exterior a b)
    (hC : ∀ n (hn : 0 < n), red hn (C n) = exterior c d)
    (hbc : Respects w (exterior b a * exterior c d))
    (hda : Respects w (exterior d c * exterior a b)) :
    let p := SmallImage.size_pos Graviterra.SevenModel.Index
    SmallImage.imageGroup p F O (fun n => adapted w (t n) (A n) (2*n^4)) =
    SmallImage.imageGroup p F O (fun n => adapted w (t n) (C n) (2*n^4)) := by
  choose B hab hba hB using inverse_available a b ab ba A hA
  choose D hcd _ hD using inverse_available c d cd dc C hC
  apply chart_equivalence F hF O (fun _ => w) (fun _ => hw) t
    (fun n => A n) (fun n => B n) (fun n => C n) (fun n => D n) hab hba hcd
  · intro i x y hxy
    cases i with
    | zero => exact ⟨0,Subsingleton.elim (α := ZMod 1) _ _⟩
    | succ i =>
      exact red_zero (Nat.succ_pos i) (A := B (i+1) * C (i+1)) (i := x) (j := y) (by
        rw [map_mul,hB,hC]; exact hbc _ _ hxy)
  · intro i x y hxy
    cases i with
    | zero => exact ⟨0,Subsingleton.elim (α := ZMod 1) _ _⟩
    | succ i =>
      exact red_zero (Nat.succ_pos i) (A := D (i+1) * A (i+1)) (i := x) (j := y) (by
        rw [map_mul,hD,hA]; exact hda _ _ hxy)
#print axioms chart_binary
end Graviterra.Exterior

namespace Graviterra.Exterior
open Finset
variable {n : ℕ}

/-- Entries below a strict weight boundary vanish. -/
def Preserves (w : Fin 3 → ℝ) (g : Frame) : Prop :=
  ∀ i j, w i < w j → g i j = 0

noncomputable def weight (w : Fin 3 → ℝ) (x : Slot) : ℝ :=
  (if x.1 then w 0 else 0) + (if x.2.1 then w 1 else 0) + (if x.2.2 then w 2 else 0)

theorem weight_normalized (w : Fin 3 → ℝ) (hw : w 0 = 1)
    (h₁ : |w 1| ≤ 1) (h₂ : |w 2| ≤ 1) : Normalized (weight w) := by
  constructor
  · refine ⟨Equiv.refl _, ?_⟩
    intro b
    simp [weight,hw]
    ring
  · have bound (a : ℝ) (h : |a| ≤ 1) (i j : Bool) :
        (if i then a else 0) ≤ (if j then a else 0) + 1 := by
      obtain ⟨hl,hh⟩ := abs_le.mp h
      cases i <;> cases j <;> simp <;> linarith
    intro x y
    unfold weight
    linarith [bound (w 0) (by simp [hw]) y.1 x.1, bound (w 1) h₁ y.2.1 x.2.1,
      bound (w 2) h₂ y.2.2 x.2.2]

noncomputable def byDegree (w : Fin 3 → ℝ) (a : Bool × Option (Fin 3)) : ℝ :=
  let v := match a.2 with
    | none => 0
    | some i => w i
  if a.1 then w 0 + w 1 + w 2 - v else v

theorem weight_code (w : Fin 3 → ℝ) (x : Slot) : weight w x = byDegree w (slotCode x) := by
  rcases x with ⟨_|_,_|_,_|_⟩ <;> simp [weight,byDegree,slotCode] <;> ring

theorem exterior_respects (w : Fin 3 → ℝ) (g h : Frame)
    (hg : Preserves w g) (hh : Preserves w h) : Respects (weight w) (exterior g h) := by
  intro i j hij
  rw [weight_code,weight_code] at hij
  simp only [exterior,Matrix.of_apply]
  generalize slotCode i = x at *
  generalize slotCode j = y at *
  rcases x with ⟨_|_,_|i⟩ <;> rcases y with ⟨_|_,_|j⟩ <;>
    simp [byDegree,block] at hij ⊢
  · exact hg i j hij
  · exact hh j i hij

theorem relative_compatible (hn : 0 < n) (w : Fin 3 → ℝ)
    (a b c d : Frame) (A B C D : Mat n)
    (ha : red hn A = exterior a b) (hb : red hn B = exterior b a)
    (hc : red hn C = exterior c d) (hd : red hn D = exterior d c)
    (hbc : Preserves w (b*c)) (hda : Preserves w (d*a)) :
    Compatible (weight w) (B*C : Mat n) ∧ Compatible (weight w) (D*A : Mat n) := by
  constructor
  · intro i j hij
    apply red_zero hn
    rw [map_mul,hb,hc,exterior_comp]
    exact exterior_respects w _ _ hbc hda _ _ hij
  · intro i j hij
    apply red_zero hn
    rw [map_mul,hd,ha,exterior_comp]
    exact exterior_respects w _ _ hda hbc _ _ hij

end Graviterra.Exterior

#print axioms Graviterra.Exterior.weight_normalized
#print axioms Graviterra.Exterior.relative_compatible

namespace Graviterra.Exterior
open Finset

def reverseFirst : Slot ≃ Slot where
  toFun x := (!x.1,x.2)
  invFun x := (!x.1,x.2)
  left_inv x := by simp
  right_inv x := by simp

def switchFirstSecond : Slot ≃ Slot where
  toFun x := (x.2.1,x.1,x.2.2)
  invFun x := (x.2.1,x.1,x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def switchFirstThird : Slot ≃ Slot where
  toFun x := (x.2.2,x.2.1,x.1)
  invFun x := (x.2.2,x.2.1,x.1)
  left_inv _ := rfl
  right_inv _ := rfl

theorem weight_pivot (w : Fin 3 → ℝ) (i : Fin 3) :
    ∃ e : Slot ≃ Slot, ∀ b, weight w (e (true,b)) = weight w (e (false,b)) + w i := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl|rfl|rfl
  · refine ⟨Equiv.refl _, fun b => ?_⟩
    simp [weight]
    ring
  · refine ⟨switchFirstSecond, fun b => ?_⟩
    simp [weight,switchFirstSecond]
    ring
  · refine ⟨switchFirstThird, fun b => ?_⟩
    simp [weight,switchFirstThird]

theorem normalized_signed (w : Fin 3 → ℝ) (hw : ∀ i, |w i| ≤ 1) (he : ∃ i, |w i| = 1) :
    (∃ e : Slot ≃ Slot, ∀ b, weight w (e (true,b)) = weight w (e (false,b)) + 1) ∧
      ∀ x y, weight w y ≤ weight w x + 3 := by
  constructor
  · obtain ⟨i,hi⟩ := he
    obtain ⟨e,h⟩ := weight_pivot w i
    rcases le_total 0 (w i) with hpos|hneg
    · rw [abs_of_nonneg hpos] at hi
      exact ⟨e,by simpa only [hi] using h⟩
    · rw [abs_of_nonpos hneg] at hi
      refine ⟨reverseFirst.trans e, fun b => ?_⟩
      change weight w (e (false,b)) = weight w (e (true,b)) + 1
      linarith [h b]
  · have bound (a : ℝ) (h : |a| ≤ 1) (i j : Bool) :
        (if i then a else 0) ≤ (if j then a else 0) + 1 := by
      obtain ⟨hl,hh⟩ := abs_le.mp h
      cases i <;> cases j <;> simp <;> linarith
    intro x y
    unfold weight
    linarith [bound (w 0) (hw 0) y.1 x.1, bound (w 1) (hw 1) y.2.1 x.2.1,
      bound (w 2) (hw 2) y.2.2 x.2.2]

/-- Divide by the absolute largest coordinate. This keeps signs and
strict weight drops, including those involving distinct negative values. -/
theorem normalize_nonzero (w : Fin 3 → ℝ) (hw : w ≠ 0) :
    ∃ s : ℝ, 0 < s ∧ (∀ i, |w i / s| ≤ 1) ∧ ∃ i, |w i / s| = 1 := by
  obtain ⟨i,_,hi⟩ := exists_max_image (univ : Finset (Fin 3)) (fun j => |w j|) univ_nonempty
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hw
  have hs := lt_of_lt_of_le (abs_pos.mpr hj) (hi j (mem_univ _))
  refine ⟨|w i|,hs,fun k => ?_,i,?_⟩
  · rw [abs_div,abs_abs,div_le_iff₀ hs,one_mul]
    exact hi k (mem_univ _)
  · rw [abs_div,abs_abs,div_self hs.ne']

theorem preserve_rescale (w : Fin 3 → ℝ) (s : ℝ) (hs : 0 < s) (g : Frame) :
    Preserves (fun i => w i / s) g ↔ Preserves w g := by
  unfold Preserves
  simp only [div_lt_div_iff_of_pos_right hs]

theorem weight_rescale (w : Fin 3 → ℝ) (s : ℝ) (x : Slot) :
    weight (fun i => w i / s) x = weight w x / s := by
  rcases x with ⟨_|_,_|_,_|_⟩ <;> simp [weight,add_div]

theorem cut_rescale (w : Fin 3 → ℝ) (s : ℝ) (hs : 0 < s) (t : ℝ) (n m : ℕ) :
    weighted (weight (fun i => w i / s)) (t/s) n m = weighted (weight w) t n m := by
  have h (x : Word m) : score (weight (fun i => w i / s)) x =
      score (weight w) x / s := by
    simp only [score,weight_rescale]
    simp only [div_eq_mul_inv,sum_mul]
  ext v
  change (∀ x, score _ x < _ → _ ) ↔ (∀ x, score _ x < _ → _ )
  simp only [h,div_lt_div_iff_of_pos_right hs]

end Graviterra.Exterior
#print axioms Graviterra.Exterior.normalized_signed
#print axioms Graviterra.Exterior.normalize_nonzero
#print axioms Graviterra.Exterior.cut_rescale

namespace Graviterra.Exterior
/-- The zero weight gives exactly the whole tensor or zero, independently
of the chosen lift and with equality included at the threshold. -/
theorem adapted_zero {n : ℕ} (t : ℝ) (A B : Transfer n) (hab : inversePair A B) (m : ℕ) :
    adapted (weight 0) t A m = if 0 < t then ⊥ else ⊤ := by
  have hs (x : Word m) : score (weight 0) x = 0 := by simp [score,weight]
  ext v
  split
  · rename_i ht
    rw [AddSubgroup.mem_bot]
    constructor
    · rintro ⟨u,hu,rfl⟩
      have e : u = 0 := funext fun x => hu x (by rw [hs]; exact ht)
      rw [e,map_zero]
    · intro h
      rw [h]
      exact AddSubgroup.zero_mem _
  · rename_i ht
    constructor
    · exact fun _ => trivial
    · intro _
      exact ⟨act B v,fun x hx => False.elim (ht (by rwa [hs] at hx)),
        inverseOnPowers A B hab v⟩

end Graviterra.Exterior
#print axioms Graviterra.Exterior.adapted_zero

namespace Graviterra.Exterior
open Finset Matrix

/-- Span of the columns at or above the given weight.
This is indexed by all real thresholds to allow arbitrary ties. -/
def upperSpan (w : Fin 3 → ℝ) (g : Frame) (t : ℝ) : Set (Fin 3 → ZMod 2) :=
  {v | ∃ x : Fin 3 → ZMod 2, (∀ i, w i < t → x i = 0) ∧ g *ᵥ x = v}

/-- Inclusion at every threshold is a triangularity condition on the
binary transition matrix, in the original three-dimensional space. -/
theorem span_inclusion (w : Fin 3 → ℝ) (a b c : Frame) (ab : a*b = 1) (ba : b*a = 1) :
    (∀ t, upperSpan w c t ⊆ upperSpan w a t) ↔ Preserves w (b*c) := by
  constructor
  · intro h i j hij
    have hj : c *ᵥ Pi.single j 1 ∈ upperSpan w c (w j) := by
      refine ⟨_,fun k hk => ?_,rfl⟩
      exact Pi.single_eq_of_ne (show k ≠ j from fun e => lt_irrefl _ (e ▸ hk)) _
    obtain ⟨x,hx,ex⟩ := h (w j) hj
    have eq := congrArg (fun v => b *ᵥ v) ex
    dsimp only at eq
    rw [mulVec_mulVec,ba,one_mulVec,mulVec_mulVec,mulVec_single_one] at eq
    exact (congrFun eq i).symm.trans (hx i hij)
  · rintro hp t y ⟨x,hx,rfl⟩
    refine ⟨(b*c) *ᵥ x,fun i hi => ?_,?_⟩
    · change ∑ k, (b*c) i k * x k = 0
      apply sum_eq_zero
      intro k _
      rcases lt_or_ge (w k) t with hk | hk
      · rw [hx k hk,mul_zero]
      · rw [hp i k (hi.trans_le hk),zero_mul]
    · rw [mulVec_mulVec,← mul_assoc,ab,one_mul]

theorem same_chain (w : Fin 3 → ℝ) (a b c d : Frame)
    (ab : a*b = 1) (ba : b*a = 1) (cd : c*d = 1) (dc : d*c = 1) :
    upperSpan w a = upperSpan w c ↔ Preserves w (b*c) ∧ Preserves w (d*a) := by
  rw [← span_inclusion w a b c ab ba, ← span_inclusion w c d a cd dc]
  constructor
  · intro e
    rw [e]
    exact ⟨fun _ => Set.Subset.rfl,fun _ => Set.Subset.rfl⟩
  · rintro ⟨h,k⟩
    exact funext fun t => Set.Subset.antisymm (k t) (h t)
end Graviterra.Exterior
#print axioms Graviterra.Exterior.same_chain

namespace Graviterra.Exterior
open Filter
/-- Every lift of any binary basis adapted to a given signed weighted chain
represents the same rational subspace. Equal coordinates and zero are allowed. -/
theorem chain_independent (F : Filter ℕ) (hF : F ≤ atTop)
    (O : ℕ → Type) [∀ i, Finite (O i)]
    (w : Fin 3 → ℝ) (t : ℕ → ℝ)
    (a b c d : Frame) (ab : a*b = 1) (ba : b*a = 1) (cd : c*d = 1) (dc : d*c = 1)
    (A C : ∀ n, Mat n)
    (hA : ∀ n (hn : 0 < n), red hn (A n) = exterior a b)
    (hC : ∀ n (hn : 0 < n), red hn (C n) = exterior c d)
    (he : upperSpan w a = upperSpan w c) :
    let p := SmallImage.size_pos Graviterra.SevenModel.Index
    let h := SmallImage.kernels Graviterra.SevenModel.Index hF
    letI := SmallImage.rational (O := O) p h
    SmallImage.hat p h O (fun n => adapted (weight w) (t n) (A n) (2*n^4)) =
    SmallImage.hat p h O (fun n => adapted (weight w) (t n) (C n) (2*n^4)) := by
  intro p h
  letI := SmallImage.rational (O := O) p h
  by_cases hz : w = 0
  · subst w
    choose B hab _ _ using inverse_available a b ab ba A hA
    choose D hcd _ _ using inverse_available c d cd dc C hC
    have heq (i : ℕ) : adapted (weight 0) (t i) (A i) (2*i^4) =
        adapted (weight 0) (t i) (C i) (2*i^4) := by
      rw [adapted_zero _ _ _ (hab i),adapted_zero _ _ _ (hcd i)]
    simp_rw [heq]
  obtain ⟨s,hs,hu,hm⟩ := normalize_nonzero w hz
  obtain ⟨hbc,hda⟩ := (same_chain w a b c d ab ba cd dc).mp he
  let u := fun i => w i / s
  have e₁ : Preserves u (b*c) := (preserve_rescale w s hs _).mpr hbc
  have e₂ : Preserves u (d*a) := (preserve_rescale w s hs _).mpr hda
  have e := chart_binary F hF O (weight u) (normalized_signed u hu hm) (fun i => t i/s)
    a b c d ab ba cd dc A C hA hC (by rw [exterior_comp]; exact exterior_respects u _ _ e₁ e₂)
    (by rw [exterior_comp]; exact exterior_respects u _ _ e₂ e₁)
  dsimp only [adapted,u] at e
  simp_rw [cut_rescale w s hs] at e
  apply SetLike.coe_injective
  have eq := congrArg (fun G => SetLike.coe G) e
  exact eq
#print axioms chain_independent
end Graviterra.Exterior

namespace Graviterra.Exterior
open Filter Matrix Finset
variable {n m : ℕ}
variable (σ : Equiv.Perm (Fin 3))

def permSlot : Equiv.Perm Slot := slotCode.trans
  ((Equiv.prodCongr (Equiv.refl _) (Equiv.optionCongr σ)).trans slotCode.symm)
def permWord (m : ℕ) : Equiv.Perm (Word m) :=
  Equiv.arrowCongr (Equiv.refl _) (permSlot σ)
def permCols (a : Frame) : Frame := Matrix.of fun i j => a i (σ j)
def permRows (b : Frame) : Frame := Matrix.of fun i j => b (σ i) j
def permLift (A : Mat n) : Mat n := Matrix.of fun x y => A x (permSlot σ y)

theorem permWeight (w : Fin 3 → ℝ) (x : Slot) :
    weight (w ∘ σ) x = weight w (permSlot σ x) := by
  have h := Equiv.sum_comp σ w
  simp [Fin.sum_univ_succ] at h
  rw [weight_code,weight_code]
  simp only [permSlot,Equiv.trans_apply,Equiv.apply_symm_apply]
  generalize slotCode x = z
  rcases z with ⟨_|_,_|i⟩ <;> simp [byDegree] <;> linarith

theorem permScore (w : Fin 3 → ℝ) (x : Word m) :
    score (weight (w ∘ σ)) x = score (weight w) (permWord σ m x) := by
  simp only [score,permWeight]
  rfl

theorem permAct (A : Mat n) (v : Space n m) :
    act (permLift σ A) (v ∘ permWord σ m) = act A v := by
  funext x
  exact Equiv.sum_comp (permWord σ m) (fun y => entry A x y * v y)

theorem permAdapted (w : Fin 3 → ℝ) (t : ℝ) (A : Mat n) :
    adapted (weight (w ∘ σ)) t (permLift σ A) m = adapted (weight w) t A m := by
  ext z
  constructor
  · rintro ⟨v,hv,rfl⟩
    let u := v ∘ (permWord σ m).symm
    refine ⟨u,?_,?_⟩
    · intro x hx
      apply hv
      rw [permScore,Equiv.apply_symm_apply]
      exact hx
    · have e := permAct σ A u
      have p : u ∘ permWord σ m = v := by ext; simp [u]
      rw [p] at e
      exact e.symm
  · rintro ⟨v,hv,rfl⟩
    refine ⟨v ∘ permWord σ m,?_,permAct σ A v⟩
    intro x hx
    rw [permScore] at hx
    exact hv _ hx

theorem permExterior (a b : Frame) (x y : Slot) :
    exterior (permCols σ a) (permRows σ b) x y = exterior a b x (permSlot σ y) := by
  simp only [exterior,Matrix.of_apply,permSlot,Equiv.trans_apply,Equiv.apply_symm_apply]
  generalize slotCode x = u
  generalize slotCode y = v
  rcases u with ⟨_|_,_|i⟩ <;> rcases v with ⟨_|_,_|j⟩ <;> rfl

theorem permRed (a b : Frame) (A : Mat n) (hn : 0 < n) (hA : red hn A = exterior a b) :
    red hn (permLift σ A) = exterior (permCols σ a) (permRows σ b) := by
  ext x y
  rw [permExterior]
  exact congrArg (fun z : Binary => z x (permSlot σ y)) hA

theorem permInv (a b : Frame) (ab : a*b = 1) (ba : b*a = 1) :
    permCols σ a * permRows σ b = 1 ∧ permRows σ b * permCols σ a = 1 := by
  constructor
  · ext i j
    rw [Matrix.mul_apply]
    exact (Equiv.sum_comp σ (fun k => a i k * b k j)).trans
      (congrArg (fun z : Frame => z i j) ab)
  · ext i j
    change (b*a) (σ i) (σ j) = _
    rw [ba]
    simp [Matrix.one_apply]

theorem permSpan (w : Fin 3 → ℝ) (a : Frame) :
    upperSpan (w ∘ σ) (permCols σ a) = upperSpan w a := by
  have e (x : Fin 3 → ZMod 2) : permCols σ a *ᵥ (x ∘ σ) = a *ᵥ x := by
    funext i
    exact Equiv.sum_comp σ (fun j => a i j * x j)
  funext t
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨x ∘ σ.symm,?_,?_⟩
    · intro i hi
      apply hx
      simpa using hi
    · rw [← e]
      simp [Function.comp_def]
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x ∘ σ,fun i h => hx _ h,e x⟩

end Graviterra.Exterior

namespace Graviterra.Exterior
open Filter

/-- The same chain may be expressed in two different axis orders. -/
theorem permuted_chain (F : Filter ℕ) (hF : F ≤ atTop)
    (O : ℕ → Type) [∀ i, Finite (O i)]
    (w : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) (t : ℕ → ℝ)
    (a b c d : Frame) (ab : a*b = 1) (ba : b*a = 1) (cd : c*d = 1) (dc : d*c = 1)
    (A C : ∀ n, Mat n)
    (hA : ∀ n (hn : 0 < n), red hn (A n) = exterior a b)
    (hC : ∀ n (hn : 0 < n), red hn (C n) = exterior c d)
    (he : upperSpan w a = upperSpan (w ∘ σ) c) :
    let p := SmallImage.size_pos Graviterra.SevenModel.Index
    let h := SmallImage.kernels Graviterra.SevenModel.Index hF
    letI := SmallImage.rational (O := O) p h
    SmallImage.hat p h O (fun n => adapted (weight w) (t n) (A n) (2*n^4)) =
    SmallImage.hat p h O (fun n => adapted (weight (w ∘ σ)) (t n) (C n) (2*n^4)) := by
  obtain ⟨h₁,h₂⟩ := permInv σ a b ab ba
  have e := chain_independent F hF O (w ∘ σ) t _ _ c d h₁ h₂ cd dc
    (fun n => permLift σ (A n)) C (fun n hn => permRed σ a b _ hn (hA n hn)) hC
    ((permSpan σ w a).trans he)
  simp_rw [permAdapted] at e
  exact e

end Graviterra.Exterior
#print axioms Graviterra.Exterior.permuted_chain

namespace Graviterra.Exterior
open Filter Matrix Finset

/-- A nonzero term of the determinant pairs each new axis with an old
axis of at least its weight. -/
theorem axes_dominate (w v : Fin 3 → ℝ) (a b c d : Frame)
    (_ab : a*b = 1) (ba : b*a = 1) (cd : c*d = 1)
    (he : upperSpan w a = upperSpan v c) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ i, v i ≤ w (σ i) := by
  have hi : (b*c)*(d*a) = 1 := by rw [← mul_assoc,mul_assoc b c,cd,mul_one,ba]
  have hd := congrArg Matrix.det hi
  rw [det_mul,det_one] at hd
  have hn : (b*c).det ≠ 0 := left_ne_zero_of_mul_eq_one hd
  rw [det_apply] at hn
  obtain ⟨σ,_,hσ⟩ := exists_ne_zero_of_sum_ne_zero hn
  refine ⟨σ, fun i => le_of_not_gt ?_⟩
  intro h
  have hj : c *ᵥ Pi.single i 1 ∈ upperSpan v c (v i) := by
    refine ⟨_,fun k hk => ?_,rfl⟩
    exact Pi.single_eq_of_ne (show k ≠ i from fun e => lt_irrefl _ (e ▸ hk)) _
  rw [← he] at hj
  obtain ⟨x,hx,ex⟩ := hj
  have eq := congrArg (fun z => b *ᵥ z) ex
  dsimp only at eq
  rw [mulVec_mulVec,ba,one_mulVec,mulVec_mulVec,mulVec_single_one] at eq
  have z : (b*c) (σ i) i = 0 := (congrFun eq (σ i)).symm.trans (hx _ h)
  apply hσ
  have e : (∏ j, (b*c) (σ j) j) = 0 := by
    apply prod_eq_zero (mem_univ i)
    exact z
  rw [e,smul_zero]

theorem axes_match (w v : Fin 3 → ℝ) (a b c d : Frame)
    (ab : a*b = 1) (ba : b*a = 1) (cd : c*d = 1) (dc : d*c = 1)
    (he : upperSpan w a = upperSpan v c) :
    ∃ σ : Equiv.Perm (Fin 3), v = w ∘ σ := by
  obtain ⟨σ,hσ⟩ := axes_dominate w v a b c d ab ba cd he
  obtain ⟨τ,hτ⟩ := axes_dominate v w c d a b cd dc ab he.symm
  refine ⟨σ,funext fun i => le_antisymm (hσ i) (le_of_not_gt ?_)⟩
  intro h
  have lt := sum_lt_sum (s := univ) (fun j _ => hσ j) ⟨i,mem_univ i,h⟩
  have le := sum_le_sum (s := univ) (fun j _ => hτ j)
  rw [Equiv.sum_comp σ w] at lt
  rw [Equiv.sum_comp τ v] at le
  exact lt.not_ge le

theorem same_weighted_flag (F : Filter ℕ) (hF : F ≤ atTop)
    (O : ℕ → Type) [∀ i, Finite (O i)]
    (w v : Fin 3 → ℝ) (t : ℕ → ℝ)
    (a b c d : Frame) (ab : a*b = 1) (ba : b*a = 1) (cd : c*d = 1) (dc : d*c = 1)
    (A C : ∀ n, Mat n)
    (hA : ∀ n (hn : 0 < n), red hn (A n) = exterior a b)
    (hC : ∀ n (hn : 0 < n), red hn (C n) = exterior c d)
    (he : upperSpan w a = upperSpan v c) :
    let p := SmallImage.size_pos Graviterra.SevenModel.Index
    let h := SmallImage.kernels Graviterra.SevenModel.Index hF
    letI := SmallImage.rational (O := O) p h
    SmallImage.hat p h O (fun n => adapted (weight w) (t n) (A n) (2*n^4)) =
    SmallImage.hat p h O (fun n => adapted (weight v) (t n) (C n) (2*n^4)) := by
  obtain ⟨σ,rfl⟩ := axes_match w v a b c d ab ba cd dc he
  exact permuted_chain F hF O w σ t a b c d ab ba cd dc A C hA hC he
end Graviterra.Exterior
#print axioms Graviterra.Exterior.same_weighted_flag

namespace Graviterra.Exterior
open Matrix Finset

def rowChange (i : Fin 3) (z : Fin 3 → ZMod 2) : Frame :=
  1 + Matrix.of fun k l => if l = i then z k else 0

lemma rowChange_apply (i : Fin 3) (z : Fin 3 → ZMod 2) (m : Frame) (k l : Fin 3) :
    (rowChange i z * m) k l = m k l + z k * m i l := by
  rw [rowChange,add_mul,one_mul,Matrix.add_apply,Matrix.mul_apply]
  simp [ite_mul]

lemma colChange_apply (j : Fin 3) (z : Fin 3 → ZMod 2) (m : Frame) (k l : Fin 3) :
    (m * (rowChange j z).transpose) k l = m k l + z l * m k j := by
  rw [rowChange,transpose_add,transpose_one,mul_add,mul_one,Matrix.add_apply,Matrix.mul_apply]
  simp [mul_ite,mul_comm]

lemma rowChange_sq (i : Fin 3) (z : Fin 3 → ZMod 2) (hi : z i = 0) :
    rowChange i z * rowChange i z = 1 := by
  ext k l
  rw [rowChange_apply]
  by_cases e : l = i
  · subst l
    have cancel : z k + z k = 0 := by rw [← two_mul,show (2:ZMod 2)=0 by decide,zero_mul]
    simp [rowChange,hi,add_assoc,cancel]
  · simp [rowChange,e,Ne.symm e]

lemma change_allowed (w : Fin 3 → ℝ) (a b l : Frame)
    (ab : a*b = 1) (ba : b*a = 1) (hl : l*l = 1) (tri : Preserves w l) :
    (a*l)*(l*b) = 1 ∧ (l*b)*(a*l) = 1 ∧ upperSpan w (a*l) = upperSpan w a := by
  have h : (a*l)*(l*b) = 1 := by rw [← mul_assoc,mul_assoc a l,hl,mul_one,ab]
  have k : (l*b)*(a*l) = 1 := by rw [← mul_assoc,mul_assoc l b,ba,mul_one,hl]
  refine ⟨h,k,(same_chain w _ _ _ _ h k ab ba).mpr ?_⟩
  rw [mul_assoc,ba,mul_one,← mul_assoc,ba,one_mul]
  exact ⟨tri,tri⟩

def IsPivot (m : Frame) (i j : Fin 3) : Prop :=
  m i j = 1 ∧ (∀ k, k ≠ i → m k j = 0) ∧ ∀ l, l ≠ j → m i l = 0

noncomputable def pivots (m : Frame) : Finset (Fin 3) := by
  classical
  exact univ.filter fun i => ∃ j, IsPivot m i j

lemma pivot_iff (m : Frame) (i : Fin 3) : i ∈ pivots m ↔ ∃ j, IsPivot m i j := by
  classical
  simp [pivots]

/-- A row of minimal first weight among the remaining rows and a
column of maximal second weight within this row can be isolated
without changing either weighted flag or losing a previous pivot. -/
lemma improve (m r : Frame) (mr : m*r = 1) (w v : Fin 3 → ℝ)
    (h : pivots m ≠ univ) :
    ∃ l q : Frame, l*l = 1 ∧ q*q = 1 ∧ Preserves w l ∧ Preserves v q ∧
      pivots m ⊂ pivots (l*m*q) := by
  classical
  have hne : (univ \ pivots m).Nonempty := by
    by_contra! hn
    exact h (eq_univ_iff_forall.mpr (fun x => by
      by_contra hx
      exact notMem_empty x (hn ▸ mem_sdiff.mpr ⟨mem_univ x,hx⟩)))
  obtain ⟨i,hi,wi⟩ := exists_min_image _ w hne
  have hi' := (mem_sdiff.mp hi).2
  have hrow : (univ.filter fun j => m i j ≠ 0).Nonempty := by
    by_contra! hn
    have hz : (m*r) i i = 0 := by
      rw [Matrix.mul_apply]
      apply sum_eq_zero
      intro j hj
      have e : m i j = 0 := by
        by_contra he
        exact notMem_empty j (hn ▸ mem_filter.mpr ⟨hj,he⟩)
      rw [e,zero_mul]
    rw [mr,Matrix.one_apply_eq] at hz
    exact one_ne_zero hz
  obtain ⟨j,hj,vj⟩ := exists_max_image _ v hrow
  have nz := (mem_filter.mp hj).2
  have one : m i j = 1 := (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ nz
  let z := fun k => if k = i then 0 else -m k j
  let y := fun u => if u = j then 0 else -m i u
  let l := rowChange i z
  let q := (rowChange j y).transpose
  have old (k) (hk : k ∈ pivots m) : m k j = 0 := by
    obtain ⟨u,_,hu,hk'⟩ := (pivot_iff m k).mp hk
    exact hk' j (fun e => nz (e.symm ▸ hu i (by rintro rfl;contradiction)))
  refine ⟨l,q,rowChange_sq i z (by simp [z]),?_,?_,?_,?_⟩
  · unfold q
    rw [← transpose_mul,rowChange_sq j y (by simp [y]),transpose_one]
  · intro k u hku
    have neq : k ≠ u := ne_of_apply_ne _ hku.ne
    simp only [l,rowChange,Matrix.add_apply,Matrix.one_apply,if_neg neq,Matrix.of_apply,zero_add]
    by_cases e : u = i
    · subst u
      have hk : k ∈ pivots m := by
        by_contra hn
        exact hku.not_ge (wi k (mem_sdiff.mpr ⟨mem_univ _,hn⟩))
      simp [z,old k hk]
    · exact if_neg e
  · intro k u hku
    have neq : u ≠ k := ne_of_apply_ne _ hku.ne.symm
    simp only [q,Matrix.transpose_apply,rowChange,Matrix.add_apply,Matrix.one_apply,
      if_neg neq,Matrix.of_apply,zero_add]
    by_cases e : k = j
    · subst k
      have hz : m i u = 0 := by
        by_contra hn
        exact hku.not_ge (vj u (mem_filter.mpr ⟨mem_univ _,hn⟩))
      simp [y,hz]
    · exact if_neg e
  · have twice : ∀ z : ZMod 2, z + z = 0 := by decide
    have col (k) (hk : k ≠ i) : (l*m) k j = 0 := by
      simp [l,rowChange_apply,z,hk,one,twice]
    have row (u) : (l*m) i u = m i u := by simp [l,rowChange_apply,z]
    have hh : i ∈ pivots (l*m*q) := by
      rw [pivot_iff]
      refine ⟨j,?_,fun k hk => ?_,fun u hu => ?_⟩
      · simp [q,colChange_apply,row,y,one]
      · simp [q,colChange_apply,col k hk]
      · simp [q,colChange_apply,row,y,hu,one,twice]
    refine ⟨?_, fun he => hi' (he hh)⟩
    intro k hk
    have hki : k ≠ i := by rintro rfl;contradiction
    have eqk (u) : (l*m*q) k u = m k u := by
      unfold q
      rw [colChange_apply,col k hki,mul_zero,add_zero]
      simp [l,rowChange_apply,z,old k hk]
    obtain ⟨u,hku,hu,hk'⟩ := (pivot_iff m k).mp hk
    refine (pivot_iff _ _).mpr ⟨u,(eqk u).trans hku,fun x hx => ?_,fun s hs => (eqk s).trans (hk' s hs)⟩
    have huj : u ≠ j := by rintro rfl;exact one_ne_zero (hku.symm.trans (old k hk))
    unfold q
    rw [colChange_apply]
    have hzero : (l*m) x u = 0 := by simp [l,rowChange_apply,hu _ hx,hu i hki.symm]
    rw [hzero]
    by_cases e : x = i
    · subst x
      simp [y,huj,hu i hki.symm]
    · simp [col x e]
end Graviterra.Exterior

namespace Graviterra.Exterior
open Matrix Finset

theorem common_basis (w v : Fin 3 → ℝ) (a b c d : Frame)
    (ab : a*b = 1) (ba : b*a = 1) (cd : c*d = 1) (dc : d*c = 1) :
    ∃ e f : Frame, e*f = 1 ∧ f*e = 1 ∧ upperSpan w e = upperSpan w a ∧
      ∃ σ : Equiv.Perm (Fin 3), upperSpan (v ∘ σ) e = upperSpan v c := by
  classical
  let states : Set (Frame × Frame × Frame × Frame) := fun p =>
    p.1*p.2.1=1 ∧ p.2.1*p.1=1 ∧ p.2.2.1*p.2.2.2=1 ∧ p.2.2.2*p.2.2.1=1 ∧
    upperSpan w p.1 = upperSpan w a ∧ upperSpan v p.2.2.1 = upperSpan v c
  have hs : states.Nonempty :=
    ⟨(a,b,c,d),ab,ba,cd,dc,rfl,rfl⟩
  obtain ⟨⟨e,f,g,h⟩,ok,maximal⟩ := Set.exists_max_image states
    (fun p => (pivots (p.2.1*p.2.2.1)).card) (Set.toFinite _) hs
  obtain ⟨ef,fe,gh,hg,he,hg'⟩ := ok
  change e*f = 1 at ef
  change f*e = 1 at fe
  change g*h = 1 at gh
  change h*g = 1 at hg
  have hall : pivots (f*g) = univ := by
    by_contra hn
    have hr : (f*g)*(h*e)=1 := by rw [← mul_assoc,mul_assoc f g,gh,mul_one,fe]
    obtain ⟨l,q,ll,qq,pl,pq,imp⟩ := improve (f*g) (h*e) hr w v hn
    obtain ⟨el,lf,u⟩ := change_allowed w e f l ef fe ll pl
    obtain ⟨gq,qh,k⟩ := change_allowed v g h q gh hg qq pq
    have hm := maximal (e*l,l*f,g*q,q*h)
      ⟨el,lf,gq,qh,u.trans he,k.trans hg'⟩
    change (pivots ((l*f)*(g*q))).card ≤ (pivots (f*g)).card at hm
    rw [← mul_assoc,mul_assoc l f g] at hm
    exact (card_lt_card imp).not_ge hm
  choose s hs using fun i => (pivot_iff (f*g) i).mp (by rw [hall];exact mem_univ _)
  have inj : Function.Injective s := by
    intro i j eij
    by_contra hij
    have iz := (hs j).2.1 i hij
    rw [← eij,(hs i).1] at iz
    exact one_ne_zero iz
  let σ := Equiv.ofBijective s ⟨inj,Finite.surjective_of_injective inj⟩
  have eq : permCols σ g = e := by
    ext k i
    have g' : g = e*(f*g) := by rw [← mul_assoc,ef,one_mul]
    change g k (s i) = e k i
    conv => lhs; rw [g', Matrix.mul_apply]
    rw [sum_eq_single i]
    · rw [(hs i).1,mul_one]
    · intro j _ hji
      rw [(hs i).2.1 j hji,mul_zero]
    · simp
  refine ⟨e,f,ef,fe,he,σ,?_⟩
  exact (congrArg (upperSpan (v ∘ σ)) eq.symm).trans ((permSpan σ v g).trans hg')
end Graviterra.Exterior
#print axioms Graviterra.Exterior.common_basis

namespace Graviterra.Exterior
open Filter Finset Topology
open Graviterra.SmallImage Graviterra.SevenModel
noncomputable section
variable {H : Type} [Fintype H]

theorem together_le (F : Filter ℕ) (O : ℕ → Type) [∀ i, Finite (O i)]
    (C D : H → ∀ n, AddSubgroup (Exterior.Stage n))
    (incl : ∀ h, imageGroup (size_pos Index) F O (C h) ≤ imageGroup (size_pos Index) F O (D h)) :
    imageGroup (size_pos (Copies H)) F O (fun i => blocks (fun h => C h i)) ≤
    imageGroup (size_pos (Copies H)) F O (fun i => blocks (fun h => D h i)) := by
  rintro _ ⟨f,hf,rfl⟩
  let p := fun (h : H) (i : ℕ) (u : O i) (x : Index i) => f i u (h,x)
  have obtainPart (h : H) : ∃ g : Raw O Exterior.Stage,
      (∀ i u, g i u ∈ D h i) ∧ Light F (size Index) (fun i => count ((p h - g) i)) := by
    obtain ⟨g,hg,he⟩ := incl h ⟨p h,fun i u => hf i u h,rfl⟩
    refine ⟨g,hg,?_⟩
    change p h - g ∈ SmallImage.negligible F (size Index) (size_pos Index) O Exterior.Stage
    rw [← QuotientAddGroup.eq_zero_iff]
    change project (size_pos Index) F O Exterior.Stage (p h - g) = 0
    rw [map_sub,he,sub_self]
  choose q hq he using obtainPart
  let g : Raw O (Regular H) := fun i u hx => q hx.1 i u hx.2
  refine ⟨g,fun i u h => hq h i u,?_⟩
  apply Eq.symm
  rw [← sub_eq_zero,← map_sub]
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  intro j
  filter_upwards [eventually_all.mpr (fun h => he h j)] with i hi
  let r : Set.range ((f-g) i) → (∀ h, Set.range ((p h-q h) i)) := fun y h =>
    ⟨fun x => y.val (h,x),by obtain ⟨u,hu⟩ := y.property;rw [← hu];exact ⟨u,rfl⟩⟩
  have inj : Function.Injective r := by
    intro a b e
    apply Subtype.ext
    funext hx
    exact congrFun (congrArg Subtype.val (congrFun e hx.1)) hx.2
  apply (Nat.pow_le_pow_left (Nat.card_le_card_of_injective r inj) j).trans
  rw [Nat.card_pi,← Finset.prod_pow]
  apply le_trans (b := ∏ _h : H, Nat.card (Exterior.Stage i))
  · exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun h _ => hi h)
  · change _ ≤ Nat.card (Regular H i)
    rw [prod_const,card_univ]
    unfold Exterior.Stage Regular Exterior.Space
    rw [Nat.card_fun (α := H × Word (2*i^4)),Nat.card_fun (α := Word (2*i^4)),
      Nat.card_prod H, Nat.card_eq_fintype_card (α := H), Nat.mul_comm (Fintype.card H),pow_mul]

theorem together_card {i : ℕ} (U : H → AddSubgroup (Exterior.Stage i)) :
    Nat.card (blocks U) = ∏ h, Nat.card (U h) := by
  let e : blocks U ≃ (∀ h, U h) :=
    { toFun := fun f h => ⟨_,f.property h⟩
      invFun := fun g => ⟨fun hx => (g hx.1).val hx.2,fun h => (g h).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e,Nat.card_pi]

theorem together_rate [Nonempty H] {i : ℕ} (U : H → AddSubgroup (Exterior.Stage i)) (k : ℕ)
    (hk : ∀ h, Nat.card (U h) = k) :
    rate (Nat.card (blocks U)) (Nat.card (Regular H i)) = rate k (Nat.card (Exterior.Stage i)) := by
  have he : Nat.card (Regular H i) = Nat.card (Exterior.Stage i) ^ Fintype.card H := by
    unfold Exterior.Stage Regular Exterior.Space
    rw [Nat.card_fun (α := H × Word (2*i^4)),Nat.card_fun (α := Word (2*i^4)),
      Nat.card_prod H, Nat.card_eq_fintype_card (α := H),Nat.mul_comm (Fintype.card H),pow_mul]
  unfold rate
  simp_rw [together_card,hk,prod_const,card_univ,he,Nat.cast_pow,Real.log_pow]
  exact mul_div_mul_left _ _ (by positivity)

#print axioms together_le
#print axioms together_rate
end
end Graviterra.Exterior

/-!
# Independence from a split singleton by column pivots

Work after rational realization. A single decomposition is fixed for all cuts
in the two given expressions. Every plane input is invariant under each bin
projection and each spectator input is a union of bins. The column pivot of the
box product is the plane expression restricted to the spectator pivot.
-/

noncomputable section
namespace Graviterra.Seven.Independence

variable {W : Type} [AddCommGroup W] [Module ℚ W]
variable {α β J : Type} {a b : ℕ}

abbrev Space (V : Type) [AddCommGroup V] [Module ℚ V] (n : ℕ) :=
  Submodule ℚ (Fin n → V)

/-- A rational matrix acting on tuples of elements of the ambient space. -/
def matrix (A : Fin b → Fin a → ℚ) : (Fin a → W) →ₗ[ℚ] (Fin b → W) where
  toFun x j := ∑ i, A j i • x i
  map_add' x y := by
    ext j
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    ext j
    simp only [RingHom.id_apply, Pi.smul_apply, Finset.smul_sum, smul_comm c]

/-- Finite constructions on the cuts listed in α. Arity is unrestricted. -/
inductive Expr (α : Type) : ℕ → Type
  | cut (i : α) : Expr α 1
  | zero {n} : Expr α n
  | full {n} : Expr α n
  | meet {n} (e f : Expr α n) : Expr α n
  | join {n} (e f : Expr α n) : Expr α n
  | push {k n} (A : Fin n → Fin k → ℚ) (e : Expr α k) : Expr α n
  | pull {k n} (A : Fin k → Fin n → ℚ) (e : Expr α k) : Expr α n

def eval (C : α → Submodule ℚ W) : {n : ℕ} → Expr α n → Space W n
  | _, .cut i => (C i).comap (LinearMap.proj (0 : Fin 1))
  | _, .zero => ⊥
  | _, .full => ⊤
  | _, .meet e f => eval C e ⊓ eval C f
  | _, .join e f => eval C e ⊔ eval C f
  | _, .push A e => (eval C e).map (matrix A)
  | _, .pull A e => (eval C e).comap (matrix A)

theorem matrix_natural (A : Fin b → Fin a → ℚ) (g : W →ₗ[ℚ] W) (x : Fin a → W) :
    matrix A (g ∘ x) = g ∘ matrix A x := by
  ext j
  simp [matrix, Function.comp_def, map_sum]

theorem preserve (C : α → Submodule ℚ W) (g : W →ₗ[ℚ] W)
    (hg : ∀ i v, v ∈ C i → g v ∈ C i) (e : Expr α a)
    {x : Fin a → W} (hx : x ∈ eval C e) : g ∘ x ∈ eval C e := by
  induction e with
  | cut i => exact hg i _ hx
  | zero =>
    change x = 0 at hx
    change g ∘ x = 0
    ext j
    simp [hx]
  | full => trivial
  | meet e f he hf => exact ⟨he hx.1, hf hx.2⟩
  | join e f he hf =>
    rw [eval, Submodule.mem_sup] at hx ⊢
    obtain ⟨u, hu, v, hv, rfl⟩ := hx
    exact ⟨_, he hu, _, hf hv, by ext j; simp⟩
  | push A e he =>
    rw [eval, Submodule.mem_map] at hx ⊢
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨_, he hy, matrix_natural A g y⟩
  | pull A e he =>
    rw [eval, Submodule.mem_comap, matrix_natural]
    exact he hx

/-- A finite splitting of the identity into bin projections. -/
structure Bins (J W : Type) [Fintype J] [AddCommGroup W] [Module ℚ W] where
  proj : J → W →ₗ[ℚ] W
  fixed : ∀ j x, proj j (proj j x) = proj j x
  separate : ∀ j k, j ≠ k → ∀ x, proj j (proj k x) = 0
  total : ∀ x, (∑ j, proj j x) = x

variable [Fintype J] (P : Bins J W)

/-- Any collection of bins, regarded as a subspace. -/
def mask (u : J → Prop) : Submodule ℚ W where
  carrier := {x | ∀ j, ¬u j → P.proj j x = 0}
  add_mem' := by
    intro x y hx hy j h
    simp [hx j h, hy j h]
  zero_mem' := by intro j _; exact map_zero _
  smul_mem' := by
    intro c x hx j h
    simp [hx j h]

theorem projected (u : J → Prop) {j : J} (hj : u j) (x : W) :
    P.proj j x ∈ mask P u := by
  intro k hk
  exact P.separate k j (fun h => hk (h.symm ▸ hj)) x

/-- The endomorphism acts within one bin. -/
def localMap (j : J) (φ : W →ₗ[ℚ] ℚ) (v : W) : W →ₗ[ℚ] W :=
  (φ.comp (P.proj j)).smulRight (P.proj j v)

theorem local_preserve (j : J) (φ : W →ₗ[ℚ] ℚ) (v : W)
    (u : J → Prop) (x : W) (hx : x ∈ mask P u) :
    localMap P j φ v x ∈ mask P u := by
  change φ (P.proj j x) • P.proj j v ∈ mask P u
  by_cases hj : u j
  · exact (mask P u).smul_mem _ (projected P u hj v)
  · simp [hx j hj]

/-- A pivot is the set of possible values at a column with all earlier columns zero. -/
def prefixZero {V : Type} [AddCommGroup V] [Module ℚ V] (S : Space V b) (k : ℕ) :
    Space V b where
  carrier := {x | x ∈ S ∧ ∀ j : Fin b, j.val < k → x j = 0}
  zero_mem' := ⟨S.zero_mem, by simp⟩
  add_mem' := by
    intro x y hx hy
    exact ⟨S.add_mem hx.1 hy.1, fun j h => by simp [hx.2 j h, hy.2 j h]⟩
  smul_mem' := by
    intro c x hx
    exact ⟨S.smul_mem _ hx.1, fun j h => by simp [hx.2 j h]⟩

def pivot {V : Type} [AddCommGroup V] [Module ℚ V] (S : Space V b) (k : Fin b) :
    Submodule ℚ V := (prefixZero S k.val).map (LinearMap.proj k)

/-- The columns satisfy S and the rows satisfy T. -/
def box (S : Space W a) (T : Space W b) : Space (Fin a → W) b where
  carrier := {x | (∀ k, x k ∈ S) ∧ ∀ i, (fun k => x k i) ∈ T}
  zero_mem' := ⟨fun _ => S.zero_mem, fun _ => T.zero_mem⟩
  add_mem' := by
    intro x y hx hy
    exact ⟨fun k => S.add_mem (hx.1 k) (hy.1 k), fun i => T.add_mem (hx.2 i) (hy.2 i)⟩
  smul_mem' := by
    intro c x hx
    exact ⟨fun k => S.smul_mem c (hx.1 k), fun i => T.smul_mem c (hx.2 i)⟩

def restrictTo (S : Space W a) (K : Submodule ℚ W) : Space W a where
  carrier := {y | y ∈ S ∧ ∀ i, y i ∈ K}
  zero_mem' := ⟨S.zero_mem, fun _ => K.zero_mem⟩
  add_mem' := by
    intro x y hx hy
    exact ⟨S.add_mem hx.1 hy.1, fun i => K.add_mem (hx.2 i) (hy.2 i)⟩
  smul_mem' := by
    intro c x hx
    exact ⟨S.smul_mem c hx.1, fun i => K.smul_mem c (hx.2 i)⟩

section PivotProof

variable (C : α → Submodule ℚ W) (d : β → J → Prop)
    (e : Expr α a) (f : Expr β b)
    (hC : ∀ j i x, x ∈ C i → P.proj j x ∈ C i)

def enabled (T : Space W b) (k : Fin b) (j : J) : Prop :=
  ∃ x ∈ pivot T k, P.proj j x ≠ 0

/-- Every enabled spectator pivot has one scalar witness that works for
all vectors in the corresponding bin simultaneously. -/
theorem scalarWitness (k : Fin b) (j : J)
    (h : enabled P (eval (mask P ∘ d) f) k j) :
    ∃ c : Fin b → ℚ, c k = 1 ∧ (∀ l, l < k → c l = 0) ∧
      ∀ v : W, (fun l => c l • P.proj j v) ∈ eval (mask P ∘ d) f := by
  obtain ⟨x, ⟨y, hy, rfl⟩, hn⟩ := h
  change P.proj j (y k) ≠ 0 at hn
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℚ hn
  refine ⟨fun l => φ (P.proj j (y l)), hφ, ?_, ?_⟩
  · intro l hl
    simp [hy.2 l hl]
  · intro v
    exact preserve _ (localMap P j φ v)
      (fun i => local_preserve P j φ v (d i)) f hy.1

/-- The pivot of an arbitrary spectator expression consists of whole bins. -/
theorem spectatorPivot (k : Fin b) :
    pivot (eval (mask P ∘ d) f) k =
      mask P (enabled P (eval (mask P ∘ d) f) k) := by
  ext x
  constructor
  · intro hx j hj
    exact by_contra fun h => hj ⟨x, hx, h⟩
  · intro hx
    rw [← P.total x]
    apply Submodule.sum_mem
    intro j _
    by_cases h : enabled P (eval (mask P ∘ d) f) k j
    · obtain ⟨c, hk, hl, hc⟩ := scalarWitness P d f k j h
      exact ⟨_, ⟨hc x, fun l hlt => by simp [hl l hlt]⟩, by simp [hk]⟩
    · rw [hx j h]
      exact Submodule.zero_mem _

theorem boxPivot_le (S : Space W a) (T : Space W b) (k : Fin b) :
    pivot (box S T) k ≤ restrictTo S (pivot T k) := by
  rintro x ⟨z, hz, rfl⟩
  refine ⟨hz.1.1 k, fun i => ⟨fun l => z l i, ⟨hz.1.2 i, ?_⟩, rfl⟩⟩
  intro l hl
  exact congrFun (hz.2 l hl) i

include hC in
/-- The reverse inclusion is constructive. On each enabled bin the lift
is a rank-one array, with arbitrary inputs on the plane side. -/
theorem boxPivot (k : Fin b) :
    pivot (box (eval C e) (eval (mask P ∘ d) f)) k =
      restrictTo (eval C e) (pivot (eval (mask P ∘ d) f) k) := by
  apply le_antisymm (boxPivot_le _ _ _)
  intro x hx
  have hsum : (∑ j, P.proj j ∘ x) = x := by ext i; simp [Finset.sum_apply, P.total]
  rw [← hsum]
  apply Submodule.sum_mem
  intro j _
  by_cases h : enabled P (eval (mask P ∘ d) f) k j
  · obtain ⟨c, hk, hl, hc⟩ := scalarWitness P d f k j h
    let z : Fin b → Fin a → W := fun l i => c l • P.proj j (x i)
    refine ⟨z, ⟨⟨?_, fun i => hc (x i)⟩, ?_⟩, ?_⟩
    · intro l
      exact (eval C e).smul_mem (c l) (preserve C (P.proj j) (hC j) e hx.1)
    · intro l hlt
      ext i
      simp [z, hl l hlt]
    · ext i
      simp [z, hk]
  · have hz : P.proj j ∘ x = 0 := by
      ext i
      exact by_contra fun h' => h ⟨x i, hx.2 i, h'⟩
    rw [hz]
    exact Submodule.zero_mem _

end PivotProof

/-- A local use of rank-nullity on the b successive restrictions of one subspace.
There is no requirement to define an additive rank on *all* abstract subspaces. -/
def ColumnRank {V : Type} [AddCommGroup V] [Module ℚ V] (S : Space V b)
    (r : Submodule ℚ V → ℝ) (R : Space V b → ℝ) : Prop :=
  R ⊥ = 0 ∧ ∀ k : Fin b,
    R (prefixZero S k.val) =
      R (prefixZero S k.val ⊓ LinearMap.ker (LinearMap.proj k)) + r (pivot S k)

theorem rankSum {V : Type} [AddCommGroup V] [Module ℚ V] (S : Space V b)
    (r : Submodule ℚ V → ℝ) (R : Space V b → ℝ) (h : ColumnRank S r R) :
    R S = ∑ k : Fin b, r (pivot S k) := by
  have start : prefixZero S 0 = S := by
    ext x
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, by simp⟩⟩
  have finish : prefixZero S b = ⊥ := by
    apply le_bot_iff.mp
    intro x hx
    exact funext fun i => hx.2 i i.isLt
  have step (k : Fin b) :
      prefixZero S k.val ⊓ LinearMap.ker (LinearMap.proj k) = prefixZero S (k.val + 1) := by
    ext x
    change (x ∈ prefixZero S k.val ∧ x k = 0) ↔ _
    constructor
    · rintro ⟨hx, hxk⟩
      refine ⟨hx.1, fun i hi => ?_⟩
      by_cases he : i = k
      · exact he.symm ▸ hxk
      · exact hx.2 i (by omega)
    · intro hx
      exact ⟨⟨hx.1, fun i hlt => hx.2 i (by omega)⟩, hx.2 k (by omega)⟩
  let u : ℕ → ℝ := fun n => -R (prefixZero S n)
  calc
    R S = u b - u 0 := by simp [u, start, finish, h.1]
    _ = ∑ i ∈ Finset.range b, (u (i+1) - u i) := (Finset.sum_range_sub u b).symm
    _ = ∑ k : Fin b, r (pivot S k) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => u (i+1) - u i)]
      apply Finset.sum_congr rfl
      intro k _
      have hstep := h.2 k
      rw [step k] at hstep
      dsimp only [u]
      linarith

/-- The exact box law for arbitrary rational matrix constructions. The only
cross-input rank assumption is proportionality for restrictions to exterior
basis positions in a union of spectator bins, with no spectator matrix tests. -/
theorem independent (C : α → Submodule ℚ W) (d : β → J → Prop)
    (e : Expr α a) (f : Expr β b)
    (hC : ∀ j i x, x ∈ C i → P.proj j x ∈ C i)
    (r : Submodule ℚ W → ℝ) (s : Space W a → ℝ) (t : Space W b → ℝ)
    (R : Space (Fin a → W) b → ℝ)
    (uniform : ∀ u : J → Prop, s (restrictTo (eval C e) (mask P u)) =
      s (eval C e) * r (mask P u))
    (ht : ColumnRank (eval (mask P ∘ d) f) r t)
    (hR : ColumnRank (box (eval C e) (eval (mask P ∘ d) f)) s R) :
    R (box (eval C e) (eval (mask P ∘ d) f)) =
      s (eval C e) * t (eval (mask P ∘ d) f) := by
  rw [rankSum _ _ _ hR, rankSum _ _ _ ht, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [boxPivot P C d e f hC k, spectatorPivot P d f k, uniform]

end Graviterra.Seven.Independence

#print axioms Graviterra.Seven.Independence.preserve
#print axioms Graviterra.Seven.Independence.scalarWitness
#print axioms Graviterra.Seven.Independence.spectatorPivot
#print axioms Graviterra.Seven.Independence.boxPivot
#print axioms Graviterra.Seven.Independence.rankSum
#print axioms Graviterra.Seven.Independence.independent

namespace Graviterra.Seven.Independence

/-! Finite-stage plane expressions on a direct sum of repeated modules.
Use additive groups and integer matrices, also valid with arbitrary torsion. -/
open Filter
open scoped Topology

variable {α J : Type} {a b : ℕ}

/-- Choose the integer numerator for each rational matrix. The splitting
argument is valid for *any* common choice of numerators across the copies. -/
abbrev Numerator := {k n : ℕ} → (Fin n → Fin k → ℚ) → Fin n → Fin k → ℤ

section FiniteStage

variable {A B : Type} [AddCommGroup A] (num : Numerator)

def intMat (M : Fin b → Fin a → ℤ) : (Fin a → A) →+ (Fin b → A) where
  toFun x j := ∑ i, M j i • x i
  map_zero' := by ext j; simp
  map_add' x y := by ext j; simp [smul_add, Finset.sum_add_distrib]

def intEval (C : α → AddSubgroup A) :
    {n : ℕ} → Expr α n → AddSubgroup (Fin n → A)
  | _, .cut i => (C i).comap (Pi.evalAddMonoidHom _ (0 : Fin 1))
  | _, .zero => ⊥
  | _, .full => ⊤
  | _, .meet e f => intEval C e ⊓ intEval C f
  | _, .join e f => intEval C e ⊔ intEval C f
  | _, .push M e => (intEval C e).map (intMat (num M))
  | _, .pull M e => (intEval C e).comap (intMat (num M))

def copies (B : Type) (S : AddSubgroup A) : AddSubgroup (B → A) where
  carrier := {v | ∀ i, v i ∈ S}
  zero_mem' := fun _ => S.zero_mem
  add_mem' hx hy := fun i => S.add_mem (hx i) (hy i)
  neg_mem' hx := fun i => S.neg_mem (hx i)

theorem intMat_entry (M : Fin b → Fin a → ℤ) (x : Fin a → B → A)
    (l : Fin b) (j : B) :
    intMat M x l j = intMat M (fun i => x i j) l := by
  simp [intMat, Finset.sum_apply]

def products (S : B → AddSubgroup A) : AddSubgroup (B → A) where
  carrier := {v | ∀ i, v i ∈ S i}
  zero_mem' := fun i => (S i).zero_mem
  add_mem' hx hy := fun i => (S i).add_mem (hx i) (hy i)
  neg_mem' hx := fun i => (S i).neg_mem (hx i)

/-- Every fixed finite expression acts independently on
the spectator basis positions, including inverse images. -/
theorem intEval_products (C : B → α → AddSubgroup A) (e : Expr α a) (x : Fin a → B → A) :
    x ∈ intEval num (fun i => products (fun j => C j i)) e ↔
      ∀ j : B, (fun i => x i j) ∈ intEval num (C j) e := by
  induction e with
  | cut i => rfl
  | zero =>
    simp only [intEval, AddSubgroup.mem_bot, funext_iff, Pi.zero_apply]
    exact forall_comm
  | full => simp [intEval]
  | meet e f he hf =>
    simp only [intEval, AddSubgroup.mem_inf, he, hf, forall_and]
  | join e f he hf =>
    simp only [intEval, AddSubgroup.mem_sup]
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩ j
      exact ⟨_, (he u).mp hu j, _, (hf v).mp hv j, rfl⟩
    · intro h
      choose u hu v hv huv using h
      exact ⟨_, (he (fun i j => u j i)).mpr hu, _, (hf (fun i j => v j i)).mpr hv,
        by ext i j; exact congrFun (huv j) i⟩
  | push M e he =>
    simp only [intEval, AddSubgroup.mem_map]
    constructor
    · rintro ⟨u, hu, rfl⟩ j
      exact ⟨_, (he u).mp hu j, by ext l; exact (intMat_entry _ _ _ _).symm⟩
    · intro h
      choose u hu hM using h
      refine ⟨_, (he (fun i j => u j i)).mpr hu, ?_⟩
      ext l j
      rw [intMat_entry]
      exact congrFun (hM j) l
  | pull M e he =>
    simp only [intEval, AddSubgroup.mem_comap, he, intMat_entry]

/-- Every fixed finite expression acts independently and identically on
the spectator basis positions, including inverse images. -/
theorem intEval_copies (C : α → AddSubgroup A) (e : Expr α a) (x : Fin a → B → A) :
    x ∈ intEval num (copies B ∘ C) e ↔
      ∀ j : B, (fun i => x i j) ∈ intEval num C e := by
  exact intEval_products num (fun _ => C) e x

/-- Only the coordinates in U may be nonzero. -/
def inMask (U : B → Prop) (x : Fin a → B → A) : Prop :=
  ∀ j, ¬U j → ∀ i, x i j = 0

def selectEquiv (S : AddSubgroup (Fin a → A)) (U : B → Prop) :
    {x : Fin a → B → A // (∀ j : B, (fun i => x i j) ∈ S) ∧ inMask U x} ≃
    ({j : B // U j} → S) := by
  classical
  refine
    { toFun := fun x j => ⟨_, x.2.1 j⟩
      invFun := fun t => ⟨fun i j => if h : U j then (t ⟨j,h⟩).val i else 0, ?_, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro j
    by_cases h : U j
    · simp only [dif_pos h]
      exact (t ⟨j,h⟩).property
    · simp only [dif_neg h]
      exact S.zero_mem
  · intro j hj i
    simp [hj]
  · intro x
    apply Subtype.ext
    ext i j
    by_cases h : U j
    · simp [h]
    · simp [h, x.2.2 j h i]
  · intro t
    ext j i
    simp [j.2]

def restricted (C : α → AddSubgroup A) (e : Expr α a) (U : B → Prop) :=
  {x : Fin a → B → A // x ∈ intEval num (copies B ∘ C) e ∧ inMask U x}

theorem countRestricted [Finite B] (C : α → AddSubgroup A) (e : Expr α a)
    (U : B → Prop) :
    Nat.card (restricted num C e U) =
      Nat.card (intEval num C e) ^ Nat.card {j : B // U j} := by
  unfold restricted
  simp_rw [intEval_copies]
  rw [Nat.card_congr (selectEquiv _ U), Nat.card_fun]

theorem countAll [Finite B] (C : α → AddSubgroup A) (e : Expr α a) :
    Nat.card (intEval num (copies B ∘ C) e) =
      Nat.card (intEval num C e) ^ Nat.card B := by
  have h := countRestricted num C e (fun _ : B => True)
  simpa [restricted, inMask] using h

/-- The active-bin positions alone form a direct sum of copies of A. -/
def active (A : Type) [AddCommGroup A] (U : B → Prop) :=
  {x : Fin 1 → B → A // inMask U x}

theorem countActive [Finite B] (U : B → Prop) :
    Nat.card (active A U) = Nat.card A ^ Nat.card {j : B // U j} := by
  have h := Nat.card_congr (selectEquiv (⊤ : AddSubgroup (Fin 1 → A)) U)
  rw [Nat.card_fun] at h
  simpa [active, Nat.card_fun] using h

/-- Log cardinalities give normalized length, including for nonfree subgroups. -/
def normalized (X Y : Type) : ℝ := Real.log (Nat.card X) / Real.log (Nat.card Y)

/-- Exact finite proportionality on any union of bins. -/
theorem copiedMass [Finite B] (C : α → AddSubgroup A) (e : Expr α a)
    (U : B → Prop) :
    normalized (restricted num C e U) (B → A) =
      normalized (intEval num (copies B ∘ C) e) (B → A) *
        normalized (active A U) (B → A) := by
  unfold normalized
  rw [countRestricted, countAll, countActive, Nat.card_fun]
  simp only [Nat.cast_pow, Real.log_pow]
  by_cases h : (Nat.card B : ℝ) * Real.log (Nat.card A) = 0
  · simp [h]
  · rw [div_mul_div_comm, ← mul_assoc]
    apply (div_eq_div_iff h (mul_ne_zero h h)).mpr
    ring

end FiniteStage
end Graviterra.Seven.Independence

namespace Graviterra.Seven.Independence

open Filter
open scoped Topology

variable {a b : ℕ}

section SubgroupRank
variable {V : Type} [AddCommGroup V]

/-- A column restriction before taking limits. -/
def before (T : AddSubgroup (Fin b → V)) (k : ℕ) : AddSubgroup (Fin b → V) where
  carrier := {v | v ∈ T ∧ ∀ j : Fin b, j.val < k → v j = 0}
  zero_mem' := ⟨T.zero_mem, by simp⟩
  add_mem' := by
    intro x y hx hy
    exact ⟨T.add_mem hx.1 hy.1, fun j h => by simp [hx.2 j h, hy.2 j h]⟩
  neg_mem' := by
    intro x hx
    exact ⟨T.neg_mem hx.1, fun j h => by simp [hx.2 j h]⟩

def valueAt (T : AddSubgroup (Fin b → V)) (k : Fin b) : AddSubgroup V :=
  (before T k.val).map (Pi.evalAddMonoidHom _ k)

/-- Every possible pivot has equally many lifts. This uses no freeness. -/
def splitAt (T : AddSubgroup (Fin b → V)) (k : Fin b) :
    before T k.val ≃ before T (k.val+1) × valueAt T k := by
  classical
  have lifts (p : valueAt T k) :
      ∃ v ∈ before T k.val, v k = p.val := p.property
  choose rep hrep pick using lifts
  let col : before T k.val → valueAt T k :=
    fun x => ⟨x.val k, x.val, x.2, rfl⟩
  refine {
    toFun := fun x => (⟨x.val - rep (col x), ?_⟩, col x)
    invFun := fun y => ⟨y.1.val + rep y.2, ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · refine ⟨T.sub_mem x.2.1 (hrep _).1, fun j hj => ?_⟩
    by_cases h : j = k
    · rw [h, Pi.sub_apply, pick]
      exact sub_self _
    · have hl : j.val < k.val := by omega
      simp [x.2.2 j hl, (hrep (col x)).2 j hl]
  · exact ⟨T.add_mem y.1.2.1 (hrep _).1, fun j hj => by
      simp [y.1.2.2 j (show j.val < k.val + 1 by omega), (hrep y.2).2 j hj]⟩
  · intro x
    exact Subtype.ext (sub_add_cancel _ _)
  · intro y
    have eq : col ⟨y.1.val + rep y.2, by
          exact ⟨T.add_mem y.1.2.1 (hrep _).1, fun j hj => by
            simp [y.1.2.2 j (show j.val < k.val + 1 by omega), (hrep y.2).2 j hj]⟩⟩ = y.2 := by
      apply Subtype.ext
      simp [col, y.1.2.2 k (Nat.lt_succ_self _), pick]
    refine Prod.ext (Subtype.ext ?_) eq
    change y.1.val + rep y.2 - rep (col ⟨_, _⟩) = y.1.val
    rw [eq, add_sub_cancel_right]

theorem finiteRankSum [Finite V] (T : AddSubgroup (Fin b → V)) (Y : Type) :
    normalized T Y = ∑ k : Fin b, normalized (valueAt T k) Y := by
  have start : before T 0 = T := by
    ext x
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, by simp⟩⟩
  have finish : before T b = ⊥ := by
    apply le_bot_iff.mp
    intro x hx
    exact funext fun i => hx.2 i i.isLt
  let u : ℕ → ℝ := fun n => -normalized (before T n) Y
  calc
    normalized T Y = u b - u 0 := by simp [u, start, finish, normalized]
    _ = ∑ i ∈ Finset.range b, (u (i+1) - u i) := (Finset.sum_range_sub u b).symm
    _ = ∑ k : Fin b, normalized (valueAt T k) Y := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => u (i+1) - u i)]
      apply Finset.sum_congr rfl
      intro k _
      have h (X : Type) [Nonempty X] [Finite X] : (Nat.card X : ℝ) ≠ 0 :=
        by exact_mod_cast (Nat.card_pos (α := X)).ne'
      dsimp only [u, normalized]
      rw [Nat.card_congr (splitAt T k), Nat.card_prod, Nat.cast_mul,
          Real.log_mul (h _) (h _), add_div]
      ring

end SubgroupRank

/-- Rank transfer for a represented object and each of its coordinate images.
Both sides are independently obtained from normalized finite lengths. -/
theorem rankSumLimit {F : Filter ℕ} [F.NeBot]
    {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Finite (V n)]
    {Y : ℕ → Type} {T : ∀ n, AddSubgroup (Fin b → V n)}
    {x : ℝ} {z : Fin b → ℝ}
    (h : Tendsto (fun n => normalized (T n) (Y n)) F (𝓝 x))
    (g : ∀ k, Tendsto (fun n => normalized (valueAt (T n) k) (Y n)) F (𝓝 (z k))) :
    x = ∑ k, z k := by
  have hsum := tendsto_finset_sum Finset.univ (fun k _ => g k)
  exact tendsto_nhds_unique h <| hsum.congr fun n => (finiteRankSum (T n) (Y n)).symm

section Assembly

variable {W : Type} [AddCommGroup W] [Module ℚ W] {J α β : Type} [Fintype J]
variable {A B : ℕ → Type} [∀ n, AddCommGroup (A n)] [∀ n, Finite (B n)]

theorem copiedMassLimit (num : Numerator) (D : ∀ n, α → AddSubgroup (A n))
    (e : Expr α a) (U : ∀ n, B n → Prop)
    {F : Filter ℕ} [F.NeBot] {part full amount : ℝ}
    (hp : Tendsto (fun n => normalized (restricted num (D n) e (U n)) (B n → A n))
      F (𝓝 part))
    (hf : Tendsto (fun n => normalized (intEval num (copies (B n) ∘ D n) e) (B n → A n))
      F (𝓝 full))
    (ha : Tendsto (fun n => normalized (active (A n) (U n)) (B n → A n))
      F (𝓝 amount)) :
    part = full * amount := by
  apply tendsto_nhds_unique hp
  apply (hf.mul ha).congr
  exact fun n => (copiedMass num (D n) e (U n)).symm

end Assembly
end Graviterra.Seven.Independence

#print axioms Graviterra.Seven.Independence.intEval_copies
#print axioms Graviterra.Seven.Independence.countRestricted
#print axioms Graviterra.Seven.Independence.copiedMass
#print axioms Graviterra.Seven.Independence.splitAt
#print axioms Graviterra.Seven.Independence.finiteRankSum
#print axioms Graviterra.Seven.Independence.rankSumLimit
#print axioms Graviterra.Seven.Independence.copiedMassLimit

namespace Graviterra.Seven.Independence

/-! A second proof works directly on the finite stages. The first ingredient
is a finite universal abelian group presentation for every scalar test. -/
section Presentation
variable {β : Type} {a b : ℕ}

open scoped Classical

def scalar (A : Type) [AddCommGroup A] (d : β → Prop) (i : β) : AddSubgroup A :=
  if d i then ⊤ else ⊥

abbrev Pattern (b : ℕ) := ∀ (A : Type) [AddCommGroup A], AddSubgroup (Fin b → A)

def Presents {G : Type} [AddCommGroup G] (g : Fin b → G) (T : Pattern b) : Prop :=
  ∀ (A : Type) [AddCommGroup A] (x : Fin b → A),
    x ∈ T A ↔ ∃ φ : G →ₗ[ℤ] A, φ ∘ g = x

def Presented (T : Pattern b) : Prop :=
  ∃ (G : Type) (_ : AddCommGroup G), Module.Finite ℤ G ∧ ∃ g : Fin b → G, Presents g T

variable {G H A : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup A]

theorem commute (M : Fin b → Fin a → ℤ) (φ : G →ₗ[ℤ] A) (g : Fin a → G) :
    φ ∘ intMat M g = intMat M (φ ∘ g) := by
  ext i
  simp [Function.comp_def, intMat, map_sum]

theorem freeTuples (x : Fin b → A) :
    ∃ φ : (Fin b → ℤ) →ₗ[ℤ] A, φ ∘ (Pi.basisFun ℤ (Fin b)) = x := by
  exact ⟨(Pi.basisFun ℤ (Fin b)).constr ℤ x, by ext i; simp⟩

theorem impose {ι : Type} (g : Fin b → G) (r : ι → G) (T : Pattern b)
    [Module.Finite ℤ G]
    (h : ∀ (A : Type) [AddCommGroup A] (x : Fin b → A),
      x ∈ T A ↔ ∃ φ : G →ₗ[ℤ] A, φ ∘ g = x ∧ ∀ i, φ (r i) = 0) :
    Presented T := by
  let K := Submodule.span ℤ (Set.range r)
  refine ⟨G ⧸ K, inferInstance, inferInstance, K.mkQ ∘ g, ?_⟩
  intro A _ x
  rw [h A x]
  constructor
  · rintro ⟨φ, rfl, hr⟩
    have hh : K ≤ LinearMap.ker φ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact hr i
    exact ⟨K.liftQ φ hh, rfl⟩
  · rintro ⟨φ, rfl⟩
    refine ⟨φ.comp K.mkQ, rfl, fun i => ?_⟩
    have hz : K.mkQ (r i) = 0 := Submodule.Quotient.mk_eq_zero _ |>.mpr
      (Submodule.subset_span (Set.mem_range_self _))
    simp [hz]

theorem separate {G : Type} [AddCommGroup G] [Module.Finite ℤ G] (x : G) :
    (∃ φ : G →ₗ[ℤ] ℤ, φ x ≠ 0) ∨ ∃ d : ℤ, d ≠ 0 ∧ d • x = 0 := by
  let K := Submodule.torsion ℤ G
  by_cases h : x ∈ K
  · obtain ⟨d, hd⟩ := (Submodule.mem_torsion_iff x).mp h
    exact Or.inr ⟨d.val, nonZeroDivisors.coe_ne_zero d, hd⟩
  · left
    let e := Module.Free.chooseBasis ℤ (G ⧸ K)
    by_contra! hφ
    apply h
    apply (Submodule.Quotient.mk_eq_zero K).mp
    apply e.repr.injective
    ext i
    rw [map_zero]
    exact hφ ((e.coord i).comp K.mkQ)

theorem presentedZero : Presented (b := b) (fun _ _ => ⊥) := by
  refine ⟨ℤ, inferInstance, inferInstance, 0, ?_⟩
  intro A _ x
  constructor
  · intro hx
    exact ⟨0, (AddSubgroup.mem_bot.mp hx).symm⟩
  · rintro ⟨φ, rfl⟩
    ext i; simp

theorem presentedFull : Presented (b := b) (fun _ _ => ⊤) := by
  refine ⟨Fin b → ℤ, inferInstance, inferInstance, Pi.basisFun ℤ (Fin b), ?_⟩
  intro A _ x
  exact ⟨fun _ => freeTuples x, fun _ => trivial⟩

theorem presentedMeet {T U : Pattern b} (hT : Presented T) (hU : Presented U) :
    Presented (fun A _ => T A ⊓ U A) := by
  obtain ⟨G, _, _, g, hg⟩ := hT
  obtain ⟨H, _, _, u, hu⟩ := hU
  apply impose (fun j => (g j, (0 : H))) (fun j => (g j, -u j))
  intro A _ x
  rw [AddSubgroup.mem_inf, hg, hu]
  constructor
  · rintro ⟨⟨φ, hφ⟩, ⟨ψ, hψ⟩⟩
    refine ⟨φ.coprod ψ, ?_, ?_⟩
    · ext i
      simpa [Function.comp_def] using congrFun hφ i
    · intro i
      have he : φ (g i) = ψ (u i) := congrFun (hφ.trans hψ.symm) i
      simp [he]
  · rintro ⟨φ, rfl, hφ⟩
    refine ⟨⟨φ.comp (LinearMap.inl ℤ G H), rfl⟩, ⟨φ.comp (LinearMap.inr ℤ G H), ?_⟩⟩
    ext i
    change φ (0, u i) = φ (g i, 0)
    symm
    rw [← sub_eq_zero, ← map_sub]
    simpa using hφ i

theorem presentedJoin {T U : Pattern b} (hT : Presented T) (hU : Presented U) :
    Presented (fun A _ => T A ⊔ U A) := by
  obtain ⟨G, _, _, g, hg⟩ := hT
  obtain ⟨H, _, _, u, hu⟩ := hU
  refine ⟨G × H, inferInstance, inferInstance, fun i => (g i, u i), ?_⟩
  intro A _ x
  simp only [AddSubgroup.mem_sup, hg A, hu A]
  constructor
  · rintro ⟨_, ⟨φ, rfl⟩, _, ⟨ψ, rfl⟩, rfl⟩
    exact ⟨φ.coprod ψ, rfl⟩
  · rintro ⟨φ, rfl⟩
    refine ⟨_, ⟨φ.comp (LinearMap.inl ℤ G H), rfl⟩,
      _, ⟨φ.comp (LinearMap.inr ℤ G H), rfl⟩, ?_⟩
    ext i
    change φ (g i, 0) + φ (0, u i) = φ (g i, u i)
    rw [← map_add]
    simp

theorem presentedPush {T : Pattern a} (hT : Presented T) (M : Fin b → Fin a → ℤ) :
    Presented (fun A _ => (T A).map (intMat M)) := by
  obtain ⟨G, _, _, g, hg⟩ := hT
  refine ⟨G, inferInstance, inferInstance, intMat M g, ?_⟩
  intro A _ x
  simp only [AddSubgroup.mem_map, hg A]
  constructor
  · rintro ⟨_, ⟨φ, rfl⟩, rfl⟩
    exact ⟨φ, commute M φ g⟩
  · rintro ⟨φ, rfl⟩
    exact ⟨_, ⟨φ, rfl⟩, (commute M φ g).symm⟩

theorem presentedPull {T : Pattern a} (hT : Presented T) (M : Fin a → Fin b → ℤ) :
    Presented (fun A _ => (T A).comap (intMat M)) := by
  obtain ⟨G, _, _, g, hg⟩ := hT
  let F := Fin b → ℤ
  let u : Fin b → F := Pi.basisFun ℤ (Fin b)
  apply impose (fun j => (u j, (0 : G))) (fun j => (intMat M u j, -g j))
  intro A _ x
  rw [AddSubgroup.mem_comap, hg]
  constructor
  · rintro ⟨ψ, hψ⟩
    obtain ⟨φ, hφ⟩ := freeTuples x
    refine ⟨φ.coprod ψ, ?_, ?_⟩
    · ext i
      change φ (u i) + ψ 0 = x i
      rw [map_zero, add_zero]
      exact congrFun hφ i
    · intro i
      have hh : φ ∘ u = x := hφ
      have he : φ (intMat M u i) = ψ (g i) := by
        have hh2 : φ ∘ intMat M u = ψ ∘ g := by rw [commute, hh, hψ]
        exact congrFun hh2 i
      change φ (intMat M u i) + ψ (-g i) = 0
      simp [he]
  · rintro ⟨φ, rfl, hφ⟩
    refine ⟨φ.comp (LinearMap.inr ℤ F G), ?_⟩
    let ψ := φ.comp (LinearMap.inl ℤ F G)
    change _ = intMat M (ψ ∘ u)
    rw [← commute]
    ext i
    change φ (0, g i) = φ (intMat M u i, 0)
    symm
    rw [← sub_eq_zero, ← map_sub]
    simpa using ‹∀ i, φ (intMat M u i, -g i) = 0› i

/-- On full/zero cuts every fixed expression, even with arbitrary nesting
of images and preimages, has a universal finitely generated witness group. -/
theorem scalarPresented (num : Numerator) (d : β → Prop) (f : Expr β b) :
    Presented (fun A _ => intEval num (scalar A d) f) := by
  induction f with
  | cut i =>
    by_cases h : d i
    · simpa [intEval, scalar, h] using (presentedFull (b := 1))
    · have eq : (fun A (_ : AddCommGroup A) => intEval num (scalar A d) (.cut i)) =
          (fun A (_ : AddCommGroup A) => (⊥ : AddSubgroup (Fin 1 → A))) := by
        funext A _
        ext x
        change x 0 ∈ scalar A d i ↔ x = 0
        simp only [scalar, if_neg h, AddSubgroup.mem_bot]
        exact ⟨fun hx => funext fun j => by rw [Subsingleton.elim j 0]; exact hx,
          fun hx => congrFun hx 0⟩
      rw [eq]
      exact presentedZero
  | zero => exact presentedZero
  | full => exact presentedFull
  | meet e f he hf => exact presentedMeet he hf
  | join e f he hf => exact presentedJoin he hf
  | push M e he => exact presentedPush he (num M)
  | pull M e he => exact presentedPull he (num M)

theorem presentedBefore {T : Pattern b} (hT : Presented T) (k : Fin b) :
    Presented (fun A _ => before (T A) k.val) := by
  obtain ⟨G, _, _, g, hg⟩ := hT
  apply impose g (fun j : {j : Fin b // j < k} => g j.val)
  intro A _ x
  change (x ∈ T A ∧ _) ↔ _
  rw [hg]
  constructor
  · rintro ⟨⟨φ,rfl⟩,hz⟩
    exact ⟨φ,rfl,fun j => hz j j.2⟩
  · rintro ⟨φ,rfl,hφ⟩
    exact ⟨⟨φ,rfl⟩,fun j hj => hφ ⟨j,hj⟩⟩

def survives (T : Pattern b) (k : Fin b) :=
  ∃ y ∈ before (T ℤ) k.val, y k ≠ 0

def Controls (T : Pattern b) (k : Fin b) (d : ℤ) : Prop :=
  (survives T k → ∃ c : Fin b → ℤ, c k = d ∧
    ∀ (A : Type) [AddCommGroup A] (w : A),
      (fun j => c j • w) ∈ before (T A) k.val) ∧
  (¬survives T k → ∀ (A : Type) [AddCommGroup A] (x : Fin b → A),
    x ∈ before (T A) k.val → d • x k = 0)

/-- For a fixed test one nonzero integer works over every abelian group.
A live pivot can lift every multiple by this integer, and a dead pivot
can only take values killed by the same integer. -/
theorem dichotomy {T : Pattern b} (hT : Presented T) (k : Fin b) :
    ∃ d : ℤ, d ≠ 0 ∧ Controls T k d := by
  obtain ⟨G, _, _, g, hg⟩ := presentedBefore hT k
  rcases separate (g k) with ⟨φ,hφ⟩ | ⟨d,hd,hgk⟩
  · have h : survives T k := ⟨_, (hg ℤ _).mpr ⟨φ,rfl⟩, hφ⟩
    refine ⟨_, hφ, fun _ => ⟨φ ∘ g, rfl, ?_⟩, fun hn => False.elim (hn h)⟩
    intro A _ w
    exact (hg A _).mpr ⟨φ.smulRight w, rfl⟩
  · have lifts (A : Type) [AddCommGroup A] (x : Fin b → A) (hx : x ∈ before (T A) k.val) :
        d • x k = 0 := by
      obtain ⟨φ, rfl⟩ := (hg A _).mp hx
      rw [Function.comp_apply, ← map_smul, hgk, map_zero]
    refine ⟨d, hd, ?_, fun _ => lifts⟩
    rintro ⟨x, hx, hn⟩
    exact False.elim ((mul_ne_zero hd hn) (lifts ℤ x hx))

end Presentation
end Graviterra.Seven.Independence

namespace Graviterra.Seven.Independence

variable {J β α : Type} {a b : ℕ}

theorem Controls.dvd {T : Pattern b} {k : Fin b} {d e : ℤ} (h : Controls T k d)
    (he : d ∣ e) : Controls T k e := by
  obtain ⟨u, rfl⟩ := he
  constructor
  · intro hS
    obtain ⟨c, rfl, hc⟩ := h.1 hS
    refine ⟨fun j => c j * u, rfl, ?_⟩
    intro A _ w
    simpa only [mul_smul] using hc A (u • w)
  · intro hn A _ x hx
    rw [mul_comm, mul_smul, h.2 hn A x hx, smul_zero]

/-- The fixed multiplier can be shared across all spectator bins. -/
theorem common [Fintype J] {T : J → Pattern b}
    (h : ∀ j, Presented (T j)) (k : Fin b) :
    ∃ m : ℤ, m ≠ 0 ∧ ∀ j, Controls (T j) k m := by
  choose d hd hc using fun j => dichotomy (h j) k
  exact ⟨∏ j, d j, Finset.prod_ne_zero_iff.mpr fun j _ => hd j,
    fun j => (hc j).dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))⟩

section Stage
variable {A B : Type} [AddCommGroup A]

def spectral (A : Type) [AddCommGroup A] (T : J → Pattern b) (tag : B → J) :
    AddSubgroup (Fin b → B → A) where
  carrier := {v | ∀ j, (fun k => v k j) ∈ T (tag j) A}
  zero_mem' := fun j => (T (tag j) A).zero_mem
  add_mem' hx hy := fun j => (T (tag j) A).add_mem (hx j) (hy j)
  neg_mem' hx := fun j => (T (tag j) A).neg_mem (hx j)

def scalarTest (num : Numerator) (d : β → J → Prop) (f : Expr β b) (j : J) :
    Pattern b :=
  fun A _ => intEval num (scalar A (fun i => d i j)) f

def spectator (A : Type) [AddCommGroup A] (d : β → J → Prop) (tag : B → J) (i : β) :
    AddSubgroup (B → A) :=
  products (fun j => scalar A (fun l => d l (tag j)) i)

theorem spectator_eval (num : Numerator) (d : β → J → Prop) (f : Expr β b) (tag : B → J) :
    intEval num (spectator A d tag) f = spectral A (scalarTest num d f) tag := by
  ext x
  exact intEval_products num (fun j => scalar A (fun i => d i (tag j))) f x

def intBox (S : AddSubgroup (Fin a → A)) (T : AddSubgroup (Fin b → A)) :
    AddSubgroup (Fin b → Fin a → A) where
  carrier := {x | (∀ k, x k ∈ S) ∧ ∀ i, (fun k => x k i) ∈ T}
  zero_mem' := ⟨fun _ => S.zero_mem, fun _ => T.zero_mem⟩
  add_mem' := by
    intro x y hx hy
    exact ⟨fun k => S.add_mem (hx.1 k) (hy.1 k), fun i => T.add_mem (hx.2 i) (hy.2 i)⟩
  neg_mem' := by
    intro x hx
    exact ⟨fun k => S.neg_mem (hx.1 k), fun i => T.neg_mem (hx.2 i)⟩

def allowed (A : Type) [AddCommGroup A] (U : B → Prop) : AddSubgroup (B → A) where
  carrier := {x | ∀ j, ¬U j → x j = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' hx hy := fun j hj => by simp [hx j hj, hy j hj]
  neg_mem' hx := fun j hj => by simp [hx j hj]

def limited (S : AddSubgroup (Fin a → B → A)) (U : B → Prop) :
    AddSubgroup (Fin a → B → A) where
  carrier := {x | x ∈ S ∧ inMask U x}
  zero_mem' := ⟨S.zero_mem, fun _ _ _ => rfl⟩
  add_mem' hx hy := ⟨S.add_mem hx.1 hy.1, fun j hj i => by simp [hx.2 j hj i, hy.2 j hj i]⟩
  neg_mem' hx := ⟨S.neg_mem hx.1, fun j hj i => by simp [hx.2 j hj i]⟩

def scaled (m : ℤ) (X Y : AddSubgroup A) : Prop :=
  ∀ x ∈ X, m • x ∈ Y

variable (T : J → Pattern b) (tag : B → J) (k : Fin b) (m : ℤ)
  (hc : ∀ j, Controls (T j) k m)

def live (j : B) : Prop := survives (T (tag j)) k

include hc in
theorem pivotBound :
    scaled m (valueAt (spectral A T tag) k) (allowed A (live T tag k)) := by
  rintro _ ⟨x,hx,rfl⟩ j hj
  apply (hc (tag j)).2 hj A (fun l => x l j)
  exact ⟨hx.1 j, fun i hi => congrFun (hx.2 i hi) j⟩

include hc in
theorem commonLift :
    ∃ c : B → Fin b → ℤ, (∀ j, live T tag k j → c j k = m) ∧
      ∀ j (A : Type) [AddCommGroup A] (w : A),
        (fun l => c j l • w) ∈ before (T (tag j) A) k.val := by
  have h (j : B) : ∃ c : Fin b → ℤ, (live T tag k j → c k = m) ∧
      ∀ (A : Type) [AddCommGroup A] (w : A),
        (fun l => c l • w) ∈ before (T (tag j) A) k.val := by
    by_cases hj : live T tag k j
    · obtain ⟨c,hk,hw⟩ := (hc (tag j)).1 hj
      exact ⟨c, fun _ => hk, hw⟩
    · refine ⟨0, fun h => False.elim (hj h), ?_⟩
      intro A _ w
      simp only [Pi.zero_apply, zero_smul]
      exact AddSubgroup.zero_mem _
  choose c h₁ h₂ using h
  exact ⟨c,h₁,h₂⟩

include hc in
theorem pivotLift :
    scaled m (allowed A (live T tag k)) (valueAt (spectral A T tag) k) := by
  obtain ⟨c,hk,hw⟩ := commonLift T tag k m hc
  intro x hx
  refine ⟨fun l j => c j l • x j, ⟨fun j => (hw j A _).1, ?_⟩, ?_⟩
  · intro l hl
    exact funext fun j => (hw j A _).2 l hl
  · ext j
    change c j k • x j = m • x j
    by_cases hj : live T tag k j
    · rw [hk j hj]
    · simp [hx j hj]

variable (num : Numerator) (C : α → AddSubgroup A) (e : Expr α a)

include hc in
theorem boxBound :
    scaled m (valueAt (intBox (intEval num (copies B ∘ C) e) (spectral A T tag)) k)
      (limited (intEval num (copies B ∘ C) e) (live T tag k)) := by
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨AddSubgroup.zsmul_mem _ (hx.1.1 k) m, fun j hj i => ?_⟩
  apply (hc (tag j)).2 hj A (fun l => x l i j)
  exact ⟨hx.1.2 i j, fun l hl => congrFun (congrFun (hx.2 l hl) i) j⟩

include hc in
theorem boxLift :
    scaled m (limited (intEval num (copies B ∘ C) e) (live T tag k))
      (valueAt (intBox (intEval num (copies B ∘ C) e) (spectral A T tag)) k) := by
  obtain ⟨c,hk,hw⟩ := commonLift T tag k m hc
  intro x hx
  refine ⟨fun l i j => c j l • x i j,
    ⟨⟨?_, fun i j => (hw j A (x i j)).1⟩, ?_⟩, ?_⟩
  · intro l
    apply (intEval_copies num C e _).mpr
    intro j
    exact (intEval num C e).zsmul_mem ((intEval_copies num C e x).mp hx.1 j) (c j l)
  · intro l hl
    exact funext fun i => funext fun j => (hw j A _).2 l hl
  · ext i j
    change c j k • x i j = m • x i j
    by_cases hj : live T tag k j
    · rw [hk j hj]
    · simp [hx.2 j hj i]

end Stage
end Graviterra.Seven.Independence

namespace Graviterra.Seven.Independence
open Filter
open scoped Topology

variable {a b : ℕ}

section Error
variable {V : Type} [AddCommGroup V] (m : ℤ)

/-- Record the image and the difference from a chosen representative.
Injectivity bounds the loss without assuming a free or cyclic group. -/
theorem scaledBound [Finite V] {X Y : AddSubgroup V} (h : scaled m X Y) :
    Nat.card X ≤ Nat.card Y * Nat.card {v : V // m • v = 0} := by
  classical
  let K := {v : V // m • v = 0}
  let f : X → Y := fun x => ⟨m • x.val, h _ x.2⟩
  have rep (y : Y) : ∃ v : V, (∃ x : X, f x = y) → m • v = y.val := by
    by_cases hy : ∃ x : X, f x = y
    · obtain ⟨x,rfl⟩ := hy
      exact ⟨x.val,fun _ => rfl⟩
    · exact ⟨0,fun u => False.elim (hy u)⟩
  choose r hr using rep
  let i : X → Y × K := fun x => (f x, ⟨x.val - r (f x), by
    rw [smul_sub, hr (f x) ⟨x,rfl⟩]
    exact sub_self _⟩)
  rw [← Nat.card_prod]
  apply Nat.card_le_card_of_injective i
  intro x y he
  have he₁ : f x = f y := congrArg Prod.fst he
  have he₂ : x.val - r (f x) = y.val - r (f y) := congrArg (fun z => z.2.val) he
  rw [he₁] at he₂
  exact Subtype.ext (sub_left_inj.mp he₂)

theorem logBound [Finite V] {X Y : AddSubgroup V} (h : scaled m X Y)
    (Z : Type) [Nonempty Z] [Finite Z] :
    normalized X Z ≤ normalized Y Z + normalized {v : V // m • v = 0} Z := by
  let K := {v : V // m • v = 0}
  haveI : Nonempty K := ⟨⟨0, smul_zero _⟩⟩
  have pos (U : Type) [Nonempty U] [Finite U] : (0 : ℝ) < Nat.card U := by
    exact_mod_cast Nat.card_pos
  have h₁ : (1 : ℝ) ≤ Nat.card Z := by
    exact_mod_cast Nat.card_pos (α := Z)
  have h₂ : (Nat.card X : ℝ) ≤ Nat.card Y * Nat.card K := by
    exact_mod_cast scaledBound m h
  unfold normalized
  rw [← add_div, ← Real.log_mul (pos Y).ne' (pos K).ne']
  exact div_le_div_of_nonneg_right (Real.log_le_log (pos X) h₂) (Real.log_nonneg h₁)

def splitKernel (a : ℕ) : {x : Fin a → V // m • x = 0} ≃
    (Fin a → {v : V // m • v = 0}) where
  toFun x i := ⟨x.val i, congrFun x.2 i⟩
  invFun y := ⟨fun i => (y i).val, funext fun i => (y i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem kernelPower (a : ℕ) :
    normalized {x : Fin a → V // m • x = 0} V =
      (a : ℝ) * normalized {v : V // m • v = 0} V := by
  unfold normalized
  rw [Nat.card_congr (splitKernel m a), Nat.card_fun, Nat.cast_pow, Real.log_pow,
    Nat.card_fin, mul_div_assoc]

end Error

section Limit
variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Finite (V n)]
    {Z : ℕ → Type} [∀ n, Nonempty (Z n)] [∀ n, Finite (Z n)] {F : Filter ℕ}

theorem negligible (m : ℤ)
    (small : Tendsto (fun n => normalized {x : V n // m • x = 0} (Z n)) F (𝓝 0))
    (X Y : ∀ n, AddSubgroup (V n))
    (hu : ∀ n, scaled m (X n) (Y n)) (hl : ∀ n, scaled m (Y n) (X n)) :
    Tendsto (fun n => normalized (X n) (Z n) - normalized (Y n) (Z n)) F (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa only [neg_zero] using small.neg) small ?_ ?_
  · intro n
    have h := logBound m (hl n) (Z n)
    linarith
  · intro n
    have h := logBound m (hu n) (Z n)
    linarith

omit [∀ n, Nonempty (Z n)] [∀ n, Finite (Z n)] in
theorem approximatePivots (T : ∀ n, AddSubgroup (Fin b → V n))
    (Y : ∀ n, Fin b → AddSubgroup (V n))
    (he : ∀ k, Tendsto (fun n => normalized (valueAt (T n) k) (Z n) -
      normalized (Y n k) (Z n)) F (𝓝 0)) :
    Tendsto (fun n => normalized (T n) (Z n) - ∑ k, normalized (Y n k) (Z n))
      F (𝓝 0) := by
  have h := tendsto_finset_sum Finset.univ (fun k _ => he k)
  simpa only [finiteRankSum, Finset.sum_sub_distrib, Finset.sum_const_zero] using h

end Limit

section Assembly
variable {A B α : Type} [AddCommGroup A] [Finite B]

def allowedEquiv (U : B → Prop) : allowed A U ≃ active A U where
  toFun x := ⟨fun _ => x.val, fun j hj _ => x.2 j hj⟩
  invFun x := ⟨x.val 0, fun j hj => x.2 j hj 0⟩
  left_inv _ := rfl
  right_inv x := Subtype.ext (funext fun i => by
    change x.val 0 = x.val i
    rw [Subsingleton.elim i 0])

theorem limitedMass (num : Numerator) (C : α → AddSubgroup A) (e : Expr α a) (U : B → Prop) :
    normalized (limited (intEval num (copies B ∘ C) e) U) (B → A) =
      normalized (intEval num (copies B ∘ C) e) (B → A) *
        normalized (allowed A U) (B → A) := by
  unfold normalized
  rw [Nat.card_congr (allowedEquiv U)]
  exact copiedMass num C e U

end Assembly
end Graviterra.Seven.Independence

namespace Graviterra.Seven.Independence
open Filter
open scoped Topology

variable {A B : ℕ → Type} [∀ n, AddCommGroup (A n)]
    [∀ n, Finite (A n)] [∀ n, Finite (B n)] {F : Filter ℕ}
    {J α β : Type} [Fintype J] {a b : ℕ}

/-- Direct finite-stage route to the exact independence identity. No rank
hypothesis on intersections, on pivots, or on the box is needed. The two
separate input ranks converge and fixed integer kernels have vanishing
normalized length. The same statement works for arbitrary finite abelian
groups in the plane, and does not require the bins to have limiting masses. -/
theorem independentLimit
    (num : Numerator) (D : ∀ n, α → AddSubgroup (A n)) (d : β → J → Prop)
    (tag : ∀ n, B n → J) (e : Expr α a) (f : Expr β b)
    (small : ∀ m : ℤ, m ≠ 0 →
      Tendsto (fun n => normalized {x : B n → A n // m • x = 0} (B n → A n)) F (𝓝 0))
    {s t : ℝ}
    (hs : Tendsto (fun n => normalized
      (intEval num (copies (B n) ∘ D n) e) (B n → A n)) F (𝓝 s))
    (ht : Tendsto (fun n => normalized
      (intEval num (spectator (A n) d (tag n)) f) (B n → A n)) F (𝓝 t)) :
    Tendsto (fun n => normalized
      (intBox (intEval num (copies (B n) ∘ D n) e)
         (intEval num (spectator (A n) d (tag n)) f))
      (B n → A n)) F (𝓝 (s * t)) := by
  let T := scalarTest num d f
  have hp (j : J) : Presented (T j) := scalarPresented num (fun i => d i j) f
  let S := fun n => intEval num (copies (B n) ∘ D n) e
  let R := fun n => spectral (A n) T (tag n)
  let U := fun n k => live T (tag n) k
  let p := fun n => ∑ k, normalized (allowed (A n) (U n k)) (B n → A n)
  have ht' : Tendsto (fun n => normalized (R n) (B n → A n)) F (𝓝 t) := by
    simp_rw [spectator_eval] at ht
    exact ht
  have delta : Tendsto (fun n => normalized (R n) (B n → A n) - p n) F (𝓝 0) := by
    apply approximatePivots R (fun n k => allowed (A n) (U n k))
    intro k
    obtain ⟨m, hm, hc⟩ := common hp k
    exact negligible m (small m hm) _ _
      (fun n => pivotBound T (tag n) k m hc) (fun n => pivotLift T (tag n) k m hc)
  have htU : Tendsto p F (𝓝 t) := by
    simpa only [sub_zero, sub_sub_cancel] using ht'.sub delta
  have deltaBox : Tendsto (fun n => normalized (intBox (S n) (R n)) (B n → A n) -
      ∑ k, normalized (limited (S n) (U n k)) (B n → A n)) F (𝓝 0) := by
    apply approximatePivots (fun n => intBox (S n) (R n)) (fun n k => limited (S n) (U n k))
    intro k
    obtain ⟨m, hm, hc⟩ := common hp k
    have hsmall : Tendsto (fun n => normalized
        {x : Fin a → B n → A n // m • x = 0} (B n → A n)) F (𝓝 0) := by
      simp_rw [kernelPower]
      simpa only [mul_zero] using (small m hm).const_mul (a : ℝ)
    exact negligible m hsmall _ _
      (fun n => boxBound T (tag n) k m hc num (D n) e)
      (fun n => boxLift T (tag n) k m hc num (D n) e)
  have hsum : Tendsto (fun n => ∑ k, normalized (limited (S n) (U n k)) (B n → A n))
      F (𝓝 (s*t)) := by
    apply (hs.mul htU).congr
    intro n
    simp only [p, S, Finset.mul_sum, limitedMass]
  simp_rw [spectator_eval]
  simpa only [zero_add, sub_add_cancel] using deltaBox.add hsum

end Graviterra.Seven.Independence

#print axioms Graviterra.Seven.Independence.scalarPresented
#print axioms Graviterra.Seven.Independence.dichotomy
#print axioms Graviterra.Seven.Independence.common
#print axioms Graviterra.Seven.Independence.boxBound
#print axioms Graviterra.Seven.Independence.boxLift
#print axioms Graviterra.Seven.Independence.negligible
#print axioms Graviterra.Seven.Independence.independentLimit

namespace Graviterra.Seven.Independence
variable {a b : ℕ}

/-- Use the least common multiple of the denominators over the entire matrix. -/
def denominator (M : Fin b → Fin a → ℚ) : ℕ :=
  (Matrix.of M).den

def clearDenoms : Numerator := fun M => (Matrix.of M).num

theorem denominator_ne_zero (M : Fin b → Fin a → ℚ) : denominator M ≠ 0 :=
  (Matrix.of M).den_ne_zero

theorem clearDenoms_eq (M : Fin b → Fin a → ℚ) (j : Fin b) (i : Fin a) :
    (clearDenoms M j i : ℚ) = (denominator M : ℚ) * M j i := by
  rw [mul_comm]
  exact (div_eq_iff (Nat.cast_ne_zero.mpr (denominator_ne_zero M))).mp
    ((Matrix.of M).num_div_den j i)

theorem clearDenoms_matrix {W : Type} [AddCommGroup W] [Module ℚ W]
    (M : Fin b → Fin a → ℚ) (x : Fin a → W) :
    intMat (clearDenoms M) x = (denominator M : ℚ) • matrix M x := by
  ext j
  simp only [intMat, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.smul_apply,
    matrix, LinearMap.coe_mk, AddHom.coe_mk, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Int.cast_smul_eq_zsmul ℚ, clearDenoms_eq, mul_smul]

end Graviterra.Seven.Independence

#print axioms Graviterra.Seven.Independence.denominator_ne_zero
#print axioms Graviterra.Seven.Independence.clearDenoms_matrix

/-! # Common additive changes of basis before taking ranks -/
namespace Graviterra.Seven.Independence
variable {A A' α β : Type} [AddCommGroup A] [AddCommGroup A'] {a b : ℕ}

theorem intMat_natural (g : A →+ A') (M : Fin b → Fin a → ℤ) (x : Fin a → A) :
    intMat M (g ∘ x) = g ∘ intMat M x := by
  ext j
  simp [intMat, Function.comp_def, map_sum]

/-- Functoriality holds even for a map that need not be invertible. -/
theorem intEval_forward (num : Numerator) (g : A →+ A')
    (D : α → AddSubgroup A) (D' : α → AddSubgroup A')
    (hg : ∀ i v, v ∈ D i → g v ∈ D' i) (e : Expr α a)
    {x : Fin a → A} (hx : x ∈ intEval num D e) :
    g ∘ x ∈ intEval num D' e := by
  induction e with
  | cut i => exact hg i _ hx
  | zero =>
    change x = 0 at hx
    change g ∘ x = 0
    ext j
    simp [hx]
  | full => trivial
  | meet e f he hf => exact ⟨he hx.1,hf hx.2⟩
  | join e f he hf =>
    rw [intEval,AddSubgroup.mem_sup] at hx ⊢
    obtain ⟨u,hu,v,hv,rfl⟩ := hx
    exact ⟨_,he hu,_,hf hv,by ext j; simp⟩
  | push M e he =>
    rw [intEval,AddSubgroup.mem_map] at hx ⊢
    obtain ⟨y,hy,rfl⟩ := hx
    exact ⟨_,he hy,intMat_natural g _ y⟩
  | pull M e he =>
    rw [intEval,AddSubgroup.mem_comap,intMat_natural]
    exact he hx

theorem intEval_transport (num : Numerator) (E : A ≃+ A') (D : α → AddSubgroup A)
    (e : Expr α a) (x : Fin a → A) :
    E ∘ x ∈ intEval num (fun i => (D i).map E.toAddMonoidHom) e ↔ x ∈ intEval num D e := by
  let D' := fun i => (D i).map E.toAddMonoidHom
  constructor
  · intro h
    have back : ∀ i v, v ∈ D' i → E.symm.toAddMonoidHom v ∈ D i := by
      rintro i _ ⟨v,hv,rfl⟩
      change E.symm (E v) ∈ D i
      rwa [E.symm_apply_apply]
    have k := intEval_forward num E.symm.toAddMonoidHom D' D back e h
    have eq : E.symm.toAddMonoidHom ∘ (E ∘ x) = x := funext fun i => E.symm_apply_apply _
    rwa [eq] at k
  · exact intEval_forward num E.toAddMonoidHom D D' (fun _ _ h => ⟨_,h,rfl⟩) e

theorem intEval_card (num : Numerator) (E : A ≃+ A') (D : α → AddSubgroup A)
    (e : Expr α a) :
    Nat.card (intEval num (fun i => (D i).map E.toAddMonoidHom) e) =
      Nat.card (intEval num D e) := by
  symm
  apply Nat.card_congr
  exact Equiv.subtypeEquiv (Equiv.piCongrRight (fun _ : Fin a => E.toEquiv))
    (fun x => (intEval_transport num E D e x).symm)

/-- The same ambient equivalence acts on every row and column. -/
theorem intBox_card (num : Numerator) (E : A ≃+ A') (D : α → AddSubgroup A)
    (C : β → AddSubgroup A) (e : Expr α a) (f : Expr β b) :
    Nat.card (intBox (intEval num (fun i => (D i).map E.toAddMonoidHom) e)
      (intEval num (fun j => (C j).map E.toAddMonoidHom) f)) =
      Nat.card (intBox (intEval num D e) (intEval num C f)) := by
  symm
  apply Nat.card_congr
  refine Equiv.subtypeEquiv (Equiv.piCongrRight (fun _ : Fin b =>
    Equiv.piCongrRight (fun _ : Fin a => E.toEquiv))) ?_
  intro x
  exact and_congr (forall_congr' (fun j => (intEval_transport num E D e (x j)).symm))
    (forall_congr' (fun i => (intEval_transport num E C f (fun j => x j i)).symm))

#print axioms intEval_transport
#print axioms intEval_card
#print axioms intBox_card
end Graviterra.Seven.Independence

namespace Graviterra.Seven.Independence

open Filter Graviterra.SmallImage
variable {b : ℕ → ℕ} (pos : ∀ n, 1 ≤ b n) (F : Filter ℕ) (O E : ℕ → Type)
    [∀ n, Finite (O n)] [∀ n, AddCommGroup (E n)]

section Tuple
variable (ι : Type) [Fintype ι]

def tupleMap :
    SmallImage.Space F b pos O (fun n => ι → E n) →+ (ι → SmallImage.Space F b pos O E) where
  toFun x i := descend pos (fun n => Pi.evalAddMonoidHom (fun _ : ι => E n) i) F O x
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

omit [Fintype ι] in
theorem tupleMap_project (f : Raw O (fun n => ι → E n)) (i : ι) :
    tupleMap pos F O E ι (project pos F O _ f) i =
      project pos F O E (fun n w => f n w i) := rfl

open scoped Classical in
def pick (A : Type) [AddCommGroup A] (i : ι) : A →+ (ι → A) where
  toFun x j := if i = j then x else 0
  map_zero' := by ext; simp
  map_add' := by intros; ext j; by_cases h : i = j <;> simp [h]

theorem tupleMap_bijective : Function.Bijective (tupleMap pos F O E ι) := by
  classical
  let p := project pos F O (fun n => ι → E n)
  let q := project pos F O E
  let t := tupleMap pos F O E ι
  let ins := fun i => descend pos (fun n => pick ι (E n) i) F O
  have h (x : SmallImage.Space F b pos O (fun n => ι → E n)) :
      ∑ i, ins i (t x i) = x := by
    obtain ⟨f, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    let v := fun i => (fun n w => pick ι (E n) i (f n w i) : Raw O (fun n => ι → E n))
    change ∑ i, p (v i) = p f
    rw [← map_sum]
    congr 1
    ext n w j
    simp [v, Finset.sum_apply, pick]
  constructor
  · intro x y he
    change t x = t y at he
    exact (h x).symm.trans (by rw [he, h])
  · intro x
    choose f hf using fun i => QuotientAddGroup.mk'_surjective
      (SmallImage.negligible F b pos O E) (x i)
    exact ⟨p (fun n w i => f i n w), funext hf⟩

/-- Realization commutes with any fixed finite power. Its inverse expands a
tuple as the sum of coordinate insertions, without comparing cardinalities. -/
def tuple : SmallImage.Space F b pos O (fun n => ι → E n) ≃+
    (ι → SmallImage.Space F b pos O E) :=
  AddEquiv.ofBijective _ (tupleMap_bijective pos F O E ι)

theorem tuple_project (f : Raw O (fun n => ι → E n)) (i : ι) :
    tuple pos F O E ι (project pos F O _ f) i =
      project pos F O E (fun n w => f n w i) := rfl

end Tuple

variable {E} {ι : Type} [Fintype ι]

def tupleHat (U : ∀ n, AddSubgroup (ι → E n)) :
    AddSubgroup (ι → SmallImage.Space F b pos O E) :=
  (imageGroup pos F O U).map (tuple pos F O E ι).toAddMonoidHom

theorem tuple_mem (U : ∀ n, AddSubgroup (ι → E n))
    (v : SmallImage.Space F b pos O (fun n => ι → E n)) :
    tuple pos F O E ι v ∈ tupleHat pos F O U ↔ v ∈ imageGroup pos F O U := by
  constructor
  · rintro ⟨w, hw, he⟩
    exact (tuple pos F O E ι).injective he ▸ hw
  · exact fun h => ⟨v, h, rfl⟩

theorem tupleHat_iff (U : ∀ n, AddSubgroup (ι → E n))
    (v : ι → SmallImage.Space F b pos O E) :
    v ∈ tupleHat pos F O U ↔ (tuple pos F O E ι).symm v ∈ imageGroup pos F O U := by
  rw [← tuple_mem, AddEquiv.apply_symm_apply]

theorem tupleHat_inf (U V : ∀ n, AddSubgroup (ι → E n)) :
    tupleHat pos F O (fun n => U n ⊓ V n) = tupleHat pos F O U ⊓ tupleHat pos F O V := by
  ext v
  rw [AddSubgroup.mem_inf, tupleHat_iff, tupleHat_iff, tupleHat_iff,
      SmallImage.meet, AddSubgroup.mem_inf]

theorem tupleHat_sup (U V : ∀ n, AddSubgroup (ι → E n)) :
    tupleHat pos F O (fun n => U n ⊔ V n) = tupleHat pos F O U ⊔ tupleHat pos F O V := by
  unfold tupleHat
  rw [SmallImage.join, AddSubgroup.map_sup]

theorem tupleHat_top :
    tupleHat pos F O (fun n => (⊤ : AddSubgroup (ι → E n))) = ⊤ := by
  apply top_unique
  intro v _
  rw [tupleHat_iff]
  obtain ⟨f, he⟩ := QuotientAddGroup.mk'_surjective _ ((tuple pos F O E ι).symm v)
  exact ⟨f,fun _ _ => trivial,he⟩

theorem tupleHat_bot :
    tupleHat pos F O (fun n => (⊥ : AddSubgroup (ι → E n))) = ⊥ := by
  apply le_bot_iff.mp
  rintro _ ⟨_,⟨f,hf,rfl⟩,rfl⟩
  have h : f = 0 := funext fun n => funext fun w => hf n w
  simp [h]

variable {a c : ℕ}

theorem tupleIntMat (M : Fin c → Fin a → ℤ)
    (v : SmallImage.Space F b pos O (fun n => Fin a → E n)) :
    tuple pos F O E (Fin c)
        (descend pos (fun n => (intMat M : (Fin a → E n) →+ (Fin c → E n))) F O v) =
      intMat M (tuple pos F O E (Fin a) v) := by
  obtain ⟨f, rfl⟩ := QuotientAddGroup.mk'_surjective _ v
  ext j
  let g := fun i => (fun n w => f n w i : Raw O E)
  change project pos F O E (fun n w => ∑ i, M j i • f n w i) =
    ∑ i, M j i • project pos F O E (g i)
  simp_rw [← map_zsmul, ← map_sum]
  congr 1
  ext n w
  simp [g, Finset.sum_apply]

theorem tupleHat_push (M : Fin c → Fin a → ℤ) (U : ∀ n, AddSubgroup (Fin a → E n)) :
    tupleHat pos F O (fun n => (U n).map (intMat M)) =
      (tupleHat pos F O U).map (intMat M) := by
  unfold tupleHat
  rw [← SmallImage.direct, AddSubgroup.map_map, AddSubgroup.map_map]
  congr 1
  exact AddMonoidHom.ext (tupleIntMat pos F O M)

theorem tupleHat_pull (M : Fin c → Fin a → ℤ) (U : ∀ n, AddSubgroup (Fin c → E n)) :
    tupleHat pos F O (fun n => (U n).comap (intMat M)) =
      (tupleHat pos F O U).comap (intMat M) := by
  ext x
  obtain ⟨v,rfl⟩ := (tuple pos F O E (Fin a)).surjective x
  rw [tuple_mem, ← SmallImage.inverse, AddSubgroup.mem_comap, AddSubgroup.mem_comap,
      ← tupleIntMat, tuple_mem]

theorem tupleHat_cut (U : ∀ n, AddSubgroup (E n))
    (x : Fin 1 → SmallImage.Space F b pos O E) :
    x ∈ tupleHat pos F O (fun n => (U n).comap (Pi.evalAddMonoidHom (fun _ : Fin 1 => E n) (0 : Fin 1))) ↔
      x 0 ∈ imageGroup pos F O U := by
  obtain ⟨v,rfl⟩ := (tuple pos F O E (Fin 1)).surjective x
  rw [tuple_mem, ← SmallImage.inverse]
  rfl


section Scalar
variable {W : Type} [AddCommGroup W] [Module ℚ W]

theorem castPush (M : Fin c → Fin a → ℚ) (S : Space W a) :
    S.toAddSubgroup.map (intMat (clearDenoms M)) = (S.map (matrix M)).toAddSubgroup := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [clearDenoms_matrix]
    exact ⟨_, S.smul_mem (denominator M : ℚ) hx, map_smul _ _ _⟩
  · rintro ⟨x,hx,rfl⟩
    have hd : (denominator M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (denominator_ne_zero M)
    refine ⟨_, S.smul_mem (denominator M : ℚ)⁻¹ hx, ?_⟩
    rw [clearDenoms_matrix, map_smul, smul_inv_smul₀ hd]

theorem castPull (M : Fin c → Fin a → ℚ) (S : Space W c) :
    S.toAddSubgroup.comap (intMat (clearDenoms M)) = (S.comap (matrix M)).toAddSubgroup := by
  ext x
  change intMat (clearDenoms M) x ∈ S ↔ matrix M x ∈ S
  rw [clearDenoms_matrix]
  have hd : (denominator M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (denominator_ne_zero M)
  exact S.smul_mem_iff hd

theorem castJoin (S T : Space W a) :
    S.toAddSubgroup ⊔ T.toAddSubgroup = (S ⊔ T).toAddSubgroup := by
  ext v
  rw [AddSubgroup.mem_sup]
  exact Submodule.mem_sup.symm

end Scalar

variable [∀ n, Finite (E n)] {α : Type}

/-- Every finite rational matrix test is realized by the corresponding
integer test on all stages. The quotient permits sparse corrections for
inverse images and intersections. -/
theorem tupleHat_eval (h : SmallKernels F b E) (D : ∀ n, α → AddSubgroup (E n))
    (e : Expr α a) :
    letI := rational (O := O) pos h
    tupleHat pos F O (fun n => intEval clearDenoms (D n) e) =
      (eval (fun i => hat pos h O (fun n => D n i)) e).toAddSubgroup := by
  letI := rational (O := O) pos h
  induction e with
  | cut i =>
    ext x
    exact tupleHat_cut pos F O (fun n => D n i) x
  | zero => exact tupleHat_bot pos F O
  | full => exact tupleHat_top pos F O
  | meet e f he hf =>
    simp only [intEval, tupleHat_inf, he, hf, eval]
    rfl
  | join e f he hf =>
    simp only [intEval, tupleHat_sup, he, hf, eval, castJoin]
  | push M e he =>
    simp only [intEval, tupleHat_push, he, eval, castPush]
  | pull M e he =>
    simp only [intEval, tupleHat_pull, he, eval, castPull]

end Graviterra.Seven.Independence

#print axioms Graviterra.Seven.Independence.tuple
#print axioms Graviterra.Seven.Independence.tupleIntMat
#print axioms Graviterra.Seven.Independence.tupleHat_eval
end

namespace Graviterra.Seven.Independence
open Filter SmallImage
open scoped Topology

variable (I B : ℕ → Type) [∀ n, Finite (I n)] [∀ n, Finite (B n)]
    [∀ n, Nonempty (I n)] [∀ n, Nonempty (B n)]

abbrev SplitStage (n : ℕ) := B n → Stage I n
noncomputable abbrev mass (n : ℕ) := Nat.card (SplitStage I B n)

theorem mass_gt {F : Filter ℕ} (hF : F ≤ atTop) : ∀ᶠ n in F, 1 < mass I B n := by
  filter_upwards [hF (eventually_ge_atTop 1)] with n hn
  unfold mass SplitStage Stage
  rw [Nat.card_fun,Nat.card_fun,Nat.card_zmod]
  have h₁ : 0 < Nat.card (I n) := Nat.card_pos
  have h₂ : 0 < Nat.card (B n) := Nat.card_pos
  exact one_lt_pow₀ (one_lt_pow₀ (one_lt_pow₀ (by decide) (by omega)) h₁.ne') h₂.ne'

omit [∀ n, Nonempty (I n)] [∀ n, Nonempty (B n)] in
theorem splitSmall {F : Filter ℕ} (hF : F ≤ atTop) :
    SmallKernels F (mass I B) (SplitStage I B) := by
  intro k hk j
  filter_upwards [kernels I hF k hk j] with n hn
  let K := (nsmulAddMonoidHom k : Stage I n →+ Stage I n).ker
  let t : (nsmulAddMonoidHom k : SplitStage I B n →+ SplitStage I B n).ker →
      (B n → K) := fun x i => ⟨x.val i, congrFun (show k • x.val = 0 from x.property) i⟩
  have inj : Function.Injective t :=
    fun x y e => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun e i))
  apply (Nat.pow_le_pow_left (Nat.card_le_card_of_injective _ inj) j).trans
  unfold mass SplitStage
  rw [Nat.card_fun,Nat.card_fun,← pow_mul,Nat.mul_comm,pow_mul]
  exact Nat.pow_le_pow_left hn _

variable {J α β : Type} [Fintype J] {a b : ℕ}

/-- Exact adapted product for all finite expressions at once. No input
rank, output rank, negligible torsion or bin convergence hypotheses. -/
theorem exactProduct (F : Ultrafilter ℕ) (hF : (F : Filter ℕ) ≤ atTop)
    (num : Numerator) (D : ∀ n, α → AddSubgroup (Stage I n)) (d : β → J → Prop)
    (tag : ∀ n, B n → J) (e : Expr α a) (f : Expr β b) :
    let S := fun n => intEval num (copies (B n) ∘ D n) e
    let T := fun n => intEval num (spectator (Stage I n) d (tag n)) f
    ∃ s t : ℝ,
      Tendsto (fun n => normalized (S n) (SplitStage I B n)) F (𝓝 s) ∧
      Tendsto (fun n => normalized (T n) (SplitStage I B n)) F (𝓝 t) ∧
      Tendsto (fun n => normalized (intBox (S n) (T n)) (SplitStage I B n)) F (𝓝 (s*t)) := by
  intro S T
  have hgt := mass_gt I B hF
  have sz (r n : ℕ) : Nat.card (Fin r → SplitStage I B n) ≤ mass I B n ^ r := by
    rw [Nat.card_fun,Nat.card_fin]
  obtain ⟨s,_,hs⟩ := exists_rank F a hgt (sz a) S
  obtain ⟨t,_,ht⟩ := exists_rank F b hgt (sz b) T
  exact ⟨s,t,hs,ht,independentLimit num D d tag e f
    (torsion_rate (splitSmall I B hF) hgt) hs ht⟩

#print axioms exactProduct
end Graviterra.Seven.Independence
namespace Graviterra.Seven.Independence
open Filter SmallImage
noncomputable section
variable {r : ℕ → ℕ} (pos : ∀ n, 1 ≤ r n) (F : Filter ℕ) (O : ℕ → Type)
    {E : ℕ → Type} [∀ i, Finite (O i)] [∀ i, AddCommGroup (E i)]
    {a b : ℕ}

def rectangles (S : ∀ n, AddSubgroup (Fin a → E n)) (T : ∀ n, AddSubgroup (Fin b → E n)) :=
  fun n => intBox (S n) (T n)

def array (E : ℕ → Type) [∀ n, AddCommGroup (E n)] (a b : ℕ) :=
  fun (z : SmallImage.Space F r pos O (fun n => Fin b → Fin a → E n)) (j : Fin b) =>
    tuple pos F O E (Fin a) (tuple pos F O (fun n => Fin a → E n) (Fin b) z j)

theorem array_inj : Function.Injective (array pos F O E a b) := by
  intro x y e
  apply (tuple pos F O (fun n => Fin a → E n) (Fin b)).injective
  exact funext fun j => (tuple pos F O E (Fin a)).injective (congrFun e j)

theorem array_surjective : Function.Surjective (array pos F O E a b) := by
  intro v
  let t := tuple pos F O E (Fin a)
  let u := tuple pos F O (fun n => Fin a → E n) (Fin b)
  refine ⟨u.symm (fun j => t.symm (v j)), ?_⟩
  change (fun j => t (u (u.symm _) j)) = v
  simp only [AddEquiv.apply_symm_apply]
theorem tuple_rep {ι : Type} [Fintype ι] (U : ∀ n, AddSubgroup (ι → E n))
    (v : ι → SmallImage.Space F r pos O E) :
    v ∈ tupleHat pos F O U ↔
      ∃ f : Raw O (fun n => ι → E n), (∀ n w, f n w ∈ U n) ∧
        ∀ i, project pos F O E (fun n w => f n w i) = v i := by
  constructor
  · rintro ⟨_,⟨f,hf,rfl⟩,rfl⟩
    exact ⟨f,hf,fun _ => rfl⟩
  · rintro ⟨f,hf,h⟩
    exact ⟨_,⟨f,hf,rfl⟩,funext h⟩

/-- Actual row and column conditions in the quotient. The two families
of representatives need not agree at any individual finite stage. -/
theorem box_rep (S : ∀ n, AddSubgroup (Fin a → E n)) (T : ∀ n, AddSubgroup (Fin b → E n))
    (z : SmallImage.Space F r pos O (fun n => Fin b → Fin a → E n)) :
    z ∈ imageGroup pos F O (rectangles S T) ↔
    (∀ j, array pos F O E a b z j ∈ tupleHat pos F O S) ∧
    ∀ i, (fun j => array pos F O E a b z j i) ∈ tupleHat pos F O T := by
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact ⟨fun j => (tuple_rep pos F O S _).mpr
      ⟨fun n w => f n w j,fun n w => (hf n w).1 j,fun _ => rfl⟩,
      fun i => (tuple_rep pos F O T _).mpr
      ⟨fun n w j => f n w j i,fun n w => (hf n w).2 i,fun _ => rfl⟩⟩
  · rintro ⟨hs,ht⟩
    choose g hg eg using (fun j => (tuple_rep pos F O S _).mp (hs j))
    choose f hf ef using (fun i => (tuple_rep pos F O T _).mp (ht i))
    let R := fun n => intBox (S n) (⊤ : AddSubgroup (Fin b → E n))
    let C := fun n => intBox (⊤ : AddSubgroup (Fin a → E n)) (T n)
    have e : rectangles S T = fun n => R n ⊓ C n := by
      funext n
      ext x
      change (_ ∧ _) ↔ ((_ ∧ _) ∧ (_ ∧ _))
      exact ⟨fun h => ⟨⟨h.1,fun _ => trivial⟩,fun _ => trivial,h.2⟩,fun h => ⟨h.1.1,h.2.2⟩⟩
    rw [e,meet]
    constructor
    · refine ⟨fun n w j => g j n w, fun n w => ⟨fun j => hg j n w,fun _ => trivial⟩,?_⟩
      exact array_inj pos F O (funext fun j => funext (eg j))
    · refine ⟨fun n w j i => f i n w j, fun n w => ⟨fun _ => trivial,fun i => hf i n w⟩,?_⟩
      exact array_inj pos F O (funext fun j => funext fun i => ef i j)
#print axioms box_rep
end
end Graviterra.Seven.Independence

namespace Graviterra.Seven.Independence
open Filter SmallImage
open scoped Topology
noncomputable section
section Semantics
variable {r : ℕ → ℕ} (pos : ∀ n, 1 ≤ r n) (F : Filter ℕ) (O : ℕ → Type)
    (E : ℕ → Type) [∀ i, Finite (O i)] [∀ i, AddCommGroup (E i)] [∀ i, Finite (E i)]

/-- A rank for a predicate on the actual quotient. The last condition
makes the value independent of the chosen stage representatives. -/
def HasRank (P : SmallImage.Space F r pos O E → Prop) (u : ℝ) : Prop :=
  ∃ U : ∀ n, AddSubgroup (E n),
    (∀ z, z ∈ imageGroup pos F O U ↔ P z) ∧
    Tendsto (fun n => rate (Nat.card (U n)) (r n)) F (𝓝 u) ∧
    ∀ᶠ n in F, ∃ e : O n → U n, Function.Surjective e

theorem HasRank.unique [F.NeBot] (hr : ∀ᶠ n in F, 1 < r n)
    {P : SmallImage.Space F r pos O E → Prop} {u v : ℝ}
    (h : HasRank pos F O E P u) (g : HasRank pos F O E P v) : u = v := by
  obtain ⟨U,hu,x,m⟩ := h
  obtain ⟨V,hv,y,k⟩ := g
  have he : imageGroup pos F O U = imageGroup pos F O V := by ext z; rw [hu,hv]
  exact le_antisymm (rank_mono pos U V hr m he.le x y) (rank_mono pos V U hr k he.ge y x)
end Semantics

variable (I B : ℕ → Type) [∀ n, Finite (I n)] [∀ n, Finite (B n)]
    [∀ n, Nonempty (I n)] [∀ n, Nonempty (B n)]

abbrev Samples (n : ℕ) := Fin n → SplitStage I B n
omit [∀ n, Nonempty (I n)] [∀ n, Nonempty (B n)] in
lemma mass_pos (n : ℕ) : 1 ≤ mass I B n := Nat.card_pos

omit [∀ n, Nonempty (I n)] [∀ n, Nonempty (B n)] in
theorem enough {F : Filter ℕ} (hF : F ≤ atTop) {E : ℕ → Type} [∀ n, AddCommGroup (E n)]
    [∀ n, Finite (E n)] (k : ℕ) (h : ∀ n, Nat.card (E n) = mass I B n ^ k)
    (U : ∀ n, AddSubgroup (E n)) :
    ∀ᶠ n in F, ∃ e : Samples I B n → U n, Function.Surjective e := by
  classical
  filter_upwards [hF (eventually_ge_atTop k)] with n hn
  have bound : Nat.card (U n) ≤ Nat.card (Samples I B n) := by
    apply (Nat.card_le_card_of_injective _ (U n).subtype_injective).trans
    unfold Samples
    rw [h,Nat.card_fun,Nat.card_fin]
    exact Nat.pow_le_pow_right (show 0 < mass I B n from Nat.card_pos) hn
  letI := Fintype.ofFinite (U n)
  letI := Fintype.ofFinite (Samples I B n)
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at bound
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le bound
  exact ⟨Function.invFun e, (Function.leftInverse_invFun e.injective).surjective⟩

variable {J α β : Type} [Fintype J] {a b : ℕ}
set_option maxHeartbeats 1600000 in
/-- Exact rational box-product independence under a common plane / spectator splitting. -/
theorem rationalProduct (F : Ultrafilter ℕ) (hF : (F : Filter ℕ) ≤ atTop)
    (D : ∀ n, α → AddSubgroup (Stage I n)) (d : β → J → Prop)
    (tag : ∀ n, B n → J) (e : Expr α a) (f : Expr β b) :
    let O := Samples I B
    let E := SplitStage I B
    let p := mass_pos I B
    let h := splitSmall I B hF
    letI := rational (O := O) p h
    let S := eval (fun i => hat p h O (fun n => copies (B n) (D n i))) e
    let T := eval (fun i => hat p h O (fun n => spectator (Stage I n) d (tag n) i)) f
    ∃ s t : ℝ,
      HasRank p F O (fun n => Fin a → E n) (fun z => tuple p F O E (Fin a) z ∈ S) s ∧
      HasRank p F O (fun n => Fin b → E n) (fun z => tuple p F O E (Fin b) z ∈ T) t ∧
      HasRank p F O (fun n => Fin b → Fin a → E n)
        (fun z => array p F O E a b z ∈ box S T) (s*t) := by
  intro O E p h S T
  letI := rational (O := O) p h
  let P := fun n => copies (B n) ∘ D n
  let Q := fun n => spectator (Stage I n) d (tag n)
  let U := fun n => intEval clearDenoms (P n) e
  let V := fun n => intEval clearDenoms (Q n) f
  obtain ⟨s,t,hs,ht,hb⟩ := exactProduct I B F hF clearDenoms D d tag e f
  have su : tupleHat p F O U = S.toAddSubgroup := tupleHat_eval p F O h P e
  have tv : tupleHat p F O V = T.toAddSubgroup := tupleHat_eval p F O h Q f
  refine ⟨s,t,⟨U,?_,hs,?_⟩,⟨V,?_,ht,?_⟩,⟨rectangles U V,?_,hb,?_⟩⟩
  · intro z
    rw [← tuple_mem,su]
    rfl
  · apply enough I B hF a
    intro n
    rw [Nat.card_fun,Nat.card_fin]
  · intro z
    rw [← tuple_mem,tv]
    rfl
  · apply enough I B hF b
    intro n
    rw [Nat.card_fun,Nat.card_fin]
  · intro z
    rw [box_rep,su,tv]
    rfl
  · apply enough I B hF (a*b)
    intro n
    rw [Nat.card_fun,Nat.card_fin,Nat.card_fun,Nat.card_fin,pow_mul]

#print axioms HasRank.unique
#print axioms rationalProduct
end
end Graviterra.Seven.Independence

namespace Graviterra.Seven.Independence
open Filter SmallImage
open scoped Topology
noncomputable section
variable (K : ℕ → Type) [∀ n, Finite (K n)]
abbrev Points (n : ℕ) := Fin n → Stage K n
theorem ample {F : Filter ℕ} (hF : F ≤ atTop) {E : ℕ → Type} [∀ n, AddCommGroup (E n)]
    [∀ n, Finite (E n)] (k : ℕ) (h : ∀ n, Nat.card (E n) = size K n ^ k)
    (U : ∀ n, AddSubgroup (E n)) :
    ∀ᶠ n in F, ∃ e : Points K n → U n, Function.Surjective e := by
  classical
  filter_upwards [hF (eventually_ge_atTop k)] with n hn
  have bound : Nat.card (U n) ≤ Nat.card (Points K n) := by
    apply (Nat.card_le_card_of_injective _ (U n).subtype_injective).trans
    unfold Points
    rw [h,Nat.card_fun,Nat.card_fin]
    exact Nat.pow_le_pow_right (show 0 < size K n from Nat.card_pos) hn
  letI := Fintype.ofFinite (U n)
  letI := Fintype.ofFinite (Points K n)
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at bound
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le bound
  exact ⟨Function.invFun e, (Function.leftInverse_invFun e.injective).surjective⟩

variable (I B : ℕ → Type) [∀ n, Finite (I n)] [∀ n, Finite (B n)]
    [∀ n, Nonempty (I n)] [∀ n, Nonempty (B n)]

variable {J α β : Type} [Fintype J] {a b : ℕ}
set_option maxHeartbeats 1600000 in
/-- Product in a fixed ambient space after an arbitrary common additive equivalence. -/
theorem transportedProduct (F : Ultrafilter ℕ) (hF : (F : Filter ℕ) ≤ atTop)
    (L : ∀ n, SplitStage I B n ≃+ Stage K n)
    (D : ∀ n, α → AddSubgroup (Stage I n)) (d : β → J → Prop)
    (tag : ∀ n, B n → J) (e : Expr α a) (f : Expr β b) :
    let O := Points K
    let E := Stage K
    let p := size_pos K
    let h := kernels K hF
    letI := rational (O := O) p h
    let S := eval (fun i => hat p h O (fun n => (copies (B n) (D n i)).map (L n).toAddMonoidHom)) e
    let T := eval (fun i => hat p h O (fun n => (spectator (Stage I n) d (tag n) i).map (L n).toAddMonoidHom)) f
    ∃ s t : ℝ,
      HasRank p F O (fun n => Fin a → E n) (fun z => tuple p F O E (Fin a) z ∈ S) s ∧
      HasRank p F O (fun n => Fin b → E n) (fun z => tuple p F O E (Fin b) z ∈ T) t ∧
      HasRank p F O (fun n => Fin b → Fin a → E n)
        (fun z => array p F O E a b z ∈ box S T) (s*t) := by
  intro O E p h S T
  letI := rational (O := O) p h
  let P := fun n => copies (B n) ∘ D n
  let Q := fun n => spectator (Stage I n) d (tag n)
  let X := fun n i => (P n i).map (L n).toAddMonoidHom
  let Y := fun n i => (Q n i).map (L n).toAddMonoidHom
  let U := fun n => intEval clearDenoms (X n) e
  let V := fun n => intEval clearDenoms (Y n) f
  obtain ⟨s,t,hs,ht,hb⟩ := exactProduct I B F hF clearDenoms D d tag e f
  have su : tupleHat p F O U = S.toAddSubgroup := tupleHat_eval p F O h X e
  have tv : tupleHat p F O V = T.toAddSubgroup := tupleHat_eval p F O h Y f
  have card (n) : size K n = Nat.card (SplitStage I B n) := Nat.card_congr (L n).symm.toEquiv
  refine ⟨s,t,⟨U,?_,?_,?_⟩,⟨V,?_,?_,?_⟩,⟨rectangles U V,?_,?_,?_⟩⟩
  · intro z
    rw [← tuple_mem,su]
    rfl
  · apply hs.congr
    intro n
    simp only [U,X,card,intEval_card]
    rfl
  · apply ample K hF a
    intro n
    rw [Nat.card_fun,Nat.card_fin]
  · intro z
    rw [← tuple_mem,tv]
    rfl
  · apply ht.congr
    intro n
    simp only [V,Y,card,intEval_card]
    rfl
  · apply ample K hF b
    intro n
    rw [Nat.card_fun,Nat.card_fin]
  · intro z
    rw [box_rep,su,tv]
    rfl
  · apply hb.congr
    intro n
    simp only [rectangles,U,V,X,Y,card,intBox_card]
    rfl
  · apply ample K hF (a*b)
    intro n
    rw [Nat.card_fun,Nat.card_fin,Nat.card_fun,Nat.card_fin,pow_mul]

#print axioms transportedProduct
end
end Graviterra.Seven.Independence


/-! # A single adapted basis for a finite collection of relabelled summands -/
namespace Graviterra.Seven.Independence
open Filter SmallImage
open scoped Topology
noncomputable section

variable (H : Type) (K I B : ℕ → Type) (n : ℕ)
abbrev widen (n : ℕ) := H × K n

/-- Same coordinates as the direct sum indexed by H, flattened into
a function on the product of the index sets. -/
def layers (C : H → AddSubgroup (Stage K n)) : AddSubgroup (Stage (widen H K) n) where
  carrier := {x | ∀ h, (fun i => x (h,i)) ∈ C h}
  zero_mem' := fun h => (C h).zero_mem
  add_mem' hx hy := fun h => (C h).add_mem (hx h) (hy h)
  neg_mem' hx := fun h => (C h).neg_mem (hx h)

/-- Group spectator coordinates together across all relabellings. Each
summand can use its own additive equivalence to the ambient coordinates. -/
def blockEquiv (L : H → SplitStage I B n ≃+ Stage K n) :
    SplitStage (widen H I) B n ≃+ Stage (widen H K) n where
  toFun x hk := L hk.1 (fun j i => x j (hk.1,i)) hk.2
  invFun y j hi := (L hi.1).symm (fun k => y (hi.1,k)) j hi.2
  left_inv x := by
    funext j hi
    exact congrFun (congrFun ((L hi.1).symm_apply_apply (fun b i => x b (hi.1,i))) j) hi.2
  right_inv y := by
    funext hk
    exact congrFun ((L hk.1).apply_symm_apply (fun k => y (hk.1,k))) hk.2
  map_add' x y := by
    funext hk
    exact congrFun (map_add (L hk.1) (fun j i => x j (hk.1,i))
      (fun j i => y j (hk.1,i))) hk.2

theorem block_map (L : H → SplitStage I B n ≃+ Stage K n)
    (U : AddSubgroup (SplitStage (widen H I) B n)) (V : H → AddSubgroup (SplitStage I B n))
    (e : ∀ x, x ∈ U ↔ ∀ h, (fun j i => x j (h,i)) ∈ V h) :
    U.map (blockEquiv H K I B n L).toAddMonoidHom =
      layers H K n (fun h => (V h).map (L h).toAddMonoidHom) := by
  ext y
  rw [AddSubgroup.mem_map_equiv,e]
  exact forall_congr' (fun h => (AddSubgroup.mem_map_equiv
    (f := L h) (K := V h) (x := fun i => y (h,i))).symm)

theorem block_plane (L : H → SplitStage I B n ≃+ Stage K n)
    (D : H → AddSubgroup (Stage I n)) :
    (copies (B n) (layers H I n D)).map (blockEquiv H K I B n L).toAddMonoidHom =
      layers H K n (fun h => (copies (B n) (D h)).map (L h).toAddMonoidHom) := by
  apply block_map H K I B n L _ (fun h => copies (B n) (D h))
  intro x
  exact forall_comm

variable {J α β : Type}

theorem block_spectator (L : H → SplitStage I B n ≃+ Stage K n)
    (d : β → J → Prop) (tag : B n → J) (i : β) :
    (spectator (Stage (widen H I) n) d tag i).map (blockEquiv H K I B n L).toAddMonoidHom =
      layers H K n (fun h => (spectator (Stage I n) d tag i).map (L h).toAddMonoidHom) := by
  apply block_map H K I B n L _ (fun _ => spectator (Stage I n) d tag i)
  intro x
  change (∀ j, x j ∈ scalar (Stage (widen H I) n) (fun l => d l (tag j)) i) ↔
      ∀ h j, (fun u => x j (h,u)) ∈ scalar (Stage I n) (fun l => d l (tag j)) i
  rw [forall_comm (α := H)]
  apply forall_congr'
  intro j
  by_cases hj : d i (tag j)
  · simp [scalar,hj]
  · simp [scalar,hj,funext_iff,Prod.forall]

variable [Finite H] [Nonempty H] [∀ n, Finite (K n)] [∀ n, Finite (I n)] [∀ n, Finite (B n)]
    [∀ n, Nonempty (I n)] [∀ n, Nonempty (B n)]
    [Fintype J] {a b : ℕ}

set_option maxHeartbeats 1600000 in
/-- Exact independence across a finite direct sum. Each summand may have
different plane cuts. The spectator tests have a common membership pattern. -/
theorem blockProduct (F : Ultrafilter ℕ) (hF : (F : Filter ℕ) ≤ atTop)
    (L : ∀ n, H → SplitStage I B n ≃+ Stage K n)
    (D : ∀ n, H → α → AddSubgroup (Stage I n)) (d : β → J → Prop)
    (tag : ∀ n, B n → J) (e : Expr α a) (f : Expr β b) :
    let O := Points (widen H K)
    let E := Stage (widen H K)
    let p := size_pos (widen H K)
    let h := kernels (widen H K) hF
    letI := rational (O := O) p h
    let S := eval (fun i => hat p h O (fun n => layers H K n
      (fun j => (copies (B n) (D n j i)).map (L n j).toAddMonoidHom))) e
    let T := eval (fun i => hat p h O (fun n => layers H K n
      (fun j => (spectator (Stage I n) d (tag n) i).map (L n j).toAddMonoidHom))) f
    ∃ s t : ℝ,
      HasRank p F O (fun n => Fin a → E n) (fun z => tuple p F O E (Fin a) z ∈ S) s ∧
      HasRank p F O (fun n => Fin b → E n) (fun z => tuple p F O E (Fin b) z ∈ T) t ∧
      HasRank p F O (fun n => Fin b → Fin a → E n)
        (fun z => array p F O E a b z ∈ box S T) (s*t) := by
  have result := transportedProduct (widen H K) (widen H I) B F hF
    (fun n => blockEquiv H K I B n (L n)) (fun n i => layers H I n (fun j => D n j i))
    d tag e f
  simpa only [block_plane,block_spectator] using result

#print axioms blockEquiv
#print axioms block_plane
#print axioms block_spectator
#print axioms blockProduct

end
end Graviterra.Seven.Independence

/-!
# A finite sign-flip proof of the Gaussian cut limit

The discrete integration by parts identity gives Stein’s equation in the limit.
A compactly supported centered test admits an explicit solution. A second-moment
estimate handles truncation, and two continuous ramps control each upper cut.
The Gaussian is specified by its normalized density exp(−x²/2).

The final theorems concern literal coordinate submodules over ℤ/(2^n).
Their normalized log-cardinality is exactly a Boolean-cube frequency.
The strip estimate is uniform in the location of the cut.
-/
noncomputable section
open Filter Topology Finset Set MeasureTheory
namespace Graviterra.SignLimits

variable {I Ω : Type} [Fintype I] [Fintype Ω] [Nonempty Ω]

def mean (f : Ω → ℝ) := (∑ w, f w) / Fintype.card Ω

def s (d : I → Ω → ℝ) (w : Ω) := ∑ i, d i w

structure Signs (d : I → Ω → ℝ) : Prop where
  flip : ∀ i, ∃ e : Ω ≃ Ω, ∀ w,
      d i (e w) = -d i w ∧ s d (e w) = s d w - 2*d i w
  energy : ∀ w, ∑ i, (d i w)^2 = 1

lemma mean_one : mean (fun _ : Ω => 1) = 1 := by
  simp [mean, (show (Fintype.card Ω : ℝ) ≠ 0 by positivity)]

omit [Nonempty Ω] in
lemma mean_sub (f g : Ω → ℝ) :
    mean (fun w => f w - g w) = mean f - mean g := by
  simp only [mean, Finset.sum_sub_distrib, sub_div]

omit [Nonempty Ω] in
lemma mean_mul (c : ℝ) (f : Ω → ℝ) :
    mean (fun w => c * f w) = c * mean f := by
  simp only [mean, ← Finset.mul_sum, mul_div_assoc]

lemma mean_le {f g : Ω → ℝ} (h : ∀ w, f w ≤ g w) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum fun w _ => h w) (by positivity)

lemma mean_bound {f : Ω → ℝ} {ε : ℝ} (h : ∀ w, |f w| ≤ ε) : |mean f| ≤ ε := by
  unfold mean
  rw [abs_div, abs_of_nonneg (show 0 ≤ (Fintype.card Ω : ℝ) by positivity), div_le_iff₀ (by positivity)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact (sum_le_sum (fun w _ => h w)).trans (by simp [mul_comm])

variable {d : I → Ω → ℝ}

def flux (d : I → Ω → ℝ) (f : ℝ → ℝ) (w : Ω) :=
  ∑ i, d i w * (f (s d w) - f (s d w - 2*d i w))/2

omit [Nonempty Ω] in
lemma Signs.ibp (hd : Signs d) (f : ℝ → ℝ) :
    mean (fun w => s d w * f (s d w)) = mean (flux d f) := by
  have H : ∀ i, (∑ w, d i w * f (s d w - 2*d i w)) =
      - ∑ w, d i w * f (s d w) := by
    intro i
    obtain ⟨e, he⟩ := hd.flip i
    rw [← e.sum_comp (fun w => d i w * f (s d w)), ← Finset.sum_neg_distrib]
    apply sum_congr rfl
    intro w _
    simp only [(he w).1, (he w).2, neg_mul, neg_neg]
  unfold mean flux
  congr 1
  simp only [s, Finset.sum_mul] at H ⊢
  rw [sum_comm, sum_comm (s := (univ : Finset Ω))]
  apply sum_congr rfl
  intro i _
  simp only [mul_sub, ← Finset.sum_div, Finset.sum_sub_distrib]
  rw [H i]
  ring

lemma Signs.variance (hd : Signs d) :
    mean (fun w => (s d w)^2) = 1 := by
  rw [show (fun w => (s d w)^2) = (fun w => s d w * id (s d w)) by ext; simp [sq],
    hd.ibp, ← mean_one (Ω := Ω)]
  congr 1
  ext w
  rw [flux, ← hd.energy w]
  apply sum_congr rfl
  intro i _
  simp only [id_eq]
  ring

lemma slope_bound {f g : ℝ → ℝ} (h : ∀ x, HasDerivAt f (g x) x)
    {ε δ : ℝ} (hu : ∀ {x y : ℝ}, dist x y < δ → dist (g x) (g y) < ε)
    (x y : ℝ) (hxy : |x-y| < δ) :
    |g x * (x-y) - (f x - f y)| ≤ ε * |x-y| := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr (fun z => (h z).continuousAt)
  have hs : ∃ c, |x-c| < δ ∧ f x - f y = g c * (x-y) := by
    rcases lt_trichotomy x y with hl|hl|hl
    · obtain ⟨c, ⟨a,b⟩, z⟩ :=
        exists_hasDerivAt_eq_slope f g hl hc.continuousOn (fun t _ => h t)
      rw [eq_div_iff (by linarith : y-x ≠ 0)] at z
      rw [abs_lt] at hxy
      exact ⟨c, abs_lt.mpr ⟨by linarith, by linarith⟩, by linarith⟩
    · exact ⟨x, by simpa [hl] using hxy, by simp [hl]⟩
    · obtain ⟨c, ⟨a,b⟩, z⟩ :=
        exists_hasDerivAt_eq_slope f g hl hc.continuousOn (fun t _ => h t)
      rw [eq_div_iff (by linarith : x-y ≠ 0)] at z
      rw [abs_lt] at hxy
      exact ⟨c, abs_lt.mpr ⟨by linarith, by linarith⟩, z.symm⟩
  obtain ⟨c, small, eq⟩ := hs
  rw [eq, ← sub_mul, abs_mul]
  have := hu (x:=x) (y:=c) (by rwa [Real.dist_eq])
  rw [Real.dist_eq] at this
  exact mul_le_mul_of_nonneg_right this.le (abs_nonneg _)

lemma Signs.stein (hd : Signs d) {f g : ℝ → ℝ}
    (h : ∀ x, HasDerivAt f (g x) x) {ε δ : ℝ}
    (hu : ∀ {x y : ℝ}, dist x y < δ → dist (g x) (g y) < ε)
    (tiny : ∀ i w, |2 * d i w| < δ) :
    |mean (fun w => g (s d w) - s d w * f (s d w))| ≤ ε := by
  rw [mean_sub, hd.ibp, ← mean_sub]
  apply mean_bound
  intro w
  have step (i : I) :
      |g (s d w) * d i w ^ 2 -
       d i w * (f (s d w) - f (s d w - 2 * d i w)) / 2| ≤ ε * d i w ^ 2 := by
    have aux := slope_bound h hu (s d w) (s d w - 2*d i w)
      (by simpa using tiny i w)
    rw [sub_sub_cancel, abs_mul (2:ℝ), abs_of_pos (by norm_num : (2:ℝ)>0)] at aux
    have H := mul_le_mul_of_nonneg_left aux (show 0 ≤ |d i w /2| by positivity)
    rw [← abs_mul, abs_div, abs_of_pos (by norm_num : (2:ℝ)>0)] at H
    convert H using 1
    · congr 1; ring
    · rw [show |d i w|/2 * (ε * (2*|d i w|)) = ε * |d i w|^2 by ring, sq_abs]
  unfold flux
  have hsum : ∀ c : ℝ, c = ∑ i, c * d i w ^ 2 := by
    intro c; rw [← Finset.mul_sum, hd.energy, mul_one]
  rw [hsum (g (s d w)), ← sum_sub_distrib, hsum ε]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => step i)


/-- Unnormalised standard Gaussian weight. -/
def weight (x : ℝ) := Real.exp (-(x^2/2))
lemma weight_pos (x : ℝ) : 0 < weight x := Real.exp_pos _
lemma weight_cont : Continuous weight := by unfold weight; fun_prop

lemma weight_int : Integrable weight := by
  have h : Summable (fun n : ℤ => Real.exp 2 * Real.exp (-1) ^ n.natAbs) := by
    have s := (summable_geometric_of_lt_one (Real.exp_pos (-1)).le
      (show Real.exp (-1) < 1 by simp)).mul_left (Real.exp 2)
    simpa [summable_int_iff_summable_nat_and_neg] using And.intro s s
  have hi (n : ℤ) : IntegrableOn weight (Set.Icc (n:ℝ) (n+1)) :=
    weight_cont.integrableOn_Icc
  rw [← integrableOn_univ, ← iUnion_Icc_intCast ℝ]
  refine integrableOn_iUnion_of_summable_integral_norm hi
    (Summable.of_nonneg_of_le (fun n => integral_nonneg (fun _ => norm_nonneg _)) ?_ h)
  intro n
  have bound : ∀ x ∈ Set.Icc (n:ℝ) (n+1), ‖weight x‖ ≤ Real.exp 2 * Real.exp (-1) ^ n.natAbs := by
    intro x hx
    rw [Real.norm_eq_abs, abs_of_pos (weight_pos x), weight, ← Real.exp_nat_mul,
      ← Real.exp_add, Real.exp_le_exp, Nat.cast_natAbs, Int.cast_abs]
    rcases hx with ⟨l,r⟩
    rw [mul_neg_one]
    have : |(n:ℝ)| ≤ 2 + x^2/2 :=
      abs_le.mpr ⟨by nlinarith [sq_nonneg (x+1)], by nlinarith [sq_nonneg (x-1)]⟩
    linarith
  refine (setIntegral_mono_on (hi n).norm (integrableOn_const isCompact_Icc.measure_lt_top.ne)
    measurableSet_Icc bound).trans ?_
  simp [Real.volume_real_Icc_of_le (show (n:ℝ) ≤ n+1 by linarith)]

def normZ : ℝ := ∫ x, weight x
lemma normZ_pos : 0 < normZ :=
  integral_pos_of_integrable_nonneg_nonzero weight_cont weight_int
    (fun x => (weight_pos x).le) (weight_pos 0).ne'

def gauss (h : ℝ → ℝ) : ℝ := (∫ x, weight x * h x) / normZ

lemma zero_stein (h : ℝ → ℝ) (hc : Continuous h) {R : ℝ} (hr : 0 < R)
    (support : ∀ x, R ≤ |x| → h x = 0) (mass : (∫ x, weight x * h x) = 0) :
    ∃ f g : ℝ → ℝ, (∀ x, HasDerivAt f (g x) x) ∧ UniformContinuous g ∧
      ∀ x, g x - x * f x = h x := by
  let u := fun x => weight x * h x
  have huc : Continuous u := weight_cont.mul hc
  have hzero : ∀ x, R ≤ |x| → u x = 0 := by
    intro x hx; simp [u, support x hx]
  have iz : (∫ t in -R..R, u t) = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R),
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact mass
    · intro x hx
      refine hzero x (le_of_not_gt ?_)
      exact fun hlt => hx ⟨(abs_lt.mp hlt).1, (abs_lt.mp hlt).2.le⟩
  let F := fun x => ∫ t in -R..x, u t
  let f := fun x => Real.exp (x^2/2) * F x
  let g := fun x => x * f x + h x
  have hd : ∀ x, HasDerivAt f (g x) x := by
    intro x
    have dF : HasDerivAt F (u x) x := intervalIntegral.integral_hasDerivAt_right
      (huc.intervalIntegrable _ _) huc.aestronglyMeasurable.stronglyMeasurableAtFilter huc.continuousAt
    have dx : HasDerivAt (fun y : ℝ => y^2/2) x x := by
      simp only [sq]; convert ((hasDerivAt_id' x).mul (hasDerivAt_id' x)).div_const 2 using 1; ring
    convert dx.exp.mul dF using 1
    have aux : Real.exp (x^2/2) * weight x = 1 := by
      simp [weight, ← Real.exp_add]
    simp only [g, f, u]
    rw [← mul_assoc (Real.exp (x^2/2)) (weight x), aux]; ring
  refine ⟨f,g,hd,?_,fun x => by simp [g]⟩
  have cf : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)
  refine (show Continuous g from (continuous_id.mul cf).add hc).uniformContinuous_of_tendsto_cocompact
    (x:=0) ?_
  apply tendsto_const_nhds.congr'
  filter_upwards [(isCompact_Icc (a:=-R) (b:=R)).compl_mem_cocompact] with x hx
  change x ∉ Set.Icc (-R) R at hx
  have ha : R ≤ |x| := le_of_not_gt fun hl =>
    hx ⟨(abs_lt.mp hl).1.le, (abs_lt.mp hl).2.le⟩
  have hf : F x = 0 := by
    unfold F
    rcases le_total x (-R) with l|l
    · rw [intervalIntegral.integral_symm]
      rw [intervalIntegral.integral_zero_ae, neg_zero]
      refine Eventually.of_forall fun t ht => hzero t ?_
      rw [Set.uIoc_of_le l] at ht
      exact le_trans (by linarith [ht.2] : R ≤ -t) (neg_le_abs t)
    · have r : R ≤ x := le_of_not_gt fun f => hx ⟨l, f.le⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (huc.intervalIntegrable (-R) R) (huc.intervalIntegrable R x), iz, zero_add]
      refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun t ht => hzero t ?_)
      rw [Set.uIoc_of_le r] at ht
      exact ht.1.le.trans (le_abs_self _)
  simp [g, f, hf, support x ha]

def UnitTest (h : ℝ → ℝ) : Prop := ∀ x, 0 ≤ h x ∧ h x ≤ 1

lemma UnitTest.dom {h : ℝ → ℝ} (hh : UnitTest h) (x : ℝ) :
    ‖weight x * h x‖ ≤ weight x := by
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (weight_pos x).le (hh x).1)]
  exact mul_le_of_le_one_right (weight_pos x).le (hh x).2

lemma UnitTest.integ {h : ℝ → ℝ} (hh : UnitTest h) (hc : Continuous h) :
    Integrable (fun x => weight x * h x) :=
  weight_int.mono' (weight_cont.mul hc).aestronglyMeasurable (Eventually.of_forall hh.dom)

lemma gaussian_dct {h : ℝ → ℝ} {f : ℕ → ℝ → ℝ} (hc : ∀ n, Continuous (f n))
    (hu : ∀ n, UnitTest (f n)) (hlim : ∀ᵐ x, Tendsto (fun n => f n x) atTop (𝓝 (h x))) :
    Tendsto (fun n => ∫ x, weight x * f n x) atTop (𝓝 (∫ x, weight x * h x)) := by
  refine tendsto_integral_of_dominated_convergence weight
    (fun n => (weight_cont.mul (hc n)).aestronglyMeasurable) weight_int
    (fun n => Eventually.of_forall (hu n).dom) ?_
  filter_upwards [hlim] with x hx
  exact hx.const_mul _

def taper (n : ℕ) (x : ℝ) := min 1 (max 0 (n+1-|x|))
lemma taper_cont (n : ℕ) : Continuous (taper n) := by unfold taper; fun_prop
lemma taper_unit (n : ℕ) : UnitTest (taper n) := fun _ =>
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
lemma taper_eq {x : ℝ} {n : ℕ} (hx : |x| ≤ n) : taper n x = 1 :=
  min_eq_left ((show 1 ≤ (n:ℝ)+1-|x| by linarith).trans (le_max_right _ _))

def c (n : ℕ) (h : ℝ → ℝ) :=
  (∫ x, weight x * (taper n x * h x)) / (∫ x, weight x * taper n x)

lemma cpos (n : ℕ) : 0 < ∫ x, weight x * taper n x :=
  integral_pos_of_integrable_nonneg_nonzero (weight_cont.mul (taper_cont n))
    ((taper_unit n).integ (taper_cont n))
    (fun x => mul_nonneg (weight_pos x).le (taper_unit n x).1)
    (x:=0) (by simpa [taper_eq (show |(0:ℝ)| ≤ n by simp)] using (weight_pos 0).ne')

lemma tapered {h : ℝ → ℝ} (hu : UnitTest h) (n : ℕ) :
    UnitTest (fun x => taper n x * h x) :=
  fun x => ⟨mul_nonneg (taper_unit n x).1 (hu x).1,
    (mul_le_of_le_one_right (taper_unit n x).1 (hu x).2).trans (taper_unit n x).2⟩

lemma cunit {h : ℝ → ℝ} (hc : Continuous h) (hu : UnitTest h) (n : ℕ) :
    0 ≤ c n h ∧ c n h ≤ 1 := by
  constructor
  · exact div_nonneg (integral_nonneg fun x =>
      mul_nonneg (weight_pos x).le (tapered hu n x).1) (cpos n).le
  rw [c, div_le_iff₀ (cpos n), one_mul]
  exact integral_mono ((tapered hu n).integ ((taper_cont n).mul hc))
    ((taper_unit n).integ (taper_cont n))
    (fun x => mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (taper_unit n x).1 (hu x).2) (weight_pos x).le)

lemma clim {h : ℝ → ℝ} (hc : Continuous h) (hu : UnitTest h) :
    Tendsto (fun n => c n h) atTop (𝓝 (gauss h)) := by
  have lim (x : ℝ) : Tendsto (fun n => taper n x) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |x|)] with n hn
    exact (taper_eq hn).symm
  have num := gaussian_dct (h:=h) (f:=fun n x => taper n x * h x)
    (fun n => (taper_cont n).mul hc) (tapered hu)
    (Eventually.of_forall fun x => by simpa using (lim x).mul_const (h x))
  have den : Tendsto (fun n => ∫ x, weight x * taper n x) atTop (𝓝 normZ) := by
    simpa [normZ] using gaussian_dct (h:=fun _ => 1) taper_cont taper_unit
      (Eventually.of_forall lim)
  exact num.div den normZ_pos.ne'

lemma centered_mass {h : ℝ → ℝ} (hc : Continuous h) (hu : UnitTest h) (n : ℕ) :
    (∫ x, weight x * (taper n x * (h x - c n h))) = 0 := by
  simp_rw [show ∀ x, weight x * (taper n x * (h x - c n h)) =
    weight x * (taper n x * h x) - c n h * (weight x * taper n x) from fun x => by ring]
  rw [integral_sub ((tapered hu n).integ ((taper_cont n).mul hc))
    (((taper_unit n).integ (taper_cont n)).const_mul _), integral_const_mul, c,
    div_mul_cancel₀ _ (cpos n).ne', sub_self]

lemma mean_error (hd : Signs d) {h : ℝ → ℝ} (hc : Continuous h) (hu : UnitTest h)
    {n : ℕ} (hn : 0 < n) :
    |mean (fun w => h (s d w)) - c n h -
      mean (fun w => taper n (s d w) * (h (s d w) - c n h))| ≤ (1 / (n:ℝ))^2 := by
  have bound (x : ℝ) :
      |h x - c n h - taper n x * (h x - c n h)| ≤ (1 / (n:ℝ))^2 * x^2 := by
    by_cases hx : |x| ≤ n
    · rw [taper_eq hx, one_mul, sub_self, abs_zero]; positivity
    rw [← one_sub_mul, abs_mul]
    have hn' : 0 < (n:ℝ) := by positivity
    have H := cunit hc hu n
    have ht := taper_unit n x
    have a : |1 - taper n x| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have b : |h x - c n h| ≤ 1 := abs_le.mpr ⟨by linarith [hu x], by linarith [hu x]⟩
    refine (mul_le_one₀ a (abs_nonneg _) b).trans ?_
    rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), one_mul]
    nlinarith [sq_abs x, not_le.mp hx]
  have eq : mean (fun _ : Ω => c n h) = c n h := by
    simpa [mean_one] using mean_mul (Ω:=Ω) (c n h) (fun _ => 1)
  rw [← eq, ← mean_sub, eq, ← mean_sub]
  unfold mean
  rw [abs_div, abs_of_nonneg (show 0 ≤ (Fintype.card Ω : ℝ) by positivity)]
  refine (div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (fun w _ => bound (s d w)))) (by positivity)).trans ?_
  change mean (fun w => (1 / (n:ℝ))^2 * (s d w)^2) ≤ _
  rw [mean_mul, hd.variance, mul_one]

def cut (t x : ℝ) : ℝ := if t ≤ x then 1 else 0

def ramp (a t : ℝ) (n : ℕ) (x : ℝ) := min 1 (max 0 (a+n*(x-t)))

lemma ramp_cont (a t : ℝ) (n : ℕ) : Continuous (ramp a t n) := by unfold ramp; fun_prop
lemma ramp_unit (a t : ℝ) (n : ℕ) : UnitTest (ramp a t n) := fun _ =>
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

lemma ramp_lower (t : ℝ) (n : ℕ) (x : ℝ) : ramp 0 t n x ≤ cut t x := by
  unfold cut
  split
  · exact (ramp_unit 0 t n x).2
  · rename_i h
    refine min_le_of_right_le (max_le le_rfl ?_)
    simpa using mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n : (0:ℝ) ≤ n)
      (sub_nonpos.mpr (not_le.mp h).le : x-t ≤ 0)

lemma ramp_upper (t : ℝ) (n : ℕ) (x : ℝ) : cut t x ≤ ramp 1 t n x := by
  unfold cut
  split
  · rename_i h
    exact le_min le_rfl (le_max_of_le_right
      (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr h))))
  · exact (ramp_unit 1 t n x).1

lemma ramp_lim (a t : ℝ) :
    Tendsto (fun n => gauss (ramp a t n)) atTop (𝓝 (gauss (cut t))) := by
  refine (gaussian_dct (ramp_cont a t) (ramp_unit a t) ?_).div_const normZ
  filter_upwards [Measure.ae_ne volume t] with x hx
  apply tendsto_const_nhds.congr'
  rcases lt_or_gt_of_ne hx with h|h
  · filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (a / (t-x)))] with n hn
    have ha := (div_le_iff₀ (sub_pos.mpr h)).mp hn
    simp [cut, not_le.mpr h, ramp, max_eq_left (by linarith : a+n*(x-t) ≤ 0)]
  · filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop ((1-a) / (x-t)))] with n hn
    have ha := (div_le_iff₀ (sub_pos.mpr h)).mp hn
    exact (if_pos h.le).trans (min_eq_left (le_max_of_le_right (by linarith))).symm

section Array

variable {J W : ℕ → Type} [∀ k, Fintype (J k)] [∀ k, Fintype (W k)]
  [∀ k, Nonempty (W k)] {D : ∀ k, J k → W k → ℝ}

/-- A triangular array. Each row consists of separately flippable increments.
The maximum increment goes to zero, and the total squared length is exactly one. -/
structure ArrayLaw (D : ∀ k, J k → W k → ℝ) : Prop where
  signs : ∀ k, Signs (D k)
  tiny : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, ∀ i w, |2 * D k i w| < δ

lemma ArrayLaw.compact (H : ArrayLaw D) {h : ℝ → ℝ} (hc : Continuous h) (hu : UnitTest h)
    (n : ℕ) :
    Tendsto (fun k => mean (fun w => taper n (s (D k) w) * (h (s (D k) w) - c n h)))
      atTop (𝓝 0) := by
  have z : ∀ x : ℝ, (n:ℝ)+1 ≤ |x| → taper n x * (h x - c n h) = 0 := by
    intro x hx; simp [taper, max_eq_left (sub_nonpos.mpr hx)]
  obtain ⟨f,g,hd,hg,hrel⟩ := zero_stein _ ((taper_cont n).mul (hc.sub continuous_const))
    (show (0:ℝ) < n+1 by positivity) z (centered_mass hc hu n)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hu'⟩ := Metric.uniformContinuous_iff.mp hg (ε/2) (half_pos hε)
  filter_upwards [H.tiny δ hδ] with k hk
  have A := (H.signs k).stein hd (ε:=ε/2) (fun {_ _} hxy => hu' hxy) hk
  simp_rw [hrel] at A
  rw [Real.dist_eq, sub_zero]; exact A.trans_lt (half_lt_self hε)

/-- Gaussian limit for continuous tests with values in the unit interval. -/
theorem ArrayLaw.continuous (H : ArrayLaw D) {h : ℝ → ℝ} (hc : Continuous h) (hu : UnitTest h) :
    Tendsto (fun k => mean (fun w => h (s (D k) w))) atTop (𝓝 (gauss h)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have e : 0 < ε/3 := by positivity
  have z : Tendsto (fun n : ℕ => (1 / (n:ℝ))^2) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).pow 2
  obtain ⟨n,⟨a,b⟩,hn⟩ := (((Metric.tendsto_nhds.mp (clim hc hu) _ e).and
    (z.eventually (gt_mem_nhds e))).and (eventually_gt_atTop 0)).exists
  filter_upwards [Metric.tendsto_nhds.mp (H.compact hc hu n) _ e] with k hk
  rw [Real.dist_eq, sub_zero, abs_lt] at hk
  rw [Real.dist_eq, abs_lt] at a ⊢
  have he := abs_le.mp (mean_error (H.signs k) hc hu hn)
  constructor <;> linarith

/-- Gaussian upper-cut probabilities, including ties at finite sample sizes. -/
theorem ArrayLaw.threshold (H : ArrayLaw D) (t : ℝ) :
    Tendsto (fun k => mean (fun w => cut t (s (D k) w))) atTop (𝓝 (gauss (cut t))) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have e := half_pos hε
  obtain ⟨n,a,b⟩ := ((Metric.tendsto_nhds.mp (ramp_lim 0 t) _ e).and
    (Metric.tendsto_nhds.mp (ramp_lim 1 t) _ e)).exists
  have z (u : ℝ) := Metric.tendsto_nhds.mp
    (H.continuous (ramp_cont u t n) (ramp_unit u t n)) _ e
  filter_upwards [z 0, z 1] with k hk hl
  rw [Real.dist_eq, abs_lt] at hk hl a b ⊢
  have lo := mean_le (fun w => ramp_lower t n (s (D k) w))
  have hi := mean_le (fun w => ramp_upper t n (s (D k) w))
  constructor <;> linarith

end Array

#print axioms Graviterra.SignLimits.ArrayLaw.threshold

section Cubes

variable [DecidableEq I]

def sign (b : Bool) : ℝ := if b then 1 else -1

def cube (a : I → ℝ) (i : I) (w : I → Bool) := a i * sign (w i)

omit [Fintype I] [DecidableEq I] in
lemma cube_abs (a : I → ℝ) (i : I) (w : I → Bool) : |cube a i w| = |a i| := by
  unfold cube sign
  cases w i <;> simp

lemma cube_flip (i : I) : ∃ e : (I → Bool) ≃ (I → Bool), ∀ (a : I → ℝ) w,
    cube a i (e w) = -cube a i w ∧ s (cube a) (e w) = s (cube a) w - 2*cube a i w := by
  let e := fun w : I → Bool => Function.update w i (!w i)
  have hi : Function.Involutive e := by intro w; simp [e]
  refine ⟨hi.toPerm, fun a w => ?_⟩
  have h : cube a i (e w) = -cube a i w := by
    simp only [cube,e,Function.update_self,sign]
    cases w i <;> simp
  refine ⟨h,?_⟩
  change s _ (e w) = _
  have he : (∑ j ∈ univ.erase i, cube a j (e w)) =
      ∑ j ∈ univ.erase i, cube a j w := by
    apply sum_congr rfl
    intro j hj
    simp [cube, e, (mem_erase.mp hj).1]
  unfold s
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (fun j => cube a j w) (mem_univ i),
    h, he]
  ring
lemma cube_signs {a : I → ℝ} (ha : ∑ i, (a i)^2 = 1) : Signs (cube a) := by
  constructor
  · intro i
    obtain ⟨e,he⟩ := cube_flip i
    exact ⟨e,he a⟩
  · intro w
    rw [← ha]
    apply sum_congr rfl
    intro i _
    rw [← sq_abs, cube_abs, sq_abs]

variable (a : I → ℝ)

def score (m : ℕ) (w : I × Fin m → Bool) : ℝ :=
  (∑ i, a i * ∑ j : Fin m, sign (w (i,j))) / Real.sqrt m

def coefficients (m : ℕ) (σ : ℝ) (ij : I × Fin m) := (a ij.1 / σ) / Real.sqrt m

omit [DecidableEq I] in
lemma coefficients_score (m : ℕ) (σ : ℝ) (w : I × Fin m → Bool) :
    s (cube (coefficients a m σ)) w = score a m w / σ := by
  simp only [s, score, Fintype.sum_prod_type, cube, coefficients, mul_sum, sum_div]
  exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => by ring))

variable {a} {σ : ℝ}

omit [DecidableEq I] in
lemma coefficients_energy (hσ : 0 < σ) (ha : ∑ i, (a i)^2 = σ^2) {m : ℕ} (hm : 0 < m) :
    ∑ p, (coefficients a m σ p)^2 = 1 := by
  have hm' : (0:ℝ) < m := by positivity
  rw [Fintype.sum_prod_type]
  simp only [coefficients, div_pow, Real.sq_sqrt hm'.le, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_div, ha]
  field_simp

omit [DecidableEq I] in
lemma coefficients_tiny (a : I → ℝ) (σ : ℝ) {m : ℕ → ℕ} (grow : Tendsto m atTop atTop)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in atTop, ∀ i w, |2 * cube (coefficients a (m k) σ) i w| < δ := by
  have grow' : Tendsto (fun k => Real.sqrt (m k)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp grow)
  have h : ∀ i, ∀ᶠ k in atTop, 0 < Real.sqrt (m k) ∧
        |(2:ℝ)| * |a i / σ| / δ < Real.sqrt (m k) :=
    fun i => (grow'.eventually (eventually_gt_atTop _)).and
      (grow'.eventually (eventually_gt_atTop _))
  filter_upwards [eventually_all.mpr h] with k hk
  intro p w
  obtain ⟨h₁,h₂⟩ := hk p.1
  rw [abs_mul, cube_abs, coefficients, abs_div, abs_of_pos h₁,
    ← mul_div_assoc, div_lt_iff₀ h₁]
  rw [div_lt_iff₀ hδ, mul_comm (Real.sqrt _)] at h₂
  exact h₂

/-- Every nonconstant linear combination of independent fair-sign scores.
Taking coefficients all +1 or all −1 in dimension three gives the signed total scores. -/
theorem linear_cut (hσ : 0 < σ) (ha : ∑ i, (a i)^2 = σ^2)
    {m : ℕ → ℕ} (pos : ∀ k, 0 < m k) (grow : Tendsto m atTop atTop) (t : ℝ) :
    Tendsto (fun k => mean (fun w => cut t (score a (m k) w))) atTop
      (𝓝 (gauss (cut (t / σ)))) := by
  have H : ArrayLaw (fun k => cube (coefficients a (m k) σ)) :=
    ⟨fun k => cube_signs (coefficients_energy hσ ha (pos k)),
      fun _ e => coefficients_tiny a σ grow e⟩
  simpa only [coefficients_score, cut, div_le_div_iff_of_pos_right hσ] using H.threshold (t/σ)

theorem zero_cut {m : ℕ} (t : ℝ) :
    mean (fun w => cut t (score (fun _ : I => 0) m w)) = cut t 0 := by
  simpa [score, mean_one] using
    mean_mul (Ω:=I × Fin m → Bool) (cut t 0) (fun _ => 1)

end Cubes

#print axioms Graviterra.SignLimits.linear_cut

section Strips

lemma cut_unit (t : ℝ) : UnitTest (cut t) := by
  intro x; unfold cut; split <;> simp

lemma cut_antitone (x : ℝ) : Antitone (fun t => cut t x) := by
  intro u v huv
  by_cases h : v ≤ x
  · simp [cut,h,huv.trans h]
  · simpa [cut,h] using (cut_unit u x).1

lemma cut_limit {l : Filter ℝ} [l.IsCountablyGenerated] {h : ℝ → ℝ}
    (ha : ∀ᵐ x, ∀ᶠ t in l, cut t x = h x) :
    Tendsto (fun t => gauss (cut t)) l (𝓝 (gauss h)) := by
  have hm (t : ℝ) : Measurable (cut t) :=
    Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const measurable_const
  refine Tendsto.div_const (tendsto_integral_filter_of_dominated_convergence weight
    (Eventually.of_forall fun t => (weight_cont.measurable.mul (hm t)).aestronglyMeasurable)
    (Eventually.of_forall fun t => Eventually.of_forall (cut_unit t).dom) weight_int ?_) _
  filter_upwards [ha] with x hx
  apply tendsto_const_nhds.congr'
  filter_upwards [hx] with t ht
  simp [ht]

theorem gauss_cut_cont : Continuous (fun t => gauss (cut t)) := by
  rw [continuous_iff_continuousAt]
  intro t
  apply cut_limit
  filter_upwards [Measure.ae_ne volume t] with x hx
  rcases lt_or_gt_of_ne hx with h|h
  · filter_upwards [lt_mem_nhds h] with u hu
    simp [cut, not_le.mpr h, not_le.mpr hu]
  · filter_upwards [gt_mem_nhds h] with u hu
    simp [cut, h.le, hu.le]

lemma gauss_cut_top : Tendsto (fun t => gauss (cut t)) atTop (𝓝 0) := by
  have h : gauss (fun _ => 0) = 0 := by simp [gauss]
  rw [← h]
  refine cut_limit (Eventually.of_forall fun x => ?_)
  filter_upwards [eventually_gt_atTop x] with t ht
  simp [cut, not_le.mpr ht]

lemma gauss_cut_bot : Tendsto (fun t => gauss (cut t)) atBot (𝓝 1) := by
  have h : gauss (fun _ => 1) = 1 := by
    simp [gauss]
    exact div_self normZ_pos.ne'
  rw [← h]
  refine cut_limit (Eventually.of_forall fun x => ?_)
  filter_upwards [eventually_le_atBot x] with t ht
  simp [cut, ht]

lemma strip_bound {B : ℕ → ℝ → ℝ} (anti : ∀ k, Antitone (B k))
    (unit : ∀ k, UnitTest (B k)) {σ : ℝ} (hσ : 0 < σ)
    (clt : ∀ t, Tendsto (fun k => B k t) atTop (𝓝 (gauss (cut (t/σ)))))
    {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ t, B k (t - u k) - B k t < ε := by
  obtain ⟨l,hl⟩ := (gauss_cut_bot.eventually (lt_mem_nhds
    (show 1-ε < 1 by linarith))).exists
  obtain ⟨r,hr⟩ := (gauss_cut_top.eventually (gt_mem_nhds he)).exists
  have hl' : 1-ε < gauss (cut (l*σ/σ)) := by rwa [mul_div_cancel_right₀ _ hσ.ne']
  have hr' : gauss (cut (r*σ/σ)) < ε := by rwa [mul_div_cancel_right₀ _ hσ.ne']
  let K := Set.Icc (l*σ) (r*σ+1)
  have hc : Continuous (fun t => gauss (cut (t/σ))) :=
    gauss_cut_cont.comp (continuous_id.div_const σ)
  have hcompact : ∀ᶠ z : ℕ × ℝ in atTop ×ˢ 𝓝ˢ K,
      B z.1 (z.2 - u z.1) - B z.1 z.2 < ε := by
    apply (show IsCompact K from isCompact_Icc).mem_prod_nhdsSet_of_forall
    intro x _
    have ct : Tendsto (fun a => gauss (cut ((x-a)/σ)) - gauss (cut ((x+a)/σ)))
        (𝓝 (0:ℝ)) (𝓝 0) := by
      simpa using (((hc.comp ((continuous_const (y:=x)).sub continuous_id)).sub
        (hc.comp ((continuous_const (y:=x)).add continuous_id))).tendsto (0:ℝ))
    obtain ⟨a,ha,ha'⟩ := ((ct.eventually (gt_mem_nhds he)).filter_mono nhdsWithin_le_nhds
      |>.and (self_mem_nhdsWithin (s:=Set.Ioi 0))).exists
    change 0 < a at ha'
    have lim := ((clt (x-a)).sub (clt (x+a))).eventually (gt_mem_nhds ha)
    change ∀ᶠ z : ℕ × ℝ in atTop ×ˢ 𝓝 x, B z.1 (z.2-u z.1) - B z.1 z.2 < ε
    filter_upwards [tendsto_fst.eventually lim,
      tendsto_fst.eventually (hu.eventually (gt_mem_nhds (half_pos ha'))),
      tendsto_snd.eventually (lt_mem_nhds (show x-a/2 < x by linarith)),
      tendsto_snd.eventually (gt_mem_nhds (show x < x+a by linarith))] with z h hu' ha hb
    exact lt_of_le_of_lt (sub_le_sub (anti z.1 (show x-a ≤ z.2-u z.1 by linarith))
      (anti z.1 hb.le)) h
  filter_upwards [hcompact.curry, (clt _).eventually (lt_mem_nhds hl'),
    (clt _).eventually (gt_mem_nhds hr'), hu.eventually (gt_mem_nhds zero_lt_one)]
    with k hk h₁ h₂ h₃
  intro t
  by_cases h : t < l*σ
  · linarith [(unit k (t-u k)).2, anti k h.le]
  by_cases h' : r*σ+1 < t
  · linarith [(unit k t).1, anti k (show r*σ ≤ t-u k by linarith)]
  exact hk.self_of_nhdsSet t ⟨le_of_not_gt h, le_of_not_gt h'⟩

/-- Uniform, including a threshold chosen after observing the row.
This is the width estimate used when two binary lifts differ by 2-adic errors. -/
theorem linear_strip [DecidableEq I] {a : I → ℝ} {σ : ℝ}
    (hσ : 0 < σ) (ha : ∑ i, (a i)^2 = σ^2)
    {m : ℕ → ℕ} (pos : ∀ k, 0 < m k) (grow : Tendsto m atTop atTop)
    {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ t, mean (fun w => cut (t-u k) (score a (m k) w)) -
      mean (fun w => cut t (score a (m k) w)) < ε := by
  refine strip_bound (B:=fun k t => mean (fun w => cut t (score a (m k) w)))
    (fun k _ _ h => mean_le (fun w => cut_antitone _ h)) ?_
    hσ (linear_cut hσ ha pos grow) hu he
  intro k t
  exact ⟨div_nonneg (sum_nonneg (fun w _ => (cut_unit t _).1)) (by positivity),
    (mean_le (fun w => (cut_unit t (score a (m k) w)).2)).trans mean_one.le⟩

end Strips

#print axioms Graviterra.SignLimits.linear_strip

section Covariance

variable [DecidableEq I]

lemma cube_mean (a : I → ℝ) : mean (s (cube a)) = 0 := by
  have h (i : I) : ∑ w, cube a i w = 0 := by
    obtain ⟨e,he⟩ := cube_flip i
    have z := e.sum_comp (cube a i)
    simp_rw [(fun w => (he a w).1), Finset.sum_neg_distrib] at z
    linarith
  simp [mean, s, sum_comm (s:=(univ : Finset (I → Bool))),h]

lemma cube_cov (a b : I → ℝ) :
    mean (fun w => s (cube a) w * s (cube b) w) = ∑ i, a i * b i := by
  have pair (i : I) : ∑ w, cube a i w * s (cube b) w =
      (Fintype.card (I → Bool):ℝ) * (a i * b i) := by
    obtain ⟨e,he⟩ := cube_flip i
    have h (w : I → Bool) :
        cube a i (e w) * s (cube b) (e w) =
          2 * (a i * b i) - cube a i w * s (cube b) w := by
      rw [(he a w).1, (he b w).2]
      unfold cube sign
      cases w i <;> simp <;> ring
    have z := e.sum_comp (fun w => cube a i w * s (cube b) w)
    simp only [h, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at z
    linarith
  unfold mean
  rw [div_eq_iff (by positivity), mul_comm, mul_sum]
  simp_rw [show ∀ w, s (cube a) w * s (cube b) w =
    ∑ i, cube a i w * s (cube b) w from fun w => by rw [← sum_mul]; rfl]
  rw [sum_comm]
  exact sum_congr rfl (fun i _ => pair i)

theorem score_mean (a : I → ℝ) (m : ℕ) : mean (score a m) = 0 := by
  simpa only [coefficients_score, div_one] using
    (show mean (fun w => s (cube (coefficients a m 1)) w) = 0 from cube_mean _)

/-- Exact covariance on every nonempty row, before taking limits. -/
theorem score_cov (a b : I → ℝ) {m : ℕ} (hm : 0 < m) :
    mean (fun w => score a m w * score b m w) = ∑ i, a i * b i := by
  have h := cube_cov (coefficients a m 1) (coefficients b m 1)
  simp only [coefficients_score, div_one] at h
  rw [h, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  have hp : (0:ℝ) < m := by positivity
  simp only [coefficients, div_one, div_mul_div_comm, ← sq, Real.sq_sqrt hp.le,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

end Covariance

#print axioms Graviterra.SignLimits.score_cov

section Ranks

/-- The free module on all monomials, with coefficients modulo 2^n. -/
abbrev Ambient (n : ℕ) (Ω : Type) := Ω → ZMod (2^n)

/-- The span of the coordinate vectors whose indices satisfy p. -/
def coord (n : ℕ) (p : Ω → Prop) : Submodule (ZMod (2^n)) (Ambient n Ω) where
  carrier := {f | ∀ w, ¬ p w → f w = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro f g hf hg w hw
    simp [Pi.add_apply, hf w hw, hg w hw]
  smul_mem' := by
    intro a f hf w hw
    simp [Pi.smul_apply, hf w hw]

def coordEquiv (n : ℕ) (p : Ω → Prop) [DecidablePred p] :
    coord n p ≃ ({w // p w} → ZMod (2^n)) where
  toFun f w := f.val w.val
  invFun x := ⟨fun w => if h : p w then x ⟨w,h⟩ else 0, by
    intro w hw
    simp [hw]⟩
  left_inv f := Subtype.ext (by
    funext w
    by_cases h : p w
    · simp [h]
    · simp [h,f.property w h])
  right_inv x := by
    funext w
    simp [w.property]

def rank {n : ℕ} (U : Submodule (ZMod (2^n)) (Ambient n Ω)) : ℝ :=
  Real.log (Nat.card U) / Real.log (Nat.card (Ambient n Ω))

omit [Nonempty Ω] in
lemma coord_rank {n : ℕ} (hn : 0 < n) (p : Ω → Prop) [DecidablePred p] :
    rank (coord n p) = mean (fun w => if p w then 1 else 0) := by
  have hz : Nat.card (ZMod (2^n)) = 2^n := by rw [Nat.card_eq_fintype_card, ZMod.card]
  have hlog : Real.log ((2:ℝ)^n) ≠ 0 :=
    (Real.log_pos (one_lt_pow₀ (by norm_num : (1:ℝ) < 2) hn.ne')).ne'
  unfold rank mean Ambient
  rw [Nat.card_congr (coordEquiv n p), Nat.card_fun, Nat.card_fun, hz]
  simp only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow (2^n:ℝ),
    Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]
  exact mul_div_mul_right _ _ hlog

variable [DecidableEq I]

/-- The actual upper-cut submodule in the monomial basis indexed by the inclusion bits. -/
def scoreSpace (a : I → ℝ) (n m : ℕ) (t : ℝ) :
    Submodule (ZMod (2^n)) (Ambient n (I × Fin m → Bool)) :=
  coord n (fun w => t ≤ score a m w)

theorem scoreSpace_rank (a : I → ℝ) {n : ℕ} (hn : 0 < n) (m : ℕ) (t : ℝ) :
    rank (scoreSpace a n m t) = mean (fun w => cut t (score a m w)) :=
  coord_rank hn _

/-- The rank limit for nonconstant scores. The depth and the
slot count are independent parameters. Only the slot count has to diverge here. -/
theorem rank_limit {a : I → ℝ} {σ : ℝ} (hσ : 0 < σ) (ha : ∑ i, (a i)^2 = σ^2)
    {n m : ℕ → ℕ} (depth : ∀ k, 0 < n k)
    (pos : ∀ k, 0 < m k) (grow : Tendsto m atTop atTop) (t : ℝ) :
    Tendsto (fun k => rank (scoreSpace a (n k) (m k) t)) atTop
      (𝓝 (gauss (cut (t / σ)))) := by
  simp_rw [fun k => scoreSpace_rank a (depth k) (m k) t]
  exact linear_cut hσ ha pos grow t

theorem rank_strip {a : I → ℝ} {σ : ℝ} (hσ : 0 < σ) (ha : ∑ i, (a i)^2 = σ^2)
    {n m : ℕ → ℕ} (depth : ∀ k, 0 < n k)
    (pos : ∀ k, 0 < m k) (grow : Tendsto m atTop atTop)
    {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ t, rank (scoreSpace a (n k) (m k) (t-u k)) -
      rank (scoreSpace a (n k) (m k) t) < ε := by
  filter_upwards [linear_strip hσ ha pos grow hu he] with k hk
  intro t
  rw [scoreSpace_rank a (depth k), scoreSpace_rank a (depth k)]
  exact hk t

theorem zero_rank {n : ℕ} (depth : 0 < n) (m : ℕ) (t : ℝ) :
    rank (scoreSpace (fun _ : I => 0) n m t) = cut t 0 := by
  rw [scoreSpace_rank _ depth, zero_cut]

end Ranks

#print axioms Graviterra.SignLimits.rank_limit
#print axioms Graviterra.SignLimits.rank_strip
#print axioms Graviterra.SignLimits.zero_rank

end Graviterra.SignLimits

namespace Graviterra.SignLimits

/-!
## Independent rows and the finite grid law

A single monomial is indexed by a Boolean array. Its rows are disjoint blocks
of slots, so products of arbitrary row tests factor already at finite depth.
This gives the rank of each half-open box and its product Gaussian limit.
-/

section Grid

variable {I : Type} [Fintype I] [DecidableEq I]

lemma mean_equiv {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → ℝ) :
    mean (fun w => f (e w)) = mean f := by
  rw [mean, mean, e.sum_comp f, Fintype.card_congr e]

/-- Independence is an exact counting identity, with no asymptotic error. -/
theorem independent_rows {m : ℕ} (f : I → (Fin m → Bool) → ℝ) :
    mean (fun w : I × Fin m → Bool => ∏ i, f i (fun j => w (i,j))) =
    ∏ i, mean (f i) := by
  refine (mean_equiv (Equiv.curry I (Fin m) Bool) (fun w => ∏ i, f i (w i))).trans ?_
  simp only [mean, Finset.prod_div_distrib, Fintype.prod_sum, Finset.prod_const,
    card_univ, Fintype.card_fun, Nat.cast_pow]

def rowScore (m : ℕ) (w : Fin m → Bool) := (∑ j, sign (w j)) / Real.sqrt m

def readings (m : ℕ) (w : I × Fin m → Bool) (i : I) :=
  rowScore m (fun j => w (i,j))

omit [DecidableEq I] in
lemma score_readings (a : I → ℝ) (m : ℕ) (w : I × Fin m → Bool) :
    score a m w = ∑ i, a i * readings m w i := by
  simp only [score, readings, rowScore, sum_div, mul_div_assoc]

lemma row_cut_limit {m : ℕ → ℕ} (pos : ∀ k, 0 < m k)
    (grow : Tendsto m atTop atTop) (t : ℝ) :
    Tendsto (fun k => mean (fun w => cut t (rowScore (m k) w))) atTop
      (𝓝 (gauss (cut t))) := by
  let one := fun _ : Unit => (1:ℝ)
  have law := linear_cut (a:=one) (σ:=1) zero_lt_one (by simp [one]) pos grow t
  rw [div_one] at law
  apply law.congr'
  refine Eventually.of_forall (fun k => ?_)
  let e : (Fin (m k) → Bool) ≃ (Unit × Fin (m k) → Bool) :=
    ⟨fun w ij => w ij.2, fun v j => v ((),j), fun _ => rfl, fun _ => rfl⟩
  simpa [score, one, rowScore, e] using
    (mean_equiv e (fun v => cut t (score one (m k) v))).symm

def binTest (a b x : ℝ) : ℝ := if a ≤ x ∧ x < b then 1 else 0

lemma binTest_eq {a b : ℝ} (h : a ≤ b) (x : ℝ) :
    binTest a b x = cut a x - cut b x := by
  rcases lt_or_ge x a with h₁|h₁
  · simp [binTest, cut, not_le.mpr h₁, not_le.mpr (h₁.trans_le h)]
  rcases lt_or_ge x b with h₂|h₂
  · simp [binTest, cut, h₁, h₂, not_le.mpr h₂]
  · simp [binTest, cut, h₁, h₂, not_lt.mpr h₂]

lemma gauss_binTest {a b : ℝ} (h : a ≤ b) :
    gauss (binTest a b) = gauss (cut a) - gauss (cut b) := by
  have hi (t : ℝ) : Integrable (fun x => weight x * cut t x) := by
    have hm : Measurable (cut t) :=
      Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const measurable_const
    exact weight_int.mono' (weight_cont.measurable.mul hm).aestronglyMeasurable
      (Eventually.of_forall (cut_unit t).dom)
  simp only [gauss, binTest_eq h, mul_sub, integral_sub (hi a) (hi b), sub_div]

theorem row_bin_limit {m : ℕ → ℕ} (pos : ∀ k, 0 < m k)
    (grow : Tendsto m atTop atTop) {a b : ℝ} (h : a ≤ b) :
    Tendsto (fun k => mean (fun w => binTest a b (rowScore (m k) w))) atTop
      (𝓝 (gauss (binTest a b))) := by
  simp only [gauss_binTest h, binTest_eq h, mean_sub]
  exact (row_cut_limit pos grow a).sub (row_cut_limit pos grow b)

/-- One common coordinate submodule for a simultaneous half-open box of readings. -/
def boxSpace (n m : ℕ) (a b : I → ℝ) :
    Submodule (ZMod (2^n)) (Ambient n (I × Fin m → Bool)) :=
  coord n (fun w => ∀ i, a i ≤ readings m w i ∧ readings m w i < b i)

theorem box_rank {n : ℕ} (depth : 0 < n) (m : ℕ) (a b : I → ℝ) :
    rank (boxSpace n m a b) =
      ∏ i, mean (fun v => binTest (a i) (b i) (rowScore m v)) := by
  rw [boxSpace, coord_rank depth]
  simpa only [binTest, readings, Fintype.prod_boole] using
    (independent_rows (m:=m) (fun i v => binTest (a i) (b i) (rowScore m v)))

/-- Every finite number of coordinates, including the three bits in a binary basis. -/
theorem box_rank_limit {n m : ℕ → ℕ} (depth : ∀ k, 0 < n k)
    (pos : ∀ k, 0 < m k) (grow : Tendsto m atTop atTop)
    {a b : I → ℝ} (h : ∀ i, a i ≤ b i) :
    Tendsto (fun k => rank (boxSpace (n k) (m k) a b)) atTop
      (𝓝 (∏ i, gauss (binTest (a i) (b i)))) := by
  simp_rw [fun k => box_rank (depth k) (m k) a b]
  exact tendsto_finset_prod _ (fun i _ => row_bin_limit pos grow (h i))

end Grid

#print axioms Graviterra.SignLimits.independent_rows
#print axioms Graviterra.SignLimits.box_rank_limit

end Graviterra.SignLimits

namespace Graviterra.SignLimits
section Unions

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]

def Contains (a b x : I → ℝ) : Prop := ∀ i, a i ≤ x i ∧ x i < b i

def gridSpace (n m : ℕ) (a b : J → I → ℝ) :
    Submodule (ZMod (2^n)) (Ambient n (I × Fin m → Bool)) :=
  coord n (fun w => ∃ j, Contains (a j) (b j) (readings m w))

/-- The boxes are disjoint in score space. Empty boxes are allowed. -/
def DisjointGrid (a b : J → I → ℝ) : Prop :=
  ∀ x j k, Contains (a j) (b j) x → Contains (a k) (b k) x → j = k

theorem grid_sum {n : ℕ} (depth : 0 < n) (m : ℕ)
    {a b : J → I → ℝ} (h : DisjointGrid a b) :
    rank (gridSpace n m a b) = ∑ j, rank (boxSpace n m (a j) (b j)) := by
  classical
  have step (x : I → ℝ) :
      (if ∃ j, Contains (a j) (b j) x then (1:ℝ) else 0) =
        ∑ j, if Contains (a j) (b j) x then (1:ℝ) else 0 := by
    by_cases hx : ∃ j, Contains (a j) (b j) x
    · rw [if_pos hx]
      obtain ⟨k,hk⟩ := hx
      rw [sum_eq_single_of_mem k (mem_univ k), if_pos hk]
      intro j _ hj
      exact if_neg (fun h' => hj (h x j k h' hk))
    · rw [if_neg hx]
      exact (sum_eq_zero (fun j _ => if_neg (fun h' => hx ⟨j,h'⟩))).symm
  simp only [gridSpace,boxSpace,coord_rank depth,mean,step]
  rw [Finset.sum_comm, Finset.sum_div]
  simp only [Contains]
  congr! 3
  split_ifs <;> rfl

/-- Every finite union of disjoint half-open boxes has its own exact product-limit formula. -/
theorem grid_limit {n m : ℕ → ℕ} (depth : ∀ k, 0 < n k)
    (pos : ∀ k, 0 < m k) (grow : Tendsto m atTop atTop)
    {a b : J → I → ℝ} (h : DisjointGrid a b) (ordered : ∀ j i, a j i ≤ b j i) :
    Tendsto (fun k => rank (gridSpace (n k) (m k) a b)) atTop
      (𝓝 (∑ j, ∏ i, gauss (binTest (a j i) (b j i)))) := by
  simp_rw [fun k => grid_sum (depth k) (m k) h]
  exact tendsto_finset_sum _ (fun j _ => box_rank_limit depth pos grow (ordered j))

end Unions
#print axioms grid_limit
end Graviterra.SignLimits

namespace Graviterra.SignLimits
section ProjectionGrid

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]

abbrev Cell (I : Type) (k : ℕ) := I → Fin (2*k*(k+1))
def lower {k : ℕ} (j : Cell I k) (i : I) := ((j i).val : ℝ) / (k+1:ℝ) - k
def upper {k : ℕ} (j : Cell I k) (i : I) := (((j i).val : ℝ)+1) / (k+1:ℝ) - k

omit [Fintype I] [DecidableEq I] in
lemma covers (k : ℕ) (x : I → ℝ) (hx : ∀ i, -(k:ℝ) ≤ x i ∧ x i < k) :
    ∃ j : Cell I k, Contains (lower j) (upper j) x := by
  let z (i : I) := (x i + k) * (k+1:ℝ)
  have hz (i : I) : 0 ≤ z i := mul_nonneg (by linarith [(hx i).1]) (by positivity)
  have top (i : I) : ⌊z i⌋₊ < 2*k*(k+1) := by
    rw [Nat.floor_lt (hz i)]
    push_cast
    exact mul_lt_mul_of_pos_right (by linarith [(hx i).2]) (by positivity)
  refine ⟨fun i => ⟨_, top i⟩, fun i => ?_⟩
  simp only [lower, upper, sub_le_iff_le_add, lt_sub_iff_add_lt, div_le_iff₀ (by positivity : 0 < (k:ℝ)+1),
    lt_div_iff₀ (by positivity : 0 < (k:ℝ)+1)]
  exact ⟨Nat.floor_le (hz i), Nat.lt_floor_add_one _⟩

omit [Fintype I] [DecidableEq I] in
lemma cell_unique {k : ℕ} {x : I → ℝ} {j l : Cell I k}
    (h : Contains (lower j) (upper j) x) (g : Contains (lower l) (upper l) x) : j = l := by
  funext i
  have f (p : Cell I k) (u : Contains (lower p) (upper p) x) :
      (p i).val = ⌊(x i + k) * (k+1:ℝ)⌋₊ := by
    have r := u i
    simp only [lower, upper, sub_le_iff_le_add, lt_sub_iff_add_lt, div_le_iff₀ (by positivity : 0 < (k:ℝ)+1),
      lt_div_iff₀ (by positivity : 0 < (k:ℝ)+1)] at r
    exact (Nat.floor_eq_iff (le_trans (by positivity) r.1) |>.mpr r).symm
  exact Fin.ext ((f j h).trans (f l g).symm)

def dot (a x : I → ℝ) := ∑ i, a i * x i
def margin (a : I → ℝ) (k : ℕ) := (∑ i, |a i|) / (k+1:ℝ)
omit [DecidableEq I] in
lemma oscillation {k : ℕ} {j : Cell I k} {x y : I → ℝ} (a : I → ℝ)
    (hx : Contains (lower j) (upper j) x) (hy : Contains (lower j) (upper j) y) :
    dot a x - dot a y ≤ margin a k := by
  unfold dot margin
  rw [← sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_le_sum
  intro i _
  have gap : upper j i - lower j i = 1/(k+1:ℝ) := by unfold upper lower; ring
  have near : |x i-y i| ≤ 1/(k+1:ℝ) := abs_le.mpr (by
    constructor <;> linarith [(hx i).1,(hx i).2,(hy i).1,(hy i).2])
  rw [← mul_sub, div_eq_mul_one_div]
  exact (le_abs_self _).trans ((abs_mul _ _).le.trans
    (mul_le_mul_of_nonneg_left near (abs_nonneg _)))

def region (a : J → I → ℝ) (t : J → ℝ) (x : I → ℝ) := ∀ j, t j ≤ dot (a j) x
def inner (P : (I → ℝ) → Prop) (k : ℕ) :=
  {j : Cell I k // ∀ x, Contains (lower j) (upper j) x → P x}

open scoped Classical in
noncomputable instance inner_finite (P : (I → ℝ) → Prop) (k : ℕ) : Fintype (inner P k) := by
  unfold inner
  infer_instance

def inside (P : (I → ℝ) → Prop) (k : ℕ) (x : I → ℝ) :=
  ∃ j : inner P k, Contains (lower j.val) (upper j.val) x

def test (P : Prop) : ℝ := by classical exact if P then 1 else 0
lemma yes {P : Prop} (h : P) : test P = 1 := by simp [test,h]
lemma no {P : Prop} (h : ¬ P) : test P = 0 := by simp [test,h]

omit [DecidableEq I] in
lemma dominate (a : J → I → ℝ) (t : J → ℝ) (k : ℕ) (x : I → ℝ) :
    test (region a t x) ≤ test (inside (region a t) k x) +
      ((1 - test (∀ i, -(k:ℝ) ≤ x i ∧ x i < k)) +
      ∑ j, binTest (t j) (t j + margin (a j) k) (dot (a j) x)) := by
  classical
  have hi : 0 ≤ test (inside (region a t) k x) := by unfold test; split <;> norm_num
  have hb : 0 ≤ 1 - test (∀ i, -(k:ℝ) ≤ x i ∧ x i < k) := by unfold test; split <;> norm_num
  have hp (j : J) : 0 ≤ binTest (t j) (t j + margin (a j) k) (dot (a j) x) :=
    by unfold binTest; split <;> norm_num
  have hs := Finset.sum_nonneg (s:=Finset.univ) (fun j _ => hp j)
  by_cases hx : region a t x
  · rw [yes hx]
    by_cases hu : ∀ i, -(k:ℝ) ≤ x i ∧ x i < k
    · by_cases hd : ∀ j, t j + margin (a j) k ≤ dot (a j) x
      · obtain ⟨j,hj⟩ := covers k x hu
        have low : inside (region a t) k x := by
          refine ⟨⟨j,?_⟩,hj⟩
          intro y hy l
          linarith [oscillation (a l) hj hy, hd l]
        rw [yes low]
        linarith
      · push Not at hd
        obtain ⟨j,hj⟩ := hd
        have he := Finset.single_le_sum (f:=fun l => binTest (t l) (t l + margin (a l) k) (dot (a l) x))
          (fun l _ => hp l) (mem_univ j)
        dsimp only at he
        rw [show binTest (t j) (t j + margin (a j) k) (dot (a j) x) = 1 by
          exact if_pos ⟨hx j,hj⟩] at he
        linarith
    · rw [no hu]
      linarith
  · rw [no hx]
    linarith

def freq (m : ℕ) (P : (I → ℝ) → Prop) :=
  mean (fun w : I × Fin m → Bool => test (P (readings m w)))

/-- Product normal mass computed from all cells lying entirely in the region. -/
def lowerMass (P : (I → ℝ) → Prop) (k : ℕ) :=
  ∑ j : inner P k, ∏ i, gauss (binTest (lower j.val i) (upper j.val i))

lemma freq_grid (m : ℕ) (P : (I → ℝ) → Prop) (k : ℕ) :
    freq m (inside P k) = rank (gridSpace 1 m (fun j : inner P k => lower j.val)
      (fun j => upper j.val)) := by
  classical
  rw [gridSpace, coord_rank (by decide)]
  unfold freq inside test
  congr! 2
  split_ifs <;> rfl

lemma inner_limit {m : ℕ → ℕ} (pos : ∀ k, 0 < m k) (grow : Tendsto m atTop atTop)
    (P : (I → ℝ) → Prop) (k : ℕ) :
    Tendsto (fun l => freq (m l) (inside P k)) atTop (𝓝 (lowerMass P k)) := by
  simp_rw [freq_grid]
  refine grid_limit (n:=fun _ => 1) (fun _ => zero_lt_one) pos grow ?_ ?_
  · exact fun _ _ _ hj hl => Subtype.ext (cell_unique hj hl)
  · intro j i
    unfold lower upper
    exact sub_le_sub (div_le_div_of_nonneg_right (by linarith) (by positivity)) le_rfl

lemma freq_bound (m : ℕ) (P : (I → ℝ) → Prop) : freq m P ≤ 1 := by
  refine le_trans (mean_le (g:=fun _ : I × Fin m → Bool => 1) ?_) mean_one.le
  intro w
  unfold test
  split <;> norm_num

lemma freq_sub (m : ℕ) (P : (I → ℝ) → Prop) (k : ℕ) :
    freq m (inside P k) ≤ freq m P := by
  apply mean_le
  intro w
  by_cases h : inside P k (readings m w)
  · rw [yes h]
    obtain ⟨j,hj⟩ := h
    rw [yes (j.property _ hj)]
  · rw [no h]
    unfold test
    split <;> norm_num

lemma lower_squeeze {b : ℕ → ℕ → ℝ} {c : ℕ → ℕ → ℝ} {u v a : ℕ → ℝ}
    (hb : ∀ k, Tendsto (b k) atTop (𝓝 (u k)))
    (hc : ∀ k, Tendsto (c k) atTop (𝓝 (v k)))
    (hv : Tendsto v atTop (𝓝 0))
    (lo : ∀ k l, b k l ≤ a l) (hi : ∀ k l, a l ≤ b k l + c k l)
    (bound : ∀ l, a l ≤ 1) :
    Tendsto a atTop (𝓝 (sSup (Set.range u))) := by
  have h : BddAbove (Set.range u) := by
    refine ⟨1,?_⟩
    rintro _ ⟨k,rfl⟩
    exact le_of_tendsto (hb k) (Eventually.of_forall (fun l => (lo k l).trans (bound l)))
  refine tendsto_order.mpr ⟨fun x hx => ?_,fun x hx => ?_⟩
  · obtain ⟨_,⟨k,rfl⟩,hk⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) hx
    filter_upwards [(hb k).eventually (lt_mem_nhds hk)] with l hl
    exact lt_of_lt_of_le hl (lo k l)
  · obtain ⟨k,hk⟩ := (hv.eventually (gt_mem_nhds (sub_pos.mpr hx))).exists
    have he : u k + v k < x := by
      have hg := le_csSup h (Set.mem_range_self k)
      change v k < x - _ at hk
      linarith
    filter_upwards [((hb k).add (hc k)).eventually (gt_mem_nhds he)] with l hl
    exact lt_of_le_of_lt (hi k l) hl

def cubeRegion (k : ℕ) (x : I → ℝ) := ∀ i, -(k:ℝ) ≤ x i ∧ x i < k
def cubeMass (I : Type) [Fintype I] (k : ℕ) :=
  ∏ _i : I, gauss (binTest (-(k:ℝ)) k)

lemma cube_freq (m k : ℕ) :
    freq m (cubeRegion (I:=I) k) =
    rank (boxSpace 1 m (fun _ : I => -(k:ℝ)) (fun _ => k)) := by
  rw [boxSpace, coord_rank (by decide)]
  unfold freq cubeRegion test
  congr! 2
  split_ifs <;> rfl

lemma cube_mass_limit (I : Type) [Fintype I] :
    Tendsto (cubeMass I) atTop (𝓝 1) := by
  have h : Tendsto (fun k : ℕ => gauss (binTest (-(k:ℝ)) k)) atTop (𝓝 1) := by
    simp_rw [fun k : ℕ => gauss_binTest (show -(k:ℝ) ≤ k by linarith [(Nat.cast_nonneg (α:=ℝ) k)])]
    have ht : Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def,sub_zero] using
      (gauss_cut_bot.comp (tendsto_neg_atTop_atBot.comp ht)).sub (gauss_cut_top.comp ht)
  simpa only [Finset.prod_const_one] using
    tendsto_finset_prod Finset.univ (fun _ : I => fun _ => h)

def bandFreq (a : I → ℝ) (t : ℝ) (m k : ℕ) :=
  mean (fun w => binTest t (t + margin a k) (score a m w))

def bandMass (a : I → ℝ) (σ t : ℝ) (k : ℕ) :=
  gauss (cut (t/σ)) - gauss (cut ((t + margin a k)/σ))

lemma band_limit {m : ℕ → ℕ} (pos : ∀ k, 0 < m k) (grow : Tendsto m atTop atTop)
    {a : I → ℝ} {σ : ℝ} (hσ : 0 < σ) (ha : ∑ i, a i ^ 2 = σ^2) (t : ℝ) (k : ℕ) :
    Tendsto (fun l => bandFreq a t (m l) k) atTop (𝓝 (bandMass a σ t k)) := by
  have h : t ≤ t + margin a k := le_add_of_nonneg_right (by unfold margin; positivity)
  simp only [bandFreq, binTest_eq h, mean_sub]
  exact (linear_cut hσ ha pos grow t).sub (linear_cut hσ ha pos grow _)

omit [DecidableEq I] in
lemma band_mass_limit (a : I → ℝ) (σ t : ℝ) :
    Tendsto (bandMass a σ t) atTop (𝓝 0) := by
  have h : Tendsto (margin a) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hs : Tendsto (fun k => (t + margin a k) / σ) atTop (𝓝 (t/σ)) :=
    by simpa using ((tendsto_const_nhds (x:=t)).add h).div_const σ
  simpa only [Function.comp_def, sub_self] using
    (tendsto_const_nhds (x:=gauss (cut (t/σ)))).sub ((gauss_cut_cont.tendsto _).comp hs)

lemma band_any {m : ℕ → ℕ} (pos : ∀ k, 0 < m k) (grow : Tendsto m atTop atTop)
    {a : I → ℝ} {σ : ℝ} (hσ : 0 ≤ σ) (ha : ∑ i, a i ^ 2 = σ^2) (t : ℝ) (k : ℕ) :
    Tendsto (fun l => bandFreq a t (m l) k) atTop (𝓝 (bandMass a σ t k)) := by
  rcases hσ.eq_or_lt with h|h
  · subst σ
    have hh (i : I) : a i = 0 := by
      have hm := Finset.single_le_sum (f:=fun l => a l ^ 2) (fun l _ => sq_nonneg _) (mem_univ i)
      nlinarith
    simp only [bandMass,bandFreq,margin,hh,abs_zero,sum_const_zero,zero_div,add_zero,
      binTest_eq (le_refl t),sub_self,mean]
    simp
  · exact band_limit pos grow h ha t k
lemma mean_add {Ω : Type} (f g : Ω → ℝ) [Fintype Ω] :
    mean (fun w => f w + g w) = mean f + mean g := by
  simp only [mean, Finset.sum_add_distrib, add_div]

lemma mean_sum {Ω : Type} [Fintype Ω] (f : J → Ω → ℝ) :
    mean (fun w => ∑ j, f j w) = ∑ j, mean (f j) := by
  simp only [mean]
  rw [Finset.sum_comm,Finset.sum_div]

lemma freq_dominate (a : J → I → ℝ) (t : J → ℝ) (k m : ℕ) :
    freq m (region a t) ≤ freq m (inside (region a t) k) +
      ((1 - freq m (cubeRegion (I:=I) k)) + ∑ j, bandFreq (a j) (t j) m k) := by
  have h := mean_le (fun w => dominate a t k (readings m w))
  simp only [mean_add, mean_sub, mean_one, mean_sum] at h
  simp only [freq,bandFreq,score_readings]
  exact h

/-- Product Gaussian probability, given by the supremum of inner grid sums. -/
def normalMass (P : (I → ℝ) → Prop) := sSup (Set.range (lowerMass P))

/-- A common grid gives all simultaneous linear threshold probabilities.
Neither the rows nor the thresholds need be linearly independent. -/
theorem region_limit {m : ℕ → ℕ} (pos : ∀ k, 0 < m k) (grow : Tendsto m atTop atTop)
    {a : J → I → ℝ} {σ : J → ℝ} (hσ : ∀ j, 0 ≤ σ j)
    (ha : ∀ j, ∑ i, (a j i)^2 = (σ j)^2) (t : J → ℝ) :
    Tendsto (fun l => freq (m l) (region a t)) atTop (𝓝 (normalMass (region a t))) := by
  let v := fun k => (1 - cubeMass I k) + ∑ j, bandMass (a j) (σ j) (t j) k
  let c := fun k l => (1 - freq (m l) (cubeRegion (I:=I) k)) +
    ∑ j, bandFreq (a j) (t j) (m l) k
  refine lower_squeeze (v:=v) (c:=c) (inner_limit pos grow (region a t)) ?_ ?_
    (fun k l => freq_sub (m l) _ k) (fun k l => freq_dominate a t k (m l))
    (fun l => freq_bound (m l) _)
  · intro k
    have u : Tendsto (fun l => freq (m l) (cubeRegion (I:=I) k)) atTop (𝓝 (cubeMass I k)) := by
      simp_rw [cube_freq]
      exact box_rank_limit (n:=fun _ => 1) (fun _ => zero_lt_one) pos grow
        (a:=fun _ : I => -(k:ℝ)) (b:=fun _ => k)
        (fun _ => by linarith [(Nat.cast_nonneg (α:=ℝ) k)])
    exact (tendsto_const_nhds.sub u).add (tendsto_finset_sum _ (fun j _ =>
      band_any pos grow (hσ j) (ha j) (t j) k))
  · simpa only [sub_self, Finset.sum_const_zero, add_zero] using
      ((tendsto_const_nhds (x:=(1:ℝ))).sub (cube_mass_limit I)).add
        (tendsto_finset_sum Finset.univ (fun j _ => band_mass_limit (a j) (σ j) (t j)))

def simultaneous (a : J → I → ℝ) (n m : ℕ) (t : J → ℝ) :
    Submodule (ZMod (2^n)) (Ambient n (I × Fin m → Bool)) :=
  coord n (fun w => ∀ j, t j ≤ score (a j) m w)

theorem simultaneous_rank {n : ℕ} (depth : 0 < n) (m : ℕ) (a : J → I → ℝ) (t : J → ℝ) :
    rank (simultaneous a n m t) = freq m (region a t) := by
  classical
  rw [simultaneous,coord_rank depth]
  simp only [score_readings, freq, region, dot, test]
  congr! 2
  split_ifs <;> rfl

theorem joint_rank_limit {n m : ℕ → ℕ} (depth : ∀ k, 0 < n k)
    (pos : ∀ k, 0 < m k) (grow : Tendsto m atTop atTop)
    {a : J → I → ℝ} {σ : J → ℝ} (hσ : ∀ j, 0 ≤ σ j)
    (ha : ∀ j, ∑ i, (a j i)^2 = (σ j)^2) (t : J → ℝ) :
    Tendsto (fun k => rank (simultaneous a (n k) (m k) t)) atTop
      (𝓝 (normalMass (region a t))) := by
  simp_rw [fun k => simultaneous_rank (depth k) (m k) a t]
  exact region_limit pos grow hσ ha t

#print axioms joint_rank_limit

omit [DecidableEq I] [Fintype J] in
theorem simultaneous_eq (a : J → I → ℝ) (n m : ℕ) (t : J → ℝ) :
    simultaneous a n m t = ⨅ j, scoreSpace (a j) n m (t j) := by
  ext v
  rw [Submodule.mem_iInf]
  constructor
  · intro h j w hw
    exact h w (fun g => hw (g j))
  · intro h w hw
    obtain ⟨j,hj⟩ := not_forall.mp (show ¬ ∀ j, t j ≤ score (a j) m w from hw)
    exact h j w hj

/-- A finite family of linear tests, allowing repeated, zero or dependent rows. -/
theorem intersection_limit {n m : ℕ → ℕ} (depth : ∀ k, 0 < n k)
    (pos : ∀ k, 0 < m k) (grow : Tendsto m atTop atTop)
    (a : J → I → ℝ) (t : J → ℝ) :
    Tendsto (fun k => rank (⨅ j, scoreSpace (a j) (n k) (m k) (t j))) atTop
      (𝓝 (normalMass (region a t))) := by
  simp_rw [← simultaneous_eq a]
  exact joint_rank_limit depth pos grow (σ:=fun j => Real.sqrt (∑ i, a j i ^ 2))
    (fun _ => Real.sqrt_nonneg _) (fun _ => (Real.sq_sqrt (by positivity)).symm) t

#print axioms intersection_limit

end ProjectionGrid
end Graviterra.SignLimits
end

namespace Graviterra.Exterior
open Finset Filter Topology
noncomputable section
variable {n m : ℕ}

def axes (m : ℕ) : Word m ≃ (Fin 3 × Fin m → Bool) where
  toFun x p := if p.1 = 0 then (x p.2).1 else if p.1 = 1 then (x p.2).2.1 else (x p.2).2.2
  invFun y i := (y (0,i),y (1,i),y (2,i))
  left_inv x := by ext <;> simp
  right_inv y := by
    funext p
    rcases p with ⟨i,j⟩
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with h|h|h <;> subst i <;> simp

def cutoff (w : Fin 3 → ℝ) (t : ℝ) (m : ℕ) :=
  (t * Real.sqrt m + (m : ℝ) * ∑ i, w i) / 2

theorem score_axes (w : Fin 3 → ℝ) (x : Word m) :
    SignLimits.score w m (axes m x) =
      (2 * score (weight w) x - (m : ℝ) * ∑ i, w i) / Real.sqrt m := by
  have hs (j : Fin m) : (∑ i, w i * SignLimits.sign (axes m x (i,j))) =
      2 * weight w (x j) - ∑ i, w i := by
    rcases h : x j with ⟨_|_,_|_,_|_⟩ <;>
      simp [Fin.sum_univ_succ,SignLimits.sign,axes,h,weight] <;> ring
  unfold SignLimits.score
  simp_rw [mul_sum]
  rw [sum_comm]
  simp_rw [hs]
  simp [score,sum_sub_distrib,← mul_sum]

theorem score_card (w : Fin 3 → ℝ) (t : ℝ) (n : ℕ) (hm : 0 < m) :
    Nat.card (weighted (weight w) (cutoff w t m) n m) =
      Nat.card (SignLimits.scoreSpace w n m t) := by
  let e := Equiv.arrowCongr (axes m) (Equiv.refl (R n))
  apply Nat.card_congr
  refine Equiv.subtypeEquiv e ?_
  intro f
  change (∀ x, score (weight w) x < cutoff w t m → f x = 0) ↔
    (∀ y, ¬ t ≤ SignLimits.score w m y → (e f) y = 0)
  rw [← (axes m).forall_congr_right]
  apply forall_congr'
  intro x
  have ee : (e f) (axes m x) = f x := by simp [e]
  rw [ee,not_le,score_axes,div_lt_iff₀ (by positivity)]
  unfold cutoff
  exact imp_congr (by constructor <;> intro <;> linarith) Iff.rfl

theorem lifted_rank (w : Fin 3 → ℝ) (t : ℝ) (A B : Transfer n)
    (h : inversePair B A) (hm : 0 < m) :
    SmallImage.rate (Nat.card (adapted (weight w) (cutoff w t m) A m))
      (Nat.card (Space n m)) = SignLimits.rank (SignLimits.scoreSpace w n m t) := by
  have hi : Function.Injective (actHom A m) :=
    (show Function.LeftInverse (act B) (actHom A m) from inverseOnPowers B A h).injective
  have he := Nat.card_congr ((weighted (weight w) (cutoff w t m) n m).equivMapOfInjective
    (actHom A m) hi).toEquiv
  have ec : Nat.card (Space n m) = Nat.card (SignLimits.Ambient n (Fin 3 × Fin m → Bool)) :=
    Nat.card_congr (Equiv.arrowCongr (axes m) (Equiv.refl (R n)))
  unfold SmallImage.rate adapted SignLimits.rank
  rw [← he,ec,score_card w t n hm]

def realizedCut (w : Fin 3 → ℝ) (t : ℝ) (A : ∀ i, Mat i) (i : ℕ) :=
  adapted (weight w) (cutoff w t (2*i^4)) (A i) (2*i^4)

theorem gaussian_lift (a b : Frame) (hab : a*b = 1) (hba : b*a = 1)
    (A : ∀ n, Mat n) (hA : ∀ n (hn : 0 < n), red hn (A n) = exterior a b)
    (w : Fin 3 → ℝ) {σ : ℝ} (hs : 0 < σ) (hw : ∑ i, (w i)^2 = σ^2) (t : ℝ) :
    Tendsto (fun i => SmallImage.rate (Nat.card (realizedCut w t A i)) (Nat.card (Stage i)))
      atTop (𝓝 (SignLimits.gauss (SignLimits.cut (t/σ)))) := by
  choose B _ hB _ using inverse_available a b hab hba A hA
  apply (tendsto_add_atTop_iff_nat 1).mp
  have hg : Tendsto (fun i : ℕ => 2*(i+1)^4) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro i
    change i ≤ 2 * (i+1)^4
    have h : i+1 ≤ (i+1)^4 := Nat.le_self_pow (by decide) _
    omega
  apply (SignLimits.rank_limit hs hw (n := fun i => i+1)
    (fun i => Nat.succ_pos _) (fun i => by positivity) hg t).congr
  intro i
  exact (lifted_rank w t _ _ (hB (i+1)) (by positivity : 0 < 2*(i+1)^4)).symm

#print axioms score_axes
#print axioms gaussian_lift
end
end Graviterra.Exterior

namespace Graviterra.Exterior
open Filter Topology Finset
noncomputable section
variable {n m : ℕ} {J : Type} [Fintype J] [Nonempty J]

omit [Nonempty J] [Fintype J] in
theorem joint_card (w : J → Fin 3 → ℝ) (t : J → ℝ) (n : ℕ) (hm : 0 < m) :
    Nat.card ↥(⨅ j, weighted (weight (w j)) (cutoff (w j) (t j) m) n m) =
      Nat.card ↥(⨅ j, SignLimits.scoreSpace (w j) n m (t j)) := by
  let e := Equiv.arrowCongr (axes m) (Equiv.refl (R n))
  apply Nat.card_congr
  refine Equiv.subtypeEquiv e ?_
  intro f
  rw [AddSubgroup.mem_iInf,Submodule.mem_iInf]
  apply forall_congr'
  intro j
  change (∀ x, score (weight (w j)) x < cutoff (w j) (t j) m → f x = 0) ↔
    (∀ y, ¬ t j ≤ SignLimits.score (w j) m y → (e f) y = 0)
  rw [← (axes m).forall_congr_right]
  apply forall_congr'
  intro x
  have ee : (e f) (axes m x) = f x := by simp [e]
  rw [ee,not_le,score_axes,div_lt_iff₀ (by positivity)]
  unfold cutoff
  exact imp_congr (by constructor <;> intro <;> linarith) Iff.rfl

omit [Fintype J] in
theorem lifted_joint_rank (w : J → Fin 3 → ℝ) (t : J → ℝ) (A B : Transfer n)
    (h : inversePair B A) (hm : 0 < m) :
    SmallImage.rate (Nat.card ↥(⨅ j, adapted (weight (w j)) (cutoff (w j) (t j) m) A m))
      (Nat.card (Space n m)) =
      SignLimits.rank (⨅ j, SignLimits.scoreSpace (w j) n m (t j)) := by
  have hi : Function.Injective (actHom A m) :=
    (show Function.LeftInverse (act B) (actHom A m) from inverseOnPowers B A h).injective
  let U := fun j => weighted (weight (w j)) (cutoff (w j) (t j) m) n m
  have he := Nat.card_congr ((iInf U).equivMapOfInjective (actHom A m) hi).toEquiv
  rw [AddSubgroup.map_iInf _ hi] at he
  have ec : Nat.card (Space n m) = Nat.card (SignLimits.Ambient n (Fin 3 × Fin m → Bool)) :=
    Nat.card_congr (Equiv.arrowCongr (axes m) (Equiv.refl (R n)))
  unfold SmallImage.rate adapted SignLimits.rank
  unfold U at he
  rw [← he,ec,joint_card w t n hm]

theorem joint_lift (a b : Frame) (hab : a*b = 1) (hba : b*a = 1)
    (A : ∀ n, Mat n) (hA : ∀ n (hn : 0 < n), red hn (A n) = exterior a b)
    (w : J → Fin 3 → ℝ) (t : J → ℝ) :
    Tendsto (fun i => SmallImage.rate (Nat.card ↥(⨅ j, realizedCut (w j) (t j) A i))
      (Nat.card (Stage i))) atTop (𝓝 (SignLimits.normalMass (SignLimits.region w t))) := by
  choose B _ hB _ using inverse_available a b hab hba A hA
  apply (tendsto_add_atTop_iff_nat 1).mp
  have hg : Tendsto (fun i : ℕ => 2*(i+1)^4) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro i
    change i ≤ 2 * (i+1)^4
    have h : i+1 ≤ (i+1)^4 := Nat.le_self_pow (by decide) _
    omega
  apply (SignLimits.intersection_limit (n := fun i => i+1)
    (fun i => Nat.succ_pos _) (fun i => by positivity) hg w t).congr
  intro i
  exact (lifted_joint_rank w t _ _ (hB (i+1)) (by positivity : 0 < 2*(i+1)^4)).symm
#print axioms joint_lift
end
end Graviterra.Exterior

namespace Graviterra.Exterior
open Filter Topology Finset
open Graviterra.SmallImage Graviterra.SevenModel
noncomputable section

variable {J : Type} [Fintype J]

theorem all_meet (F : Filter ℕ) (O : ℕ → Type) [∀ n, Finite (O n)]
    (U : J → ∀ n, AddSubgroup (Exterior.Stage n)) :
    imageGroup (size_pos Index) F O (fun n => ⨅ j, U j n) =
      ⨅ j, imageGroup (size_pos Index) F O (U j) := by
  classical
  have aux (s : Finset J) : imageGroup (size_pos Index) F O (fun n => ⨅ j ∈ s, U j n) =
      ⨅ j ∈ s, imageGroup (size_pos Index) F O (U j) := by
    induction s using Finset.induction_on with
    | empty =>
      simp
      apply top_unique
      intro v _
      obtain ⟨f, hf⟩ := QuotientAddGroup.mk'_surjective _ v
      exact ⟨f,fun _ _ => trivial,hf⟩
    | @insert j s _ ih =>
      simp_rw [Finset.iInf_insert, meet, ih]
  simpa using aux univ

abbrev TestPoints (i : ℕ) := Fin i → Exterior.Stage i

theorem samples_cover (F : Filter ℕ) (hF : F ≤ atTop)
    (U : ∀ n, AddSubgroup (Exterior.Stage n)) :
    ∀ᶠ i in F, ∃ e : TestPoints i → U i, Function.Surjective e := by
  classical
  filter_upwards [hF (eventually_ge_atTop 1)] with i hi
  let t : Fin i := ⟨0,hi⟩
  refine ⟨fun f => if h : f t ∈ U i then ⟨_,h⟩ else 0,?_⟩
  intro v
  exact ⟨fun _ => v.val,by simp [v.property]⟩

/-- The Gaussian rank for independently selected representatives of all
the input chains. The shared binary frame need not be any of these choices. -/
theorem chosen_rank [Nonempty J] (F : Ultrafilter ℕ) (hF : (F : Filter ℕ) ≤ atTop)
    (a b : Frame) (ab : a*b = 1) (ba : b*a = 1)
    (w : J → Fin 3 → ℝ) (t : J → ℝ)
    (c d : J → Frame) (cd : ∀ j, c j*d j = 1) (dc : ∀ j, d j*c j = 1)
    (C : J → ∀ n, Mat n)
    (hC : ∀ j n (hn : 0 < n), red hn (C j n) = exterior (c j) (d j))
    (he : ∀ j, upperSpan (w j) a = upperSpan (w j) (c j)) :
    let p := size_pos Index
    let h := kernels Index hF
    letI := rational (O := TestPoints) p h
    let V := ⨅ j, hat p h TestPoints (realizedCut (w j) (t j) (C j))
    Graviterra.Seven.Independence.HasRank p F TestPoints Exterior.Stage
      (fun z => z ∈ V) (SignLimits.normalMass (SignLimits.region w t)) := by
  intro p h V
  letI := rational (O := TestPoints) p h
  let A : ∀ n, Mat n := fun n => lift n (exterior a b)
  have hA : ∀ n (hn : 0 < n), red hn (A n) = exterior a b := fun _ hn => red_lift hn _
  let U := fun j => realizedCut (w j) (t j) A
  have e (j : J) : hat p h TestPoints (U j) = hat p h TestPoints
      (realizedCut (w j) (t j) (C j)) := chain_independent F hF TestPoints
    (w j) (fun i => cutoff (w j) (t j) (2*i^4)) a b (c j) (d j)
    ab ba (cd j) (dc j) A (C j) hA (hC j) (he j)
  refine ⟨fun i => ⨅ j, U j i,?_,(joint_lift a b ab ba A hA w t).mono_left hF,
    samples_cover F hF _⟩
  intro z
  rw [all_meet F TestPoints U, AddSubgroup.mem_iInf]
  dsimp only [V]
  rw [Submodule.mem_iInf]
  apply forall_congr'
  intro j
  rw [← e]
  rfl

#print axioms chosen_rank
end
end Graviterra.Exterior

namespace Graviterra.Exterior
open Filter Topology Finset
open Graviterra.SmallImage Graviterra.SevenModel
noncomputable section

variable {J : Type} [Fintype J]

variable {H : Type} [Fintype H] [Nonempty H]

omit [Nonempty H] in
theorem regular_meet (F : Filter ℕ) (O : ℕ → Type) [∀ n, Finite (O n)]
    (U : J → ∀ n, AddSubgroup (Regular H n)) :
    imageGroup (size_pos (Copies H)) F O (fun n => ⨅ j, U j n) =
      ⨅ j, imageGroup (size_pos (Copies H)) F O (U j) := by
  classical
  have aux (s : Finset J) : imageGroup (size_pos (Copies H)) F O (fun n => ⨅ j ∈ s, U j n) =
      ⨅ j ∈ s, imageGroup (size_pos (Copies H)) F O (U j) := by
    induction s using Finset.induction_on with
    | empty =>
      simp
      apply top_unique
      intro v _
      obtain ⟨f, hf⟩ := QuotientAddGroup.mk'_surjective _ v
      exact ⟨f,fun _ _ => trivial,hf⟩
    | @insert j s _ ih =>
      simp_rw [Finset.iInf_insert, meet, ih]
  simpa using aux univ

omit [Nonempty H] [Fintype H] [Fintype J] in
theorem regular_meet_blocks {i : ℕ} (U : J → H → AddSubgroup (Exterior.Stage i)) :
    blocks (fun h => ⨅ j, U j h) = ⨅ j, blocks (U j) := by
  ext x
  rw [AddSubgroup.mem_iInf]
  change (∀ h, (fun y => x (h,y)) ∈ ⨅ j, U j h) ↔
    ∀ j h, (fun y => x (h,y)) ∈ U j h
  simp only [AddSubgroup.mem_iInf]
  exact forall_comm

omit [Fintype J] in
theorem cut_size [Nonempty J] (w : J → Fin 3 → ℝ) (t : J → ℝ)
    (a b : Frame) (ab : a*b=1) (ba : b*a=1)
    (A : ∀ n, Mat n) (hA : ∀ n (hn : 0 < n), red hn (A n) = exterior a b) (i : ℕ) :
    Nat.card ↥(⨅ j, realizedCut (w j) (t j) A i) =
    Nat.card ↥(⨅ j, weighted (weight (w j)) (cutoff (w j) (t j) (2*i^4)) i (2*i^4)) := by
  obtain ⟨B,_,hB,_⟩ := inverse_available a b ab ba A hA i
  have hi : Function.Injective (actHom (A i) (2*i^4)) :=
    (show Function.LeftInverse (act B) (actHom (A i) (2*i^4)) from
      inverseOnPowers B (A i) hB).injective
  let U := fun j => weighted (weight (w j)) (cutoff (w j) (t j) (2*i^4)) i (2*i^4)
  have he := Nat.card_congr ((iInf U).equivMapOfInjective (actHom (A i) (2*i^4)) hi).toEquiv
  rw [AddSubgroup.map_iInf _ hi] at he
  exact he.symm

theorem cut_congr (F : Filter ℕ) (hF : F ≤ atTop)
    (O : ℕ → Type) [∀ i, Finite (O i)]
    (w v : Fin 3 → ℝ) (t : ℝ)
    (a b c d : Frame) (ab : a*b = 1) (ba : b*a = 1) (cd : c*d = 1) (dc : d*c = 1)
    (A C : ∀ n, Mat n)
    (hA : ∀ n (hn : 0 < n), red hn (A n) = exterior a b)
    (hC : ∀ n (hn : 0 < n), red hn (C n) = exterior c d)
    (he : upperSpan w a = upperSpan v c) :
    imageGroup (size_pos Index) F O (realizedCut w t A) =
    imageGroup (size_pos Index) F O (realizedCut v t C) := by
  have eq := same_weighted_flag F hF O w v (fun n => cutoff w t (2*n^4))
    a b c d ab ba cd dc A C hA hC he
  obtain ⟨σ,rfl⟩ := axes_match w v a b c d ab ba cd dc he
  have ht (i : ℕ) : cutoff (w ∘ σ) t i = cutoff w t i := by
    unfold cutoff
    rw [show ∑ j, (w ∘ σ) j = ∑ j, w j from Equiv.sum_comp σ w]
  unfold realizedCut
  simp_rw [ht]
  exact congrArg Submodule.toAddSubgroup eq

open Graviterra.Seven.Independence
set_option maxHeartbeats 1600000 in
/-- The same normalized joint rank on the regular representation, even if
each cut in every summand was chosen with a different basis and weight order. -/
theorem regular_rank [Nonempty J] (F : Ultrafilter ℕ) (hF : (F : Filter ℕ) ≤ atTop)
    (a b : H → Frame) (ab : ∀ r, a r*b r = 1) (ba : ∀ r, b r*a r = 1)
    (w : J → Fin 3 → ℝ) (v : H → J → Fin 3 → ℝ) (t : J → ℝ)
    (c d : H → J → Frame) (cd : ∀ r j, c r j*d r j = 1) (dc : ∀ r j, d r j*c r j = 1)
    (C : H → J → ∀ n, Mat n)
    (hC : ∀ r j n (hn : 0 < n), red hn (C r j n) = exterior (c r j) (d r j))
    (he : ∀ r j, upperSpan (w j) (a r) = upperSpan (v r j) (c r j)) :
    let p := size_pos (Copies H)
    let h := kernels (Copies H) hF
    let O := Points (Copies H)
    letI := rational (O := O) p h
    let V := ⨅ j, hat p h O (fun i => blocks (fun r =>
      realizedCut (v r j) (t j) (C r j) i))
    HasRank p F O (Regular H) (fun z => z ∈ V)
      (SignLimits.normalMass (SignLimits.region w t)) := by
  intro p h O V
  letI := rational (O := O) p h
  let A : H → ∀ n, Mat n := fun r n => lift n (exterior (a r) (b r))
  have hA (r : H) (n) (hn : 0 < n) : red hn (A r n) = exterior (a r) (b r) := red_lift hn _
  let U := fun j r => realizedCut (w j) (t j) (A r)
  let W := fun j r => realizedCut (v r j) (t j) (C r j)
  have e (j : J) (r : H) : imageGroup (size_pos Index) F O (U j r) =
      imageGroup (size_pos Index) F O (W j r) :=
    cut_congr F hF O (w j) (v r j) (t j) (a r) (b r) (c r j) (d r j)
      (ab r) (ba r) (cd r j) (dc r j) (A r) (C r j) (hA r) (hC r j) (he r j)
  let Z := fun i => blocks (fun r => ⨅ j, U j r i)
  refine ⟨Z,?_,?_,?_⟩
  · intro z
    have eq : Z = fun i => ⨅ j, blocks (fun r => U j r i) :=
      funext fun i => regular_meet_blocks (fun j r => U j r i)
    rw [eq,regular_meet F O (fun j i => blocks (fun r => U j r i)),AddSubgroup.mem_iInf]
    dsimp only [V]
    rw [Submodule.mem_iInf]
    apply forall_congr'
    intro j
    have same := le_antisymm
      (together_le F O (U j) (W j) (fun r => (e j r).le))
      (together_le F O (W j) (U j) (fun r => (e j r).ge))
    rw [same]
    rfl
  · let r₀ : H := Classical.arbitrary _
    apply ((joint_lift (a r₀) (b r₀) (ab r₀) (ba r₀) (A r₀) (hA r₀) w t).mono_left hF).congr
    intro i
    symm
    apply together_rate (fun r => ⨅ j, U j r i)
    intro r
    exact (cut_size w t (a r) (b r) (ab r) (ba r) (A r) (hA r) i).trans
      (cut_size w t (a r₀) (b r₀) (ab r₀) (ba r₀) (A r₀) (hA r₀) i).symm
  · apply ample (Copies H) hF 1
    intro i
    rw [pow_one]

#print axioms regular_rank
end
end Graviterra.Exterior

namespace Graviterra.Exterior
open Matrix Finset
noncomputable section

def planeMatrix (p q r s : ZMod 2) : Frame :=
  Matrix.of fun i j => match i,j with
    | 0,0 => 1
    | 1,1 => p
    | 1,2 => q
    | 2,1 => r
    | 2,2 => s
    | _,_ => 0

theorem plane_inverse (p q r s : ZMod 2) (h : p*s + q*r = 1) :
    planeMatrix p q r s * planeMatrix s q r p = 1 := by
  have zero (x : ZMod 2) : x+x=0 := by
    rw [← two_mul, show (2 : ZMod 2) = 0 by decide,zero_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ,planeMatrix] <;>
    first | exact h | rw [mul_comm _ p,zero] | rw [mul_comm _ s,zero] |
      rw [mul_comm r q,mul_comm s p,add_comm,h]

def planarLift (p q r s : ZMod 2) (n : ℕ) : Mat n :=
  lift n (exterior (planeMatrix p q r s) (planeMatrix s q r p))

def planePart (p q r s : ZMod 2) (n : ℕ) (i j : Bool × Bool) : R n :=
  planarLift p q r s n (false,i) (false,j)

set_option maxHeartbeats 800000 in
theorem planar_entry (p q r s : ZMod 2) (n : ℕ) (x y : Slot) :
    planarLift p q r s n x y =
      if x.1 = y.1 then planePart p q r s n x.2 y.2 else 0 := by
  rcases x with ⟨_|_,_|_,_|_⟩ <;> rcases y with ⟨_|_,_|_,_|_⟩ <;>
    simp [planePart,planarLift,lift,exterior,slotCode,block,planeMatrix]

#print axioms plane_inverse
#print axioms planar_entry
end
end Graviterra.Exterior

namespace Graviterra.Exterior
open Filter SmallImage SevenModel Seven.Independence
noncomputable section

/-- Coordinates for a binary frame and one of its tensor lifts. -/
structure Chart3 where
  f : Frame
  g : Frame
  fg : f*g = 1
  gf : g*f = 1

def Chart3.A (c : Chart3) (n : ℕ) := lift n (exterior c.f c.g)
def Chart3.isom (c : Chart3) (n : ℕ) : Exterior.Stage n ≃+ Exterior.Stage n :=
  AddEquiv.ofBijective (actHom (c.A n) (2*n^4)) (by
    obtain ⟨B,_,hB,_⟩ := inverse_available c.f c.g c.fg c.gf c.A
      (fun _ hn => red_lift hn _) n
    have hi : Function.Injective (actHom (c.A n) (2*n^4)) :=
      (show Function.LeftInverse (act B) (actHom (c.A n) (2*n^4)) from
        inverseOnPowers B (c.A n) hB).injective
    exact ⟨hi,Finite.surjective_of_injective hi⟩)

structure Turn where
  p : ZMod 2
  q : ZMod 2
  r : ZMod 2
  s : ZMod 2
  det : p*s + q*r = 1

def Turn.chart (u : Turn) : Chart3 where
  f := planeMatrix u.p u.q u.r u.s
  g := planeMatrix u.s u.q u.r u.p
  fg := plane_inverse _ _ _ _ u.det
  gf := plane_inverse _ _ _ _ (by rw [mul_comm u.s,u.det])

def Chart3.turn (c : Chart3) (u : Turn) : Chart3 where
  f := c.f * u.chart.f
  g := u.chart.g * c.g
  fg := by rw [← mul_assoc, mul_assoc c.f, u.chart.fg, mul_one, c.fg]
  gf := by rw [← mul_assoc, mul_assoc u.chart.g, c.gf, mul_one, u.chart.gf]

theorem lift_product (c : Chart3) (u : Turn) {n : ℕ} (hn : 0 < n) :
    red hn (c.A n * u.chart.A n) = exterior (c.turn u).f (c.turn u).g := by
  unfold Chart3.A
  rw [map_mul,red_lift,red_lift,exterior_comp]
  rfl

theorem adapted_product (c : Chart3) (u : Turn) (v : Fin 3 → ℝ) (t : ℝ) (n : ℕ) :
    realizedCut v t (fun i => c.A i * u.chart.A i) n =
    (realizedCut v t u.chart.A n).map (c.isom n).toAddMonoidHom := by
  unfold realizedCut adapted
  rw [AddSubgroup.map_map]
  congr 1
  apply AddMonoidHom.ext
  intro x
  exact (action_compose (c.A n) (u.chart.A n) x).symm

#print axioms lift_product
#print axioms adapted_product

end
end Graviterra.Exterior

/-! # Splitting the first inclusion bit from the two-bit plane -/
namespace Graviterra.Exterior
open Finset
open Graviterra.Seven.Independence
noncomputable section

abbrev BitWord (m : ℕ) := Fin m → Bool
abbrev PlaneWord (m : ℕ) := Fin m → Bool × Bool
abbrev PlaneTransfer (n : ℕ) := (Bool × Bool) → (Bool × Bool) → R n

variable {n m : ℕ}
def pairWord (u : BitWord m) (x : PlaneWord m) : Word m := fun i => (u i,x i)

def wordPair (m : ℕ) : (BitWord m × PlaneWord m) ≃ Word m where
  toFun p := pairWord p.1 p.2
  invFun z := (fun i => (z i).1,fun i => (z i).2)
  left_inv _ := rfl
  right_inv _ := rfl

def reassemble (n m : ℕ) : (BitWord m → PlaneWord m → R n) ≃+ Space n m where
  toFun v z := v (fun i => (z i).1) (fun i => (z i).2)
  invFun x u y := x (pairWord u y)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

def planeOp (M : PlaneTransfer n) (m : ℕ) :
    (PlaneWord m → R n) →+ (PlaneWord m → R n) where
  toFun v x := ∑ y, (∏ i, M (x i) (y i)) * v y
  map_zero' := by ext; simp
  map_add' := by intro _ _; ext; simp [mul_add,sum_add_distrib]

theorem plane_entry (A : Transfer n) (M : PlaneTransfer n)
    (hA : ∀ x y, A x y = if x.1 = y.1 then M x.2 y.2 else 0)
    (u v : BitWord m) (x y : PlaneWord m) :
    entry A (pairWord u x) (pairWord v y) =
      if u = v then ∏ i, M (x i) (y i) else 0 := by
  split
  · subst v
    simp [entry,hA,pairWord]
  · rename_i h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (by rw [hA];exact if_neg hi)

/-- Every spectator string sees exactly the same plane operator. -/
theorem plane_action (A : Transfer n) (M : PlaneTransfer n)
    (hA : ∀ x y, A x y = if x.1 = y.1 then M x.2 y.2 else 0)
    (x : Space n m) (u : BitWord m) :
    (reassemble n m).symm (act A x) u = planeOp M m ((reassemble n m).symm x u) := by
  funext y
  change (∑ z, entry A (pairWord u y) z * x z) =
    ∑ z, (∏ i, M (y i) (z i)) * x (pairWord u z)
  rw [← Equiv.sum_comp (wordPair m) (fun z => entry A (pairWord u y) z * x z),
    Fintype.sum_prod_type]
  rw [sum_eq_single u]
  · apply sum_congr rfl
    intro z _
    exact congrArg (· * x (pairWord u z)) ((plane_entry A M hA u u y z).trans (if_pos rfl))
  · intro v _ hv
    apply sum_eq_zero
    intro z _
    change entry A (pairWord u y) (pairWord v z) * _ = 0
    rw [plane_entry A M hA,if_neg (Ne.symm hv),zero_mul]
  · simp

def planeScore (w : Fin 3 → ℝ) (x : PlaneWord m) : ℝ :=
  ∑ i, ((if (x i).1 then w 1 else 0) + (if (x i).2 then w 2 else 0))

def bitScore (w : Fin 3 → ℝ) (u : BitWord m) : ℝ :=
  ∑ i, if u i then w 0 else 0

theorem plane_score (w : Fin 3 → ℝ) (hw : w 0 = 0) (u : BitWord m) (x : PlaneWord m) :
    score (weight w) (pairWord u x) = planeScore w x := by
  simp [score,weight,pairWord,hw,planeScore]

theorem axis_score (w : Fin 3 → ℝ) (h₁ : w 1 = 0) (h₂ : w 2 = 0)
    (u : BitWord m) (x : PlaneWord m) :
    score (weight w) (pairWord u x) = bitScore w u := by
  simp [score,weight,pairWord,h₁,h₂,bitScore]

def rawPlane (w : Fin 3 → ℝ) (t : ℝ) (n m : ℕ) : AddSubgroup (PlaneWord m → R n) where
  carrier := {x | ∀ y, planeScore w y < t → x y = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {x y} hx hy v h => by simp [hx v h,hy v h]
  neg_mem' := fun {x} hx v h => by simp [hx v h]

def planeCut (w : Fin 3 → ℝ) (t : ℝ) (M : PlaneTransfer n) (m : ℕ) :=
  (rawPlane w t n m).map (planeOp M m)

theorem plane_weighted (w : Fin 3 → ℝ) (hw : w 0 = 0) (t : ℝ) (n m : ℕ)
    (x : Space n m) : x ∈ weighted (weight w) t n m ↔
      ∀ u, (reassemble n m).symm x u ∈ rawPlane w t n m := by
  constructor
  · intro hx u y h
    exact hx (pairWord u y) ((plane_score w hw u y).trans_lt h)
  · intro hx z h
    obtain ⟨⟨u,y⟩,rfl⟩ := (wordPair m).surjective z
    exact hx u y ((plane_score w hw u y).symm.trans_lt h)

/-- A plane cut in its own lifted frame is copied across all spectator strings. -/
theorem adapted_plane (w : Fin 3 → ℝ) (hw : w 0 = 0) (t : ℝ)
    (A : Transfer n) (M : PlaneTransfer n)
    (hA : ∀ x y, A x y = if x.1 = y.1 then M x.2 y.2 else 0) (m : ℕ) :
    adapted (weight w) t A m =
      (copies (BitWord m) (planeCut w t M m)).map (reassemble n m).toAddMonoidHom := by
  ext x
  rw [AddSubgroup.mem_map_equiv]
  constructor
  · rintro ⟨v,hv,rfl⟩ u
    exact ⟨_, (plane_weighted w hw t n m v).mp hv u, (plane_action A M hA v u).symm⟩
  · intro hx
    choose v hv he using fun u => AddSubgroup.mem_map.mp
      (show (reassemble n m).symm x u ∈ planeCut w t M m from hx u)
    let z := reassemble n m v
    refine ⟨z,(plane_weighted w hw t n m z).mpr hv,?_⟩
    apply (reassemble n m).symm.injective
    funext u
    exact (plane_action A M hA z u).trans (he u)

/-- A signed spectator cutoff acts by keeping or dropping whole plane factors. -/
theorem axis_spectator {β J : Type} (w : Fin 3 → ℝ) (h₁ : w 1 = 0) (h₂ : w 2 = 0)
    (t : ℝ) (n m : ℕ) (d : β → J → Prop) (tag : BitWord m → J) (i : β)
    (h : ∀ u : BitWord m, d i (tag u) ↔ t ≤ bitScore w u) :
    weighted (weight w) t n m =
      (spectator (PlaneWord m → R n) d tag i).map (reassemble n m).toAddMonoidHom := by
  ext x
  rw [AddSubgroup.mem_map_equiv]
  change _ ↔ (∀ u, (reassemble n m).symm x u ∈
    scalar (PlaneWord m → R n) (fun j => d j (tag u)) i)
  constructor
  · intro hx u
    by_cases hu : d i (tag u)
    · simp [scalar,hu]
    · simp only [scalar,if_neg hu,AddSubgroup.mem_bot]
      funext y
      exact hx (pairWord u y) ((axis_score w h₁ h₂ u y).trans_lt
        (lt_of_not_ge (mt (h u).mpr hu)))
  · intro hx z hz
    obtain ⟨⟨u,y⟩,rfl⟩ := (wordPair m).surjective z
    have hu : ¬ d i (tag u) := mt (h u).mp
      (not_le.mpr ((axis_score w h₁ h₂ u y).symm.trans_lt hz))
    have he := hx u
    simp only [scalar,if_neg hu,AddSubgroup.mem_bot] at he
    exact congrFun he y

#print axioms plane_action
#print axioms adapted_plane
#print axioms axis_spectator
end
end Graviterra.Exterior

namespace Graviterra.Exterior
open Filter SmallImage SevenModel Seven.Independence
noncomputable section

abbrev PlaneIndex (i : ℕ) := PlaneWord (2*i^4)
abbrev BitIndex (i : ℕ) := BitWord (2*i^4)

def Chart3.splitAt (c : Chart3) (i : ℕ) :
    SplitStage PlaneIndex BitIndex i ≃+ Exterior.Stage i :=
  (reassemble i (2*i^4)).trans (c.isom i)

def planeGroups (u : Turn) (w : Fin 3 → ℝ) (t : ℝ) (i : ℕ) :=
  planeCut w (cutoff w t (2*i^4)) (planePart u.p u.q u.r u.s i) (2*i^4)

def planeFamily (c : Chart3) (u : Turn) (w : Fin 3 → ℝ) (t : ℝ) :=
  realizedCut w t (fun i => c.A i * u.chart.A i)

theorem plane_copies (c : Chart3) (u : Turn) (w : Fin 3 → ℝ) (hw : w 0 = 0) (t : ℝ) (i : ℕ) :
    planeFamily c u w t i =
      (copies (BitIndex i) (planeGroups u w t i)).map (c.splitAt i).toAddMonoidHom := by
  unfold planeFamily
  rw [adapted_product]
  have ep := adapted_plane w hw (cutoff w t (2*i^4)) (u.chart.A i)
    (planePart u.p u.q u.r u.s i) (planar_entry u.p u.q u.r u.s i) (2*i^4)
  unfold realizedCut
  rw [ep,AddSubgroup.map_map]
  rfl

variable {β : Type}
def testMask (j : β) (x : β → Bool) := x j = true

def bitBins (v : β → Fin 3 → ℝ) (s : β → ℝ) (i : ℕ) (b : BitIndex i) (j : β) : Bool :=
  decide (cutoff (v j) (s j) (2*i^4) ≤ bitScore (v j) b)

theorem axis_bins (c : Chart3) (v : β → Fin 3 → ℝ) (s : β → ℝ)
    (hv : ∀ j, v j 1 = 0) (hv' : ∀ j, v j 2 = 0) (j : β) (i : ℕ) :
    realizedCut (v j) (s j) c.A i =
    (spectator (SmallImage.Stage PlaneIndex i) testMask (bitBins v s i) j).map
      (c.splitAt i).toAddMonoidHom := by
  unfold realizedCut adapted
  rw [axis_spectator (v j) (hv j) (hv' j) _ i (2*i^4) testMask (bitBins v s i) j
    (by intro b; simp [testMask,bitBins]),AddSubgroup.map_map]
  rfl

variable {H α : Type} [Fintype H] [Nonempty H] [Fintype β] {a b : ℕ}

set_option maxHeartbeats 2400000 in
/-- Exact box-product independence for the actual cuts in every common binary
frame. Plane readings can have different, even incompatible, bases in every
summand. The signs and thresholds of the outsider tests are unrestricted. -/
theorem readingProduct (F : Ultrafilter ℕ) (hF : (F : Filter ℕ) ≤ atTop)
    (c : H → Chart3) (u : H → α → Turn)
    (w : H → α → Fin 3 → ℝ) (hw : ∀ r j, w r j 0 = 0) (t : α → ℝ)
    (v : β → Fin 3 → ℝ) (hv : ∀ j, v j 1 = 0) (hv' : ∀ j, v j 2 = 0) (s : β → ℝ)
    (e : Expr α a) (f : Expr β b) :
    let O := Points (Copies H)
    let E := Regular H
    let p := size_pos (Copies H)
    let h := kernels (Copies H) hF
    letI := rational (O := O) p h
    let S := eval (fun j => hat p h O (fun i => blocks
      (fun r => planeFamily (c r) (u r j) (w r j) (t j) i))) e
    let T := eval (fun j => hat p h O (fun i => blocks
      (fun r => realizedCut (v j) (s j) (c r).A i))) f
    ∃ s t : ℝ,
      HasRank p F O (fun n => Fin a → E n) (fun z => tuple p F O E (Fin a) z ∈ S) s ∧
      HasRank p F O (fun n => Fin b → E n) (fun z => tuple p F O E (Fin b) z ∈ T) t ∧
      HasRank p F O (fun n => Fin b → Fin a → E n)
        (fun z => array p F O E a b z ∈ box S T) (s*t) := by
  classical
  have plane (r : H) (j : α) (i : ℕ) := plane_copies (c r) (u r j) (w r j) (hw r j) (t j) i
  have axis (r : H) (j : β) (i : ℕ) := axis_bins (c r) v s hv hv' j i
  simp only [plane,axis]
  exact blockProduct H Index PlaneIndex BitIndex F hF (fun i r => (c r).splitAt i)
    (fun i r j => planeGroups (u r j) (w r j) (t j) i)
    testMask (bitBins v s) e f

#print axioms readingProduct
end
end Graviterra.Exterior

/-! ## One family of rational flags on the regular representation -/
namespace Graviterra.Exterior
open Filter SmallImage SevenModel Seven.Independence Matrix
noncomputable section

abbrev Frames := Frameˣ
abbrev Pool := Points (Copies Frames)
def viewFrame (u : Frames) : Chart3 := ⟨u.val,u.inv,u.val_inv,u.inv_val⟩
def Turn.unit (u : Turn) : Frames := ⟨u.chart.f,u.chart.g,u.chart.fg,u.chart.gf⟩

theorem left_span (g : Frames) (c : Frame) (v : Fin 3 → ℝ) (t : ℝ) :
    upperSpan v (g.val*c) t = (fun x => g.val *ᵥ x) '' upperSpan v c t := by
  ext z
  constructor
  · rintro ⟨x,h,rfl⟩
    exact ⟨_,⟨x,h,rfl⟩,mulVec_mulVec _ _ _⟩
  · rintro ⟨_,⟨x,h,rfl⟩,rfl⟩
    exact ⟨x,h,(mulVec_mulVec _ _ _).symm⟩

theorem transport_span (g c d : Frames) (w v : Fin 3 → ℝ)
    (he : upperSpan w c.val = upperSpan v d.val) :
    upperSpan w (g*c).val = upperSpan v (g*d).val := by
  funext t
  change upperSpan w (g.val*c.val) t = upperSpan v (g.val*d.val) t
  rw [left_span,left_span,he]

variable (F : Ultrafilter ℕ) (hF : (F : Filter ℕ) ≤ atTop)
abbrev posR := size_pos (Copies Frames)
def model (g : Frames) (w : Fin 3 → ℝ) (t : ℝ) :=
  hat posR (kernels (Copies Frames) hF) Pool
    (fun i => blocks fun r : Frames => realizedCut w t (viewFrame (r⁻¹*g)).A i)

theorem model_congr (g k : Frames) (w v : Fin 3 → ℝ) (t : ℝ)
    (he : upperSpan w g.val = upperSpan v k.val) :
    model F hF g w t = model F hF k v t := by
  let U := fun r : Frames => realizedCut w t (viewFrame (r⁻¹*g)).A
  let V := fun r : Frames => realizedCut v t (viewFrame (r⁻¹*k)).A
  have e (r : Frames) : imageGroup (size_pos Index) F Pool (U r) =
      imageGroup (size_pos Index) F Pool (V r) :=
    cut_congr F hF Pool w v t _ _ _ _ (r⁻¹*g).val_inv (r⁻¹*g).inv_val
      (r⁻¹*k).val_inv (r⁻¹*k).inv_val (viewFrame (r⁻¹*g)).A (viewFrame (r⁻¹*k)).A
      (fun _ hn => red_lift hn _) (fun _ hn => red_lift hn _) (transport_span _ _ _ _ _ he)
  exact le_antisymm (together_le F Pool U V (fun r => (e r).le))
    (together_le F Pool V U (fun r => (e r).ge))

theorem model_action (g k : Frames) (w : Fin 3 → ℝ) (t : ℝ) :
    (model F hF k w t).toAddSubgroup.map (shift F Pool g) =
    (model F hF (g*k) w t).toAddSubgroup :=
  equivariant F Pool g (fun n r => realizedCut w t (viewFrame r).A n) k

set_option maxHeartbeats 1200000 in
theorem model_rank {J : Type} [Fintype J] [Nonempty J]
    (g : Frames) (c : J → Frames) (w v : J → Fin 3 → ℝ) (t : J → ℝ)
    (he : ∀ j, upperSpan (w j) g.val = upperSpan (v j) (c j).val) :
    letI := rational (O := Pool) posR (kernels (Copies Frames) hF)
    HasRank posR F Pool (Regular Frames) (fun z => z ∈ ⨅ j, model F hF (c j) (v j) (t j))
      (SignLimits.normalMass (SignLimits.region w t)) :=
  regular_rank F hF (fun r : Frames => (r⁻¹*g).val) (fun r => (r⁻¹*g).inv)
    (fun r => (r⁻¹*g).val_inv) (fun r => (r⁻¹*g).inv_val) w (fun _ => v) t
    (fun r j => (r⁻¹*c j).val) (fun r j => (r⁻¹*c j).inv)
    (fun r j => (r⁻¹*c j).val_inv) (fun r j => (r⁻¹*c j).inv_val)
    (fun r j => (viewFrame (r⁻¹*c j)).A) (fun _ _ _ hn => red_lift hn _)
    (fun r j => transport_span r⁻¹ g (c j) _ _ (he j))

#print axioms model_congr
#print axioms model_action
#print axioms model_rank
end
end Graviterra.Exterior

namespace Graviterra.Exterior
open Matrix Finset

/-- On the three bit columns these maps exchange the last two places
and add the first entry to the second, respectively. -/
def swapMatrix : Frame := Matrix.of ![![1,0,0],![0,0,1],![0,1,0]]
def shearMatrix : Frame := Matrix.of ![![1,0,0],![1,1,0],![0,0,1]]

theorem swapMatrix_sq : swapMatrix * swapMatrix = 1 := by
  apply Matrix.ext
  decide

theorem shearMatrix_sq : shearMatrix * shearMatrix = 1 := by
  apply Matrix.ext
  decide

def swapUnit : Frameˣ := ⟨swapMatrix,swapMatrix,swapMatrix_sq,swapMatrix_sq⟩
def shearUnit : Frameˣ := ⟨shearMatrix,shearMatrix,shearMatrix_sq,shearMatrix_sq⟩

noncomputable def firstWeight : Fin 3 → ℝ := ![1,0,0]

lemma firstColumn_preserves (a b c : Frame) (ba : b*a = 1)
    (hc : ∀ i, a i 0 = c i 0) : Preserves firstWeight (b*c) := by
  have w (i : Fin 3) : firstWeight i = if i = 0 then 1 else 0 := by
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl|rfl|rfl <;> simp [firstWeight]
  intro i j hij
  rw [w,w] at hij
  have hj : j = 0 := by
    by_contra h
    rw [if_neg h] at hij
    split at hij <;> linarith
  subst j
  have hi : i ≠ 0 := by rintro rfl; exact lt_irrefl _ hij
  rw [Matrix.mul_apply]
  simp_rw [← hc]
  rw [← Matrix.mul_apply,ba,Matrix.one_apply,if_neg hi]

theorem firstColumn_equal (a c : Frameˣ)
    (hc : ∀ i, (a : Frame) i 0 = (c : Frame) i 0) :
    upperSpan firstWeight a = upperSpan firstWeight c := by
  apply (same_chain firstWeight a (↑a⁻¹) c (↑c⁻¹) a.val_inv a.inv_val c.val_inv c.inv_val).mpr
  exact ⟨firstColumn_preserves _ _ _ a.inv_val hc,
    firstColumn_preserves _ _ _ c.inv_val (fun i => (hc i).symm)⟩

theorem seventh_span :
    upperSpan firstWeight ((↑(swapUnit*shearUnit*swapUnit*shearUnit)) : Frame) =
    upperSpan firstWeight ((↑(shearUnit*swapUnit*shearUnit)) : Frame) := by
  apply firstColumn_equal
  decide

end Graviterra.Exterior
#print axioms Graviterra.Exterior.seventh_span

namespace Graviterra.Exterior
open Filter SmallImage SevenModel Seven.Independence
noncomputable section
variable (F : Ultrafilter ℕ) (hF : (F : Filter ℕ) ≤ atTop)

/-- On the same family of rational subspaces as the Gaussian rank law. -/
theorem model_TG (t : ℝ) :
    let P := (model F hF 1 firstWeight t).toAddSubgroup
    let G := ((P.map (shift F Pool shearUnit)).map
      (shift F Pool swapUnit)).map (shift F Pool shearUnit)
    G.map (shift F Pool swapUnit) = G := by
  dsimp only
  rw [model_action,model_action,model_action,model_action]
  simp only [mul_one,← mul_assoc]
  rw [model_congr F hF _ _ _ _ t seventh_span]

theorem model_plane (g : Frames) (u : Turn) (w : Fin 3 → ℝ) (t : ℝ) :
    model F hF (g*u.unit) w t =
    hat posR (kernels (Copies Frames) hF) Pool (fun i =>
      blocks fun r : Frames => planeFamily (viewFrame (r⁻¹*g)) u w t i) := by
  let U := fun r : Frames => realizedCut w t (viewFrame (r⁻¹*(g*u.unit))).A
  let V := fun r : Frames => planeFamily (viewFrame (r⁻¹*g)) u w t
  have eq (r : Frames) : imageGroup (size_pos Index) F Pool (U r) =
      imageGroup (size_pos Index) F Pool (V r) := by
    unfold U
    rw [← mul_assoc]
    let k := r⁻¹*g
    exact cut_congr F hF Pool w w t _ _ _ _ (k*u.unit).val_inv (k*u.unit).inv_val
      (k*u.unit).val_inv (k*u.unit).inv_val (viewFrame (k*u.unit)).A
      (fun i => (viewFrame k).A i * u.chart.A i)
      (fun _ hn => red_lift hn _) (fun _ hn => lift_product (viewFrame k) u hn) rfl
  exact le_antisymm (together_le F Pool U V (fun r => (eq r).le))
    (together_le F Pool V U (fun r => (eq r).ge))

set_option maxHeartbeats 2400000 in
/-- Exact independence in the model, in every binary frame and for all
rational expressions on the two input families, including matrix preimages. -/
theorem model_product {α β : Type} [Fintype β] {a b : ℕ}
    (g : Frames) (u : α → Turn)
    (w : α → Fin 3 → ℝ) (hw : ∀ j, w j 0 = 0) (t : α → ℝ)
    (v : β → Fin 3 → ℝ) (hv : ∀ j, v j 1 = 0) (hv' : ∀ j, v j 2 = 0) (s : β → ℝ)
    (e : Expr α a) (f : Expr β b) :
    let O := Pool
    let E := Regular Frames
    let p := posR
    let h := kernels (Copies Frames) hF
    letI := rational (O := O) p h
    let S := eval (fun j => model F hF (g*(u j).unit) (w j) (t j)) e
    let T := eval (fun j => model F hF g (v j) (s j)) f
    ∃ s t : ℝ,
      HasRank p F O (fun n => Fin a → E n) (fun z => tuple p F O E (Fin a) z ∈ S) s ∧
      HasRank p F O (fun n => Fin b → E n) (fun z => tuple p F O E (Fin b) z ∈ T) t ∧
      HasRank p F O (fun n => Fin b → Fin a → E n)
        (fun z => array p F O E a b z ∈ box S T) (s*t) := by
  simp only [model_plane]
  exact readingProduct F hF (fun r : Frames => viewFrame (r⁻¹*g)) (fun _ => u)
    (fun _ => w) (fun _ => hw) t v hv hv' s e f

#print axioms model_TG
#print axioms model_product
end
end Graviterra.Exterior

namespace Graviterra.Exterior
open Filter SmallImage SevenModel Seven.Independence Finset
noncomputable section
variable (F : Ultrafilter ℕ) (hF : (F : Filter ℕ) ≤ atTop)

theorem model_antitone (g : Frames) (w : Fin 3 → ℝ) :
    letI := rational (O := Pool) posR (kernels (Copies Frames) hF)
    Antitone (model F hF g w) := by
  intro s t hst _ hx
  obtain ⟨f,hf,rfl⟩ := hx
  refine ⟨f,?_,rfl⟩
  intro i x r
  obtain ⟨y,hy,he⟩ := hf i x r
  refine ⟨y,?_,he⟩
  intro u hu
  apply hy u
  apply lt_of_lt_of_le hu
  unfold cutoff
  exact div_le_div_of_nonneg_right
    (add_le_add_left (mul_le_mul_of_nonneg_right hst (Real.sqrt_nonneg _)) _) (by norm_num)

/-- The common frame and weight pairing work for every pair of thresholds.
The same pairing gives the exact covariance of the finite scores at all depths. -/
theorem model_pair (g k : Frames) (w v : Fin 3 → ℝ) :
    letI := rational (O := Pool) posR (kernels (Copies Frames) hF)
    ∃ (u : Frames) (σ : Equiv.Perm (Fin 3)),
      upperSpan w u.val = upperSpan w g.val ∧
      upperSpan (v ∘ σ) u.val = upperSpan v k.val ∧
      (∀ m : ℕ, 0 < m → SignLimits.mean (fun x =>
        SignLimits.score w m x * SignLimits.score (v ∘ σ) m x) = ∑ i, w i * v (σ i)) ∧
      ∀ t : Bool → ℝ,
        HasRank posR F Pool (Regular Frames)
          (fun z => z ∈ ⨅ j : Bool, model F hF (if j then k else g) (if j then v else w) (t j))
          (SignLimits.normalMass (SignLimits.region (fun j : Bool => if j then v ∘ σ else w) t)) := by
  obtain ⟨a,b,ab,ba,h,σ,h'⟩ := common_basis w v g.val g.inv k.val k.inv
    g.val_inv g.inv_val k.val_inv k.inv_val
  let u : Frames := ⟨a,b,ab,ba⟩
  refine ⟨u,σ,h,h',fun m hm => SignLimits.score_cov w (v ∘ σ) hm,?_⟩
  intro t
  exact model_rank F hF u (fun j : Bool => if j then k else g)
    (fun j : Bool => if j then v ∘ σ else w) (fun j : Bool => if j then v else w) t
    (by intro j; cases j; exact h; exact h')

theorem add_scores (w v : Fin 3 → ℝ) (m : ℕ) (x : Fin 3 × Fin m → Bool) :
    SignLimits.score (w+v) m x = SignLimits.score w m x + SignLimits.score v m x := by
  simp only [SignLimits.score, Pi.add_apply,add_mul,sum_add_distrib,add_div]

#print axioms model_pair
#print axioms model_antitone
#print axioms add_scores
end
end Graviterra.Exterior

namespace Graviterra.Exterior
open Filter SmallImage SmallImage.RankMetric SevenModel Seven.Independence
noncomputable section
variable (F : Ultrafilter ℕ) (hF : (F : Filter ℕ) ≤ atTop)

def rankData : Data Pool (Regular Frames) where
  F := F
  tail := hF
  b := size (Copies Frames)
  pos := posR
  gt := by
    filter_upwards [hF (eventually_ge_atTop 1)] with n hn
    unfold size SmallImage.Stage
    rw [Nat.card_fun,Nat.card_zmod]
    exact one_lt_pow₀ (one_lt_pow₀ (by decide) (by omega)) Nat.card_pos.ne'
  a := 1
  bound := by intro n; rw [pow_one]
  many := fun U => ample (Copies Frames) hF 1 (by intro i; rw [pow_one]) U

def levels (g : Frames) (w : Fin 3 → ℝ) (t : ℝ) : Family (Regular Frames) :=
  fun i => blocks fun r : Frames => realizedCut w t (viewFrame (r⁻¹*g)).A i

theorem group_levels (g : Frames) (w : Fin 3 → ℝ) (t : ℝ) :
    group (rankData F hF) (levels g w t) = (model F hF g w t).toAddSubgroup := rfl

end
end Graviterra.Exterior

namespace Graviterra.Exterior
open Filter SmallImage SmallImage.RankMetric SevenModel
noncomputable section
abbrev Scope := ∀ n, Index n → Prop
abbrev FieldFamily := Family (Regular Frames)

def back (g : Frames) (i : ℕ) (x : Regular Frames i) (r : Frames) :=
  ((viewFrame (r⁻¹*g)).isom i).symm (fun u => x (r,u))

def mask (g : Frames) (P : Scope) : FieldFamily := fun i =>
  { carrier := {x | ∀ r u, ¬ P i u → back g i x r u = 0}
    zero_mem' := by
      intro r u _
      unfold back
      change ((viewFrame (r⁻¹*g)).isom i).symm 0 u = 0
      rw [map_zero]; rfl
    add_mem' := by
      intro x y hx hy r u h
      have eq : back g i (x+y) r = back g i x r + back g i y r :=
        map_add ((viewFrame (r⁻¹*g)).isom i).symm (fun u => x (r,u)) (fun u => y (r,u))
      rw [eq,Pi.add_apply,hx r u h,hy r u h,zero_add]
    neg_mem' := by
      intro x hx r u h
      have eq : back g i (-x) r = -back g i x r :=
        map_neg ((viewFrame (r⁻¹*g)).isom i).symm (fun u => x (r,u))
      rw [eq,Pi.neg_apply,hx r u h,neg_zero] }

def passes (w : Fin 3 → ℝ) (t : ℝ) : Scope :=
  fun i x => t ≤ SignLimits.score w (2*i^4) (axes _ x)

theorem level_mask (g : Frames) (w : Fin 3 → ℝ) (t : ℝ) :
    levels g w t = mask g (passes w t) := by
  funext i
  by_cases hi : 0 < i
  · have hm : 0 < 2*i^4 := by positivity
    have eq (u : Index i) :
        ¬ passes w t i u ↔ score (weight w) u < cutoff w t (2*i^4) := by
      rw [passes,not_le,score_axes,div_lt_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast hm))]
      unfold cutoff
      constructor <;> intro <;> linarith
    ext x
    change (∀ r : Frames, (fun y => x (r,y)) ∈
      (weighted (weight w) (cutoff w t (2*i^4)) i (2*i^4)).map
        ((viewFrame (r⁻¹*g)).isom i).toAddMonoidHom) ↔
          ∀ r u, ¬ passes w t i u → back g i x r u = 0
    simp only [AddSubgroup.mem_map_equiv,eq]
    rfl
  · have hi' : i = 0 := by omega
    subst i
    haveI : Subsingleton (R 0) := inferInstanceAs (Subsingleton (ZMod 1))
    ext x
    rw [Subsingleton.elim x 0]
    exact iff_of_true (AddSubgroup.zero_mem _) (AddSubgroup.zero_mem _)

theorem mask_le (g : Frames) {P Q : Scope} (h : ∀ i u, P i u → Q i u) :
    mask g P ≤ mask g Q := by
  intro i x hx r u hu
  exact hx r u (mt (h i u) hu)

theorem mask_inter (g : Frames) (P Q : Scope) :
    mask g (fun i u => P i u ∧ Q i u) = mask g P ⊓ mask g Q := by
  refine le_antisymm (le_inf (mask_le g (fun _ _ h => h.1))
    (mask_le g (fun _ _ h => h.2))) ?_
  intro i x hx r u hu
  by_cases h : P i u
  · exact hx.2 r u (fun q => hu ⟨h,q⟩)
  · exact hx.1 r u h

theorem cover_two (g : Frames) (P Q : Scope) :
    mask g (fun i u => P i u ∨ Q i u) ≤ mask g P ⊔ mask g Q := by
  classical
  intro i x hx
  let y : Regular Frames i := fun z => ((viewFrame (z.1⁻¹*g)).isom i)
    (fun u => if P i u then back g i x z.1 u else 0) z.2
  have hy (r : Frames) : back g i y r = fun u => if P i u then back g i x r u else 0 :=
    ((viewFrame (r⁻¹*g)).isom i).symm_apply_apply (fun u => if P i u then back g i x r u else 0)
  refine AddSubgroup.mem_sup.mpr ⟨y,?_,x-y,?_,add_sub_cancel _ _⟩
  · intro r u h
    simp only [hy,if_neg h]
  · intro r u h
    have eq : back g i (x-y) r = back g i x r - back g i y r :=
      map_sub ((viewFrame (r⁻¹*g)).isom i).symm (fun u => x (r,u)) (fun u => y (r,u))
    rw [eq,hy,Pi.sub_apply]
    by_cases hu : P i u
    · rw [if_pos hu,sub_self]
    · rw [if_neg hu,hx r u (not_or.mpr ⟨hu,h⟩),sub_zero]

variable {ι : Type}
theorem cover_many (g : Frames) (P : Scope) (T : ι → Scope) (s : Finset ι) :
    mask g (fun i u => P i u ∨ ∃ j ∈ s, T j i u) ≤ mask g P ⊔ s.sup (fun j => mask g (T j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sup_insert]
    apply le_trans _ (sup_assoc _ _ _).le
    rw [sup_right_comm]
    refine le_trans (mask_le g ?_) ((cover_two g (fun i u => P i u ∨ ∃ j ∈ s, T j i u) (T j)).trans
      (sup_le_sup ih le_rfl))
    intro i u
    simp only [Finset.mem_insert]
    rintro (h|⟨k,h,hk⟩)
    · exact .inl (.inl h)
    rcases h with rfl|h
    · exact .inr hk
    · exact .inl (.inr ⟨k,h,hk⟩)
end
end Graviterra.Exterior

namespace Graviterra.Exterior
theorem rectangle_cover (K t δ : ℝ) (_hK : 0 < K) (hd : 0 < δ) :
    ∃ s : Finset (ℚ × ℚ), (∀ p ∈ s, t-δ < (p.1:ℝ)+(p.2:ℝ)) ∧
    ∀ x y : ℝ, -K ≤ x → x < K → t ≤ x+y → ∃ p ∈ s, (p.1:ℝ) ≤ x ∧ (p.2:ℝ) ≤ y := by
  classical
  let I := {p : ℚ × ℚ // t-δ < (p.1:ℝ)+(p.2:ℝ)}
  let U (p : I) := Set.Ioo (p.val.1:ℝ) (t-p.val.2)
  have cov : Set.Icc (-K) K ⊆ ⋃ p, U p := by
    intro x _
    obtain ⟨a,ha,ha'⟩ := exists_rat_btwn (show x-δ < x by linarith)
    obtain ⟨b,hb,hb'⟩ := exists_rat_btwn (show t-δ-a < t-x by linarith)
    exact Set.mem_iUnion.mpr ⟨⟨(a,b),show t-δ < (a:ℝ)+b by linarith⟩,
      ha',show x < t-b by linarith⟩
  obtain ⟨s,hs⟩ := isCompact_Icc.elim_finite_subcover U (fun _ => isOpen_Ioo) cov
  refine ⟨s.image Subtype.val,?_,?_⟩
  · intro p hp
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hp
    exact q.property
  intro x y hx hx' h
  obtain ⟨p,hp,hpx⟩ := Set.mem_iUnion₂.mp (hs (show x ∈ Set.Icc (-K) K from ⟨hx,hx'.le⟩))
  have hb : x < t-p.val.2 := hpx.2
  exact ⟨p.val,Finset.mem_image_of_mem _ hp,hpx.1.le,by linarith⟩
end Graviterra.Exterior

namespace Graviterra.Exterior
open Filter SmallImage SmallImage.RankMetric SevenModel Finset Topology
noncomputable section
abbrev PairQ := ℚ × ℚ

def rect (g : Frames) (w v : Fin 3 → ℝ) (p : PairQ) : FieldFamily :=
  levels g w p.1 ⊓ levels g v p.2

theorem rect_le (g : Frames) (w v : Fin 3 → ℝ) (p : PairQ)
    (t : ℝ) (h : t < (p.1:ℝ) + (p.2:ℝ)) :
    rect g w v p ≤ levels g (w+v) t := by
  unfold rect
  rw [level_mask,level_mask,level_mask,← mask_inter]
  apply mask_le
  intro i u hu
  unfold passes at *
  rw [add_scores]
  exact h.le.trans (add_le_add hu.1 hu.2)

theorem rect_window (g : Frames) (w v : Fin 3 → ℝ) (K t δ : ℝ) (hK : 0 < K) (hd : 0 < δ) :
    ∃ s : Finset PairQ, (∀ p ∈ s, t-δ < (p.1:ℝ) + (p.2:ℝ)) ∧
      levels g (w+v) t ⊓ levels g w (-K) ≤ levels g w K ⊔ s.sup (rect g w v) := by
  obtain ⟨s,hs,h⟩ := rectangle_cover K t δ hK hd
  refine ⟨s,hs,?_⟩
  let T : PairQ → Scope := fun p i u => passes w p.1 i u ∧ passes v p.2 i u
  have eq : rect g w v = fun p => mask g (T p) := by
    funext p
    unfold rect T
    rw [level_mask,level_mask,mask_inter]
  rw [eq,level_mask,level_mask,level_mask,← mask_inter]
  refine le_trans (mask_le g ?_) (cover_many g (passes w K) T s)
  intro i u hu
  by_cases hi : passes w K i u
  · exact Or.inl hi
  apply Or.inr
  have hx := hu.1
  unfold passes at hx
  rw [add_scores] at hx
  obtain ⟨p,hp,h₁,h₂⟩ := h _ _ hu.2 (lt_of_not_ge hi) hx
  exact ⟨p,hp,h₁,h₂⟩

variable (D : Data Pool (Regular Frames))

theorem union_group (U V : FieldFamily) :
    group D (U ⊔ V) = group D U ⊔ group D V :=
  SmallImage.join D.pos U V

theorem inter_group (U V : FieldFamily) :
    group D (U ⊓ V) = group D U ⊓ group D V :=
  SmallImage.meet D.pos U V

theorem finite_bound (s : Finset PairQ) (A : PairQ → FieldFamily) (U : FieldFamily)
    (h : ∀ p ∈ s, group D (A p) ≤ group D U) :
    group D (s.sup A) ≤ group D U := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty]
    exact group_mono D bot_le
  | @insert p s hp ih =>
    rw [Finset.sup_insert,union_group]
    exact sup_le (h p (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- The only rank that can escape a finite window is in the two tails. -/
theorem tail_bound (Z X Y U : FieldFamily) (full : rank D ⊤ = 1)
    (h : group D (Z ⊓ X) ≤ group D (Y ⊔ U)) :
    loss D Z U ≤ (1 - rank D X) + rank D Y := by
  have h₀ := triangle D Z (Z ⊓ X) U
  have h₁ := triangle D (Z ⊓ X) (Y ⊔ U) U
  rw [(loss_zero D _ _).mpr h,sum_loss] at h₁
  have h₂ := loss_mono D (show Z ≤ (⊤ : FieldFamily) from le_top) X
  have h₃ := (dimension_bounds (point D (Y ⊓ U))).1
  rw [dim_point] at h₃
  unfold loss at *
  rw [inf_eq_right.mpr inf_le_left] at h₀
  rw [top_inf_eq,full] at h₂
  linarith

end
end Graviterra.Exterior

namespace Graviterra.Exterior
open Filter SmallImage SmallImage.RankMetric SevenModel Finset Topology
noncomputable section
variable (F : Ultrafilter ℕ) (hF : (F : Filter ℕ) ≤ atTop)

/-- An intrinsic description of a cut using just the ordered lattice and the
two input flags. Intersections are taken at rational thresholds. The
quantification over upper bounds expresses the join in the distinguished
lattice without identifying it with an algebraic sum of infinitely many spaces. -/
def gridBelow (X Y : ℝ → FieldFamily) (t : ℝ) (V : FieldFamily) : Prop :=
  let D := rankData F hF
  ∀ δ : ℝ, 0 < δ → ∀ U : FieldFamily,
    (∀ p : PairQ, t-δ < (p.1:ℝ) + (p.2:ℝ) →
      group D (X p.1) ⊓ group D (Y p.2) ≤ group D U) → group D V ≤ group D U

set_option maxHeartbeats 1200000 in
/-- The continuous upper-rectangle sum of two flags in a common frame
is exactly the flag of their added weights, including atoms on the boundary. -/
theorem grid_sum_of_limits (g : Frames) (w v : Fin 3 → ℝ) (t : ℝ) (V : FieldFamily)
    (tails : Tendsto (fun K : ℝ => rank (rankData F hF) (levels g w K)) atTop (𝓝 0) ∧
      Tendsto (fun K : ℝ => rank (rankData F hF) (levels g w (-K))) atTop (𝓝 1))
    (left : Tendsto (fun d : ℝ => rank (rankData F hF) (levels g (w+v) (t-d))) (𝓝[>] 0)
      (𝓝 (rank (rankData F hF) (levels g (w+v) t)))) :
    group (rankData F hF) V ≤ (model F hF g (w+v) t).toAddSubgroup ↔
      gridBelow F hF (levels g w) (levels g v) t V := by
  let D := rankData F hF
  let Z := levels g (w+v)
  let X := levels g w
  change group D V ≤ group D (Z t) ↔ _
  constructor
  · intro h δ hd U hu
    apply h.trans
    apply (loss_zero D _ _).mp
    refine le_antisymm ?_ (loss_nonneg D _ _)
    obtain ⟨hp,hn⟩ := tails
    have lim : Tendsto (fun K : ℝ => 1 - rank D (X (-K)) + rank D (X K))
        atTop (𝓝 0) := by
      simpa only [sub_self,add_zero] using ((tendsto_const_nhds (x:=(1:ℝ))).sub hn).add hp
    apply le_of_tendsto_of_tendsto tendsto_const_nhds lim
    filter_upwards [eventually_gt_atTop (0:ℝ)] with K hK
    apply tail_bound D _ _ _ _ (mass_one D (fun _ => rfl))
    obtain ⟨s,hs,hcov⟩ := rect_window g w v K t δ hK hd
    apply (group_mono D hcov).trans
    rw [union_group,union_group]
    apply sup_le_sup le_rfl
    apply finite_bound
    intro p hp
    unfold rect
    rw [inter_group]
    exact hu p (hs p hp)
  · intro h
    apply (loss_zero D _ _).mp
    refine le_antisymm ?_ (loss_nonneg D _ _)
    have lim : Tendsto (fun δ : ℝ => rank D (Z (t-δ)) - rank D (Z t))
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [D,Z,sub_self] using left.sub
        (tendsto_const_nhds (x:=rank D (Z t)))
    apply le_of_tendsto_of_tendsto tendsto_const_nhds lim
    filter_upwards [self_mem_nhdsWithin] with δ hd
    change 0 < δ at hd
    have hV : group D V ≤ group D (Z (t-δ)) := by
      apply h δ hd
      intro p hp
      rw [← inter_group]
      exact group_mono D (rect_le g w v p _ hp)
    have hZ : group D (Z t) ≤ group D (Z (t-δ)) :=
      model_antitone F hF g (w+v) (sub_le_self _ hd.le)
    have eq : rank D (Z (t-δ) ⊓ Z t) = rank D (Z t) := by
      have e : group D (Z (t-δ) ⊓ Z t) = group D (Z t) := by
        rw [inter_group,inf_eq_right.mpr hZ]
      exact le_antisymm (rank_le D e.le) (rank_le D e.ge)
    have a := triangle D V (Z (t-δ)) (Z t)
    rw [(loss_zero D _ _).mpr hV,zero_add] at a
    unfold loss at *
    rw [eq] at a
    exact a

#print axioms grid_sum_of_limits
end
end Graviterra.Exterior

namespace Graviterra.Exterior
open Filter Topology SmallImage SmallImage.RankMetric SevenModel
noncomputable section
variable (F : Ultrafilter ℕ) (hF : (F : Filter ℕ) ≤ atTop)

/-- Every summand carries the same number of retained words, even
though its change of basis can differ. -/
theorem level_rate (g : Frames) (w : Fin 3 → ℝ) (t : ℝ) (i : ℕ) :
    rate (Nat.card (levels g w t i)) (Nat.card (Regular Frames i)) =
      rate (Nat.card (realizedCut w t (viewFrame g).A i)) (Nat.card (Exterior.Stage i)) := by
  let U := weighted (weight w) (cutoff w t (2*i^4)) i (2*i^4)
  have e (c : Chart3) : Nat.card (realizedCut w t c.A i) = Nat.card U :=
    (Nat.card_congr (U.equivMapOfInjective (actHom (c.A i) (2*i^4))
      (c.isom i).injective).toEquiv).symm
  exact together_rate (fun r : Frames => realizedCut w t (viewFrame (r⁻¹*g)).A i)
    _ (fun r => (e _).trans (e _).symm)

theorem level_limit (g : Frames) (w : Fin 3 → ℝ) (t : ℝ) :
    Tendsto (fun i => rate (Nat.card (realizedCut w t (viewFrame g).A i))
      (Nat.card (Exterior.Stage i))) F (𝓝 (rank (rankData F hF) (levels g w t))) :=
  (limit_rank (rankData F hF) (levels g w t)).congr (level_rate g w t)

theorem level_gaussian (g : Frames) (w : Fin 3 → ℝ) {σ : ℝ}
    (hs : 0 < σ) (hw : ∑ i, (w i)^2 = σ^2) (t : ℝ) :
    rank (rankData F hF) (levels g w t) = SignLimits.gauss (SignLimits.cut (t/σ)) :=
  tendsto_nhds_unique (level_limit F hF g w t)
    ((gaussian_lift g.val g.inv g.val_inv g.inv_val (viewFrame g).A
      (fun _ hn => red_lift hn _) w hs hw t).mono_left hF)

theorem level_zero (g : Frames) (t : ℝ) :
    rank (rankData F hF) (levels g 0 t) = SignLimits.cut t 0 := by
  apply tendsto_nhds_unique (level_limit F hF g 0 t)
  apply tendsto_const_nhds.congr'
  filter_upwards [hF (eventually_ge_atTop 1)] with i hi
  obtain ⟨B,_,hB,_⟩ := inverse_available g.val g.inv g.val_inv g.inv_val (viewFrame g).A
    (fun _ hn => red_lift hn _) i
  have hm : 0 < 2*i^4 := by have : 0 < i := hi; positivity
  exact (SignLimits.zero_rank (I := Fin 3) hi (2*i^4) t).symm.trans
    (lifted_rank 0 t _ _ hB hm).symm

theorem level_scale {w : Fin 3 → ℝ} (hw : w ≠ 0) :
    ∃ σ : ℝ, 0 < σ ∧ ∑ i, (w i)^2 = σ^2 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hw
  have h : 0 < ∑ j, (w j)^2 :=
    (sq_pos_of_ne_zero hi).trans_le (Finset.single_le_sum (f := fun k => (w k)^2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ i))
  exact ⟨_,Real.sqrt_pos.mpr h,(Real.sq_sqrt h.le).symm⟩

theorem level_tails (g : Frames) (w : Fin 3 → ℝ) :
    Tendsto (fun K : ℝ => rank (rankData F hF) (levels g w K)) atTop (𝓝 0) ∧
    Tendsto (fun K : ℝ => rank (rankData F hF) (levels g w (-K))) atTop (𝓝 1) := by
  by_cases h : w = 0
  · subst w
    simp_rw [level_zero]
    constructor
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop (0:ℝ)] with K hK
      simp [SignLimits.cut,hK.not_ge]
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop (0:ℝ)] with K hK
      simp [SignLimits.cut,hK.le]
  obtain ⟨σ,hs,hw⟩ := level_scale h
  simp_rw [level_gaussian F hF g w hs hw]
  exact ⟨SignLimits.gauss_cut_top.comp (tendsto_id.atTop_div_const hs),
    SignLimits.gauss_cut_bot.comp (tendsto_neg_atTop_atBot.atBot_div_const hs)⟩

theorem level_left (g : Frames) (w : Fin 3 → ℝ) (t : ℝ) :
    Tendsto (fun d : ℝ => rank (rankData F hF) (levels g w (t-d))) (𝓝[>] 0)
      (𝓝 (rank (rankData F hF) (levels g w t))) := by
  by_cases h : w = 0
  · subst w
    simp_rw [level_zero]
    apply tendsto_const_nhds.congr'
    rcases le_or_gt t 0 with ht | ht
    · filter_upwards [self_mem_nhdsWithin] with d hd
      have hpos : 0 < d := hd
      simp [SignLimits.cut,ht,show t-d ≤ 0 by linarith]
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)] with d hd
      have hlt : d < t := hd
      simp [SignLimits.cut,ht.not_ge,show ¬ t-d ≤ 0 by linarith]
  obtain ⟨σ,hs,hw⟩ := level_scale h
  simp_rw [level_gaussian F hF g w hs hw]
  have e : Tendsto (fun d : ℝ => t-d) (𝓝[>] 0) (𝓝 t) := by
    have ht : Tendsto (fun d : ℝ => t-d) (𝓝 0) (𝓝 (t-0)) :=
      (tendsto_const_nhds (x := t)).sub tendsto_id
    rw [sub_zero] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  exact (SignLimits.gauss_cut_cont.tendsto _).comp (e.div_const σ)

#print axioms level_gaussian
#print axioms level_zero
#print axioms level_tails
#print axioms level_left
end
end Graviterra.Exterior

namespace Graviterra.Exterior
open Filter SmallImage SmallImage.RankMetric SevenModel Finset Topology
noncomputable section
variable (F : Ultrafilter ℕ) (hF : (F : Filter ℕ) ≤ atTop)

/-- Adding the weights realizes the full continuous rectangle formula. -/
theorem continuous_sum (g : Frames) (w v : Fin 3 → ℝ) (t : ℝ) (V : FieldFamily) :
    group (rankData F hF) V ≤ (model F hF g (w+v) t).toAddSubgroup ↔
      gridBelow F hF (levels g w) (levels g v) t V :=
  grid_sum_of_limits F hF g w v t V (level_tails F hF g w) (level_left F hF g (w+v) t)

/-- The rectangle formula is intrinsic for every pair. The common basis
is constructed from the inputs, and the characterization on the right
only refers to the original cuts and the order on distinguished subspaces. -/
theorem model_sum (g k : Frames) (w v : Fin 3 → ℝ) :
    ∃ (u : Frames) (σ : Equiv.Perm (Fin 3)),
      upperSpan w u.val = upperSpan w g.val ∧
      upperSpan (v ∘ σ) u.val = upperSpan v k.val ∧
      ∀ (t : ℝ) (V : FieldFamily),
        group (rankData F hF) V ≤ (model F hF u (w + (v ∘ σ)) t).toAddSubgroup ↔
          gridBelow F hF (levels g w) (levels k v) t V := by
  obtain ⟨u,σ,he,he',_⟩ := model_pair F hF g k w v
  refine ⟨u,σ,he,he',?_⟩
  intro t V
  rw [continuous_sum]
  have e1 (t : ℝ) := model_congr F hF u g w w t he
  have e2 (t : ℝ) := model_congr F hF u k (v ∘ σ) v t he'
  simp only [gridBelow,group_levels,e1,e2]

/-- The rectangle test has at most one answer at a given threshold. -/
theorem sum_unique (X Y : ℝ → FieldFamily) (t : ℝ) (A B : FieldFamily)
    (ha : ∀ V, group (rankData F hF) V ≤ group (rankData F hF) A ↔ gridBelow F hF X Y t V)
    (hb : ∀ V, group (rankData F hF) V ≤ group (rankData F hF) B ↔ gridBelow F hF X Y t V) :
    group (rankData F hF) A = group (rankData F hF) B :=
  le_antisymm ((hb A).mpr ((ha A).mp le_rfl)) ((ha B).mpr ((hb B).mp le_rfl))

/-- The same statement for two arbitrary successful changes of frame. -/
theorem sum_congr (g k : Frames) (w v : Fin 3 → ℝ) (a b : Frames)
    (x y z u : Fin 3 → ℝ) (t : ℝ)
    (hx : upperSpan x a.val = upperSpan w g.val)
    (hy : upperSpan y a.val = upperSpan v k.val)
    (hz : upperSpan z b.val = upperSpan w g.val)
    (hu : upperSpan u b.val = upperSpan v k.val) :
    model F hF a (x+y) t = model F hF b (z+u) t := by
  have e1 (r : ℝ) := model_congr F hF a g x w r hx
  have e2 (r : ℝ) := model_congr F hF a k y v r hy
  have e3 (r : ℝ) := model_congr F hF b g z w r hz
  have e4 (r : ℝ) := model_congr F hF b k u v r hu
  have eq := sum_unique F hF (levels g w) (levels k v) t
    (levels a (x+y) t) (levels b (z+u) t)
  have h : group (rankData F hF) (levels a (x+y) t) =
      group (rankData F hF) (levels b (z+u) t) := by
    apply eq
    · intro V
      rw [group_levels,continuous_sum]
      simp only [gridBelow,group_levels,e1,e2]
    · intro V
      rw [group_levels,continuous_sum]
      simp only [gridBelow,group_levels,e3,e4]
  exact le_antisymm h.le h.ge

#print axioms continuous_sum
#print axioms model_sum
#print axioms sum_unique
#print axioms sum_congr
end
end Graviterra.Exterior
