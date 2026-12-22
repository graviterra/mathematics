module

public import Mathlib.Order.Preorder.Finite
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-!
# Finite reconstruction by tensor powers

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

For each degree m, the free module on m-tuples is quotiented by R m, the
span of additivity and scalar multiplication relations in each slot. P m A
is the span of the classes of tuples with all entries in A. The sum ranges
over alternatives, so the choice of A remains fixed across the m slots.

No finiteness assumption is imposed on the field or on the dimension of V.
The families are nonempty because the empty family and the singleton family
of the zero subspace have identical records in every positive degree.
-/

noncomputable section

/-! ## Maximal alternatives and their down-set -/
namespace Graviterra.TensorDetection

open Set
universe v
variable {α : Type v} [PartialOrder α] {S T : Set α} {a : α}

def down (S : Set α) := {a | ∃ b ∈ S, a ≤ b}
def peaks (S : Set α) := {a | Maximal (· ∈ S) a}

theorem below (h : a ∈ S) : a ∈ down S := ⟨a,h,le_rfl⟩

theorem peaks_sub : peaks S ⊆ S := fun _ h => h.1

theorem down_le : down S ⊆ down T ↔ S ⊆ down T := by
  refine ⟨fun h _ x => h (below x),?_⟩
  rintro h _ ⟨b,hb,le⟩
  obtain ⟨c,hc,e⟩ := h hb
  exact ⟨_,hc,le.trans e⟩

theorem down_mono (h : S ⊆ T) : down S ⊆ down T :=
  down_le.mpr (fun _ x => below (h x))

theorem peaks_down (S : Set α) : peaks (down S) = peaks S := by
  ext x
  constructor
  · rintro ⟨⟨b,hb,le⟩,maxi⟩
    have e : b = x := le_antisymm (maxi (below hb) le) le
    exact ⟨e ▸ hb,fun _ ha => maxi (below ha)⟩
  rintro ⟨hx,m⟩
  refine ⟨below hx,?_⟩
  rintro _ ⟨a,ha,h⟩ l
  exact h.trans (m ha (l.trans h))

structure Based (S : Set α) : Prop where
  finite : (peaks S).Finite
  nonempty : (peaks S).Nonempty
  covers : S ⊆ down (peaks S)

theorem based (h : S.Finite) (ne : S.Nonempty) : Based S := by
  refine ⟨h.subset peaks_sub,h.exists_maximal ne,?_⟩
  intro a ha
  obtain ⟨b,le,hb⟩ := h.exists_le_maximal ha
  exact ⟨_,hb,le⟩

theorem Based.down_peaks (h : Based S) : down (peaks S) = down S :=
  Subset.antisymm (down_mono peaks_sub) (down_le.mpr h.covers)

theorem Based.peaks_iff (h : Based S) (k : Based T) :
    peaks S = peaks T ↔ down S = down T := by
  constructor
  · exact fun e => h.down_peaks.symm.trans ((congrArg down e).trans k.down_peaks)
  exact fun e => (peaks_down S).symm.trans ((congrArg peaks e).trans (peaks_down T))

end Graviterra.TensorDetection

/-! ## Pure words and multilinear functionals -/
namespace Graviterra.TensorDetection

open Function Set Finsupp
universe u v w z
variable (K : Type u) [CommRing K] (V : Type v) [AddCommGroup V] [Module K V]
  (I : Type w) [DecidableEq I]

def relations : Submodule K ((I → V) →₀ K) :=
  Submodule.span K {z | ∃ (x : I → V) (i : I),
    (∃ a b : V, z = single (Function.update x i (a + b)) (1 : K) -
      (single (Function.update x i a) 1 + single (Function.update x i b) 1)) ∨
    (∃ (r : K) (a : V), z = single (Function.update x i (r • a)) (1 : K) -
      r • single (Function.update x i a) 1)}

abbrev Tensor := ((I → V) →₀ K) ⧸ relations K V I

variable {V I}

def word (x : I → V) : Tensor K V I := (relations K V I).mkQ (single x 1)

variable {K} {W : Type z} [AddCommGroup W] [Module K W]

def lift (f : MultilinearMap (RingHom.id K) (fun _ : I => V) W) : Tensor K V I →ₗ[K] W :=
  (relations K V I).liftQ (linearCombination K f) (by
    apply Submodule.span_le.mpr
    intro z hz
    change linearCombination K f z = 0
    rcases hz with ⟨x, i, (⟨a, b, rfl⟩ | ⟨r, a, rfl⟩)⟩
    · rw [map_sub,map_add,linearCombination_single,linearCombination_single,
        linearCombination_single,one_smul,one_smul,one_smul,f.map_update_add,sub_self]
    · rw [map_sub,map_smul,linearCombination_single,linearCombination_single,one_smul,
        one_smul,f.map_update_smul,RingHom.id_apply,sub_self])

@[simp] theorem lift_word (f : MultilinearMap (RingHom.id K) (fun _ : I => V) W) (x : I → V) :
    lift f (word K x) = f x := by
  change linearCombination K f (single x 1) = _
  rw [linearCombination_single,one_smul]

end Graviterra.TensorDetection

/-! ## Tensor powers and sums over alternatives -/
namespace Graviterra.TensorDetection

open Function Set
universe u v w
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
  {I : Type w} [DecidableEq I]

def power (I : Type w) [DecidableEq I] (A : Submodule K V) : Submodule K (Tensor K V I) :=
  Submodule.span K ((word K) '' {x : I → V | ∀ i, x i ∈ A})

def record (I : Type w) [DecidableEq I] (S : Set (Submodule K V)) : Submodule K (Tensor K V I) :=
  ⨆ A ∈ S, power I A

variable {A B : Submodule K V} {P : Submodule K (Tensor K V I)}
  {S T : Set (Submodule K V)}

theorem word_mem {x : I → V} (h : ∀ i, x i ∈ A) : word K x ∈ power I A :=
  Submodule.subset_span ⟨x,h,rfl⟩

theorem power_le : power I A ≤ P ↔ ∀ x : I → V, (∀ i, x i ∈ A) → word K x ∈ P := by
  constructor
  · exact fun h _ hx => h (word_mem hx)
  intro h
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,rfl⟩
  exact h x hx

theorem power_mono (I : Type w) [DecidableEq I] (h : A ≤ B) : power I A ≤ power I B :=
  power_le.mpr fun _ hx => word_mem fun i => h (hx i)

theorem record_le : record I S ≤ P ↔ ∀ A ∈ S, power I A ≤ P := by
  simp only [record,iSup_le_iff]

theorem member (I : Type w) [DecidableEq I] (h : A ∈ S) : power I A ≤ record I S :=
  record_le.mp le_rfl A h

end Graviterra.TensorDetection

/-! ## Product witnesses and detection -/
namespace Graviterra.TensorDetection

open Function Set
universe u v w z
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
  {I : Type w} [DecidableEq I] {J : Type z} [Fintype I] {C : Submodule K V}

def product (f : I → V →ₗ[K] K) : Tensor K V I →ₗ[K] K :=
  lift ((MultilinearMap.mkPiAlgebra K I K).compLinearMap f)

theorem product_word (f : I → V →ₗ[K] K) (x : I → V) :
    product f (word K x) = ∏ i, f i (x i) := lift_word _ x

omit [DecidableEq I] [Fintype I] in
theorem separate {A : Submodule K V} (h : ¬ C ≤ A) :
    ∃ x ∈ C, ∃ f : V →ₗ[K] K, A ≤ LinearMap.ker f ∧ f x = 1 := by
  obtain ⟨x,hx,hn⟩ := Set.not_subset.mp (show ¬ (C : Set V) ⊆ A from h)
  obtain ⟨f,hf,e⟩ := (0 : A →ₗ[K] K).exists_extend_of_notMem hn 1
  exact ⟨x,hx,f,fun y hy => LinearMap.congr_fun hf ⟨y,hy⟩,e⟩

theorem witness (A : I → Submodule K V) (h : ∀ i, ¬ C ≤ A i) :
    ∃ x : I → V, (∀ i, x i ∈ C) ∧ ∃ f : I → V →ₗ[K] K,
      (⨆ i, power I (A i)) ≤ LinearMap.ker (product f) ∧ product f (word K x) = 1 := by
  choose x hx f hf e using fun i => separate (h i)
  refine ⟨x,hx,f,iSup_le ?_,?_⟩
  · intro i
    apply power_le.mpr
    intro y hy
    rw [LinearMap.mem_ker,product_word]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hf i (hy i))
  rw [product_word]
  exact Finset.prod_eq_one (fun i _ => e i)

theorem reconstruction (A : I → Submodule K V) :
    power I C ≤ ⨆ i, power I (A i) ↔ ∃ i, C ≤ A i := by
  constructor
  · intro h
    by_contra! bad
    obtain ⟨x,hx,f,hf,e⟩ := witness A bad
    exact one_ne_zero (e.symm.trans (hf (h (word_mem hx))))
  rintro ⟨i,hi⟩
  exact (power_mono I hi).trans (le_iSup (fun i => power I (A i)) i)

omit [DecidableEq I] [Fintype I] in
theorem record_range (I : Type w) [DecidableEq I] (A : J → Submodule K V) :
    record I (range A) = ⨆ j, power I (A j) := by
  refine le_antisymm (record_le.mpr ?_) (iSup_le fun j => member I (mem_range_self j))
  rintro _ ⟨j,rfl⟩
  exact le_iSup (fun j => power I (A j)) j

theorem detect_cover {S : Set (Submodule K V)} (A : I → Submodule K V)
    (cover : range A = S) : power I C ≤ record I S ↔ ∃ a ∈ S, C ≤ a := by
  rw [← cover,record_range,reconstruction]
  exact ⟨fun ⟨i,h⟩ => ⟨_,mem_range_self i,h⟩,fun ⟨_,⟨i,rfl⟩,h⟩ => ⟨i,h⟩⟩

omit [DecidableEq I] in
theorem slots {α : Type z} {S : Set α} (h : S.Finite) (ne : S.Nonempty)
    (n : S.ncard ≤ Fintype.card I) : ∃ A : I → α, range A = S := by
  let _ := h.fintype
  let _ : Nonempty S := ne.to_subtype
  have le : Fintype.card S ≤ Fintype.card I := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact n
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le le
  refine ⟨fun i => (invFun e i).val,Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact (invFun e i).property
  intro x hx
  exact ⟨e ⟨x,hx⟩,congrArg Subtype.val (leftInverse_invFun e.injective ⟨x,hx⟩)⟩

theorem detect {S : Set (Submodule K V)} (h : S.Finite) (ne : S.Nonempty)
    (n : S.ncard ≤ Fintype.card I) :
    power I C ≤ record I S ↔ ∃ a ∈ S, C ≤ a := by
  obtain ⟨A,e⟩ := slots h ne n
  exact detect_cover A e

theorem at_degree {m : ℕ} {S : Set (Submodule K V)} (h : S.Finite) (ne : S.Nonempty)
    (n : S.ncard ≤ m) :
    power (Fin m) C ≤ record (Fin m) S ↔ ∃ a ∈ S, C ≤ a :=
  detect h ne (by rwa [Fintype.card_fin])

end Graviterra.TensorDetection

/-! ## Recovery at a single degree and equality in all degrees -/
namespace Graviterra.TensorDetection

open Set
universe u v w
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
  {S T : Set (Submodule K V)} {C : Submodule K V} {n : ℕ}

def grades (S : Set (Submodule K V)) (n : ℕ) := record (Fin (n+1)) S

def decode (W : (n : ℕ) → Submodule K (Tensor K V (Fin (n+1)))) : Set (Submodule K V) :=
  {C | ∀ n, power (Fin (n+1)) C ≤ W n}

theorem adjunction (W : (n : ℕ) → Submodule K (Tensor K V (Fin (n+1)))) :
    grades S ≤ W ↔ S ⊆ decode W :=
  ⟨fun le C h n => record_le.mp (le n) C h,
    fun h n => record_le.mpr fun _ e => h e n⟩

theorem record_down (I : Type w) [DecidableEq I] (h : down T ⊆ down S) : record I T ≤ record I S := by
  apply record_le.mpr
  intro B hb
  obtain ⟨A,ha,le⟩ := h (below hb)
  exact (power_mono I le).trans (member I ha)

theorem record_peaks (I : Type w) [DecidableEq I] (h : Based S) : record I (peaks S) = record I S :=
  le_antisymm (record_down I h.down_peaks.subset) (record_down I h.down_peaks.symm.subset)

theorem recover (h : Based S) (size : (peaks S).ncard ≤ n) :
    power (Fin n) C ≤ record (Fin n) S ↔ C ∈ down S := by
  rw [← record_peaks (Fin n) h,← h.down_peaks]
  exact at_degree h.finite h.nonempty size

theorem degree_le (h : Based S) (size : (peaks S).ncard ≤ n) :
    record (Fin n) T ≤ record (Fin n) S ↔ down T ⊆ down S :=
  ⟨fun le => down_le.mpr fun C hc => (recover h size).mp (record_le.mp le C hc),
    record_down _⟩

theorem decode_grades (h : Based S) : decode (grades S) = down S := by
  ext C
  constructor
  · intro hc
    exact (recover h (Nat.le_succ _)).mp (hc _)
  rintro ⟨A,ha,le⟩ i
  exact (power_mono _ le).trans (member _ ha)

theorem grades_le (h : Based S) : grades T ≤ grades S ↔ down T ⊆ down S := by
  rw [adjunction,decode_grades h,down_le]

theorem enough (h : Based S) (size : (peaks S).ncard ≤ n) :
    record (Fin n) T ≤ record (Fin n) S ↔ grades T ≤ grades S :=
  (degree_le h size).trans (grades_le h).symm

theorem degree_eq (hs : Based S) (ht : Based T)
    (s : (peaks S).ncard ≤ n) (t : (peaks T).ncard ≤ n) :
    record (Fin n) S = record (Fin n) T ↔ peaks S = peaks T := by
  rw [hs.peaks_iff ht,le_antisymm_iff,degree_le ht t,degree_le hs s]
  exact ⟨fun h => Subset.antisymm h.1 h.2,fun h => ⟨h.subset,h.symm.subset⟩⟩

theorem grades_eq (hs : Based S) (ht : Based T) :
    grades S = grades T ↔ peaks S = peaks T := by
  rw [hs.peaks_iff ht,le_antisymm_iff,grades_le ht,grades_le hs]
  exact ⟨fun h => Subset.antisymm h.1 h.2,fun h => ⟨h.subset,h.symm.subset⟩⟩

end Graviterra.TensorDetection

end

namespace Graviterra.TensorDetection
open Function Set Finsupp
universe u v

/-- One degree at least as large as the number of maximal alternatives suffices. -/
theorem finite_recovery {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
    {S : Set (Submodule K V)} {C : Submodule K V} {n : ℕ}
    (hs : S.Finite) (ne : S.Nonempty)
    (size : Set.ncard {A : Submodule K V | Maximal (· ∈ S) A} ≤ n) :
    let R (m : ℕ) : Submodule K ((Fin m → V) →₀ K) :=
      Submodule.span K {z | ∃ (x : Fin m → V) (i : Fin m),
        (∃ a b : V, z = single (Function.update x i (a + b)) (1 : K) -
          (single (Function.update x i a) 1 + single (Function.update x i b) 1)) ∨
        (∃ (r : K) (a : V), z = single (Function.update x i (r • a)) (1 : K) -
          r • single (Function.update x i a) 1)}
    let P (m : ℕ) (A : Submodule K V) :=
      Submodule.span K ((fun x : Fin m → V => (R m).mkQ (single x 1)) ''
        {x : Fin m → V | ∀ i, x i ∈ A})
    P n C ≤ (⨆ A ∈ S, P n A) ↔ ∃ A ∈ S, C ≤ A := by
  exact recover (C := C) (n := n) (based hs ne) size

/-- Two families have the same positive-degree records exactly when their maxima agree. -/
theorem finite_classification {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
    {S T : Set (Submodule K V)} (hs : S.Finite) (ns : S.Nonempty)
    (ht : T.Finite) (nt : T.Nonempty) :
    let R (m : ℕ) : Submodule K ((Fin m → V) →₀ K) :=
      Submodule.span K {z | ∃ (x : Fin m → V) (i : Fin m),
        (∃ a b : V, z = single (Function.update x i (a + b)) (1 : K) -
          (single (Function.update x i a) 1 + single (Function.update x i b) 1)) ∨
        (∃ (r : K) (a : V), z = single (Function.update x i (r • a)) (1 : K) -
          r • single (Function.update x i a) 1)}
    let P (m : ℕ) (A : Submodule K V) :=
      Submodule.span K ((fun x : Fin m → V => (R m).mkQ (single x 1)) ''
        {x : Fin m → V | ∀ i, x i ∈ A})
    (∀ n : ℕ, 0 < n → (⨆ A ∈ S, P n A) = ⨆ A ∈ T, P n A) ↔
      {A : Submodule K V | Maximal (· ∈ S) A} = {A : Submodule K V | Maximal (· ∈ T) A} := by
  change (∀ n : ℕ, 0 < n → record (Fin n) S = record (Fin n) T) ↔ peaks S = peaks T
  rw [← grades_eq (based hs ns) (based ht nt)]
  constructor
  · exact fun h => funext fun n => h _ (Nat.succ_pos n)
  intro h n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact congrFun h k

end Graviterra.TensorDetection
