import TetraStereo.Combinatorics.LeapSelectionSlots
import TetraStereo.Combinatorics.LeapLine

/-!
# Separating repeated entries by a partite construction
A copy of each ordered nonconstant zero sum is included. At each step a
Hales–Jewett line makes one more fiber monochromatic on a surviving copy.
-/

namespace EmptySimplex.Leap
open EmptySimplex.Contraction Selection Finset
open scoped Classical
noncomputable section
variable {p k : ℕ} [Fact p.Prime]

abbrev Edge (p k : ℕ) := {a : Fin p → Space p k // (∑ i, a i) = 0 ∧ ¬ Same a}

structure Frame (p k : ℕ) where
  X : Type
  η : Type
  xf : Fintype X
  yf : Fintype η
  u : X → η → ZMod p
  π : X → Space p k
  inj : Function.Injective u
  proj : ∀ x : Fin p → X, (∑ i, u (x i)) = 0 → (∑ i, π (x i)) = 0
  indep : ∀ x : Fin p → X, (∑ i, u (x i)) = 0 → Same x ∨ Function.Injective x
  fiber : ∀ x : Fin p → X, (∑ i, u (x i)) = 0 → Same (π ∘ x) → Same x

theorem constant_sum {ι : Type} (v : ι → ZMod p) : ∑ _ : Fin p, v = 0 := by
  funext j
  simp [sum_apply, nsmul_eq_mul]

theorem two_zero (u : Fin p → Space p k) (x y : Space p k)
    (hu : ∀ i, u i = x ∨ u i = y) (h : ∑ i, u i = 0) : Same u := by
  by_contra he
  have ne : x ≠ y := by
    rintro rfl
    exact he (fun i j ↦ (or_self_iff.mp (hu i)).trans (or_self_iff.mp (hu j)).symm)
  obtain ⟨d,hd⟩ := Function.ne_iff.mp ne
  obtain ⟨hl,hr⟩ := two_value u x y hu he
  have z : (∑ i, if u i = x then x d - y d else 0) = 0 := by
    calc
      _ = ∑ i, (u i d - y d) := sum_congr rfl fun i _ ↦ by
        rcases hu i with hi|hi <;> simp [hi,Ne.symm ne]
      _ = 0 := by
        rw [sum_sub_distrib]
        have e := congrFun h d
        simp only [sum_apply,Pi.zero_apply] at e
        simp [e,nsmul_eq_mul]
  rw [← sum_filter, sum_const, nsmul_eq_mul] at z
  exact hr.not_ge (Nat.le_of_dvd hl ((ZMod.natCast_eq_zero_iff _ _).mp
    ((mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr hd))))

def startU (x : Edge p k × Fin p) : Fin p ⊕ Edge p k → ZMod p :=
  Sum.elim (marker x.2) (fun b ↦ if x.1 = b then 1 else 0)

theorem start_cases (x : Fin p → Edge p k × Fin p) (h : ∑ i, startU (x i) = 0) :
    Same (fun i ↦ (x i).1) ∧
    (Same (fun i ↦ (x i).2) ∨ Function.Bijective (fun i ↦ (x i).2)) := by
  constructor
  · apply uniform_tags
    intro b
    simpa only [sum_apply,Pi.zero_apply,startU,Sum.elim_inr] using congrFun h (.inr b)
  · apply marker_classify
    intro b
    simpa only [sum_apply,Pi.zero_apply,startU,Sum.elim_inl] using congrFun h (.inl b)

def start (k : ℕ) (hp : 2 < p) : Frame p k where
  X := Edge p k × Fin p
  η := Fin p ⊕ Edge p k
  xf := inferInstance
  yf := inferInstance
  u := startU
  π x := x.1.val x.2
  inj := by
    intro x y e
    have a := congrFun e (.inr y.1)
    simp [startU] at a
    exact Prod.ext a (marker_distinct hp (funext fun j ↦ congrFun e (.inl j)))
  proj := by
    intro x h
    obtain ⟨he,hs|hb⟩ := start_cases x h
    · refine Eq.trans (sum_congr rfl ?_) (constant_sum ((x 0).1.val (x 0).2))
      intro j _
      rw [show x j = x 0 from Prod.ext (he j 0) (hs j 0)]
    · let e := Equiv.ofBijective (fun i ↦ (x i).2) hb
      refine Eq.trans (sum_congr rfl ?_) ((e.sum_comp (x 0).1.val).trans (x 0).1.property.1)
      intro j _
      exact congrArg (fun b : Edge p k ↦ b.val (x j).2) (he j 0)
  indep := by
    intro x h
    obtain ⟨he,hs|hb⟩ := start_cases x h
    · exact .inl fun i j ↦ Prod.ext (he i j) (hs i j)
    · exact .inr fun _ _ e ↦ hb.1 (congrArg Prod.snd e)
  fiber := by
    intro x h eq
    obtain ⟨he,hs|hb⟩ := start_cases x h
    · exact fun i j ↦ Prod.ext (he i j) (hs i j)
    · exfalso
      apply (x 0).1.property.2
      intro i j
      obtain ⟨a,rfl⟩ := hb.2 i
      obtain ⟨b,rfl⟩ := hb.2 j
      have z := eq a b
      simp only [Function.comp_apply,show (x a).1 = (x 0).1 from he a 0,
        show (x b).1 = (x 0).1 from he b 0] at z
      exact z

def Realizes (B : Frame p k) (K : Type) (T : Finset (Space p k)) : Prop :=
  ∀ f : B.X → K, ∃ g : Space p k → K, ∀ e : Edge p k, ∃ x : Fin p → B.X,
    (∑ i, B.u (x i)) = 0 ∧ (∀ i, B.π (x i) = e.val i) ∧
    ∀ i, e.val i ∈ T → f (x i) = g (e.val i)

theorem initial (k : ℕ) (hp : 2 < p) (K : Type) [Nonempty K] :
    Realizes (start k hp) K ∅ := by
  intro f
  refine ⟨fun _ ↦ Classical.arbitrary K, fun e ↦ ⟨fun i ↦ (e,i), ?_, fun _ ↦ rfl, by simp⟩⟩
  change ∑ i, startU (e,i) = 0
  funext j
  rw [sum_apply]
  cases j with
  | inl j =>
    simpa [startU] using sum_marker (Equiv.refl (Fin p)) j (fun _ ↦ 1)
  | inr b =>
    by_cases h : e = b <;> simp [startU,h,nsmul_eq_mul]


variable {B : Frame p k} {a : Space p k} {ι : Type}
abbrev Words (B : Frame p k) (a : Space p k) (ι : Type) :=
  {y : Space p k × (ι → B.X) // (∀ j, B.π (y.2 j) = a ∨ B.π (y.2 j) = y.1) ∧
    ∃ j, B.π (y.2 j) = y.1}

omit [Fact p.Prime] in
theorem word_ext {x y : Words B a ι} (h : ∀ j, x.val.2 j = y.val.2 j) : x = y := by
  obtain ⟨i,hi⟩ := x.property.2
  obtain ⟨j,hj⟩ := y.property.2
  apply Subtype.ext
  refine Prod.ext ?_ (funext h)
  rw [h i] at hi
  rw [← h j] at hj
  rcases y.property.1 i with eq|eq
  · rcases x.property.1 j with e|e
    · exact (hi.symm.trans eq).trans (hj.symm.trans e).symm
    · exact e.symm.trans hj
  · exact hi.symm.trans eq

def encode (x : Words B a ι) : Fin k ⊕ (ι × B.η) → ZMod p :=
  Sum.elim x.val.1 (fun z ↦ B.u (x.val.2 z.1) z.2)

omit [Fact p.Prime] in
theorem encode_zero (x : Fin p → Words B a ι) :
    (∑ i, encode (x i)) = 0 ↔
    (∑ i, (x i).val.1) = 0 ∧ ∀ j, (∑ i, B.u ((x i).val.2 j)) = 0 := by
  constructor
  · intro h
    constructor
    · funext d
      simpa only [sum_apply,Pi.zero_apply,encode,Sum.elim_inl] using congrFun h (.inl d)
    · intro j
      funext d
      simpa only [sum_apply,Pi.zero_apply,encode,Sum.elim_inr] using congrFun h (.inr (j,d))
  · rintro ⟨h,h'⟩
    funext d
    cases d with
    | inl i => simpa only [sum_apply,Pi.zero_apply,encode,Sum.elim_inl] using congrFun h i
    | inr z => simpa only [sum_apply,Pi.zero_apply,encode,Sum.elim_inr] using congrFun (h' z.1) z.2

def enlarge (B : Frame p k) (a : Space p k) (ι : Type) [Fintype ι] : Frame p k where
  X := Words B a ι
  η := Fin k ⊕ (ι × B.η)
  xf := by letI := B.xf; exact inferInstance
  yf := by letI := B.yf; exact inferInstance
  u := encode
  π x := x.val.1
  inj := fun _ _ h ↦ word_ext fun j ↦ B.inj (funext fun d ↦ congrFun h (.inr (j,d)))
  proj := fun x h ↦ ((encode_zero x).mp h).1
  indep := by
    intro x h
    have coord := ((encode_zero x).mp h).2
    by_cases eq : ∀ j, Same (fun i ↦ (x i).val.2 j)
    · exact .inl fun i l ↦ word_ext fun j ↦ eq j i l
    · push Not at eq
      obtain ⟨j,hj⟩ := eq
      have inj := (B.indep _ (coord j)).resolve_left hj
      exact .inr fun _ _ e ↦ inj (congrArg (fun y ↦ y.val.2 j) e)
  fiber := by
    intro x h eq i l
    apply word_ext
    intro j
    have z := ((encode_zero x).mp h).2 j
    refine B.fiber _ z (two_zero _ a (x 0).val.1 ?_ (B.proj _ z)) i l
    intro n
    exact ((x n).property.1 j).imp_right (fun e ↦ e.trans (eq n 0))

abbrev Fiber (B : Frame p k) (a : Space p k) := {x : B.X // B.π x = a}

def fill (u : ι → Fiber B a) [Nonempty ι] : Words B a ι :=
  ⟨(a,fun j ↦ (u j).val), fun j ↦ .inl (u j).property,
    ⟨Classical.arbitrary ι, (u _).property⟩⟩

def template (l : Combinatorics.Line (Fiber B a) ι) (x : B.X) : Words B a ι :=
  ⟨(B.π x,fun j ↦ (l.idxFun j).elim x Subtype.val), by
    constructor
    · intro j
      dsimp
      cases l.idxFun j with
      | none => exact .inr rfl
      | some v => exact .inl v.property
    · obtain ⟨j,hj⟩ := l.proper
      exact ⟨j,by simp [hj]⟩⟩

theorem template_zero (l : Combinatorics.Line (Fiber B a) ι) (x : Fin p → B.X)
    (h : (∑ i, B.u (x i)) = 0) : ∑ i, encode (template l (x i)) = 0 := by
  refine (encode_zero _).mpr ⟨B.proj x h, fun j ↦ ?_⟩
  simp only [template]
  cases l.idxFun j with
  | none => exact h
  | some v => exact constant_sum (B.u v.val)

omit [Fact p.Prime] in
theorem template_eq [Nonempty ι] (l : Combinatorics.Line (Fiber B a) ι) (x : Fiber B a) :
    template l x.val = fill (l x) := by
  apply word_ext
  intro j
  change (l.idxFun j).elim x.val Subtype.val = ((l.idxFun j).getD x).val
  cases l.idxFun j <;> rfl


theorem step (K : Type) [Fintype K] [Nonempty K] {T : Finset (Space p k)}
    (a : Space p k) (h : Realizes B K T) : ∃ D : Frame p k, Realizes D K (insert a T) := by
  letI := B.xf
  obtain ⟨ι,fi,hj⟩ := line_exists (Fiber B a) K
  obtain ⟨l₀,_⟩ := hj (fun _ ↦ Classical.arbitrary K)
  letI : Nonempty ι := ⟨l₀.proper.choose⟩
  refine ⟨enlarge B a ι, ?_⟩
  intro f
  obtain ⟨l,c,hl⟩ := hj (fun u ↦ f (fill u))
  obtain ⟨g,hg⟩ := h (fun x ↦ f (template l x))
  refine ⟨fun d ↦ if d = a then c else g d, fun e ↦ ?_⟩
  obtain ⟨x,hx,hπ,hf⟩ := hg e
  refine ⟨fun i ↦ template l (x i), template_zero l x hx, hπ, ?_⟩
  intro i hi
  change f (template l (x i)) = if e.val i = a then c else g (e.val i)
  split
  next he =>
    let v : Fiber B a := ⟨x i,(hπ i).trans he⟩
    exact (congrArg f (template_eq l v)).trans (hl v)
  next he => exact hf i ((mem_insert.mp hi).resolve_left he)

theorem lift_exists (p k : ℕ) [Fact p.Prime] (hp : 2 < p) (K : Type) [Fintype K] [Nonempty K] :
    ∃ (X η : Type) (_ : Fintype X) (_ : Fintype η)
    (u : X → η → ZMod p) (π : X → Space p k), Function.Injective u ∧
    (∀ x : Fin p → X, (∑ i, u (x i)) = 0 → (∑ i, π (x i)) = 0) ∧
    (∀ x : Fin p → X, (∑ i, u (x i)) = 0 → (∀ i j, x i = x j) ∨ Function.Injective x) ∧
    (∀ x : Fin p → X, (∑ i, u (x i)) = 0 → (∀ i j, π (x i) = π (x j)) → ∀ i j, x i = x j) ∧
    (∀ f : X → K, ∃ g : Space p k → K, ∀ a : Fin p → Space p k, (∑ i, a i) = 0 →
      ¬ (∀ i j, a i = a j) → ∃ x : Fin p → X, (∑ i, u (x i)) = 0 ∧
      (∀ i, π (x i) = a i) ∧ (∀ i, f (x i) = g (a i))) := by
  have all (T : Finset (Space p k)) : ∃ B : Frame p k, Realizes B K T := by
    induction T using Finset.induction_on with
    | empty => exact ⟨_,initial k hp K⟩
    | @insert a T _ ih =>
      obtain ⟨B,hB⟩ := ih
      exact step K a hB
  obtain ⟨B,hB⟩ := all univ
  refine ⟨B.X,B.η,B.xf,B.yf,B.u,B.π,B.inj,B.proj,B.indep,B.fiber,fun f ↦ ?_⟩
  obtain ⟨g,hg⟩ := hB f
  refine ⟨g,fun a hz hn ↦ ?_⟩
  obtain ⟨x,hx,hπ,hf⟩ := hg ⟨a,hz,hn⟩
  exact ⟨x,hx,hπ,fun i ↦ hf i (mem_univ _)⟩

assert_kernel_only constant_sum
assert_kernel_only two_zero
assert_kernel_only start_cases
assert_kernel_only initial
assert_kernel_only word_ext
assert_kernel_only encode_zero
assert_kernel_only template_zero
assert_kernel_only template_eq
assert_kernel_only step
assert_kernel_only lift_exists
end
end EmptySimplex.Leap
