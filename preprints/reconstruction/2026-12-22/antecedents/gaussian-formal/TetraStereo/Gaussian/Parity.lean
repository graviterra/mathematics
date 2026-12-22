import TetraStereo.Gaussian.Heights
import Mathlib.LinearAlgebra.Projection
import Mathlib.Algebra.Field.Subfield.Basic

/-!
# The third observer (Sections 10 and 10.1)

The signed calculations use the two-flag inequalities of Heights. They never
reassociate a sum or postulate a common splitting for the three reports.
The rank assumptions below apply only to the displayed distinguished
subspaces, since a strictly increasing dimension on *all* algebraic
subspaces need not exist.
-/

noncomputable section
namespace Gaussian.Parity

open Heights MeasureTheory
set_option format.width 200

def report (i : Fin 3) (b : Bool × Bool) : Bool :=
  if i = 0 then b.1 else if i = 1 then b.2 else b.1 ^^ b.2

theorem relabel (i j : Fin 3) (h : i ≠ j) :
    Function.Bijective (fun b => (report i b, report j b)) := by
  have h' : ∀ i j : Fin 3, i ≠ j →
      (∀ a b, (report i a, report j a) = (report i b, report j b) → a = b) ∧
      (∀ b : Bool × Bool, ∃ a, (report i a, report j a) = b) := by decide
  exact h' i j h

variable {F : Type*} {G : Geometry F}

/-- Chain and disjoint product data, with one common scale h (log 2).
The number of different flags in the signed diagram is not assumed. -/
structure Coins (G : Geometry F) where
  A : Fin 3 → F
  T : F
  N : F
  h : ℝ
  pos : 0 < h
  bit : ∀ i, G.pair (A i) (A i) = h
  two : G.pair T T = 2 * h
  neg : G.join T N = G.scale 0 T
  chain : ∀ i, G.pair N (A i) = -h
  together : ∀ i j, Function.Bijective (fun b => (report i b, report j b)) →
    G.join (A i) (A j) = T

namespace Coins
variable (c : Coins G)

def twice (i : Fin 3) : F := G.join (c.A i) (c.A i)
def signed (i : Fin 3) : F := G.join c.N (c.twice i)

lemma neg_pair : G.pair c.T c.N = -2 * c.h := by
  have h := G.pair_join_left c.T c.N
  rw [c.neg, G.homogeneous _ _ _ le_rfl, c.two] at h
  linarith

lemma neg_energy : G.pair c.N c.N = 2 * c.h := by
  have h := G.norm_join c.T c.N
  rw [c.neg, G.homogeneous _ _ _ le_rfl, c.two, c.neg_pair] at h
  linarith

lemma full_pair (i : Fin 3) : G.pair (c.A i) c.T = c.h := by
  obtain ⟨j, hij⟩ := exists_ne i
  have he := G.norm_join (c.A i) (c.A j)
  have hp := G.pair_join_left (c.A i) (c.A j)
  rw [c.together i j (relabel i j hij.symm), c.two, c.bit, c.bit] at he
  rw [c.together i j (relabel i j hij.symm), c.bit] at hp
  linarith

lemma energy (i : Fin 3) : G.pair (c.signed i) (c.signed i) = 2 * c.h := by
  unfold signed twice
  rw [G.norm_join, G.norm_join, G.double, c.bit, c.chain, c.neg_energy]
  ring

lemma orthogonal (i : Fin 3) : G.pair (c.signed i) c.T = 0 := by
  have h := G.super (c.signed i) c.T c.N
  rw [c.neg, G.homogeneous _ _ _ le_rfl, G.symm (c.signed i) c.N] at h
  unfold signed twice at *
  rw [G.pair_join_left, G.double, c.chain, c.neg_energy] at h
  have h' := G.super_left c.T c.N (G.join (c.A i) (c.A i))
  rw [G.double_left, c.full_pair, G.symm c.N c.T, c.neg_pair] at h'
  linarith

lemma signed_bit (i : Fin 3) : G.pair (c.signed i) (c.A i) = c.h := by
  have h := G.super (c.signed i) c.N (c.twice i)
  rw [show G.join c.N (c.twice i) = c.signed i from rfl, c.energy,
    G.symm (c.signed i) c.N] at h
  unfold signed twice at *
  rw [G.pair_join_left, G.double, G.double, c.chain, c.neg_energy] at h
  have h' := G.super_left (c.A i) c.N (G.join (c.A i) (c.A i))
  rw [c.chain, G.double_left, c.bit] at h'
  linarith

lemma restore (i : Fin 3) : G.join (c.signed i) c.T = c.twice i := by
  apply G.definite
  unfold twice
  rw [G.norm_join, G.norm_join, G.double, c.energy, c.two, c.orthogonal, c.bit]
  linarith [G.super_left (c.A i) (c.signed i) c.T, c.signed_bit i, G.symm c.T (c.A i),
    c.full_pair i]

/-- Each two signed differences attain the lower polarization bound. -/
theorem opposite (i j : Fin 3) (hij : i ≠ j) :
    G.pair (c.signed i) (c.signed j) = -2 * c.h := by
  have h := G.super (c.signed i) (c.A i) (c.A j)
  rw [c.together i j (relabel _ _ hij), c.orthogonal, c.signed_bit] at h
  have h' := G.super (c.signed i) (c.signed j) c.T
  rw [c.restore, c.orthogonal] at h'
  unfold twice at h'
  rw [G.double] at h'
  have hn := G.energy_nonneg (G.join (c.signed i) (c.signed j))
  rw [G.norm_join, c.energy, c.energy] at hn
  linarith

end Coins
#print axioms Coins.opposite

/-- Two-flag probability representation. Only second moments, the median
and the absence of an atom at zero are needed from the Gaussian law. -/
structure Scores (G : Geometry F) (A B : F) (r : ℝ) where
  μ : Measure (ℝ × ℝ)
  xx : Integrable (fun t => t.1 ^ 2) μ
  xy : Integrable (fun t => t.1 * t.2) μ
  yy : Integrable (fun t => t.2 ^ 2) μ
  left : (∫ t, t.1 ^ 2 ∂μ) = G.pair A A
  cross : (∫ t, t.1 * t.2 ∂μ) = G.pair A B
  right : (∫ t, t.2 ^ 2 ∂μ) = G.pair B B
  no_atom : ∀ᵐ t ∂μ, t.1 ≠ 0
  rectangle : r = μ.real {t | 0 ≤ t.1 ∧ 0 ≤ t.2}

theorem Scores.disjoint {A B : F} {r : ℝ} (s : Scores G A B r)
    (h : G.pair A A + 2 * G.pair A B + G.pair B B = 0) : r = 0 := by
  let f := fun t : ℝ × ℝ => t.1 ^ 2 + 2 * (t.1 * t.2) + t.2 ^ 2
  have hi : Integrable f s.μ := (s.xx.add (s.xy.const_mul 2)).add s.yy
  have hz : (∫ t, f t ∂s.μ) = 0 := by
    unfold f
    have h1 : Integrable (fun t => t.1 ^ 2 + 2 * (t.1 * t.2)) s.μ := s.xx.add (s.xy.const_mul 2)
    rw [integral_add h1 s.yy,
      integral_add s.xx (s.xy.const_mul 2), integral_const_mul, s.left, s.cross, s.right, h]
  have hn : 0 ≤ᵐ[s.μ] f := Filter.Eventually.of_forall fun t => by
    change 0 ≤ t.1 ^ 2 + 2 * (t.1 * t.2) + t.2 ^ 2
    nlinarith [sq_nonneg (t.1 + t.2)]
  have ha := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp hz
  have he : {t : ℝ × ℝ | 0 ≤ t.1 ∧ 0 ≤ t.2} =ᵐ[s.μ] (∅ : Set (ℝ × ℝ)) := by
    filter_upwards [ha, s.no_atom] with t ht hne
    change t.1 ^ 2 + 2 * (t.1 * t.2) + t.2 ^ 2 = 0 at ht
    change (0 ≤ t.1 ∧ 0 ≤ t.2) = False
    rw [eq_iff_iff, iff_false]
    rintro ⟨h₁, h₂⟩
    nlinarith [mul_nonneg h₁ h₂, sq_pos_of_ne_zero hne]
  rw [s.rectangle, measureReal_congr he, measureReal_empty]

section Graph
variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
variable {P Q R U : Submodule K W}

private theorem unique_partner (hd : Disjoint R Q) (p : W) (q q' : Q)
    (h : p + (q : W) ∈ R) (h' : p + (q' : W) ∈ R) : q = q' := by
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply Submodule.disjoint_def.mp hd
  · simpa only [add_sub_add_left_eq_sub] using R.sub_mem h h'
  · exact Q.sub_mem q.property q'.property

private theorem partner (hs : R ⊔ Q = ⊤) (p : W) : ∃ q : Q, p + (q : W) ∈ R := by
  have hp : p ∈ R ⊔ Q := hs.symm ▸ Submodule.mem_top
  obtain ⟨r, hr, q, hq, e⟩ := Submodule.mem_sup.mp hp
  exact ⟨⟨-q, Q.neg_mem hq⟩, by change p + -q ∈ R; rw [← e, add_neg_cancel_right]; exact hr⟩

/-- Linear graph from the two complementary decompositions. -/
theorem linear_graph (hrp : IsCompl R P) (hrq : IsCompl R Q) :
    ∃ e : P ≃ₗ[K] Q, ∀ (p : P) (q : Q), (p : W) + (q : W) ∈ R ↔ e p = q := by
  choose f hf using fun p : P => partner hrq.sup_eq_top (p : W)
  choose g hg using fun q : Q => partner hrp.sup_eq_top (q : W)
  have hgf (p : P) : g (f p) = p :=
    unique_partner hrp.disjoint _ _ _ (hg _) (by rw [add_comm]; exact hf _)
  have hfg (q : Q) : f (g q) = q :=
    unique_partner hrq.disjoint _ _ _ (hf _) (by rw [add_comm]; exact hg _)
  let e : P ≃ₗ[K] Q := {
    toFun := f
    invFun := g
    left_inv := hgf
    right_inv := hfg
    map_add' := fun x y => unique_partner hrq.disjoint _ _ _ (hf (x+y)) (by
      change (x : W) + y + ((f x : W) + f y) ∈ R
      rw [add_add_add_comm]
      exact R.add_mem (hf _) (hf _))
    map_smul' := fun a x => unique_partner hrq.disjoint _ _ _ (hf (a • x)) (by
      change a • (x : W) + a • (f x : W) ∈ R
      rw [← smul_add]
      exact R.smul_mem _ (hf _)) }
  refine ⟨e, fun p q => ⟨fun h => unique_partner hrq.disjoint _ _ _ (hf p) h, ?_⟩⟩
  rintro rfl
  exact hf p

private theorem transport (hd : Disjoint R Q) (hs : (R ⊓ U) ⊔ (Q ⊓ U) = U)
    (p : W) (q : Q) (h : p + (q : W) ∈ R) (hp : p ∈ U) : (q : W) ∈ U := by
  obtain ⟨r, hr, y, hy, he⟩ := Submodule.mem_sup.mp (show p ∈ (R ⊓ U) ⊔ (Q ⊓ U) by
    rw [hs]; exact hp)
  have eq : q = (⟨-y, Q.neg_mem hy.1⟩ : Q) := unique_partner hd _ _ _ h (by
    change p + -y ∈ R
    rw [← he, add_neg_cancel_right]
    exact hr.1)
  rw [eq]
  exact U.neg_mem hy.2

/-- The same graph acts simultaneously on all external labels. -/
theorem preserves (hrp : Disjoint R P) (hrq : Disjoint R Q)
    (hp : (R ⊓ U) ⊔ (P ⊓ U) = U) (hq : (R ⊓ U) ⊔ (Q ⊓ U) = U)
    (p : P) (q : Q) (h : (p : W) + (q : W) ∈ R) :
    (p : W) ∈ U ↔ (q : W) ∈ U :=
  ⟨transport hrq hq p q h, transport hrp hp q p (by rw [add_comm]; exact h)⟩

/-- Local instances of rank separation, modularity and fresh-cut
factorization. The predicate selects just the external observations. -/
structure Medians (c : Coins G) (K W : Type*) [Field K] [AddCommGroup W] [Module K W] where
  cut : Fin 3 → Submodule K W
  d : Submodule K W → ℝ
  ext : Submodule K W → Prop
  top : ext ⊤
  scores : ∀ i j, i ≠ j → Scores G (c.signed i) (c.signed j) (d (cut i ⊓ cut j))
  separates : ∀ i j, d (cut i ⊓ cut j) = 0 → cut i ⊓ cut j = ⊥
  half : ∀ U, ext U → ∀ i, d (cut i ⊓ U) = d U / 2
  add : ∀ U, ext U → ∀ i j, Disjoint (cut i ⊓ U) (cut j ⊓ U) →
    d ((cut i ⊓ U) ⊔ (cut j ⊓ U)) = d (cut i ⊓ U) + d (cut j ⊓ U)
  faithful : ∀ U, ext U → ∀ i j, d ((cut i ⊓ U) ⊔ (cut j ⊓ U)) = d U →
    (cut i ⊓ U) ⊔ (cut j ⊓ U) = U

namespace Medians
variable {c : Coins G} (m : Medians c K W)

theorem disjoint (i j : Fin 3) (h : i ≠ j) : Disjoint (m.cut i) (m.cut j) := by
  rw [disjoint_iff]
  apply m.separates
  apply (m.scores i j h).disjoint
  rw [c.energy, c.energy, c.opposite i j h]
  ring

theorem split (i j : Fin 3) (h : i ≠ j) (U : Submodule K W) (hu : m.ext U) :
    (m.cut i ⊓ U) ⊔ (m.cut j ⊓ U) = U := by
  apply m.faithful U hu
  rw [m.add U hu i j ((m.disjoint i j h).mono inf_le_left inf_le_left),
    m.half U hu, m.half U hu]
  ring

theorem complement (i j : Fin 3) (h : i ≠ j) : IsCompl (m.cut i) (m.cut j) :=
  ⟨m.disjoint i j h, codisjoint_iff.mpr (by simpa using m.split i j h ⊤ m.top)⟩

theorem diamond :
    IsCompl (m.cut 0) (m.cut 1) ∧
    ∃ e : m.cut 0 ≃ₗ[K] m.cut 1,
      (∀ (p : m.cut 0) (q : m.cut 1), (p : W) + (q : W) ∈ m.cut 2 ↔ e p = q) ∧
      ∀ U, m.ext U → ∀ p : m.cut 0, (p : W) ∈ U ↔ (e p : W) ∈ U := by
  have hp := m.complement 2 0 (by decide)
  have hq := m.complement 2 1 (by decide)
  obtain ⟨e, he⟩ := linear_graph hp hq
  exact ⟨m.complement 0 1 (by decide), e, he, fun U hu p =>
    preserves hp.disjoint hq.disjoint (m.split 2 0 (by decide) U hu)
      (m.split 2 1 (by decide) U hu) p (e p) ((he _ _).mpr rfl)⟩

end Medians
end Graph
#print axioms Medians.diamond

/-!
## Encoding equations in a finite frame

Work in coordinates after the axis identifications. A single term below
works simultaneously for a whole family of spaces and label assignments.
The primitive spaces are the axes, the negative diagonals along a connected
graph, and external labels imposed on all axes. The only operations are
subspace sum and intersection. We eliminate auxiliary coordinates by
summing with their axes, so a fixed supply of three spare axes suffices.
-/

namespace Frame

variable {I M : Type*} {X : M → Type*} [∀ m, AddCommGroup (X m)]
  {E : I → I → Prop}

inductive Term (E : I → I → Prop)
  | bot | top
  | axis (i : I)
  | wire (i j : I) (h : E i j)
  | label (i : I)
  | meet (a b : Term E)
  | join (a b : Term E)

/-- Satisfaction in one chart. The additive decomposition in a sum
is represented by y and x - y. -/
def Term.sat {V : Type*} [AddCommGroup V] (U : I → Set V) :
    Term E → (I → V) → Prop
  | .bot, x => x = 0
  | .top, _ => True
  | .axis i, x => ∀ j, j ≠ i → x j = 0
  | .wire i j _, x => x i = -x j ∧ ∀ k, k ≠ i → k ≠ j → x k = 0
  | .label i, x => ∀ j, x j ∈ U i
  | .meet a b, x => a.sat U x ∧ b.sat U x
  | .join a b, x => ∃ y, a.sat U y ∧ b.sat U (x-y)

variable (E) (U : ∀ m, I → Set (X m))

def Defines (P : ∀ m, (I → X m) → Prop) : Prop :=
  ∃ t : Term E, ∀ m x, t.sat (U m) x ↔ P m x

namespace Defines
variable {E U} {P Q : ∀ m, (I → X m) → Prop}

theorem congr (hp : Defines E U P) (h : ∀ m x, P m x ↔ Q m x) : Defines E U Q := by
  obtain ⟨t, ht⟩ := hp
  exact ⟨t, fun m x => (ht m x).trans (h m x)⟩

theorem meet (hp : Defines E U P) (hq : Defines E U Q) :
    Defines E U (fun m x => P m x ∧ Q m x) := by
  obtain ⟨t, ht⟩ := hp
  obtain ⟨s, hs⟩ := hq
  exact ⟨.meet t s, fun m x => (ht m x).and (hs m x)⟩

theorem join (hp : Defines E U P) (hq : Defines E U Q) :
    Defines E U (fun m x => ∃ y, P m y ∧ Q m (x-y)) := by
  obtain ⟨t, ht⟩ := hp
  obtain ⟨s, hs⟩ := hq
  exact ⟨.join t s, fun m x => exists_congr fun y => (ht m y).and (hs m (x-y))⟩

variable (E U)

theorem all {J : Type*} (s : Finset J) (P : J → ∀ m, (I → X m) → Prop)
    (h : ∀ i ∈ s, Defines E U (P i)) :
    Defines E U (fun m x => ∀ i ∈ s, P i m x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨.top, by simp [Term.sat]⟩
  | @insert i s _ ih =>
    apply ((h i (by simp)).meet (ih fun j hj => h j (by simp [hj]))).congr
    simp

theorem axis (i : I) : Defines E U (fun _ x => ∀ j, j ≠ i → x j = 0) :=
  ⟨.axis i, fun _ _ => Iff.rfl⟩

variable [DecidableEq I]

theorem mask (s : Finset I) : Defines E U (fun _ x => ∀ j ∉ s, x j = 0) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨.bot, by simp [Term.sat, funext_iff]⟩
  | @insert i s _ ih =>
    apply (ih.join (axis E U i)).congr
    intro m x
    constructor
    · rintro ⟨y, hy, hz⟩ j hj
      simp only [Finset.mem_insert, not_or] at hj
      simpa [hy j hj.2] using hz j hj.1
    · intro h
      refine ⟨Function.update x i 0, ?_, ?_⟩
      · intro j hj
        by_cases he : j = i
        · subst j; simp
        · simpa [he] using h j (by simp [he, hj])
      · intro j hj
        simp [hj]

variable [Fintype I]

theorem zero (i : I) : Defines E U (fun _ x => x i = 0) := by
  apply (mask E U (Finset.univ.erase i)).congr
  simp

theorem input (h : ∀ m i, 0 ∈ U m i) (i : I) :
    Defines E U (fun m x => x i ∈ U m i) := by
  have hl : Defines E U (fun m x => ∀ j, x j ∈ U m i) := ⟨.label i, fun _ _ => Iff.rfl⟩
  apply (hl.join (zero E U i)).congr
  intro m x
  constructor
  · rintro ⟨y, hy, hz⟩
    rw [show x i = y i from sub_eq_zero.mp hz]
    exact hy i
  · intro hx
    refine ⟨Function.update 0 i (x i), ?_, by simp⟩
    intro j
    by_cases he : j = i
    · subst j; simpa using hx
    · simpa [he] using h m i

theorem edge {i j : I} (h : E i j) :
    Defines E U (fun _ x => x i = -x j) := by
  have hw : Defines E U (fun _ x => x i = -x j ∧ ∀ k, k ≠ i → k ≠ j → x k = 0) :=
    ⟨.wire i j h, fun _ _ => Iff.rfl⟩
  apply (hw.join ((zero E U i).meet (zero E U j))).congr
  intro m x
  constructor
  · rintro ⟨y, ⟨hy, _⟩, hi, hj⟩
    rw [show x i = y i from sub_eq_zero.mp hi, show x j = y j from sub_eq_zero.mp hj, hy]
  · intro hx
    refine ⟨fun k => if k = i ∨ k = j then x k else 0, ?_, ?_⟩
    · exact ⟨by simp [hx], fun k hi hj => by simp [hi, hj]⟩
    · simp

variable {E U}

omit [Fintype I] in
theorem forget (hp : Defines E U P) (i : I) :
    Defines E U (fun m x => ∃ y, P m (Function.update x i y)) := by
  apply (hp.join (axis E U i)).congr
  intro m x
  constructor
  · rintro ⟨y, hy, hz⟩
    have he : Function.update x i (y i) = y := by
      funext j
      by_cases h : j = i
      · subst j; simp
      · rw [Function.update_of_ne h]
        exact sub_eq_zero.mp (hz j h)
    exact ⟨y i, he.symm ▸ hy⟩
  · rintro ⟨y, hy⟩
    exact ⟨_, hy, fun j hj => by simp [hj]⟩

/-- Generic three-axis addition (or composition of two negative diagonals). -/
theorem add_relation {i j k : I} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (f : ∀ m, X m → X m)
    (ha : Defines E U (fun m x => x i = f m (x j)))
    (hb : Defines E U (fun m x => x i = f m (x k))) :
    Defines E U (fun m x => x i = f m (x j) + f m (x k)) := by
  apply ((ha.meet (zero E U k)).join (hb.meet (zero E U j))).congr
  intro m x
  constructor
  · rintro ⟨y, ⟨hy, hk⟩, hi, hj⟩
    simp only [Pi.sub_apply, hk, sub_zero] at hi
    rw [sub_eq_iff_eq_add.mp hi, hy, show x j = y j from sub_eq_zero.mp hj, add_comm]
  · intro hx
    let y := Function.update (Function.update x k 0) i (f m (x j))
    refine ⟨y, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [y, hij.symm, hik.symm, hjk, hx]

theorem anti {i k : I} (path : Relation.ReflTransGen E i k) (hik : i ≠ k) :
    Defines E U (fun _ x => x i = -x k) := by
  induction path with
  | refl => exact (hik rfl).elim
  | @tail j k p e ih =>
    by_cases hij : i = j
    · subst j; exact edge E U e
    by_cases hjk : j = k
    · subst k; exact ih hij
    have ha : Defines E U (fun _ x => x j = -x i) :=
      (ih hij).congr (by intros; rw [eq_neg_iff_add_eq_zero, eq_neg_iff_add_eq_zero, add_comm])
    have h := add_relation (Ne.symm hij) hjk hik (fun _ x => -x) ha (edge E U e)
    apply ((h.meet (zero E U j)).forget j).congr
    intro m x
    simp only [Function.update_self, Function.update_of_ne hij, Function.update_of_ne (Ne.symm hjk),
      exists_eq_right, ← neg_add, eq_neg_iff_add_eq_zero, zero_add]

end Defines

/-- Two spare axes for scalar computations are available off any pair. -/
structure Supply (E : I → I → Prop) : Prop where
  connected : ∀ i j, Relation.ReflTransGen E i j
  spares : ∀ i j : I, i ≠ j → ∃ k l, i ≠ k ∧ j ≠ k ∧ i ≠ l ∧ j ≠ l ∧ k ≠ l

namespace Supply

variable {E U} [DecidableEq I] [Fintype I] (s : Supply E)
include s

theorem copy {i j : I} (h : i ≠ j) : Defines E U (fun _ x => x i = x j) := by
  obtain ⟨k, _, hi, hj, _⟩ := s.spares i j h
  apply (((Defines.anti (U := U) (s.connected i k) hi).meet
    (Defines.anti (s.connected j k) hj)).forget k).congr
  intro m x
  simp [hi, hj]
  exact ⟨fun ⟨_, h₁, h₂⟩ => h₁.trans h₂.symm, fun he => ⟨-x j, by simp [he]⟩⟩

theorem add {i j k : I} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Defines E U (fun _ x => x i = x j + x k) :=
  Defines.add_relation hij hik hjk (fun _ x => x) (s.copy hij) (s.copy hik)

variable {K : Type*} [Field K] [∀ m, Module K (X m)]

/-- Scalar graphs over the frame are closed under field operations. -/
def scalars (s : Supply E) (U : ∀ m, I → Set (X m)) : Subfield K where
  carrier := {a | ∀ i j, i ≠ j → Defines E U (fun _ x => x i = a • x j)}
  zero_mem' := by intro i j _; simpa using Defines.zero E U i
  one_mem' := by intro i j h; simpa using s.copy (U := U) h
  neg_mem' := by
    intro a ha i j hij
    obtain ⟨k, _, hi, hj, _⟩ := s.spares i j hij
    apply (((Defines.anti (U := U) (s.connected i k) hi).meet (ha k j hj.symm)).forget k).congr
    intro m x
    simp [hi, hj]
  add_mem' := by
    intro a b ha hb i j hij
    obtain ⟨k, l, hi, hj, hi', hj', hk⟩ := s.spares i j hij
    apply ((((s.add (U := U) hi hi' hk).meet ((ha k j hj.symm).meet
      (hb l j hj'.symm))).forget k).forget l).congr
    intro m x
    simp [hi, hj, hi', hj', hk.symm, add_smul]
  mul_mem' := by
    intro a b ha hb i j hij
    obtain ⟨k, _, hi, hj, _⟩ := s.spares i j hij
    apply (((ha i k hi).meet (hb k j hj.symm)).forget k).congr
    intro m x
    simp [hi, hj, mul_smul]
  inv_mem' := by
    intro a ha i j hij
    by_cases h : a = 0
    · simpa [h] using Defines.zero E U i
    · apply (ha j i hij.symm).congr
      intro m x
      rw [eq_inv_smul_iff₀ h, eq_comm]

theorem scalar [Subsingleton (Subfield K)] {i j : I} (h : i ≠ j) (a : K) :
    Defines E U (fun _ x => x i = a • x j) := by
  have ha : a ∈ s.scalars U := by
    rw [Subsingleton.elim (s.scalars U) (⊤ : Subfield K)]
    trivial
  exact ha i j h

variable [Subsingleton (Subfield K)]

/-- A row with arbitrary coefficients. When processing the next input,
the old output slot becomes a spare in the recursive construction. -/
theorem row (a : I → K) (D : Finset I) (i k l : I)
    (ik : i ≠ k) (il : i ≠ l) (kl : k ≠ l) (hi : i ∉ D) (hk : k ∉ D) (hl : l ∉ D) :
    Defines E U (fun _ x => x i = ∑ j ∈ D, a j • x j) := by
  induction D using Finset.induction_on generalizing i k l with
  | empty => simpa using Defines.zero E U i
  | @insert j D hj ih =>
    simp only [Finset.mem_insert, not_or] at hi hk hl
    have h₁ := s.scalar (U := U) hk.1 (a j)
    have h₂ := ih l i k il.symm kl.symm ik hl.2 hi.2 hk.2
    apply ((((s.add ik il kl).meet (h₁.meet h₂)).forget k).forget l).congr
    intro m x
    have keep (u v : X m) :
        (∑ z ∈ D, a z • Function.update (Function.update x l u) k v z) =
          ∑ z ∈ D, a z • x z := by
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [Function.update_of_ne (show z ≠ k from fun h => hk.2 (h ▸ hz)),
        Function.update_of_ne (show z ≠ l from fun h => hl.2 (h ▸ hz))]
    simp only [keep, Function.update_self, Function.update_of_ne ik, Function.update_of_ne il,
      Function.update_of_ne kl.symm, Function.update_of_ne (Ne.symm hk.1), Function.update_of_ne (Ne.symm hl.1),
      Finset.sum_insert hj]
    simp

/-- The coordinates in D carry the inputs. All other coordinates
are zero, including the temporary variables used to check each row. -/
def solutions {J : Type*} (A : J → I → K) (D : Finset I) (U : ∀ m, I → Set (X m))
    (m : M) (x : I → X m) : Prop :=
  (∀ j ∉ D, x j = 0) ∧ (∀ j ∈ D, x j ∈ U m j) ∧
    ∀ r, (∑ j ∈ D, A r j • x j) = 0

theorem encode {J : Type*} [Fintype J] (A : J → I → K) (D : Finset I)
    (spare : ∃ i k l, i ≠ k ∧ i ≠ l ∧ k ≠ l ∧ i ∉ D ∧ k ∉ D ∧ l ∉ D)
    (hu : ∀ m i, 0 ∈ U m i) :
    Defines E U (solutions A D U) := by
  obtain ⟨i,k,l,ik,il,kl,hi,hk,hl⟩ := spare
  have h₁ := Defines.all E U D (fun j m x => x j ∈ U m j)
    (fun j _ => Defines.input E U hu j)
  have h₂ := Defines.all E U Finset.univ
    (fun r _ x => x i = ∑ j ∈ D, A r j • x j)
    (fun r _ => s.row (A r) D i k l ik il kl hi hk hl)
  apply ((Defines.mask E U D).meet (h₁.meet h₂)).congr
  intro m x
  simp only [solutions, Finset.mem_univ, forall_true_left]
  constructor
  · rintro ⟨hz, hin, he⟩
    exact ⟨hz, hin, fun r => (he r).symm.trans (hz i hi)⟩
  · rintro ⟨hz, hin, he⟩
    exact ⟨hz, hin, fun r => (hz i hi).trans (he r).symm⟩

/-- Uniform rank transfer. The input still needed for an ambient model is
the coordinate chart and the rank comparison for restriction to its base
axis. No equality of solution ranks in different models is assumed. -/
theorem rank_transfer {J : Type*} [Fintype J] (A : J → I → K) (D : Finset I)
    (spare : ∃ i k l, i ≠ k ∧ i ≠ l ∧ k ≠ l ∧ i ∉ D ∧ k ∉ D ∧ l ∉ D)
    (hu : ∀ m i, 0 ∈ U m i)
    (d : ∀ m, Set (I → X m) → ℝ) (ambient : M → ℝ) (δ : ℝ) (hδ : δ ≠ 0)
    (restrict : ∀ m, d m {x | solutions A D U m x} = δ * ambient m)
    (agree : ∀ (t : Term E) m n, d m {x | t.sat (U m) x} = d n {x | t.sat (U n) x}) :
    ∀ m n, ambient m = ambient n := by
  obtain ⟨t, ht⟩ := s.encode A D spare hu
  have he (m) : {x | t.sat (U m) x} = {x | solutions A D U m x} := Set.ext (ht m)
  intro m n
  have h := agree t m n
  rw [he, he, restrict, restrict] at h
  exact mul_left_cancel₀ hδ h

end Supply
end Frame
#print axioms Frame.Supply.encode
#print axioms Frame.Supply.rank_transfer

section Doubling
variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
variable {P Q U : Submodule K W}

/-- A split label is read coordinatewise in the two summands. -/
private theorem read_split (h : IsCompl P Q) (hu : (P ⊓ U) ⊔ (Q ⊓ U) = U)
    (p : P) (q : Q) : (p : W) + (q : W) ∈ U ↔ (p : W) ∈ U ∧ (q : W) ∈ U := by
  refine ⟨fun hx => ?_, fun h => U.add_mem h.1 h.2⟩
  rw [← hu] at hx
  obtain ⟨x, hz, y, hy, he⟩ := Submodule.mem_sup.mp hx
  have eq : ((⟨x,hz.1⟩ : P), (⟨y,hy.1⟩ : Q)) = (p,q) :=
    (Submodule.prodEquivOfIsCompl P Q h).injective he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact ⟨hz.2,hy.2⟩

/-- The recursive step for the coordinate chart. Both halves use the same
old coordinates, with one sign reversed. Consequently every old cut is
read on both halves and the new bridge is a negative diagonal. -/
theorem Medians.doubleChart {c : Coins G} (m : Medians c K W)
    {V : Type*} [AddCommGroup V] [Module K V] (a : V ≃ₗ[K] m.cut 0) :
    ∃ b : (V × V) ≃ₗ[K] W,
      (∀ x y, b (x,y) ∈ m.cut 0 ↔ y = 0) ∧
      (∀ x y, b (x,y) ∈ m.cut 1 ↔ x = 0) ∧
      (∀ x y, b (x,y) ∈ m.cut 2 ↔ x = -y) ∧
      ∀ U, m.ext U → ∀ x y, b (x,y) ∈ U ↔ (a x : W) ∈ U ∧ (a y : W) ∈ U := by
  obtain ⟨hpq, e, he, hu⟩ := m.diamond
  let f := ((LinearEquiv.neg K).trans a).trans e
  let b := (a.prodCongr f).trans (Submodule.prodEquivOfIsCompl _ _ hpq)
  refine ⟨b, ?_, ?_, ?_, ?_⟩
  · intro x y
    change (a x : W) + (f y : W) ∈ m.cut 0 ↔ _
    rw [Submodule.add_mem_iff_right _ (a x).property]
    constructor
    · intro h
      apply (map_eq_zero_iff f f.injective).mp
      apply Subtype.ext
      exact Submodule.disjoint_def.mp hpq.disjoint _ h (f y).property
    · rintro rfl
      simp
  · intro x y
    change (a x : W) + (f y : W) ∈ m.cut 1 ↔ _
    rw [Submodule.add_mem_iff_left _ (f y).property]
    constructor
    · intro h
      apply (map_eq_zero_iff a a.injective).mp
      apply Subtype.ext
      exact Submodule.disjoint_def.mp hpq.disjoint _ (a x).property h
    · rintro rfl
      simp
  · intro x y
    change (a x : W) + (e (a (-y)) : W) ∈ m.cut 2 ↔ _
    rw [he, e.injective.eq_iff, a.injective.eq_iff]
  · intro U h x y
    change (a x : W) + (e (a (-y)) : W) ∈ U ↔ _
    rw [read_split hpq (m.split 0 1 (by decide) U h), ← hu U h]
    simp

end Doubling
#print axioms Medians.doubleChart

namespace Frame
variable {K I V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {E : I → I → Prop} {U : I → Set V}

/-- Actual unary subspaces for the primitive diagrams in one model. -/
structure Chart (K W : Type*) [Field K] [Module K V] [AddCommGroup W] [Module K W]
    (E : I → I → Prop) (U : I → Set V) where
  coords : (I → V) ≃ₗ[K] W
  axis : I → Submodule K W
  bridge : ∀ i j, E i j → Submodule K W
  label : I → Submodule K W
  axis_mem : ∀ i x, coords x ∈ axis i ↔ ∀ j, j ≠ i → x j = 0
  bridge_mem : ∀ i j h x, coords x ∈ bridge i j h ↔
    x i = -x j ∧ ∀ k, k ≠ i → k ≠ j → x k = 0
  label_mem : ∀ i x, coords x ∈ label i ↔ ∀ j, x j ∈ U i

namespace Chart
variable (C : Chart K W E U)

def eval : Term E → Submodule K W
  | .bot => ⊥
  | .top => ⊤
  | .axis i => C.axis i
  | .wire i j h => C.bridge i j h
  | .label i => C.label i
  | .meet a b => eval a ⊓ eval b
  | .join a b => eval a ⊔ eval b

theorem eval_mem (t : Term E) (x : I → V) :
    C.coords x ∈ C.eval t ↔ t.sat U x := by
  induction t generalizing x with
  | bot => simp [eval, Term.sat]
  | top => simp [eval, Term.sat]
  | axis i => exact C.axis_mem i x
  | wire i j h => exact C.bridge_mem i j h x
  | label i => exact C.label_mem i x
  | meet a b ha hb => exact (ha x).and (hb x)
  | join a b ha hb =>
    rw [eval, Submodule.mem_sup, Term.sat]
    constructor
    · rintro ⟨p, hp, q, hq, he⟩
      refine ⟨C.coords.symm p, (ha _).mp (by simpa), (hb _).mp ?_⟩
      rw [map_sub, C.coords.apply_symm_apply, ← he, add_sub_cancel_left]
      exact hq
    · rintro ⟨y, hy, hz⟩
      exact ⟨C.coords y, (ha y).mpr hy, C.coords (x-y), (hb (x-y)).mpr hz,
        by rw [map_sub, add_comm, sub_add_cancel]⟩

end Chart

section Transfer
variable {M : Type*} {X Y : M → Type*}
  [∀ m, AddCommGroup (X m)] [∀ m, Module K (X m)]
  [∀ m, AddCommGroup (Y m)] [∀ m, Module K (Y m)]
  [DecidableEq I] [Fintype I] [Subsingleton (Subfield K)]
  {U : ∀ m, I → Set (X m)}

/-- Rank comparison directly on unary submodules. Here `level m k` is
the rank of the solution test after restriction to the first k fresh cuts.
`half` is the single-cut law. The two injective projections of the
distinguished comparison graph give `axis_rank`. -/
theorem Supply.unary {J : Type*} [Fintype J] (s : Supply E) (A : J → I → K) (D : Finset I)
    (spare : ∃ i k l, i ≠ k ∧ i ≠ l ∧ k ≠ l ∧ i ∉ D ∧ k ∉ D ∧ l ∉ D)
    (hu : ∀ m i, 0 ∈ U m i)
    (C : ∀ m, Chart K (Y m) E (U m)) (d : ∀ m, Submodule K (Y m) → ℝ)
    (n : ℕ) (level : M → ℕ → ℝ)
    (half : ∀ m k, k < n → level m (k + 1) = level m k / 2)
    (axis_rank : ∀ m (L : Submodule K (Y m)),
      (∀ x, (C m).coords x ∈ L ↔ solutions A D U m x) → d m L = level m n)
    (agree : ∀ t m p, d m ((C m).eval t) = d p ((C p).eval t)) :
    ∀ m p, level m 0 = level p 0 := by
  obtain ⟨t, ht⟩ := s.encode A D spare hu
  have h (m) := axis_rank m ((C m).eval t) fun x =>
    ((C m).eval_mem t x).trans (ht m x)
  intro m p
  have he : level m n = level p n := (h m).symm.trans ((agree t m p).trans (h p))
  suffices back : ∀ k ≤ n, level m k = level p k → level m 0 = level p 0 from back n le_rfl he
  intro k hk eq
  induction k with
  | zero => exact eq
  | succ k ih =>
    rw [half m k hk, half p k hk] at eq
    apply ih (Nat.le_of_succ_le hk)
    linarith

end Transfer
end Frame
#print axioms Frame.Supply.unary
end Gaussian.Parity
