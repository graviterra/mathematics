import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Nat.PrimeFin
import Mathlib.LinearAlgebra.Prod
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Ambient nonuniqueness, §§9–9.2

The field input is a densely generated rank lattice in arity one. We work
with lattice pairs, and lift any supplied subspace representation. The local
input is a many-sorted partial algebra, including unique sequence witnesses
as possibly infinitary operations. The interpretation of these data in the
full filtration and arithmetic axioms is external to this module.
-/

noncomputable section
open Set Filter Topology
open scoped Cardinal ENNReal
namespace Gaussian.Ambient

abbrev Weight := Ioc (0 : ℝ) (1 / 2)

theorem continuum_weights : Cardinal.mk Weight = 𝔠 :=
  Cardinal.mk_Ioc_real (by norm_num)

def mix (t : Weight) (a b : ℝ) := t.val * a + (1 - t.val) * b

@[simp] theorem mix_same (t : Weight) (a : ℝ) : mix t a a = a := by
  unfold mix
  ring

lemma mix_mono (t : Weight) {a b c d : ℝ} (hac : a ≤ c) (hbd : b ≤ d) :
    mix t a b ≤ mix t c d :=
  add_le_add (mul_le_mul_of_nonneg_left hac t.property.1.le)
    (mul_le_mul_of_nonneg_left hbd (by linarith [t.property.2]))

/-- Midpoint comparison against every test pair, including off-diagonal ones.
The input and output distances here are squared. -/
theorem double_midpoint {F : Type*} (D : F → F → ℝ) (t : Weight) (a b m : F)
    (h : ∀ z, D m z ≤ (D a z + D b z) / 2 - D a b / 4) (x y : F) :
    mix t (D m x) (D m y) ≤
      (mix t (D a x) (D a y) + mix t (D b x) (D b y)) / 2 -
      mix t (D a b) (D a b) / 4 := by
  refine (mix_mono t (h x) (h y)).trans_eq ?_
  unfold mix
  ring

structure Rank (α : Type*) [Lattice α] where
  d : α → ℝ
  mono : Monotone d
  modular : ∀ a b, d (a ⊔ b) + d (a ⊓ b) = d a + d b
  faithful : ∀ a b, a ≤ b → d b ≤ d a → b ≤ a

namespace Rank

variable {α : Type*} [Lattice α] (r : Rank α)

/-- The full product, with componentwise order and lattice operations. -/
def double (t : Weight) : Rank (α × α) where
  d x := mix t (r.d x.1) (r.d x.2)
  mono _ _ h := mix_mono t (r.mono h.1) (r.mono h.2)
  modular x y := by
    change mix t (r.d (x.1 ⊔ y.1)) (r.d (x.2 ⊔ y.2)) +
      mix t (r.d (x.1 ⊓ y.1)) (r.d (x.2 ⊓ y.2)) = _
    unfold mix
    linear_combination t.val * r.modular x.1 y.1 + (1 - t.val) * r.modular x.2 y.2
  faithful x y h k := by
    have ha := mul_le_mul_of_nonneg_left (r.mono h.1) t.property.1.le
    have ht : 0 < 1 - t.val := by linarith [t.property.2]
    have hb := mul_le_mul_of_nonneg_left (r.mono h.2) ht.le
    unfold mix at k
    exact ⟨r.faithful _ _ h.1 (le_of_mul_le_mul_left (by linarith) t.property.1),
      r.faithful _ _ h.2 (le_of_mul_le_mul_left (by linarith) ht)⟩

@[simp] theorem diagonal_rank (t : Weight) (a : α) :
    (r.double t).d (a, a) = r.d a := mix_same _ _

def delta (a b : α) : ℝ := r.d a + r.d b - 2 * r.d (a ⊓ b)

theorem delta_nonneg (a b : α) : 0 ≤ r.delta a b := by
  unfold delta
  linarith [r.mono (inf_le_left (a := a) (b := b)), r.mono (inf_le_right (a := a) (b := b))]

theorem delta_double (t : Weight) (x y : α × α) :
    (r.double t).delta x y = mix t (r.delta x.1 y.1) (r.delta x.2 y.2) := by
  change mix t (r.d x.1) (r.d x.2) + mix t (r.d y.1) (r.d y.2) -
    2 * mix t (r.d (x.1 ⊓ y.1)) (r.d (x.2 ⊓ y.2)) = _
  unfold mix delta
  ring

/-- Matrix rank identity for the product. The maps may connect different
arities, and only the original rank identity is required. -/
theorem double_matrix {β : Type*} [Lattice β] (s : Rank β) (t : Weight)
    (F : α → β) (G : β → α)
    (h : ∀ a b, s.d (F a ⊔ b) - s.d b = r.d a - r.d (a ⊓ G b))
    (x : α × α) (y : β × β) :
    (s.double t).d (Prod.map F F x ⊔ y) - (s.double t).d y =
      (r.double t).d x - (r.double t).d (x ⊓ Prod.map G G y) := by
  change mix t (s.d (F x.1 ⊔ y.1)) (s.d (F x.2 ⊔ y.2)) -
    mix t (s.d y.1) (s.d y.2) = mix t (r.d x.1) (r.d x.2) -
    mix t (r.d (x.1 ⊓ G y.1)) (r.d (x.2 ⊓ G y.2))
  unfold mix
  linear_combination t.val * h x.1 y.1 + (1 - t.val) * h x.2 y.2

/-- Increasing sequences in both orientations, with their actual bounds.
This formulation also applies on a lattice of distinguished spaces that
does not contain suprema of arbitrary families. -/
def Sequential (R : α → α → Prop) : Prop :=
  ∀ a : ℕ → α, (∀ m n, m ≤ n → R (a m) (a n)) →
    ∃ x, (∀ n, R (a n) x) ∧ Tendsto (fun n => r.d (a n)) atTop (𝓝 (r.d x))

theorem double_sequential (t : Weight) (R : α → α → Prop) (h : r.Sequential R) :
    (r.double t).Sequential (fun x y => R x.1 y.1 ∧ R x.2 y.2) := by
  intro a ha
  obtain ⟨x,hx,lx⟩ := h (fun n => (a n).1) (fun m n hmn => (ha m n hmn).1)
  obtain ⟨y,hy,ly⟩ := h (fun n => (a n).2) (fun m n hmn => (ha m n hmn).2)
  exact ⟨(x,y), fun n => ⟨hx n, hy n⟩, (lx.const_mul t.val).add (ly.const_mul (1 - t.val))⟩

def radius (C : Set α) : ℝ := sSup (range fun x => sInf (r.delta x '' C))

/-- The invariant only needs preservation of the distance and the set of
constructions. No pointwise fixing of generators is assumed. -/
theorem radius_iso {β : Type*} [Lattice β] (s : Rank β)
    (C : Set α) (D : Set β) (e : α ≃ β)
    (hd : ∀ x y, s.delta (e x) (e y) = r.delta x y) (hc : e '' C = D) :
    r.radius C = s.radius D := by
  subst D
  have h (a : α) : s.delta (e a) '' (e '' C) = r.delta a '' C := by
    rw [image_image]
    simp only [hd]
  unfold radius
  congr 1
  ext v
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨e a, congrArg sInf (h a)⟩
  · rintro ⟨b, rfl⟩
    obtain ⟨a, rfl⟩ := e.surjective b
    exact ⟨a, (congrArg sInf (h a)).symm⟩

def Dense (C : Set α) : Prop := ∀ a ε, 0 < ε → ∃ c ∈ C, r.delta a c < ε

variable [BoundedOrder α]

theorem delta_le_one (hu : r.d ⊤ = 1) (hl : r.d ⊥ = 0) (a b : α) :
    r.delta a b ≤ 1 := by
  unfold delta
  linarith [r.modular a b, r.mono (le_top (a := a ⊔ b)), r.mono (bot_le (a := a ⊓ b))]

/-- A direct proof of the actual supremum of infima, including its extremal
point. The constructions in the double come from the original diagonal. -/
theorem radius_double (hu : r.d ⊤ = 1) (hl : r.d ⊥ = 0)
    {C : Set α} (hc : r.Dense C) (t : Weight) :
    (r.double t).radius ((fun a => (a,a)) '' C) = t.val := by
  let D := (fun a : α => (a,a)) '' C
  let f (x : α × α) := sInf ((r.double t).delta x '' D)
  have hupper (x : α × α) : f x ≤ t.val := by
    by_contra! h
    obtain ⟨c, hC, hδ⟩ := hc x.2 (f x - t.val) (by linarith)
    have hle : f x ≤ (r.double t).delta x (c,c) :=
      csInf_le ⟨0, by rintro _ ⟨y, _, rfl⟩; exact (r.double t).delta_nonneg x y⟩
        ⟨(c,c), ⟨c,hC,rfl⟩,rfl⟩
    rw [delta_double] at hle
    change f x ≤ mix t (r.delta x.1 c) (r.delta x.2 c) at hle
    unfold mix at hle
    linarith [mul_le_mul_of_nonneg_left (r.delta_le_one hu hl x.1 c) t.property.1.le,
      mul_nonneg t.property.1.le (r.delta_nonneg x.2 c)]
  have hlower : t.val ≤ f (⊤, ⊥) := by
    obtain ⟨b, hb, _⟩ := hc ⊥ 1 one_pos
    refine le_csInf ⟨_, (b,b), ⟨b,hb,rfl⟩,rfl⟩ ?_
    rintro _ ⟨_, ⟨c, hC, rfl⟩, rfl⟩
    rw [delta_double]
    simp only [mix, delta, top_inf_eq, bot_inf_eq, hl, hu]
    have hd : 0 ≤ r.d c := hl ▸ r.mono bot_le
    linarith [mul_nonneg (show 0 ≤ 1 - 2 * t.val by linarith [t.property.2]) hd]
  exact le_antisymm (csSup_le (range_nonempty f) (by rintro _ ⟨x, rfl⟩; exact hupper x))
    (le_csSup_of_le ⟨t.val, by rintro _ ⟨x, rfl⟩; exact hupper x⟩
      (mem_range_self (f := f) (⊤,⊥)) hlower)

theorem distinguish (hu : r.d ⊤ = 1) (hl : r.d ⊥ = 0) {C : Set α}
    (hc : r.Dense C) (t u : Weight) (e : α × α ≃ α × α)
    (hd : ∀ x y, (r.double u).delta (e x) (e y) = (r.double t).delta x y)
    (he : e '' ((fun a => (a,a)) '' C) = (fun a => (a,a)) '' C) : t = u := by
  have hh := (r.double t).radius_iso (r.double u) _ _ e hd he
  rw [r.radius_double hu hl hc, r.radius_double hu hl hc] at hh
  exact Subtype.ext hh

end Rank

/-- Sorts may encode arities as well as Sub, Cl and Lat. A rule can have an
arbitrary input set, in particular ℕ for sequence limits. -/
structure Signature where
  I : Type
  R : Type
  Arg : R → Type
  src : ∀ r, Arg r → I
  dst : R → I

universe u

/-- Named subsets permit permuting comparison-map inputs. `op` is the graph
of a partial operation, so closure only applies on its actual domain. -/
structure Model (S : Signature) where
  X : S.I → Type u
  names : ∀ i, Set (X i)
  op : ∀ r, ((j : S.Arg r) → X (S.src r j)) → X (S.dst r) → Prop
  unique : ∀ r x y z, op r x y → op r x z → y = z

namespace Model

variable {S : Signature} (M : Model.{u} S)

structure Closed (C : ∀ i, Set (M.X i)) : Prop where
  named : ∀ i, M.names i ⊆ C i
  step : ∀ r x y, (∀ j, x j ∈ C (S.src r j)) → M.op r x y → y ∈ C (S.dst r)

def Minimal : Prop := ∀ C, M.Closed C → ∀ i x, x ∈ C i

def gen (i : S.I) : Set (M.X i) := {x | ∀ C, M.Closed C → x ∈ C i}

theorem gen_closed : M.Closed M.gen where
  named i _ h _ hC := hC.named i h
  step r x y hx h _ hC := hC.step r x y (fun j => hx j _ hC) h

/-- Restriction to the intersection of all closed families. -/
def core : Model S where
  X i := M.gen i
  names i := {x | x.val ∈ M.names i}
  op r x y := M.op r (fun j => (x j).val) y.val
  unique _ _ _ _ hy hz := Subtype.ext (M.unique _ _ _ _ hy hz)

theorem core_minimal : M.core.Minimal := by
  intro C hC i x
  let A (k : S.I) : Set (M.X k) := {z | ∃ hz : z ∈ M.gen k, ⟨z,hz⟩ ∈ C k}
  have hA : M.Closed A := by
    constructor
    · intro k z hz
      exact ⟨M.gen_closed.named k hz, hC.named k hz⟩
    · intro r a b ha h
      have hm (j) : a j ∈ M.gen (S.src r j) := (ha j).choose
      let a' (j) : M.core.X (S.src r j) := ⟨a j, hm j⟩
      have hb := M.gen_closed.step r a b hm h
      exact ⟨hb, hC.step r a' ⟨b, hb⟩ (fun j => (ha j).choose_spec) h⟩
  have hx : x.val ∈ A i := x.property A hA
  exact hx.choose_spec

abbrev double : Model S where
  X i := M.X i × M.X i
  names i := {z | z.1 = z.2 ∧ z.1 ∈ M.names i}
  op r x y := M.op r (fun j => (x j).1) y.1 ∧ M.op r (fun j => (x j).2) y.2
  unique _ _ _ _ hy hz :=
    Prod.ext (M.unique _ _ _ _ hy.1 hz.1) (M.unique _ _ _ _ hy.2 hz.2)

/-- For finitary field operations this describes exactly all construction
values. The same argument covers the local infinitary closure. -/
theorem gen_double (i : S.I) (a b : M.X i) :
    (a,b) ∈ M.double.gen i ↔ a = b ∧ a ∈ M.gen i := by
  constructor
  · intro h
    let D (k : S.I) : Set (M.double.X k) := {x | x.1 = x.2 ∧ x.1 ∈ M.gen k}
    have hD : M.double.Closed D := by
      constructor
      · intro k z hz
        exact ⟨hz.1, M.gen_closed.named k hz.2⟩
      · intro r x y hx hy
        have eq : (fun j => (x j).1) = (fun j => (x j).2) := funext fun j => (hx j).1
        have hy' := hy.2
        rw [← eq] at hy'
        exact ⟨M.unique _ _ _ _ hy.1 hy',
          M.gen_closed.step _ _ _ (fun j => (hx j).2) hy.1⟩
    exact h D hD
  · rintro ⟨rfl,ha⟩ C hC
    let A (k : S.I) : Set (M.X k) := {x | (x,x) ∈ C k}
    have hA : M.Closed A := by
      constructor
      · intro k z hz
        exact hC.named k (a := (z,z)) ⟨rfl,hz⟩
      · intro r x y hx hy
        exact hC.step r (fun j => (x j,x j)) (y,y) hx ⟨hy,hy⟩
    exact ha A hA

theorem gen_double_set (i : S.I) :
    M.double.gen i = (fun a => (a,a)) '' M.gen i := by
  ext ⟨a,b⟩
  rw [gen_double]
  constructor
  · rintro ⟨rfl,h⟩
    exact ⟨a,h,rfl⟩
  · rintro ⟨x,h,hx⟩
    cases hx
    exact ⟨rfl,h⟩

/-- Every generated rank is preserved in each sort equipped with a rank. -/
theorem same_ranks (i : S.I) [Lattice (M.X i)] (r : Rank (M.X i)) (t : Weight) :
    (r.double t).d '' M.double.gen i = r.d '' M.gen i := by
  rw [M.gen_double_set, image_image]
  simp only [Rank.diagonal_rank]

/-- Distinct parameters cannot be identified by an isomorphism of the data
preserving the metric and carrying the generated family onto itself. -/
theorem field_separation (i : S.I) [Lattice (M.X i)] [BoundedOrder (M.X i)]
    (r : Rank (M.X i)) (hu : r.d ⊤ = 1) (hl : r.d ⊥ = 0) (hc : r.Dense (M.gen i))
    (t s : Weight) (e : M.double.X i ≃ M.double.X i)
    (hd : ∀ x y, (r.double s).delta (e x) (e y) = (r.double t).delta x y)
    (he : e '' M.double.gen i = M.double.gen i) : t = s := by
  rw [M.gen_double_set] at he
  exact r.distinguish hu hl hc t s e hd he

/-- For local lattices the two distinct generated elements can be o and σ₁o. -/
def HasPair : Prop := ∃ i a b, a ∈ M.gen i ∧ b ∈ M.gen i ∧ a ≠ b

theorem double_core_not_minimal (hp : M.HasPair) : ¬ M.core.double.Minimal := by
  obtain ⟨i,a,b,ha,hb,hne⟩ := hp
  intro h
  have hd := h _ M.core.double.gen_closed i (⟨a,ha⟩, ⟨b,hb⟩)
  exact hne (congrArg Subtype.val ((M.core.gen_double i _ _).mp hd).1)

/-- Isomorphisms preserve the named ranges setwise, as well as the graphs
of all rules, including the partial rules. -/
structure Iso (N : Model.{u} S) where
  e : ∀ i, M.X i ≃ N.X i
  names : ∀ i a, e i a ∈ N.names i ↔ a ∈ M.names i
  graph : ∀ r a b, N.op r (fun j => e (S.src r j) (a j)) (e (S.dst r) b) ↔ M.op r a b

namespace Iso

variable {M N : Model.{u} S} (f : M.Iso N)

def symm : N.Iso M where
  e i := (f.e i).symm
  names i a := by
    rw [← f.names]
    simp
  graph r a b := by
    rw [← f.graph]
    simp

theorem preserves_gen (i : S.I) {a : M.X i} (ha : a ∈ M.gen i) :
    f.e i a ∈ N.gen i := by
  intro C hC
  apply ha (fun k => (f.e k) ⁻¹' C k)
  constructor
  · intro k x hx
    exact hC.named k ((f.names k x).mpr hx)
  · intro r x y hx hy
    exact hC.step _ _ _ hx ((f.graph r x y).mpr hy)

theorem gen_image (i : S.I) : (f.e i) '' M.gen i = N.gen i := by
  ext a
  constructor
  · rintro ⟨b,hb,rfl⟩
    exact f.preserves_gen i hb
  · intro ha
    exact ⟨_, f.symm.preserves_gen i ha, (f.e i).apply_symm_apply a⟩

include f in
theorem minimal_iff : M.Minimal ↔ N.Minimal := by
  constructor
  · intro h C hC i x
    obtain ⟨a,rfl⟩ := (f.e i).surjective x
    exact f.preserves_gen i (h _ M.gen_closed _ _) C hC
  · intro h C hC i x
    obtain ⟨a,rfl⟩ := (f.symm.e i).surjective x
    exact f.symm.preserves_gen i (h _ N.gen_closed _ _) C hC

end Iso

/-- A continuum of distinguished models, with parameters recovered from
any putative rank- and meet-preserving isomorphism. -/
theorem weight_recovered (i : S.I) [Lattice (M.X i)] [BoundedOrder (M.X i)]
    (r : Rank (M.X i)) (hu : r.d ⊤ = 1) (hl : r.d ⊥ = 0) (hc : r.Dense (M.gen i))
    (t s : Weight) (f : M.double.Iso M.double)
    (hRank : ∀ x, (r.double s).d (f.e i x) = (r.double t).d x)
    (hMeet : ∀ x y : M.X i × M.X i, (f.e i x : M.X i × M.X i) ⊓ f.e i y = f.e i (x ⊓ y)) :
    t = s := by
  apply M.field_separation i r hu hl hc t s (f.e i) _ (f.gen_image i)
  intro x y
  unfold Rank.delta
  rw [hMeet, hRank, hRank, hRank]

end Model

theorem continuum_prime_sets : Cardinal.mk (Set Nat.Primes) = 𝔠 := by
  rw [Cardinal.mk_set, Cardinal.mk_eq_aleph0, Cardinal.two_power_aleph0]

section Primes
variable {S : Nat.Primes → Signature} (M : ∀ p, Model.{u} (S p))

open scoped Classical in
def chooseLocals (A : Set Nat.Primes) (p : Nat.Primes) : Model.{u} (S p) :=
  if p ∈ A then (M p).core.double else (M p).core

theorem test_prime (hp : ∀ p, (M p).HasPair) (A : Set Nat.Primes) (p : Nat.Primes) :
    (chooseLocals M A p).Minimal ↔ p ∉ A := by
  by_cases h : p ∈ A
  · simp [chooseLocals, h, (M p).double_core_not_minimal (hp p)]
  · simp [chooseLocals, h, (M p).core_minimal]

theorem prime_set_recovered (hp : ∀ p, (M p).HasPair) (A B : Set Nat.Primes)
    (h : ∀ p, Nonempty ((chooseLocals M A p).Iso (chooseLocals M B p))) : A = B := by
  ext p
  obtain ⟨f⟩ := h p
  have hh := f.minimal_iff
  rw [test_prime M hp, test_prime M hp] at hh
  exact not_iff_not.mp hh

end Primes

/-- Extended dimensions, using the identity-map cases of the dimension
relations. This allows infinite distances in the witness arguments. -/
structure Relative (α : Type*) [Lattice α] where
  rel : α → α → ℝ≥0∞
  zero : ∀ x y, x ≤ y → rel x y = 0
  sep : ∀ x y, rel x y = 0 → rel y x = 0 → x = y
  chain : ∀ x y z, x ≤ y → y ≤ z → rel z x = rel z y + rel y x
  join : ∀ x y, rel x y = rel (x ⊔ y) y
  meet : ∀ x y, rel x y = rel x (x ⊓ y)

namespace Relative

variable {α : Type*} [Lattice α] (r : Relative α)

theorem mono (z : α) {x y : α} (h : x ≤ y) : r.rel x z ≤ r.rel y z := by
  rw [r.join x z, r.join y z, r.chain _ _ _ (le_sup_right (a := x) (b := z))
    (sup_le_sup h le_rfl)]
  exact le_add_self

theorem anti (x : α) {y z : α} (h : y ≤ z) : r.rel x z ≤ r.rel x y := by
  rw [r.meet x z, r.meet x y, r.chain _ _ _ (inf_le_inf_left x h) inf_le_left]
  exact le_self_add

theorem increasing_unique (a : ℕ → α) (x y : α)
    (hx : ∀ n, a n ≤ x) (hy : ∀ n, a n ≤ y)
    (lx : Tendsto (fun n => r.rel x (a n)) atTop (𝓝 0))
    (ly : Tendsto (fun n => r.rel y (a n)) atTop (𝓝 0)) : x = y :=
  r.sep _ _ (bot_unique (ge_of_tendsto' lx fun n => r.anti x (hy n)))
    (bot_unique (ge_of_tendsto' ly fun n => r.anti y (hx n)))

theorem decreasing_unique (a : ℕ → α) (x y : α)
    (hx : ∀ n, x ≤ a n) (hy : ∀ n, y ≤ a n)
    (lx : Tendsto (fun n => r.rel (a n) x) atTop (𝓝 0))
    (ly : Tendsto (fun n => r.rel (a n) y) atTop (𝓝 0)) : x = y :=
  r.sep _ _ (bot_unique (ge_of_tendsto' ly fun n => r.mono y (hx n)))
    (bot_unique (ge_of_tendsto' lx fun n => r.mono x (hy n)))

def average (a b : ℝ≥0∞) := (a + b) / 2

@[simp] theorem average_diag (a : ℝ≥0∞) : average a a = a :=
  by rw [average, ENNReal.add_div, ENNReal.add_halves]

@[simp] theorem average_zero (a b : ℝ≥0∞) : average a b = 0 ↔ a = 0 ∧ b = 0 := by
  simp [average]

def double : Relative (α × α) where
  rel x y := average (r.rel x.1 y.1) (r.rel x.2 y.2)
  zero x y h := by rw [r.zero _ _ h.1, r.zero _ _ h.2, average_diag]
  sep x y h k := by
    rw [average_zero] at h k
    exact Prod.ext (r.sep _ _ h.1 k.1) (r.sep _ _ h.2 k.2)
  chain x y z h k := by
    rw [r.chain _ _ _ h.1 k.1, r.chain _ _ _ h.2 k.2]
    unfold average
    rw [add_add_add_comm, ENNReal.add_div]
  join x y := congrArg₂ average (r.join x.1 y.1) (r.join x.2 y.2)
  meet x y := congrArg₂ average (r.meet x.1 y.1) (r.meet x.2 y.2)

/-- For convergence to zero in the double the componentwise conditions
are necessary and sufficient. This deals with both D5 orientations. -/
theorem average_limit (a b : ℕ → ℝ≥0∞) :
    Tendsto (fun n => average (a n) (b n)) atTop (𝓝 0) ↔
    Tendsto a atTop (𝓝 0) ∧ Tendsto b atTop (𝓝 0) := by
  constructor
  · intro h
    have hs : Tendsto (fun n => a n + b n) atTop (𝓝 0) := by
      have hh := ENNReal.Tendsto.mul_const h (b := 2) (Or.inr (by simp))
      simpa only [average, ENNReal.div_mul_cancel (by simp : (2 : ℝ≥0∞) ≠ 0)
        (by simp : (2 : ℝ≥0∞) ≠ ∞), zero_mul] using hh
    exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
      (fun _ => zero_le _) (fun _ => le_self_add),
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
      (fun _ => zero_le _) (fun _ => le_add_self)⟩
  · rintro ⟨ha,hb⟩
    have hh := ENNReal.Tendsto.mul_const (ha.add hb) (b := 2⁻¹) (Or.inr (by simp))
    simpa [average, div_eq_mul_inv] using hh

/-- T8 implies that any T9 lift is unique. -/
theorem lifting_unique (d : ℕ → α) (t8 : ∀ x y, r.rel x y = ⨆ n, r.rel x (y ⊔ d n))
    (x y : α) (h : ∀ n, x ⊔ d n = y ⊔ d n) : x = y := by
  apply r.sep
  · rw [t8]
    exact bot_unique (iSup_le fun n => by rw [← h n, r.zero _ _ le_sup_left]; exact le_rfl)
  · rw [t8]
    exact bot_unique (iSup_le fun n => by rw [h n, r.zero _ _ le_sup_left]; exact le_rfl)

/-- Synchronized T8 on the direct double, including infinite suprema. -/
theorem double_t8 (d : ℕ → α) (hd : Antitone d)
    (t8 : ∀ x y, r.rel x y = ⨆ n, r.rel x (y ⊔ d n)) (x y : α × α) :
    r.double.rel x y = ⨆ n, r.double.rel x (y ⊔ (d n,d n)) := by
  have mono' (a b : α) : Monotone (fun n => r.rel a (b ⊔ d n)) :=
    fun _ _ h => r.anti a (sup_le_sup le_rfl (hd h))
  change (r.rel x.1 y.1 + r.rel x.2 y.2) / 2 = _
  rw [t8 x.1 y.1, t8 x.2 y.2, ENNReal.iSup_add_iSup_of_monotone
    (mono' x.1 y.1) (mono' x.2 y.2), ENNReal.iSup_div]
  rfl

end Relative

section Representation

variable {K V W : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    [AddCommMonoid W] [Module K W]

/-- Representation at any fixed arity. For V = W^ι we use W^ι × W^ι
as the coordinate model of (W × W)^ι. -/
structure Representation (K V α : Type*) [Semiring K] [AddCommMonoid V] [Module K V]
    [Lattice α] where
  sub : α → Submodule K V
  inj : Function.Injective sub
  inf : ∀ x y, sub (x ⊓ y) = sub x ⊓ sub y
  sup : ∀ x y, sub (x ⊔ y) = sub x ⊔ sub y

variable {α β : Type*} [Lattice α] [Lattice β]
    (P : Representation K V α) (Q : Representation K W β)

def Representation.double : Representation K (V × V) (α × α) where
  sub x := (P.sub x.1).prod (P.sub x.2)
  inj := by
    intro x y h
    have h₁ := congrArg (Submodule.map (LinearMap.fst K V V)) h
    have h₂ := congrArg (Submodule.map (LinearMap.snd K V V)) h
    simp only [Submodule.prod_map_fst, Submodule.prod_map_snd] at h₁ h₂
    exact Prod.ext (P.inj h₁) (P.inj h₂)
  inf x y := by
    change (P.sub (x.1 ⊓ y.1)).prod (P.sub (x.2 ⊓ y.2)) = _
    rw [P.inf, P.inf, Submodule.prod_inf_prod]
  sup x y := by
    change (P.sub (x.1 ⊔ y.1)).prod (P.sub (x.2 ⊔ y.2)) = _
    rw [P.sup, P.sup, Submodule.prod_sup_prod]

theorem Representation.double_map (v : V →ₗ[K] W) (F : α → β)
    (h : ∀ x, (P.sub x).map v = Q.sub (F x)) (x : α × α) :
    (P.double.sub x).map (v.prodMap v) = Q.double.sub (F x.1, F x.2) := by
  simp only [Representation.double, LinearMap.prodMap_map_prod, h]

theorem Representation.double_comap (v : V →ₗ[K] W) (G : β → α)
    (h : ∀ y, (Q.sub y).comap v = P.sub (G y)) (y : β × β) :
    (Q.double.sub y).comap (v.prodMap v) = P.double.sub (G y.1, G y.2) := by
  simp only [Representation.double, LinearMap.prodMap_comap_prod, h]

end Representation

/-- Any equation d(A ⊠ B) = d(A) d(B) survives on diagonal constructions,
including when the three arities have different rank lattices. -/
theorem double_A2 {α β γ : Type*} [Lattice α] [Lattice β] [Lattice γ]
    (r : Rank α) (s : Rank β) (u : Rank γ) (t : Weight) (box : α → β → γ)
    (x : α) (y : β) (h : u.d (box x y) = r.d x * s.d y) :
    (u.double t).d (box x y, box x y) =
      (r.double t).d (x, x) * (s.double t).d (y, y) := by
  simpa only [Rank.diagonal_rank] using h

#print axioms continuum_weights
#print axioms double_midpoint
#print axioms Rank.double
#print axioms Rank.delta_double
#print axioms Rank.double_matrix
#print axioms Rank.double_sequential
#print axioms Rank.radius_iso
#print axioms Rank.radius_double
#print axioms Rank.distinguish
#print axioms Model.gen_closed
#print axioms Model.core_minimal
#print axioms Model.gen_double
#print axioms Model.same_ranks
#print axioms Model.field_separation
#print axioms Model.double_core_not_minimal
#print axioms Model.Iso.gen_image
#print axioms Model.Iso.minimal_iff
#print axioms Model.weight_recovered
#print axioms continuum_prime_sets
#print axioms test_prime
#print axioms prime_set_recovered
#print axioms Relative.increasing_unique
#print axioms Relative.decreasing_unique
#print axioms Relative.double
#print axioms Relative.average_limit
#print axioms Relative.lifting_unique
#print axioms Relative.double_t8
#print axioms Representation.double
#print axioms Representation.double_map
#print axioms Representation.double_comap
#print axioms double_A2

end Gaussian.Ambient
