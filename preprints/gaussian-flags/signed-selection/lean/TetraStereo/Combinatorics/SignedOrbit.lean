import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Rat.Encodable
import Mathlib.Data.Setoid.Basic
import Mathlib.Logic.Equiv.List

/-!
# Signed cuts on countably many bits

A relabeling is a finite cube permutation extended by identity on all other
bits. Equality of labels uses the actual equivalence relation, the sign and
the rational threshold, forgetting presentations and choices of support.
-/
namespace Graviterra.SignedOrbit
noncomputable section

abbrev World := ℕ → Bool
abbrev Cube (s : Finset ℕ) := s → Bool

/-- Spectators stay unchanged. Active outputs use only active inputs. -/
structure LocalMap (s : Finset ℕ) (f : World → World) : Prop where
  outside : ∀ x i, i ∉ s → f x i = x i
  inside : ∀ x y, (∀ i ∈ s, x i = y i) → ∀ i ∈ s, f x i = f y i

variable {s t : Finset ℕ} {f g : World → World}

theorem LocalMap.mono (h : LocalMap s f) (le : s ⊆ t) : LocalMap t f := by
  refine ⟨fun x i hi => h.outside x i (fun a => hi (le a)), ?_⟩
  intro x y eq i hi
  by_cases a : i ∈ s
  · exact h.inside x y (fun j hj => eq j (le hj)) i a
  · rw [h.outside _ _ a, h.outside _ _ a, eq i hi]

theorem LocalMap.comp (h : LocalMap s f) (k : LocalMap s g) : LocalMap s (f ∘ g) :=
  ⟨fun x i hi => (h.outside (g x) i hi).trans (k.outside x i hi),
    fun x y e => h.inside _ _ (k.inside x y e)⟩

def Within (s : Finset ℕ) (p : Equiv.Perm World) :=
  LocalMap s p ∧ LocalMap s p.symm

variable {p r : Equiv.Perm World}

theorem Within.mono (h : Within s p) (le : s ⊆ t) : Within t p :=
  ⟨h.1.mono le, h.2.mono le⟩

theorem Within.one (s : Finset ℕ) : Within s 1 :=
  ⟨⟨fun _ _ _ => rfl, fun _ _ e => e⟩, ⟨fun _ _ _ => rfl, fun _ _ e => e⟩⟩

theorem Within.mul (h : Within s p) (k : Within s r) : Within s (p*r) :=
  ⟨h.1.comp k.1, k.2.comp h.2⟩

theorem Within.inv (h : Within s p) : Within s p⁻¹ := ⟨h.2, h.1⟩

def relabelings : Subgroup (Equiv.Perm World) where
  carrier := {p | ∃ s, Within s p}
  one_mem' := ⟨∅, Within.one _⟩
  mul_mem' := by
    rintro p r ⟨s, h⟩ ⟨t, k⟩
    exact ⟨s ∪ t, (h.mono Finset.subset_union_left).mul (k.mono Finset.subset_union_right)⟩
  inv_mem' := by
    rintro p ⟨s,h⟩
    exact ⟨s, h.inv⟩

abbrev Perm : Type := ↥relabelings

def restrict (s : Finset ℕ) (x : World) : Cube s := fun i => x i.val

def splice (s : Finset ℕ) (a : Cube s) (x : World) : World :=
  fun i => if h : i ∈ s then a ⟨i,h⟩ else x i

@[simp] theorem restrict_splice (a : Cube s) (x : World) :
    restrict s (splice s a x) = a := by
  funext i
  simp [restrict, splice, i.property]

def act (e : Equiv.Perm (Cube s)) (x : World) :=
  splice s (e (restrict s x)) x

theorem act_local (e : Equiv.Perm (Cube s)) : LocalMap s (act e) := by
  refine ⟨fun x i hi => by simp [act, splice, hi], ?_⟩
  intro x y eq i hi
  have a : restrict s x = restrict s y := funext fun j => eq j.val j.property
  simp [act, a, splice, hi]

theorem undo (e : Equiv.Perm (Cube s)) (x : World) : act e.symm (act e x) = x := by
  unfold act
  rw [restrict_splice, Equiv.symm_apply_apply]
  funext i
  by_cases hi : i ∈ s <;> simp [splice, hi, restrict]

/-- Every finite cube permutation gives an actual permutation of all strings. -/
def lift (s : Finset ℕ) (e : Equiv.Perm (Cube s)) : Perm :=
  ⟨⟨act e, act e.symm, undo e, undo e.symm⟩, s, act_local e, act_local e.symm⟩

theorem lift_within (e : Equiv.Perm (Cube s)) : Within s (lift s e).val :=
  ⟨act_local e, act_local e.symm⟩

private def traceOn (s : Finset ℕ) (f : World → World) (a : Cube s) :=
  restrict s (f (splice s a (fun _ => false)))

private theorem trace_restrict (h : LocalMap s f) (x : World) :
    traceOn s f (restrict s x) = restrict s (f x) := by
  funext i
  exact h.inside (splice s (restrict s x) (fun _ => false)) x
    (fun j hj => by simp [splice, restrict, hj]) i.val i.property

private theorem trace_undo (h : Within s p) (a : Cube s) :
    traceOn s p.symm (traceOn s p a) = a := by
  unfold traceOn
  exact (trace_restrict h.2 (p (splice s a (fun _ => false)))).trans
    (by rw [Equiv.symm_apply_apply, restrict_splice])

theorem exists_lift {g : Perm} (h : Within s g.val) :
    ∃ e, lift s e = g := by
  let e : Equiv.Perm (Cube s) :=
    ⟨traceOn s g.val, traceOn s g.val.symm, trace_undo h, trace_undo h.inv⟩
  refine ⟨e, Subtype.ext (Equiv.ext fun x => ?_)⟩
  change splice s (traceOn s g.val (restrict s x)) x = g.val x
  rw [trace_restrict h.1]
  funext i
  by_cases hi : i ∈ s
  · simp [splice, hi, restrict]
  · simp [splice, hi, h.1.outside x i hi]

instance permCountable : Countable Perm := by
  let F : (Σ s : Finset ℕ, Equiv.Perm (Cube s)) → Perm := fun x => lift x.1 x.2
  apply Function.Surjective.countable (f := F)
  intro g
  obtain ⟨s, h⟩ := g.property
  obtain ⟨e, he⟩ := exists_lift (g := g) h
  exact ⟨⟨s,e⟩, he⟩

/-- The positive orbit forgets all bits except the one marked. -/
def half (i : ℕ) : Setoid World where
  r x y := x i = y i
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

/-- The negative orbit keeps all bits except the one marked. -/
def matching (i : ℕ) : Setoid World where
  r x y := ∀ j, j ≠ i → x j = y j
  iseqv := ⟨fun _ _ _ => rfl, fun h j hj => (h j hj).symm,
    fun h k j hj => (h j hj).trans (k j hj)⟩

def primitive (i : ℕ) (sign : Bool) := if sign then half i else matching i

def transport (g : Perm) (R : Setoid World) : Setoid World where
  r x y := R.r (g.val.symm x) (g.val.symm y)
  iseqv := ⟨fun _ => R.refl _, fun h => R.symm h, fun h k => R.trans h k⟩

@[simp] theorem transport_one (R : Setoid World) : transport 1 R = R := rfl

theorem transport_mul (g k : Perm) (R : Setoid World) :
    transport (g*k) R = transport g (transport k R) := rfl

structure Label where
  sign : Bool
  threshold : ℚ
  partition : Setoid World
  orbit : ∃ (i : ℕ) (g : Perm), partition = transport g (primitive i sign)

theorem Label.ext {a b : Label} (sg : a.sign = b.sign)
    (th : a.threshold = b.threshold) (part : a.partition = b.partition) : a = b := by
  cases a
  cases b
  congr

def mark (i : ℕ) (sign : Bool) (q : ℚ) : Label :=
  ⟨sign, q, primitive i sign, i, 1, rfl⟩

def move (g : Perm) (l : Label) : Label where
  sign := l.sign
  threshold := l.threshold
  partition := transport g l.partition
  orbit := by
    obtain ⟨i, k, h⟩ := l.orbit
    exact ⟨i, g*k, by rw [h, transport_mul]⟩

private theorem unmove (g : Perm) (l : Label) : move g⁻¹ (move g l) = l := by
  refine Label.ext rfl rfl ?_
  change transport g⁻¹ (transport g l.partition) = l.partition
  rw [← transport_mul, inv_mul_cancel, transport_one]

def rename (g : Perm) : Equiv.Perm Label :=
  ⟨move g, move g⁻¹, unmove g, by simpa only [inv_inv] using unmove g⁻¹⟩

@[simp] theorem rename_one : rename 1 = 1 :=
  Equiv.ext fun _ => Label.ext rfl rfl rfl

theorem rename_mul (g k : Perm) : rename (g*k) = rename g * rename k :=
  Equiv.ext fun _ => Label.ext rfl rfl rfl

@[simp] theorem rename_sign (g : Perm) (l : Label) : (rename g l).sign = l.sign := rfl

@[simp] theorem rename_threshold (g : Perm) (l : Label) :
    (rename g l).threshold = l.threshold := rfl

theorem rename_rel (g : Perm) (l : Label) (x y : World) :
    (rename g l).partition.r (g.val x) (g.val y) ↔ l.partition.r x y := by
  change l.partition.r (g.val.symm (g.val x)) (g.val.symm (g.val y)) ↔ _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

theorem present (l : Label) : ∃ (i : ℕ) (g : Perm), l = rename g (mark i l.sign l.threshold) := by
  obtain ⟨i,g,h⟩ := l.orbit
  exact ⟨i,g,Label.ext rfl rfl h⟩

instance labelCountable : Countable Label := by
  let F : ℕ × Perm × Bool × ℚ → Label := fun (i,g,b,q) => rename g (mark i b q)
  apply Function.Surjective.countable (f := F)
  intro l
  obtain ⟨i,g,h⟩ := present l
  exact ⟨(i,g,l.sign,l.threshold), h.symm⟩

/-- A presentation entirely within the indicated block. -/
def Supported (s : Finset ℕ) (l : Label) : Prop :=
  ∃ i ∈ s, ∃ g : Perm, Within s g.val ∧ l = rename g (mark i l.sign l.threshold)

theorem mark_supported {i : ℕ} (hi : i ∈ s) (sign : Bool) (q : ℚ) :
    Supported s (mark i sign q) :=
  ⟨i,hi,1,Within.one s,by rw [rename_one]; rfl⟩

theorem supported_mono {l : Label} (le : s ⊆ t) (h : Supported s l) : Supported t l := by
  obtain ⟨i,hi,g,hg,e⟩ := h
  exact ⟨i, le hi, g, hg.mono le, e⟩

theorem supported_exists (l : Label) : ∃ s, Supported s l := by
  obtain ⟨i,g,h⟩ := present l
  obtain ⟨s,hg⟩ := g.property
  exact ⟨insert i s, i, Finset.mem_insert_self _ _, g, hg.mono (Finset.subset_insert _ _), h⟩

theorem rename_supported {g : Perm} {l : Label} (hg : Within s g.val) (h : Supported s l) :
    Supported s (rename g l) := by
  obtain ⟨i,hi,k,hk,e⟩ := h
  refine ⟨i,hi,g*k,hg.mul hk,?_⟩
  rw [rename_mul, Equiv.Perm.mul_apply, rename_sign, rename_threshold]
  exact congrArg (rename g) e

theorem rename_supported_iff {g : Perm} {l : Label} (hg : Within s g.val) :
    Supported s (rename g l) ↔ Supported s l :=
  ⟨fun h => by simpa only [← Equiv.Perm.mul_apply, ← rename_mul, inv_mul_cancel, rename_one,
    Equiv.Perm.one_apply] using rename_supported (g := g⁻¹) hg.inv h, rename_supported hg⟩

/-- A controlled flip of the third bit with the first two as controls. -/
def gateMap (x : World) (i : ℕ) : Bool :=
  if i = 2 ∧ x 0 = true ∧ x 1 = true then !(x i) else x i

theorem gate_involution (x : World) : gateMap (gateMap x) = x := by
  funext i
  by_cases h : i = 2 ∧ x 0 = true ∧ x 1 = true <;> simp [gateMap,h]

theorem gate_local : LocalMap {0,1,2} gateMap := by
  constructor
  · intro x i hi
    have h : i ≠ 2 := fun e => hi (by simp [e])
    simp [gateMap, h]
  · intro x y e i hi
    simp only [gateMap, e 0 (by simp), e 1 (by simp), e i hi]

def gate : Perm :=
  ⟨⟨gateMap, gateMap, gate_involution, gate_involution⟩, {0,1,2}, gate_local, gate_local⟩

theorem gate_apply (x : World) (i : ℕ) :
    gate.val x i = if i = 2 ∧ x 0 = true ∧ x 1 = true then !(x i) else x i := rfl

theorem gate_within : Within {0,1,2} gate.val := ⟨gate_local,gate_local⟩

@[simp] theorem gate_square : gate * gate = 1 := Subtype.ext (Equiv.ext gate_involution)

theorem gate_rename (l : Label) : rename gate (rename gate l) = l := by
  rw [← Equiv.Perm.mul_apply, ← rename_mul, gate_square, rename_one, Equiv.Perm.one_apply]

private theorem preserve_matching (h : LocalMap s f) {i : ℕ} (hi : i ∉ s)
    {x y : World} (eq : (matching i).r x y) : (matching i).r (f x) (f y) := by
  intro j hj
  by_cases hs : j ∈ s
  · exact h.inside x y (fun k hk => eq k (fun e => hi (e ▸ hk))) j hs
  · rw [h.outside x j hs, h.outside y j hs, eq j hj]

theorem mark_fixed {g : Perm} (hg : Within s g.val) {i : ℕ} (hi : i ∉ s)
    (sign : Bool) (q : ℚ) : rename g (mark i sign q) = mark i sign q := by
  refine Label.ext rfl rfl (Setoid.ext fun x y => ?_)
  cases sign
  · change (matching i).r (g.val.symm x) (g.val.symm y) ↔ (matching i).r x y
    refine ⟨fun h => ?_, preserve_matching hg.2 hi⟩
    simpa only [Equiv.apply_symm_apply] using preserve_matching hg.1 hi h
  · change (g.val.symm x i = g.val.symm y i) ↔ (x i = y i)
    rw [hg.2.outside _ _ hi, hg.2.outside _ _ hi]

theorem commute {g k : Perm} (hg : Within s g.val) (hk : Within t k.val) (d : Disjoint s t) :
    g*k = k*g := by
  refine Subtype.ext (Equiv.ext fun x => funext fun i => ?_)
  change g.val (k.val x) i = k.val (g.val x) i
  have a : ∀ j ∈ s, j ∉ t := Finset.disjoint_left.mp d
  have b : ∀ j ∈ t, j ∉ s := Finset.disjoint_left.mp d.symm
  by_cases hi : i ∈ s
  · rw [hk.1.outside _ i (a i hi)]
    exact hg.1.inside _ _ (fun j hj => hk.1.outside _ j (a j hj)) i hi
  rw [hg.1.outside _ i hi]
  by_cases ht : i ∈ t
  · exact (hk.1.inside _ _ (fun j hj => hg.1.outside x j (b j hj)) i ht).symm
  rw [hk.1.outside _ i ht, hk.1.outside _ i ht, hg.1.outside _ i hi]

/-- A relabeling acting on disjoint coordinates fixes the actual label. -/
theorem supported_fixed {l : Label} (h : Supported s l) {g : Perm}
    (hg : Within t g.val) (d : Disjoint s t) : rename g l = l := by
  obtain ⟨i,hi,k,hk,e⟩ := h
  conv_lhs => rw [e, ← Equiv.Perm.mul_apply, ← rename_mul, commute hg hk d.symm, rename_mul,
    Equiv.Perm.mul_apply, mark_fixed hg (Finset.disjoint_left.mp d hi)]
  exact e.symm

#print axioms exists_lift
#print axioms permCountable
#print axioms labelCountable
#print axioms supported_exists
#print axioms rename_supported_iff
#print axioms supported_fixed
#print axioms gate_apply
#print axioms gate_rename


theorem gate_half_fixed {i : ℕ} (hi : i ≠ 2) (q : ℚ) :
    rename gate (mark i true q) = mark i true q := by
  refine Label.ext rfl rfl (Setoid.ext fun x y => ?_)
  change gateMap x i = gateMap y i ↔ x i = y i
  simp [gateMap, hi]

theorem gate_matching_fixed (q : ℚ) :
    rename gate (mark 2 false q) = mark 2 false q := by
  refine Label.ext rfl rfl (Setoid.ext fun x y => ?_)
  change (∀ j, j ≠ 2 → gateMap x j = gateMap y j) ↔ (∀ j, j ≠ 2 → x j = y j)
  exact ⟨fun h j hj => by simpa [gateMap, hj] using h j hj,
    fun h j hj => by simpa [gateMap, hj] using h j hj⟩

/-- This involution genuinely changes the target half-partition. -/
theorem gate_half_moved (q : ℚ) : rename gate (mark 2 true q) ≠ mark 2 true q := by
  intro e
  let x : World := fun j => decide (j ≠ 2)
  let y : World := fun _ => false
  have h := (rename_rel gate (mark 2 true q) x y).mpr rfl
  rw [e] at h
  change gateMap x 2 = gateMap y 2 at h
  contradiction

/-- Flipping either control can now change the target as well. -/
theorem gate_matching_moved {i : ℕ} (hi : i = 0 ∨ i = 1) (q : ℚ) :
    rename gate (mark i false q) ≠ mark i false q := by
  intro e
  let x : World := fun _ => true
  let y : World := fun j => decide (j ≠ i)
  have hx : (mark i false q).partition.r x y :=
    fun j hj => by simp [x,y,hj]
  have h := (rename_rel gate (mark i false q) x y).mpr hx
  rw [e] at h
  have hi2 : 2 ≠ i := by rcases hi with rfl | rfl <;> decide
  have h2 : gateMap x 2 = gateMap y 2 := h 2 hi2
  rcases hi with rfl | rfl <;> simp [x, y, gateMap] at h2

#print axioms gate_matching_fixed
#print axioms gate_half_fixed
#print axioms gate_matching_moved
#print axioms gate_half_moved
end
end Graviterra.SignedOrbit
