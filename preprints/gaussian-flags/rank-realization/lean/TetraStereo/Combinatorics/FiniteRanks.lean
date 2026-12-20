import TetraStereo.Combinatorics.Realization
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Sublattice

/-! Derive the cylinder valuation from finite-dimensional tests in the
language. There is no strictness assumption on the original ranks. -/
namespace Graviterra.RankForcing
open RationalPoints
noncomputable section
open Classical
variable {U : ℕ → Type} {J : Type} {W : Type*} [AddCommGroup W] [Module ℚ W]
variable {n m : ℕ}

structure Table (U : ℕ → Type) (W : Type*) [AddCommGroup W] [Module ℚ W] where
  raw : ∀ {n}, U n → Rel W n
  r : ∀ {n}, U n → ℝ
  all : ∀ n, U n
  zero : ∀ n, U n
  join : ∀ {n}, U n → U n → U n
  meet : ∀ {n}, U n → U n → U n
  push : ∀ {m n}, (Fin m → Fin n → ℚ) → U n → U m
  pull : ∀ {m n}, (Fin m → Fin n → ℚ) → U m → U n
  rawAll : ∀ n, raw (all n) = ⊤
  rawZero : ∀ n, raw (zero n) = ⊥
  rawJoin : ∀ {n} (a b : U n), raw (join a b) = raw a ⊔ raw b
  rawMeet : ∀ {n} (a b : U n), raw (meet a b) = raw a ⊓ raw b
  rawPush : ∀ {m n} (t : Fin m → Fin n → ℚ) a, raw (push t a) = (raw a).map (mat W t)
  rawPull : ∀ {m n} (t : Fin m → Fin n → ℚ) a, raw (pull t a) = (raw a).comap (mat W t)
  norm : ∀ n, r (all n) = n
  mono : ∀ {n} {a b : U n}, raw a ≤ raw b → r a ≤ r b
  modular : ∀ {n} (a b : U n), r (meet a b) + r (join a b) = r a + r b
  matrix : ∀ {m n} (t : Fin m → Fin n → ℚ) a b,
    r (join (push t a) b) - r b = r a - r (meet a (pull t b))

/-- Projection to named coordinates. -/
def pick (W : Type*) [AddCommGroup W] [Module ℚ W] (i : Fin n ↪ Key J) :
    Values J W →ₗ[ℚ] (Fin n → W) where
  toFun w := w ∘ i
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem pickOnto (i : Fin n ↪ Key J) : Function.Surjective (pick W i) := by
  intro x
  exact ⟨Function.extend i x 0,funext fun j => i.injective.extend_apply x 0 j⟩

theorem pullOrder {i : Fin n ↪ Key J} {A B : Rel W n}
    (h : A.comap (pick W i) ≤ B.comap (pick W i)) : A ≤ B := by
  intro x hx
  obtain ⟨y,rfl⟩ := pickOnto i x
  exact h (show y ∈ A.comap (pick W i) from hx)

theorem pullSup (i : Fin n ↪ Key J) (A B : Rel W n) :
    (A ⊔ B).comap (pick W i) = A.comap (pick W i) ⊔ B.comap (pick W i) := by
  apply le_antisymm
  · intro w hw
    obtain ⟨x,hx,y,hy,e⟩ := Submodule.mem_sup.mp (Submodule.mem_comap.mp hw)
    obtain ⟨a,rfl⟩ := pickOnto i x
    refine Submodule.mem_sup.mpr ⟨a,hx,w-a,?_,add_sub_cancel _ _⟩
    rw [Submodule.mem_comap, map_sub, ← e, add_sub_cancel_left]
    exact hy
  · apply sup_le
    · intro x hx; exact Submodule.mem_sup_left (Submodule.mem_comap.mp hx)
    · intro x hx; exact Submodule.mem_sup_right (Submodule.mem_comap.mp hx)

namespace Table
variable (T : Table U W)
lemma congr {a b : U n} (e : T.raw a = T.raw b) : T.r a = T.r b :=
  le_antisymm (T.mono e.le) (T.mono e.ge)

lemma gap (t : Fin m → Fin n → ℚ) (B : U m) :
    n - T.r (T.pull t B) = T.r (T.join (T.push t (T.all n)) B) - T.r B := by
  have e := T.congr (a := T.meet (T.all n) (T.pull t B)) (b := T.pull t B) (by
    rw [T.rawMeet,T.rawAll,top_inf_eq])
  rw [T.matrix, e, T.norm]

lemma surjective (t : Fin m → Fin n → ℚ) (B : U m) (onto : Function.Surjective (mat W t)) :
    n - T.r (T.pull t B) = m - T.r B := by
  rw [T.gap]
  have e : T.raw (T.join (T.push t (T.all n)) B) = T.raw (T.all m) := by
    rw [T.rawJoin,T.rawPush,T.rawAll,T.rawAll]
    apply top_unique
    intro x _
    obtain ⟨v,rfl⟩ := onto x
    exact Submodule.mem_sup_left (Submodule.mem_map.mpr ⟨v,Submodule.mem_top,rfl⟩)
  rw [T.congr e,T.norm]

lemma contract (t : Fin m → Fin n → ℚ) (A B : U m) :
    T.r (T.pull t A) - T.r (T.pull t (T.meet A B)) ≤ T.r A - T.r (T.meet A B) := by
  have le : T.r (T.join (T.push t (T.all n)) (T.meet A B)) ≤
      T.r (T.join (T.push t (T.all n)) A) :=
    T.mono (by rw [T.rawJoin,T.rawJoin,T.rawMeet]; exact sup_le_sup_left inf_le_left _)
  linarith only [le,T.gap t A,T.gap t (T.meet A B)]

/-- Realize any finite set of formal linear combinations by one matrix. -/
theorem supportMatrix (x : Fin n → Vars J) :
    ∃ (m : ℕ) (i : Fin m ↪ Key J) (t : Fin n → Fin m → ℚ),
      ∀ w : Values J W, ev w ∘ x = mat W t (pick W i w) := by
  let s := (Finset.univ : Finset (Fin n)).biUnion fun k => (x k).support
  let e := s.equivFin.symm
  let i : Fin s.card ↪ Key J := ⟨fun k => ↑(e k),fun _ _ h => e.injective (Subtype.ext h)⟩
  refine ⟨s.card,i,fun k j => x k (i j),fun w => ?_⟩
  ext k
  have h : (x k).support ⊆ s := fun l hl =>
    Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _,hl⟩
  change ev w (x k) = ∑ j, x k (i j) • w (i j)
  rw [ev,Finsupp.linearCombination_apply_of_mem_supported ℚ (v := w) (s := s)
    (l := x k) (by rw [Finsupp.mem_supported]; exact h)]
  exact (Finset.sum_attach s (fun l => x k l • w l)).symm.trans
    (Fintype.sum_equiv e.symm _ _ (fun j => by simp [i]))


/-- A displayed finite cylinder with its measured codimension. -/
def Present (S : Submodule ℚ (Values J W)) (d : ℝ) :=
  ∃ (n : ℕ) (i : Fin n ↪ Key J) (a : U n),
    S = (T.raw a).comap (pick W i) ∧ d = n - T.r a

theorem enlarge {i : Fin n ↪ Key J} {j : Fin m ↪ Key J}
    (h : Set.range i ⊆ Set.range j) (A : U n) :
    ∃ B : U m, (T.raw A).comap (pick W i) = (T.raw B).comap (pick W j) ∧
      (n:ℝ) - T.r A = m - T.r B := by
  choose f hf using fun k => (show ∃ l, j l = i k from h ⟨k,rfl⟩)
  let t : Fin n → Fin m → ℚ := fun k l => if f k = l then 1 else 0
  have proj (w : Values J W) : mat W t (pick W j w) = pick W i w := by
    ext k
    simp [mat,t,pick,hf]
  have onto : Function.Surjective (mat W t) := by
    intro x
    obtain ⟨w,rfl⟩ := pickOnto i x
    exact ⟨_,proj w⟩
  refine ⟨T.pull t A,?_,(T.surjective t A onto).symm⟩
  rw [T.rawPull]
  ext w
  simp only [Submodule.mem_comap,proj]

theorem common {S B : Submodule ℚ (Values J W)} {d e : ℝ}
    (p : T.Present S d) (q : T.Present B e) :
    ∃ (k : ℕ) (u : Fin k ↪ Key J) (a b : U k),
    S = (T.raw a).comap (pick W u) ∧ d = k - T.r a ∧
    B = (T.raw b).comap (pick W u) ∧ e = k - T.r b := by
  obtain ⟨n,i,A,rfl,rfl⟩ := p
  obtain ⟨m,j,D,rfl,rfl⟩ := q
  let s := Finset.univ.image i ∪ Finset.univ.image j
  let u : Fin s.card ↪ Key J :=
    ⟨fun k => ↑(s.equivFin.symm k),fun _ _ h => s.equivFin.symm.injective (Subtype.ext h)⟩
  have mem {x} (hx : x ∈ s) : x ∈ Set.range u :=
    ⟨s.equivFin ⟨x,hx⟩, by simp [u]⟩
  have left : Set.range i ⊆ Set.range u := by
    rintro _ ⟨k,rfl⟩
    exact mem (Finset.mem_union_left _ (Finset.mem_image_of_mem i (Finset.mem_univ k)))
  have right : Set.range j ⊆ Set.range u := by
    rintro _ ⟨k,rfl⟩
    exact mem (Finset.mem_union_right _ (Finset.mem_image_of_mem j (Finset.mem_univ k)))
  obtain ⟨a,h1,h2⟩ := T.enlarge left A
  obtain ⟨b,h3,h4⟩ := T.enlarge right D
  exact ⟨_,u,a,b,h1,h2,h3,h4⟩

theorem anti {S B : Submodule ℚ (Values J W)} {d e : ℝ}
    (p : T.Present S d) (q : T.Present B e) (le : S ≤ B) : e ≤ d := by
  obtain ⟨_,_,_,_,rfl,rfl,rfl,rfl⟩ := T.common p q
  exact sub_le_sub_left (T.mono (pullOrder le)) _

theorem presentBoth {S B : Submodule ℚ (Values J W)} {d e : ℝ}
    (p : T.Present S d) (q : T.Present B e) :
    ∃ x y, T.Present (S ⊓ B) x ∧ T.Present (S ⊔ B) y ∧ x+y = d+e := by
  obtain ⟨k,u,a,b,rfl,rfl,rfl,rfl⟩ := T.common p q
  refine ⟨k - T.r (T.meet a b),k - T.r (T.join a b),
    ⟨k,u,_,?_,rfl⟩,⟨k,u,_,?_,rfl⟩,?_⟩
  · rw [T.rawMeet]; rfl
  · rw [T.rawJoin, pullSup]
  · linarith [T.modular a b]

def lattice (J : Type) : Sublattice (Submodule ℚ (Values J W)) where
  carrier := {A | ∃ x, T.Present A x}
  supClosed' := by
    rintro _ ⟨_,a⟩ _ ⟨_,b⟩
    obtain ⟨_,y,_,hy,_⟩ := T.presentBoth a b
    exact ⟨y,hy⟩
  infClosed' := by
    rintro _ ⟨_,a⟩ _ ⟨_,b⟩
    obtain ⟨x,_,hx,_,_⟩ := T.presentBoth a b
    exact ⟨x,hx⟩

instance orderTop : OrderTop (T.lattice J) where
  top := ⟨⊤,0,0,⟨Fin.elim0,fun i => Fin.elim0 i⟩,T.all 0,by rw [T.rawAll]; rfl,
    by rw [T.norm]; simp⟩
  le_top a := show a.val ≤ ⊤ from le_top

def height (S : T.lattice J) : ℝ :=
  Classical.choose (show ∃ d, T.Present S.val d from S.property)

lemma measured (S : T.lattice J) : T.Present S.val (T.height S) :=
  Classical.choose_spec (show ∃ d, T.Present S.val d from S.property)

lemma value (S : T.lattice J) {d : ℝ} (p : T.Present S.val d) : T.height S = d :=
  le_antisymm (T.anti p (T.measured S) le_rfl) (T.anti (T.measured S) p le_rfl)

def cylinders (J : Type) : Cylinders (T.lattice J) (Values J W) where
  sub := ⟨⟨Subtype.val,Subtype.val_injective⟩,Iff.rfl⟩
  top := rfl
  inf _ _ := rfl
  sup _ _ := rfl
  h := T.height
  anti := fun a b h => T.anti (T.measured a) (T.measured b) h
  modular := by
    intro a b
    obtain ⟨_,_,p,q,e⟩ := T.presentBoth (T.measured a) (T.measured b)
    rw [T.value (a ⊓ b) p,T.value (a ⊔ b) q,e]


/-- The linear conditions on arbitrary tuples have finite presentations. -/
theorem testExists (a : U n) (x : Fin n → Vars J) :
    ∃ S : T.lattice J, ∀ w, w ∈ S.val ↔ ev w ∘ x ∈ T.raw a := by
  obtain ⟨k,i,t,e⟩ := supportMatrix (W := W) x
  refine ⟨⟨(T.raw (T.pull t a)).comap (pick W i), k - T.r (T.pull t a),
    k, i, T.pull t a, rfl, rfl⟩,fun w => ?_⟩
  change w ∈ (T.raw (T.pull t a)).comap (pick W i) ↔ _
  simp only [e,T.rawPull,Submodule.mem_comap]

def test (a : U n) (x : Fin n → Vars J) : T.lattice J := (T.testExists a x).choose

lemma testMem (a : U n) (x : Fin n → Vars J) (w) :
    w ∈ (T.test a x).val ↔ ev w ∘ x ∈ T.raw a := (T.testExists a x).choose_spec w

lemma chartValue (a : U n) (x : Fin n → Vars J) (i : Fin m ↪ Key J)
    (t : Fin n → Fin m → ℚ) (e : ∀ w, ev w ∘ x = mat W t (pick W i w)) :
    T.height (T.test a x) = m - T.r (T.pull t a) := by
  apply T.value
  refine ⟨m,i,T.pull t a,?_,rfl⟩
  ext w
  simp only [T.testMem,e,T.rawPull,Submodule.mem_comap]

def language (label : (Σ n, U n) ↪ J) : Language U (T.cylinders J) where
  raw := T.raw
  rank := T.r
  meet := T.meet
  meetOk := T.rawMeet
  label := label
  cyl := T.test
  mem := T.testMem
  size := by
    intro n a j
    apply T.value
    let i : Fin n ↪ Key J := ⟨fun k => (0,j,k.val),by
      intro b c e
      exact Fin.ext (congrArg (fun p => p.2.2) e)⟩
    refine ⟨n,i,a,?_,rfl⟩
    ext w
    rw [T.testMem, Submodule.mem_comap]
    exact Iff.of_eq <| congrArg (· ∈ T.raw a) (show ev w ∘ block 0 j n = pick W i w by ext; simp [pick,i])
  contract := by
    intro n a b x
    obtain ⟨k,i,t,e⟩ := supportMatrix (W := W) x
    have meetTest : T.test a x ⊓ T.test b x = T.test (T.meet a b) x := by
      apply Subtype.ext
      ext w
      change w ∈ (T.test a x).val ⊓ (T.test b x).val ↔ _
      simp only [Submodule.mem_inf,T.testMem,T.rawMeet]
    change T.height (T.test a x ⊓ T.test b x) - T.height (T.test a x) ≤ _
    rw [meetTest,T.chartValue _ _ i t e,T.chartValue _ _ i t e]
    linarith only [T.contract t a b]

def operations (label : (Σ n, U n) ↪ J) : Operators (T.language label) where
  bot := T.zero
  botOk := T.rawZero
  add := T.join
  addOk := T.rawJoin
  img := T.push
  imgOk := T.rawPush

end Table
#print axioms Table.common
#print axioms Table.language
end
end Graviterra.RankForcing
