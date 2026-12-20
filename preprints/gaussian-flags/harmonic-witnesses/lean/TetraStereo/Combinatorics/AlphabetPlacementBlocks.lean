import TetraStereo.Combinatorics.AlphabetPlacement
import TetraStereo.Combinatorics.TwinPlacement

/-!
# Allocating many copy blocks and routing actual labels

The blocks have arbitrary widths, including zero. A nonempty diagram may
have arbitrarily many copies of each block. The choice of block for a term
generator is forced by its signed partition, independently of its threshold.
-/
namespace Graviterra.AlphabetPlacement
open SignedOrbit SignedSelection RankForcing
noncomputable section
variable {s t : Finset ℕ} {l : Label} {d n : ℕ}

private theorem noExternalMark {i : ℕ} (hi : i ∉ t) (b : Bool) (q : ℚ) :
    ¬ Supported t (mark i b q) := by
  rintro ⟨j,hj,k,hk,m⟩
  change mark i b q = rename k (mark j b q) at m
  have e := congrArg (rename k⁻¹) m
  rw [mark_fixed (g := k⁻¹) hk.inv hi,← Equiv.Perm.mul_apply,← rename_mul,
    inv_mul_cancel,rename_one,Equiv.Perm.one_apply] at e
  let x : World := fun _ => false
  let y : World := fun a => decide (a = i)
  have h : i ≠ j := fun r => hi (r.symm ▸ hj)
  have eq : (primitive i b).r x y ↔ (primitive j b).r x y :=
    Iff.of_eq (congrArg (fun z : Label => z.partition.r x y) e)
  cases b
  · have p : (matching i).r x y := fun a ha => by simp [x,y,ha]
    have v : (matching j).r x y := eq.mp p
    simpa [x,y] using v i h
  · have p : (half j).r x y := by change x j = y j; simp [x,y,h.symm]
    have v : x i = y i := eq.mpr p
    simp [x,y] at v

theorem exclusive (a : Supported s l) (b : Supported t l) (dis : Disjoint s t) : False := by
  obtain ⟨i,hi,k,hk,e⟩ := a
  have f := (supported_fixed b (g := k⁻¹) hk.inv dis.symm).symm.trans (congrArg (rename k⁻¹) e)
  rw [← Equiv.Perm.mul_apply,← rename_mul,inv_mul_cancel,rename_one,Equiv.Perm.one_apply] at f
  exact noExternalMark (Finset.disjoint_left.mp dis hi) l.sign l.threshold
    (show Supported t _ from f ▸ b)

open Classical in
private def route (hd : 0 < d) (s : Fin d → Finset ℕ) (l : Label) : Fin d :=
  if h : ∃ i, Supported (s i) (relevel l 0) then h.choose else ⟨0,hd⟩

private theorem routes (hd : 0 < d) (s : Fin d → Finset ℕ)
    (dis : Pairwise (fun i j => Disjoint (s i) (s j))) {i : Fin d}
    (h : Supported (s i) l) : route hd s l = i := by
  have ex : ∃ j, Supported (s j) (relevel l 0) := ⟨i,supported_axis h 0⟩
  rw [route,dif_pos ex]
  exact by_contra fun ne => exclusive ex.choose_spec (supported_axis h 0) (dis ne)

/-- One finite collection of blocks of arbitrary prescribed sizes. -/
theorem allocate {ι : Type} [Finite ι] (width : ι → ℕ) :
    ∃ s : ι → Finset ℕ, Pairwise (fun i j => Disjoint (s i) (s j)) ∧
      ∀ i, (s i).card = width i := by
  classical
  obtain ⟨f,hf⟩ := exists_injective_nat (Σ i, Fin (width i))
  let v (i : ι) : Fin (width i) ↪ ℕ :=
    ⟨fun k => f ⟨i,k⟩,fun _ _ h => by simpa using hf h⟩
  refine ⟨fun i => Finset.univ.map (v i),?_,fun i => by simp⟩
  intro i j ne
  apply Finset.disjoint_left.mpr
  intro x a b
  obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp a
  obtain ⟨w,_,e⟩ := Finset.mem_map.mp b
  exact ne (congrArg Sigma.fst (hf e)).symm

abbrev Index (q : Fin d → ℕ) := Σ i, Fin (q i)

/-- Widths refer to bits. The two families of codes may have different
storage types. They are connected by the specified finite bijections. -/
structure Layout (q : Fin d → ℕ) (A : Fin d → Type) (B : Index q → Type)
    (f : ∀ j, A j.1 ≃ B j) where
  p : Placement
  same : p.count = d
  src : Fin d → Finset ℕ
  dst : Index q → Finset ℕ
  left : ∀ i, Cube (src i) ≃ A i
  right : ∀ j, Cube (dst j) ≃ B j
  g : Index q → Perm
  separate : Pairwise (fun i j => Disjoint (src i) (src j))
  fresh : Pairwise (fun i j => Disjoint (dst i) (dst j))
  free : ∀ i j, Disjoint (src i) (dst j)
  moves : ∀ j, Sends (((left j.1).trans (f j)).trans (right j).symm) (g j)
  carries : ∀ j l, Supported (src j.1) l → Supported (dst j) (rename (g j) l)
  routes : ∀ i l, Supported (src i) l → p.source (p.block l) = src i
  rows : ∀ i l, Supported (src i) l → p.plan.rows l =
    List.ofFn (fun k : Fin (q i) => fun a : ℚ => Term.gen (rename (g ⟨i,k⟩) (relevel l a)))

variable {q : Fin d → ℕ} {A : Fin d → Type} {B : Index q → Type}
    {f : ∀ j, A j.1 ≃ B j}

private def wire (hd : 0 < d) (hq : ∀ i, 0 < q i)
    (s : Fin d → Finset ℕ) (t : Index q → Finset ℕ)
    (hs : Pairwise (fun i j => Disjoint (s i) (s j)))
    (ht : Pairwise (fun i j => Disjoint (t i) (t j)))
    (g : Index q → Perm) (e : ∀ j : Index q, Cube (s j.1) ≃ Cube (t j))
    (he : ∀ j, Sends (e j) (g j)) : Placement where
  count := d
  source := s
  separate := hs
  copies := q
  positive := hq
  target := t
  fresh := ht
  send := g
  input j := (he j).input
  rest j := (he j).rest
  block := route hd s
  common x y h k := by
    have eq : relevel x 0 = relevel y 0 := Label.ext h rfl k
    have he := congrArg (route hd s) eq
    exact he

private def carrier (s : Finset ℕ) (C : Type) [Fintype C] (h : Fintype.card C = 2 ^ s.card) :
    Cube s ≃ C :=
  Fintype.equivOfCardEq (by simp [Cube,h])

theorem realize (hd : 0 < d) (hq : ∀ i, 0 < q i) [∀ i, Fintype (A i)] [∀ j, Fintype (B j)]
    (width : Fin d → ℕ) (cap : ∀ i, Fintype.card (A i) = 2 ^ width i)
    (f : ∀ j : Index q, A j.1 ≃ B j) : Nonempty (Layout q A B f) := by
  let w : Fin d ⊕ Index q → ℕ := Sum.elim width (fun j => width j.1)
  obtain ⟨all,dis,hc⟩ := allocate w
  let s := fun i => all (.inl i)
  let t := fun j => all (.inr j)
  have hs : Pairwise (fun i j => Disjoint (s i) (s j)) := fun _ _ ne =>
    dis (fun h => ne (Sum.inl.inj h))
  have ht : Pairwise (fun i j => Disjoint (t i) (t j)) := fun _ _ ne =>
    dis (fun h => ne (Sum.inr.inj h))
  have free : ∀ i j, Disjoint (s i) (t j) := fun i j => dis (by simp)
  have cs : ∀ i, (s i).card = width i := fun i => hc (.inl i)
  have ct : ∀ j, (t j).card = width j.1 := fun j => hc (.inr j)
  let left i := carrier (s i) (A i) (by rw [cs,cap])
  let right j := carrier (t j) (B j) (by rw [ct,← Fintype.card_congr (f j),cap])
  let e (j : Index q) := ((left j.1).trans (f j)).trans (right j).symm
  let g (j : Index q) := exchange (free j.1 j) (e j)
  have send (j : Index q) : Sends (e j) (g j) := sends_exchange _ _
  refine ⟨wire hd hq s t hs ht g e send,rfl,s,t,left,right,g,hs,ht,free,send,?_,?_,?_⟩
  · intro j l hl
    have eq : Fintype.card ↥(s j.1) = Fintype.card ↥(t j) := by simp [cs,ct]
    exact (send j).supported (Fintype.equivOfCardEq eq) hl
  · intro i l hl
    exact congrArg s (routes hd s hs hl)
  · intro i l hl
    change List.ofFn (fun k : Fin (q (route hd s l)) =>
      fun a : ℚ => Term.gen (rename (g ⟨route hd s l,k⟩) (relevel l a))) = _
    rw [routes hd s hs hl]

namespace Layout
variable (L : Layout q A B f)

theorem apply_word (j : Index q) (x : World) :
    L.right j (restrict (L.dst j) ((L.g j).val x)) =
      f j (L.left j.1 (restrict (L.src j.1) x)) := by
  rw [(L.moves j).visible]
  simp

def admissible (a : Term Label n) :=
  BlockProgram.onBlock (fun _ l => ∃ i, Supported (L.src i) l) ∅ a

theorem applies (a : Term Label n) (ha : L.admissible a) : L.p.applies a := by
  induction a with
  | zero | all => trivial
  | gen l =>
    obtain ⟨i,hi⟩ := ha
    show Supported (L.p.source (L.p.block l)) l
    rwa [L.routes i l hi]
  | join _ _ h k | meet _ _ h k => exact ⟨h ha.1,k ha.2⟩
  | push _ _ h | pull _ _ h => exact h ha

theorem exactReplication {R : Rules} (H : Output R) (a : Term Label n) (ha : L.admissible a) :
    (Term.universal R).seqTable.r (CopyGrid.substitute L.p.plan R a) = R.r a :=
  H.replicate _ a (L.applies a ha)

end Layout

#print axioms exclusive
#print axioms realize
#print axioms Layout.apply_word
#print axioms Layout.exactReplication
end
end Graviterra.AlphabetPlacement
