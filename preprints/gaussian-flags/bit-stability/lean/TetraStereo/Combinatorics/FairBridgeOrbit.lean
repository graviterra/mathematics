import TetraStereo.Combinatorics.FairBridgeCriterion

/-! # Every positive label, independent of answer naming

No prescribed mismatch or orientations are required for the orbit
criterion. Merely finding distinct positive labels at threshold zero arbitrarily close
implies a uniform modulus for every positive bit comparison.
-/
namespace Graviterra.FairBridge
open Fintype SignedOrbit SignedSelection GridMetric Filter Topology
open scoped Classical
noncomputable section
variable {s : Finset ℕ} {l m : Label} {f g : Cube s → Bool}

theorem present_read (u : Supported s l) (a : l.sign = true) (b : l.threshold = 0) :
    ∃ f : Cube s → Bool, Reads l f := by
  obtain ⟨i,hi,p,hp,eq⟩ := u
  obtain ⟨e,rfl⟩ := exists_lift (g := p) hp
  rw [a,b] at eq
  let j : ↥s := ⟨i,hi⟩
  let c := fun x : Cube s => x j
  have w : Reads (mark i true 0) c := ⟨rfl,rfl,by
    convert fair_coord j using 1,fun _ _ => Iff.rfl⟩
  rw [eq]
  exact ⟨_,w.move (fair_pull w.fair e.symm) e (fun x => by simp)⟩

theorem Reads.flip (b : Reads m g) : Reads m (fun x => !(g x)) := by
  refine ⟨b.pos,b.zero,?_,fun x y => ?_⟩
  · simpa [Fair,size] using (show size g false = size g true from b.fair.symm)
  rw [b.partition]
  simp

theorem diff_pos (a : Reads l f) (b : Reads m g) (ne : l ≠ m) : 0 < rate f g := by
  have e : ¬∀ x, f x = g x := fun e => ne (a.unique (funext e ▸ b))
  obtain ⟨x,hx⟩ := not_forall.mp e
  have n : 0 < mismatch f g :=
    Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩
  have c : 0 < card (Cube s) := card_pos
  unfold rate
  positivity

theorem flip_rate (f g : Cube s → Bool) :
    rate f g + rate f (fun x => !(g x)) = 1 := by
  have t : mismatch f g + mismatch f (fun x => !(g x)) = card (Cube s) := by
    have e (x : Cube s) : (f x ≠ !(g x)) ↔ ¬ f x ≠ g x := by
      cases f x <;> cases g x <;> decide
    unfold mismatch
    simp_rw [e]
    exact Finset.univ.card_filter_add_card_filter_not _
  unfold rate
  rw [← add_div,← Nat.cast_add,t,div_self]
  exact_mod_cast (Fintype.card_pos (α := Cube s)).ne'

theorem orient (a : l.sign = true) (b : l.threshold = 0) (x : m.sign = true)
    (y : m.threshold = 0) (ne : l ≠ m) :
    ∃ (s : Finset ℕ) (f g : Cube s → Bool), Reads l f ∧ Reads m g ∧
      0 < rate f g ∧ rate f g ≤ 1/2 := by
  obtain ⟨s,u⟩ := supported_exists l
  obtain ⟨t,v⟩ := supported_exists m
  obtain ⟨f,hf⟩ := present_read (supported_mono (show s ⊆ s ∪ t from Finset.subset_union_left) u) a b
  obtain ⟨g,hg⟩ := present_read (supported_mono (show t ⊆ s ∪ t from Finset.subset_union_right) v) x y
  by_cases small : rate f g ≤ 1/2
  · exact ⟨_,_,_,hf,hg,diff_pos hf hg ne,small⟩
  exact ⟨_,_,_,hf,hg.flip,diff_pos hf hg.flip ne, by linarith [flip_rate f g]⟩

variable {S : Rules} (h : Output S)
def Cluster : Prop := ∀ ε : ℝ, 0 < ε → ∃ l m : Label, l.sign = true ∧ l.threshold = 0 ∧
  m.sign = true ∧ m.threshold = 0 ∧ l ≠ m ∧ dist h l m < ε

theorem sparse_of_cluster (c : Cluster h) : Sparse h := by
  intro ε he
  obtain ⟨l,m,a,b,x,y,ne,d⟩ := c ε he
  obtain ⟨s,f,g,u,v,p,q⟩ := orient a b x y ne
  exact ⟨s,f,g,l,m,u,v,p,q,d⟩

#print axioms present_read
#print axioms orient
#print axioms sparse_of_cluster
end
end Graviterra.FairBridge
