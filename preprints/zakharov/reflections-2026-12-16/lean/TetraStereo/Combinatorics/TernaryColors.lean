import TetraStereo.Combinatorics.TernaryHull

/-! # Representatives of actual vertices chosen by binary colors

Only a pair of reachable nonvertices with the same short pattern and
both colors selected can prevent this matching. In particular a lone
private point creates no restriction.
-/
namespace Zakharov.Lattice.Ternary
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n : ℕ} {b : Fin 5 → Row (Fin n)} {F A B : Finset (Fin n)}
  {x y z w : Pt} {s : Finset (Fin n)}

attribute [local instance 2000] decSites

abbrev chosen (b : Fin 5 → Row (Fin n)) (s : Finset (Fin n)) (i : ↥s) :=
  vertex b i.val

def Eligible (b : Fin 5 → Row (Fin n)) (s : Finset (Fin n)) (x : Pt) : Prop :=
  Reach b x ∧ ∃ i ∈ s, parity x = parity (vertex b i)

def Scarce (b : Fin 5 → Row (Fin n)) (s : Finset (Fin n)) : Prop :=
  ∀ z w, Eligible b s z → Eligible b s w → (∀ i, z ≠ vertex b i) →
    (∀ i, w ≠ vertex b i) → through b z = through b w → (through b z).card ≤ 2 → z = w

theorem Third.eligible (t : Third x y z) (gx : Eligible b s x) (gy : Eligible b s y) :
    Eligible b s z := by
  obtain ⟨i,hi,eq⟩ := gx.2
  exact ⟨.step gx.1 gy.1 t,i,hi,t.color.trans eq⟩

theorem eligible_steps (hu : UnitConfig (vertex b)) (s : Finset (Fin n)) :
    Steps (chosen b s) (Eligible b s) (through b) := by
  intro x y gx gy ne e
  obtain ⟨z,t⟩ := integral_third e
  obtain ⟨w,u⟩ := integral_third e.symm
  exact ⟨z,t.eligible gx gy,t.meet gx.1 gy.1,t,fun i => t.nonvertex hu gx.1 gy.1 ne u i.val⟩

theorem hit_three (hu : UnitConfig (vertex b)) (low : Scarce b s)
    {C} (hit : Hit (Eligible b s) (through b) C) : 2 < C.card := by
  obtain ⟨x,y,gx,gy,ne,e,eq⟩ := hit
  obtain ⟨z,t⟩ := integral_third e
  obtain ⟨w,u⟩ := integral_third e.symm
  have pz := (t.meet gx.1 gy.1).trans eq
  have pw := (u.meet gy.1 gx.1).trans ((inter_comm _ _).trans eq)
  by_contra! small
  exact t.different u ne (low z w (t.eligible gx gy) (u.eligible gy gx)
    (t.nonvertex hu gx.1 gy.1 ne u) (u.nonvertex hu gy.1 gx.1 ne.symm t)
    (pz.trans pw.symm) (pz.symm ▸ small))

theorem small_eligible (hu : UnitConfig (vertex b)) (low : Scarce b s) :
    SmallBases (chosen b s) (Eligible b s) (through b) := by
  intro C hc
  obtain ⟨F,G,H,mf,mg,mh,fg,fh,gh⟩ := two_lt_card_iff.mp (hit_three hu low hc.1)
  have peak (J) (h : J ∈ C) : Peak b J := by
    obtain ⟨x,y,_,_,_,_,e⟩ := hc.1
    exact mem_peaks.mp (mem_filter.mp (mem_inter.mp (e.symm ▸ h :
      J ∈ through b x ∩ through b y)).1).1
  let X := labels (chosen b s) (through b) C
  have sub : X.image Subtype.val ⊆ F ∩ G ∩ H := by
    intro i hi
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    have m (J) (j : J ∈ C) : k.val ∈ J := by
      have r := ((mem_through (pair_vertex b k.val)).mp (mem_labels.mp hk j)).2
      exact singleton_subset_iff.mp r
    exact mem_inter.mpr ⟨mem_inter.mpr ⟨m F mf,m G mg⟩,m H mh⟩
  have le := (card_le_card sub).trans (triple_cap hu (peak F mf) (peak G mg) (peak H mh) fg fh gh)
  rw [card_image_of_injective _ Subtype.val_injective] at le
  exact le

theorem match_colors (hu : UnitConfig (vertex b)) (low : Scarce b s) :
    ∃ p w, Rooted (chosen b s) p ∧ Assigned (chosen b s) (Eligible b s) (through b) p w := by
  have inj : Function.Injective (chosen b s) :=
    fun _ _ e => Subtype.ext (Ten.unit_inj hu e)
  exact match_small inj (unit_reindex hu (Function.Embedding.subtype (· ∈ s)))
    (fun i => ⟨.original i.val,i.val,i.property,rfl⟩) (eligible_steps hu s) (small_eligible hu low)

assert_kernel_only eligible_steps
assert_kernel_only hit_three
assert_kernel_only small_eligible
assert_kernel_only match_colors
#print axioms Zakharov.Lattice.Ternary.match_colors
end Zakharov.Lattice.Ternary
