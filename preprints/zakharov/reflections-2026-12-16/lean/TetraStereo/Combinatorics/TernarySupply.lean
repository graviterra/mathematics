import TetraStereo.Combinatorics.TernaryShortage

/-! # From two-way trisection closure and face geometry to a global matching -/
namespace Zakharov.Lattice.Ternary
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {α ι : Type} [Fintype ι]
  {v : ι → Pt} {pat : Pt → Finset α} {good : Pt → Prop}
  {x y : Pt} {C D : Finset α}

theorem local_supply (inj : Function.Injective v) (gv : ∀ i, good (v i))
    (cl : Steps v good pat) (hit : Hit good pat C)
    (cap : (labels v pat C).card ≤ 4)
    (off : (labels v pat C).card = 4 → Apart v pat C)
    (chord : (labels v pat C).card = 4 → Chords v pat C) :
    (labels v pat C).card ≤ (total v good pat C).card := by
  by_contra! small
  obtain ⟨four,same,a,b,two⟩ := shortage cl gv small cap off hit
  let endpt (p q : Pt) : Pt := fun k => 2 * p k - q k
  have sub : (labels v pat C).image v ⊆ {endpt a b,endpt b a} := by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨j,hj,ne,pc⟩ := chord four i hi
    have eq := same i hi j hj
    obtain ⟨s,gs,ps,ts,ns⟩ := cl (gv i) (gv j) (inj.ne ne) eq
    obtain ⟨t,gt,pt,tt,nt⟩ := cl (gv j) (gv i) (inj.ne ne.symm) eq.symm
    rw [inter_comm] at pt
    have e : v i = endpt t s := by
      funext k
      unfold endpt
      have := ts k
      have := tt k
      omega
    have n := ts.different tt (inj.ne ne)
    rw [e]
    rcases two s ⟨gs,ps.trans pc,ns⟩ with rfl | rfl <;>
      rcases two t ⟨gt,pt.trans pc,nt⟩ with rfl | rfl <;> simp_all only [ne_eq,not_true_eq_false,
        mem_insert,mem_singleton,or_true,true_or]
  have le := card_le_card sub
  rw [card_image_of_injective _ inj,four] at le
  have k := card_insert_le (endpt a b) {endpt b a}
  rw [card_singleton] at k
  omega

variable [Fintype α]

theorem match_chords (inj : Function.Injective v) (gv : ∀ i, good (v i))
    (cl : Steps v good pat)
    (geom : ∀ C, Bottom good pat C → (labels v pat C).card ≤ 4 ∧
      ((labels v pat C).card = 4 → Apart v pat C ∧ Chords v pat C)) :
    ∃ p w, Rooted v p ∧ Assigned v good pat p w := by
  refine match_all inj gv (fun C hc => ?_)
  obtain ⟨cap,extra⟩ := geom C hc
  exact local_supply inj gv cl hc.1 cap (fun f => (extra f).1) (fun f => (extra f).2)

assert_kernel_only local_supply
assert_kernel_only match_chords
#print axioms Zakharov.Lattice.Ternary.match_chords
end Zakharov.Lattice.Ternary
