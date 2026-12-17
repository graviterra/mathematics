import TetraStereo.Combinatorics.TernaryEscape

/-! # Double counting children with a single option -/
namespace Zakharov.Lattice.Ternary
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {α ι : Type} [Fintype α] [Fintype ι]
  {v : ι → Pt} {pat : Pt → Finset α} {good : Pt → Prop}
  {x y : Pt} {C D : Finset α}
variable {p : ι → ι} {i j : ι} {S : Finset ι}

noncomputable def bases (good : Pt → Prop) (pat : Pt → Finset α) :=
  univ.filter (Bottom good pat)

noncomputable def credit (v : ι → Pt) (good : Pt → Prop) (pat : Pt → Finset α)
    (p : ι → ι) (i : ι) (C : Finset α) : ℕ :=
  (if i ∈ kids v pat p C then 1 else 0) +
  (if i ∈ kids v pat p C ∧ Alone good pat (edge v pat p i) C then 1 else 0)

theorem child_credit (hp : Rooted v p) (inj : Function.Injective v) (gv : ∀ i, good (v i))
    (ki : p i ≠ i) : 2 ≤ ∑ C ∈ bases good pat, credit v good pat p i C := by
  let X := (bases good pat).filter (fun C => i ∈ kids v pat p C)
  let Y := (bases good pat).filter (fun C => i ∈ kids v pat p C ∧ Alone good pat (edge v pat p i) C)
  have mem (C) : C ∈ X ↔ Bottom good pat C ∧ C ⊆ edge v pat p i := by
    simp [X,bases,mem_kids_iff,ki]
  simp only [credit,sum_add_distrib,sum_boole,Nat.cast_id]
  change 2 ≤ X.card + Y.card
  have hit : Hit good pat (edge v pat p i) :=
    ⟨_,_,gv i,gv (p i),inj.ne ki.symm,(hp i).2.symm,rfl⟩
  obtain ⟨C,hc,sub⟩ := hit.minimal
  have mx := (mem C).mpr ⟨hc,sub⟩
  have pos := card_pos.mpr (show X.Nonempty from ⟨C,mx⟩)
  by_cases small : X.card ≤ 1
  · have single : Alone good pat (edge v pat p i) C :=
      ⟨hc,sub,fun D hd sd => card_le_one.mp small D ((mem D).mpr ⟨hd,sd⟩) C mx⟩
    obtain ⟨a,b⟩ := mem_filter.mp mx
    have py := card_pos.mpr (show Y.Nonempty from ⟨C,mem_filter.mpr ⟨a,b,single⟩⟩)
    omega
  omega

theorem bank_credit (hp : Rooted v p) (inj : Function.Injective v)
    (gv : ∀ i, good (v i)) (hu : UnitConfig v) (cl : Steps v good pat)
    (hc : Bottom good pat C) (cap : (labels v pat C).card ≤ 4) (S : Finset ι) :
    ∑ i ∈ S, credit v good pat p i C ≤
      2 * (bank good pat C ∩ S.biUnion (menu v good pat p)).card := by
  let X := S.filter (fun i => i ∈ kids v pat p C)
  let Y := S.filter (fun i => i ∈ kids v pat p C ∧ Alone good pat (edge v pat p i) C)
  have xy := card_le_card (show Y ⊆ X from fun i m =>
    mem_filter.mpr ⟨(mem_filter.mp m).1,(mem_filter.mp m).2.1⟩)
  have k := card_le_card (show X ⊆ kids v pat p C from fun i m => (mem_filter.mp m).2)
  simp only [credit,sum_add_distrib,sum_boole,Nat.cast_id]
  change X.card + Y.card ≤ _
  by_cases pos : 0 < X.card
  swap
  · omega
  obtain ⟨a,ma⟩ := card_pos.mp pos
  have avail := card_le_card (fresh_bank (v:=v) (p:=p) (S:=S) (i:=a) hc
    (mem_inter.mpr (mem_filter.mp ma)))
  by_cases sm : (total v good pat C).card < (labels v pat C).card
  swap
  · have b := hp.budget pat C
    have d := hc.available gv
    unfold total at sm
    omega
  have t : Thin v good pat C := ⟨gv,hu,cl,hc,cap,sm⟩
  have b := t.budget hp
  have d := t.two
  by_cases big : 1 < Y.card
  swap
  · omega
  obtain ⟨u,mu,w,mw,ne⟩ := one_lt_card.mp big
  obtain ⟨su,ku,ou⟩ := mem_filter.mp mu
  obtain ⟨sw,kw,ow⟩ := mem_filter.mp mw
  have a1 := (mem_kids_iff.mp ku).1
  have a2 := (mem_kids_iff.mp kw).1
  by_cases e : edge v pat p u = C
  · have f : edge v pat p w ≠ C := fun h => ne (t.exact hp inj a1 a2 e h)
    have := t.extra hp inj sw a2 ow f
    omega
  have := t.extra hp inj su a1 ou e
  omega

assert_kernel_only child_credit
assert_kernel_only bank_credit
end Zakharov.Lattice.Ternary
