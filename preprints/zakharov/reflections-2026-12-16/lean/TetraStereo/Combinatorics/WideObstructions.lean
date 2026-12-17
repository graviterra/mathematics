import TetraStereo.Combinatorics.GeoClassFew
import TetraStereo.Combinatorics.WideLocal
import TetraStereo.Combinatorics.GeoPlaneSmallTwo

/-!
# How many local obstructions are necessary in codimension two?

Discard comparisons solvable inside a two-gain patch. Maximize the
remaining supports under inclusion among regions admitting a first gain.
Every surviving maximum is proper, admits exactly one gain, and contains
a comparison which cannot be placed in any two-gain patch.
-/
namespace Zakharov.Family
open Finset
open scoped Classical
variable {d n : ℕ} {b : Fin d → Row (Fin n)} {f : Family (d+2) n}
  {S T : Finset (Fin n)}

def Region (f : Family (d+2) n) (b : Fin d → Row (Fin n)) (S : Finset (Fin n)) :=
  ∃ r, f.data (fun i => i ∈ S) r ∧ ¬ Generated (fun i j => b j i) (fun i => i ∈ S) r

def Survives (f : Family (d+2) n) (b : Fin d → Row (Fin n)) (S : Finset (Fin n)) :=
  ∃ w : Comparison (Fin n), (∀ l, w.agrees (b l)) ∧ w.On (fun i => i ∈ S) ∧
    ¬∃ J, w.On J ∧ f.TwoGain b J

structure Essential (f : Family (d+2) n) (b : Fin d → Row (Fin n))
    (S : Finset (Fin n)) : Prop where
  row : f.Region b S
  hard : f.Survives b S
  maximal : ∀ T, S ⊆ T → f.Region b T → T = S

noncomputable def essential (f : Family (d+2) n) (b : Fin d → Row (Fin n)) :=
  univ.filter (f.Essential b)

theorem Essential.one (h : f.Essential b S) :
    ¬ f.TwoGain b (fun i => i ∈ S) := by
  obtain ⟨_,_,hw,hn⟩ := h.hard
  exact fun g => hn ⟨_,hw,g⟩

theorem Essential.proper {B : Base f d} (h : f.Essential B.b S) : S ≠ univ := by
  rintro rfl
  obtain ⟨r,hr,hg⟩ := h.row
  have h' : f.Global r := restrict hr fun _ _ => mem_univ _
  obtain ⟨c,a,ha⟩ := B.span _ h'
  exact hg ⟨1,c,one_ne_zero,a,fun i _ => by rw [one_mul,ha i]⟩

theorem Essential.necessary (h : f.Essential b S) :
    ∃ P ∈ peaks b, ∃ w : Comparison (Fin n), (∀ l, w.agrees (b l)) ∧
      w.On (fun i => i ∈ S ∩ P) ∧ ¬∃ J, w.On J ∧ f.TwoGain b J := by
  obtain ⟨w,ha,hw,hn⟩ := h.hard
  obtain ⟨P,hP,he⟩ := caught (fun l => (ha l).integral)
  exact ⟨P,hP,w,ha,fun i => mem_inter.mpr ⟨hw i,he i⟩,hn⟩

theorem essential_cover (f : Family (d+2) n) (b : Fin d → Row (Fin n))
    (w : Comparison (Fin n)) (h : ∀ j, w.agrees (b j)) :
    (∃ g : ↥(f.essential b), w.On (fun i => i ∈ g.val)) ∨
      ∃ J, w.On J ∧ f.TwoGain b J := by
  by_cases done : ∃ J, w.On J ∧ f.TwoGain b J
  · exact Or.inr done
  let A := univ.filter fun S : Finset (Fin n) => w.On (fun i => i ∈ S) ∧ f.Region b S
  let U := univ.filter w.imageSupport
  have mem (S) : S ∈ A ↔ w.On (fun i => i ∈ S) ∧ f.Region b S := by simp [A]
  have reg : f.Region b U := by
    rw [Region,show (fun i => i ∈ U) = w.imageSupport by funext i; simp [U]]
    exact f.forced_gain w h
  have u : U ∈ A := (mem U).mpr ⟨fun j => mem_filter.mpr ⟨mem_univ _,j,rfl⟩,reg⟩
  obtain ⟨S,hs,hm⟩ := exists_max_image A card ⟨_,u⟩
  obtain ⟨hw,hr⟩ := (mem S).mp hs
  have e : f.Essential b S := by
    refine ⟨hr,⟨w,h,hw,done⟩,fun T sub ht => ?_⟩
    exact (eq_of_subset_of_card_le sub (hm T ((mem T).mpr ⟨fun j => sub (hw j),ht⟩))).symm
  exact Or.inl ⟨⟨S,mem_filter.mpr ⟨mem_univ _,e⟩⟩,hw⟩

theorem Base.four (B : Base f d) (hn : L (d+2) < n) : 4 ≤ #(f.essential B.b) := by
  by_contra! h
  apply hn.not_ge
  apply f.fewPlus B.b B.mem B.free (fun (g : ↥(f.essential B.b)) i => i ∈ g.val)
    (by rw [Fintype.card_coe]; omega) (f.essential_cover B.b)
  exact fun g => (mem_filter.mp g.property).2.row

theorem Base.eleven {g : Family 5 n} (B : Base g 3) (hn : L 5 < n) :
    11 ≤ #(univ.image (fun i l => B.b l i)) := by
  have hc := card_le_mul_card_image (f := fun i l => B.b l i) univ (L 2) fun z _ =>
    recurs_le stable_two (B.fiber _ z fun i hi => congrFun (mem_filter.mp hi).2)
  rw [card_univ,Fintype.card_fin,L_two] at hc
  have := edel
  omega

assert_kernel_only Essential.one
assert_kernel_only Essential.proper
assert_kernel_only Essential.necessary
assert_kernel_only essential_cover
assert_kernel_only Base.four
assert_kernel_only Base.eleven
end Zakharov.Family
