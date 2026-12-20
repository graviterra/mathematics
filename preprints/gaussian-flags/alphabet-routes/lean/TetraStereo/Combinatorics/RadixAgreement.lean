import TetraStereo.Combinatorics.RadixRoutes

/-! # One large invariant set for all diagrams on a finite list of presentations -/
namespace Graviterra.Radix
open Filter Topology Fintype Equiv
open scoped Classical
noncomputable section
variable {X : ℕ → Type} [∀ k, Fintype (X k)] [∀ k, Nonempty (X k)]

def Full (s : ∀ k, Finset (X k)) :=
  Tendsto (fun k => ((s k).card : ℝ) / card (X k)) atTop (𝓝 1)

theorem Full.inter {s t : ∀ k, Finset (X k)} (hs : Full s) (ht : Full t) :
    Full (fun k => s k ∩ t k) := by
  unfold Full at *
  have r := tendsto_const_nhds (x := (1 : ℝ)) (f := (atTop : Filter ℕ))
  have l := (hs.add ht).sub r
  rw [add_sub_cancel_right] at l
  refine l.squeeze r (fun k => ?_) fun k => ?_
  · have h : (0 : ℝ) < card (X k) := by exact_mod_cast Fintype.card_pos
    dsimp only
    rw [← add_div,sub_le_iff_le_add,← div_self h.ne',← add_div,div_le_div_iff_of_pos_right h]
    exact_mod_cast (show (s k).card + (t k).card ≤ (s k ∩ t k).card + card (X k) by
      have e := Finset.card_union_add_card_inter (s k) (t k)
      have a := Finset.card_le_univ (s k ∪ t k)
      omega)
  · have h : (0 : ℝ) < card (X k) := by exact_mod_cast Fintype.card_pos
    dsimp only
    rw [div_le_iff₀ h,one_mul]
    exact_mod_cast (Finset.card_le_univ _)

def meetAll {ι : Type} (s : Finset ι) (b : ι → ∀ k, Finset (X k)) (k : ℕ) :=
  Finset.univ.filter fun x => ∀ i ∈ s, x ∈ b i k

omit [∀ k, Nonempty (X k)] in
theorem mem_meetAll {ι : Type} {s : Finset ι} {b : ι → ∀ k, Finset (X k)}
    {k : ℕ} {x : X k} : x ∈ meetAll s b k ↔ ∀ i ∈ s, x ∈ b i k := by
  simp [meetAll]

theorem Full.all {ι : Type} (s : Finset ι) (b : ι → ∀ k, Finset (X k))
    (h : ∀ i, Full (b i)) :
    Full (meetAll s b) := by
  unfold meetAll
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty,false_implies,implies_true,Finset.filter_true]
    unfold Full
    apply (tendsto_const_nhds (x := (1 : ℝ))).congr'
    refine Eventually.of_forall fun k => ?_
    have p : (0 : ℝ) < card (X k) := by exact_mod_cast Fintype.card_pos
    simp [p.ne']
  | @insert i s hi ih =>
    convert (h i).inter ih using 1
    funext k
    ext x
    simp

namespace View
variable {c : Clock} {A ι : Type} [Fintype A] [Fintype ι] (v : ι → View c A)

def available (i : ι × Perm A) (k : ℕ) := ((v i.1).pull i.2).good k

omit [Fintype ι] in
theorem avail (i : ι × Perm A) (k : ℕ) (x : c.Words A k) :
    x ∈ available v i k ↔ i.2 ∘ x ∈ (v i.1).good k :=
  Finset.mem_map_equiv

def family : Option (ι × Perm A) → ∀ k, Finset (c.Words A k)
  | none => c.saved A
  | some i => available v i

def common := meetAll Finset.univ (family v)

theorem saved {k : ℕ} {w : c.Words A k} (h : w ∈ common v k) : w ∈ c.saved A k :=
  mem_meetAll.mp h none (Finset.mem_univ _)

theorem mem {k : ℕ} {w : c.Words A k} (h : w ∈ common v k) (i : ι) (g : Perm A) :
    g ∘ w ∈ (v i).good k :=
  (avail v (i,g) k w).mp (mem_meetAll.mp h (some (i,g)) (Finset.mem_univ _))

theorem stable {k : ℕ} {w : c.Words A k} (h : w ∈ common v k) (g : Perm A) :
    g ∘ w ∈ common v k := by
  refine mem_meetAll.mpr ?_
  rintro (_ | i) _
  · exact (c.code A k).stable g _ (saved v h)
  · exact (avail v i k _).mpr (mem v h i.1 (i.2 * g))

theorem commute {k : ℕ} {w : c.Words A k} (h : w ∈ common v k)
    (i j : ι) (g : Perm A) :
    (v i).route (v j) k g ((v i).encode k w) = (v j).encode k (g ∘ w) :=
  (v i).correct (v j) k g w (mem v h i 1) (saved v h) (mem v h j g)

variable [Nonempty A]

omit [Fintype ι] [Nonempty A] in
theorem available_full (i : ι × Perm A) : Full (available v i) :=
  ((v i.1).pull i.2).density

theorem common_full : Full (common v) := by
  apply Full.all
  rintro (_ | i)
  · exact c.word_density A
  · exact available_full v i

theorem fraction (i : ι) :
    Tendsto (fun k => ((common v k).card : ℝ) / card ((v i).bits k)) atTop (𝓝 1) := by
  have t := (show Tendsto _ _ _ from common_full v).div (c.ratio_types A) one_ne_zero
  rw [div_one] at t
  apply t.congr'
  refine Eventually.of_forall fun k => ?_
  have hw : (card (c.Words A k) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := c.Words A k)).ne'
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ hw,(v i).size,c.bits_card]

end View
#print axioms Full.inter
#print axioms Full.all
#print axioms View.stable
#print axioms View.commute
#print axioms View.common_full
#print axioms View.fraction
end
end Graviterra.Radix
