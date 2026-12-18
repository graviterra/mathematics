import TetraStereo.Combinatorics.ZakharovSixEscape
import TetraStereo.Combinatorics.ZakharovSixBinaryFaces

/-!
# Intrinsic covers of the weighted pyramid

Duplicating the vertical coordinate gives ordinary simplex readings. A
mixed comparison on the entire ground yields the required primary test.
-/

noncomputable section
namespace Zakharov.Six
open Finset
variable {K : Type} [Field K] [CharZero K] {n h k : ℕ}
  {X : Fin n → Fin h → ℚ} {Y : Fin n → Fin (k+1) → K}
  {p : Fin n → Fin 4 → ℕ}

/-- The factor two in the height coordinate counts the same facet twice. -/
theorem pyramid_cover (hp : GridReadings X p)
    (grid : ∀ i, p i 0 + p i 1 + p i 2 + 2 * p i 3 = 4)
    (s : Finset (Fin n)) (hs : Active X s) :
    s ⊆ face p 3 ∨ s ⊆ face p 0 ∨ s ⊆ face p 1 ∨ s ⊆ face p 2 := by
  let dup : Fin 5 → Fin 4 := ![0, 1, 2, 3, 3]
  let q (i : Fin n) (j : Fin 5) := p i (dup j)
  have hq : GridReadings X q := fun j => hp (dup j)
  have total (i : Fin n) : ∑ j, q i j = 4 := by
    simp [Fin.sum_univ_succ, q, dup]
    have := grid i
    omega
  obtain ⟨j,hj⟩ := simplex_cover (d := 4) total hq hs
  change s ⊆ face p (dup j) at hj
  generalize dup j = l at hj
  fin_cases l
  · exact .inr (.inl hj)
  · exact .inr (.inr (.inl hj))
  · exact .inr (.inr (.inr hj))
  · exact .inl hj

/-- An active ground needs no separately supplied covector or cover. -/
theorem active_pyramid_exchange {m : Pyramid.Middle} (hc : m.Caps) (hn : 45 ≤ m.mass)
    (hx : m.first ≤ 25 ∧ m.second ≤ 25 ∧ m.third ≤ 25)
    (adm : Admissible X Y) (hp : GridReadings X p)
    (grid : ∀ i, p i 0 + p i 1 + p i 2 + 2 * p i 3 = 4)
    (ha : Active X (face p 3)) (hb : SideTest X Y (face p 0) m.first)
    (hc' : SideTest X Y (face p 1) m.second) (hd : SideTest X Y (face p 2) m.third) :
    ∃ (r : Fin n → ℚ) (U : Fin n → Fin k → K), Admissible (augmented X r) U := by
  obtain ⟨w,he,hw⟩ := ha
  obtain ⟨g,hg,hdg⟩ := adm.localTest w hw
  have ng : g ≠ 0 := fun h => hdg (by rw [h]; rfl)
  apply pyramid_exchange hc hn hx adm ng (pyramid_cover hp grid) _ hb hc' hd
  rw [← he]
  intro e _ hno
  by_contra bad
  exact hno ⟨g,hg,bad⟩

/-- A parent with two rational layers may be the unique exception to a
common covector. This also allows a row with zero height part. -/
theorem exchange_binary_parent (adm : Admissible X Y)
    {f b : Module.Dual K (Fin (k+1) → K)} (hf : f ≠ 0) {S : Finset (Fin n)}
    (cover : ∀ s, Active X s → Allows X Y s f ∨ s ⊆ S)
    {r : Fin n → Fin 2} {c : K} {a : (Fin h → ℚ) →ₗ[ℚ] K}
    (read : ∀ i ∈ S, ((r i).val : K) = c + a (X i) + b (Y i))
    (rat : ∀ j, RationalFace X Y (S.filter fun i => r i = j)) :
    ∃ (t : Fin n → ℚ) (U : Fin n → Fin k → K), Admissible (augmented X t) U := by
  have ev {e} (he : OnBase X S e) :
      b (weight Y e) = ((∑ i, e i * ((r i).val : ℚ) : ℚ) : K) :=
    eval_affine (r := fun i => ((r i).val : ℚ)) (a := a) (c := c)
      (fun i hi => by simpa using read i hi) he
  by_cases ker : ∀ v, b v = 0 → f v = 0
  · apply exchange_common adm (C := Active X) (fun s h _ => ⟨s,h,Finset.Subset.refl _⟩) hf
    intro s hs
    rcases cover s hs with h | h
    · exact h
    intro e _ hn
    apply ker
    by_contra bad
    exact hn ⟨b,fun d hd => ⟨_,ev (hd.mono h)⟩,bad⟩
  push Not at ker
  obtain ⟨v,hb,hv⟩ := ker
  apply exchange_after_test adm hv
  intro w hw
  rcases cover (used w) ⟨w,rfl,hw⟩ with ok | sub
  · exact ⟨0,by simp,fun _ _ => ⟨0,by simp⟩,fun _ => ok⟩
  refine ⟨b,hb,fun e he => ⟨_,ev (he.mono sub)⟩,fun hz => ?_⟩
  rw [ev ((delta_base w X hw).mono sub), Rat.cast_eq_zero] at hz
  obtain ⟨j,hj⟩ := BinaryFaces.binary_on_parent (t := r) sub hz
  exact ((rat j).allows f).mono hj

namespace Pyramid

def Meets (p : Fin n → Fin 4 → ℕ) (j : Fin 4) : Prop :=
  ∃ i ∈ face p j, p i 3 = 0

/-- Discard the apex from a side missing the ground. -/
def selected (p : Fin n → Fin 4 → ℕ) (j : Fin 4) : Finset (Fin n) := by
  classical
  exact (face p j).filter fun i => Meets p j ∨ p i 3 = 1

/-- On a side missing the ground, the vertical reading minus one is a bit. -/
theorem side_or_apex (hp : GridReadings X p)
    (grid : ∀ i, p i 0 + p i 1 + p i 2 + 2 * p i 3 = 4)
    {s : Finset (Fin n)} (hs : Active X s) {j : Fin 4} (hj : s ⊆ face p j) :
    s ⊆ selected p j ∨ ∀ i ∈ s, p i 3 = 2 := by
  classical
  by_cases hm : Meets p j
  · exact .inl fun i hi => mem_filter.mpr ⟨hj hi,.inl hm⟩
  obtain ⟨w,rfl,hw⟩ := hs
  obtain ⟨c,L,hL⟩ := hp 3
  let t (i : Fin n) : Fin 2 := ⟨p i 3 - 1, by have := grid i; omega⟩
  have te (i) (hi : i ∈ used w) : (t i).val + 1 = p i 3 := by
    have ne : p i 3 ≠ 0 := fun e => hm ⟨i,hj hi,e⟩
    simp only [t]
    omega
  have he : ∑ i, delta w i * ((t i).val : ℚ) = 0 := by
    have hz := eval_affine (X := X) (Y := fun _ => (0 : Fin 0 → ℚ))
      (g := 0) (a := L) (c := c - 1) (r := fun i => ((t i).val : ℚ))
      (by
        intro i hi
        have hc := hL i
        rw [← te i hi, Nat.cast_add, Nat.cast_one] at hc
        simp only [Rat.cast_id, LinearMap.zero_apply, add_zero]
        linarith) (delta_base w X hw)
    simpa only [LinearMap.zero_apply, Rat.cast_id] using hz.symm
  obtain ⟨a,ha⟩ := BinaryFaces.binary_on_parent (t := t) hj he
  have val (i) (hi : i ∈ used w) : p i 3 = a.val + 1 := by
    rw [← te i hi, (mem_filter.mp (ha hi)).2]
  fin_cases a
  · exact .inl fun i hi => mem_filter.mpr ⟨hj hi,.inr (val i hi)⟩
  · exact .inr val

/-- Assign comparisons confined to the apex to any side meeting the ground. -/
theorem selected_cover (hp : GridReadings X p)
    (grid : ∀ i, p i 0 + p i 1 + p i 2 + 2 * p i 3 = 4)
    (hit : Meets p 0 ∨ Meets p 1 ∨ Meets p 2)
    (s : Finset (Fin n)) (hs : Active X s) :
    s ⊆ face p 3 ∨ s ⊆ selected p 0 ∨ s ⊆ selected p 1 ∨ s ⊆ selected p 2 := by
  classical
  have apex (e : ∀ i ∈ s, p i 3 = 2) :
      s ⊆ selected p 0 ∨ s ⊆ selected p 1 ∨ s ⊆ selected p 2 := by
    have aux (j : Fin 4) (hj : j = 0 ∨ j = 1 ∨ j = 2) (hm : Meets p j) :
        s ⊆ selected p j := by
      intro i hi
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,.inl hm⟩
      have hg := grid i
      have he := e i hi
      rcases hj with rfl | rfl | rfl <;> omega
    exact hit.imp (aux _ (.inl rfl)) (Or.imp (aux _ (.inr (.inl rfl))) (aux _ (.inr (.inr rfl))))
  rcases pyramid_cover hp grid s hs with g | a | b | c
  · exact .inl g
  · exact .inr ((side_or_apex hp grid hs a).elim Or.inl apex)
  · exact .inr ((side_or_apex hp grid hs b).elim (fun h => .inr (.inl h)) apex)
  · exact .inr ((side_or_apex hp grid hs c).elim (fun h => .inr (.inr h)) apex)

/-- The three private ground sites are permutations of (2,1,1,0). -/
theorem ground_hits (grid : ∀ i, p i 0 + p i 1 + p i 2 + 2 * p i 3 = 4)
    (pop : 28 ≤ (face p 3).card)
    (cap : ∀ a, (univ.filter fun i => p i = a).card ≤ 9) :
    Meets p 0 ∨ Meets p 1 ∨ Meets p 2 := by
  let A (a : Fin 4 → ℕ) := univ.filter fun i => p i = a
  let a : Fin 4 → ℕ := ![2,1,1,0]
  let b : Fin 4 → ℕ := ![1,2,1,0]
  let c : Fin 4 → ℕ := ![1,1,2,0]
  by_contra! hn
  have cover : face p 3 ⊆ A a ∪ A b ∪ A c := by
    intro i hi
    have e : p i 3 = 0 := (mem_filter.mp hi).2
    have h₀ : p i 0 ≠ 0 := fun h => hn.1 ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,e⟩
    have h₁ : p i 1 ≠ 0 := fun h => hn.2.1 ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,e⟩
    have h₂ : p i 2 ≠ 0 := fun h => hn.2.2 ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,e⟩
    have hg := grid i
    simp only [A, mem_union, mem_filter, mem_univ, true_and]
    by_cases x : p i 0 = 2
    · left; left; funext j; fin_cases j <;> simp [a] <;> omega
    by_cases y : p i 1 = 2
    · left; right; funext j; fin_cases j <;> simp [b] <;> omega
    right; funext j; fin_cases j <;> simp [c] <;> omega
  have h := (card_le_card cover).trans (card_union_le _ _)
  have hab := card_union_le (A a) (A b)
  have ha : (A a).card ≤ 9 := cap a
  have hb : (A b).card ≤ 9 := cap b
  have hc : (A c).card ≤ 9 := cap c
  omega

/-- At a peak an active ground and the local side tests bound the middle,
including when an entire side has no ground labels. -/
theorem middle_bound (peak : Peak K n h k) {m : Middle}
    (hc : m.Caps) (hx : m.first ≤ 25 ∧ m.second ≤ 25 ∧ m.third ≤ 25)
    (adm : Admissible X Y) (hp : GridReadings X p)
    (grid : ∀ i, p i 0 + p i 1 + p i 2 + 2 * p i 3 = 4)
    (pop : 28 ≤ (face p 3).card)
    (cap : ∀ a, (univ.filter fun i => p i = a).card ≤ 9)
    (ha : Active X (face p 3)) (hb : SideTest X Y (selected p 0) m.first)
    (hc' : SideTest X Y (selected p 1) m.second) (hd : SideTest X Y (selected p 2) m.third) :
    m.mass ≤ 44 := by
  by_contra! hn
  obtain ⟨w,he,hw⟩ := ha
  obtain ⟨g,hg,hdg⟩ := adm.localTest w hw
  have ng : g ≠ 0 := fun h => hdg (by rw [h]; rfl)
  have ok : Allows X Y (face p 3) g := by
    rw [← he]
    intro e _ hno
    by_contra bad
    exact hno ⟨g,hg,bad⟩
  obtain ⟨r,U,hU⟩ := pyramid_exchange hc hn hx adm ng
    (selected_cover hp grid (ground_hits grid pop cap)) ok hb hc' hd
  exact peak.higher ⟨augmented X r,U,hU⟩

def loadAt (p : Fin n → Fin 4 → ℕ) (a b c : ℕ) :=
  (univ.filter fun i => p i = ![a,b,c,1]).card

def actualMiddle (p : Fin n → Fin 4 → ℕ) : Middle :=
  ⟨loadAt p 2 0 0, loadAt p 0 2 0, loadAt p 0 0 2,
   loadAt p 0 1 1, loadAt p 1 0 1, loadAt p 1 1 0⟩

theorem mass_eq (grid : ∀ i, p i 0 + p i 1 + p i 2 + 2 * p i 3 = 4) :
    (actualMiddle p).mass = (univ.filter fun i => p i 3 = 1).card := by
  have eq (v : Fin 4 → ℕ) (a b c : ℕ) :
      v = ![a,b,c,1] ↔ v 0 = a ∧ v 1 = b ∧ v 2 = c ∧ v 3 = 1 := by
    constructor
    · rintro rfl; simp
    · rintro ⟨h₀,h₁,h₂,h₃⟩
      funext j
      fin_cases j <;> simp [h₀,h₁,h₂,h₃]
  simp only [Middle.mass, actualMiddle, loadAt, card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [eq]
  have h := grid i
  split_ifs <;> omega

theorem middle_card_le (peak : Peak K n h k)
    (hc : (actualMiddle p).Caps)
    (hx : (actualMiddle p).first ≤ 25 ∧ (actualMiddle p).second ≤ 25 ∧
      (actualMiddle p).third ≤ 25)
    (adm : Admissible X Y) (hp : GridReadings X p)
    (grid : ∀ i, p i 0 + p i 1 + p i 2 + 2 * p i 3 = 4)
    (pop : 28 ≤ (face p 3).card)
    (cap : ∀ a, (univ.filter fun i => p i = a).card ≤ 9)
    (ha : Active X (face p 3)) (hb : SideTest X Y (selected p 0) (actualMiddle p).first)
    (hc' : SideTest X Y (selected p 1) (actualMiddle p).second)
    (hd : SideTest X Y (selected p 2) (actualMiddle p).third) :
    (univ.filter fun i => p i 3 = 1).card ≤ 44 := by
  rw [← mass_eq grid]
  exact middle_bound peak hc hx adm hp grid pop cap ha hb hc' hd

/-- Local line data before ruling out the 2,7,9 profile. -/
def SplitLine (x q z : ℕ) : Prop :=
  ∃ a b c u v : ℕ, a + b + c = z ∧ u + v = q ∧ u ≤ 4 ∧ v ≤ 4 ∧
    (z = 9 → (a = 1 ∧ b = 4 ∧ c = 4) ∨ (a = 3 ∧ b = 3 ∧ c = 3) ∨
      (a = 4 ∧ b = 4 ∧ c = 1)) ∧ x + u + a ≤ 8 ∧ x + v + c ≤ 8

/-- Final ordered census under the local two-short-side and line hypotheses.
The third row is the only possibility at 100. -/
theorem last_tables {m : Middle} {N A h X Y : ℕ} (hc : m.Caps)
    (hn : 100 ≤ N) (hN : N = A + m.mass + h) (hy : 2*Y < N) (hx : 2*X ≤ Y)
    (ha : A ≤ Y) (hh : h ≤ 9) (hb : m.mass ≤ 42) (hedge : m.first ≤ X)
    (h₂ : m.second ≤ 18 ∧ m.q ≤ 8) (h₃ : m.third ≤ 18 ∧ m.r ≤ 8)
    (ho : m.y ≤ m.z)
    (line : m.x = 2 → m.q = 7 → m.z = 9 → SplitLine m.x m.q m.z) :
    (N = 100 ∨ N = 101) ∧ A + 51 = N ∧ h = 9 ∧ m.mass = 42 ∧
      ((N = 101 ∧ m = ⟨1,8,9,8,8,8⟩) ∨ (N = 101 ∧ m = ⟨1,9,9,7,8,8⟩) ∨
        m = ⟨2,8,8,8,8,8⟩) := by
  obtain ⟨hm,hh',ht⟩ := Middle.top_masses hn hN hy hx ha hh hb
  refine ⟨by omega,by omega,hh',hm,?_⟩
  rcases Middle.two_short hc hm (by omega) h₂ h₃ ho with e | e | e | e
  · left
    rw [e] at hedge
    change 25 ≤ X at hedge
    exact ⟨by omega,e⟩
  · right; left
    rw [e] at hedge
    change 25 ≤ X at hedge
    exact ⟨by omega,e⟩
  · exact .inr (.inr e)
  · rw [e] at line
    obtain ⟨a,b,c,u,v,_,hs,hu,hv,hz,h₁,h₂'⟩ := line rfl rfl rfl
    exact (Middle.no_279 (hz rfl) ⟨hs,hu,hv⟩ h₁ h₂').elim

end Pyramid
end Zakharov.Six
