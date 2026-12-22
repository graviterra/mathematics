import TetraStereo.Gaussian.Indicator
import TetraStereo.Gaussian.Infinite
import TetraStereo.Gaussian.CoinCut
import TetraStereo.Gaussian.Compare

/-! Scalar weighted indicator part of Definitions 4.1 and 5.2.
The path universe and Gaussian coordinate conventions are specialized here. -/
noncomputable section
open MeasureTheory Set Filter Topology Real
namespace Gaussian.Indicator
open Blocks Tail Asymptotic Fragment

variable {L : Type*} [Lattice L] [OrderBot L]

structure World (L : Type*) [Lattice L] [OrderBot L] where
  d : L → ℝ
  mono : Monotone d
  zero : d ⊥ = 0
  mass : ∀ X, d X ≤ 1
  modular : ∀ X Y, d (X ⊔ Y) + d (X ⊓ Y) = d X + d Y
  G : Normals
  main : ∀ k, Chain L d G k
  privateBit : ℕ → Chain L d G 0
  o1 : ∀ k (e : Equiv.Perm (Ω k)), ∃ g : L ≃o L, (∀ U, d (g U) = d U) ∧
    ∀ p s a, g ((main k).cut p s a) = (main k).cut (Setoid.comap e p) s a

namespace World
variable (W : World L)

theorem move (k : ℕ) (e : Equiv.Perm (Ω k)) :
    ∃ g : L ≃o L, (∀ U, W.d (g U) = W.d U) ∧
      (∀ a, g ((W.main k).full a) = (W.main k).full a) ∧
      ∀ f a, g ((W.main k).axis f a) = (W.main k).axis (f ∘ e) a := by
  obtain ⟨g,hg,he⟩ := W.o1 k e
  have hh : Setoid.comap e (⊥ : Part k) = ⊥ := by
    ext x y
    change e x = e y ↔ x = y
    exact e.injective.eq_iff
  refine ⟨g,hg,?_,?_⟩
  · intro a; unfold Chain.full; rw [he,hh]
  · intro f a; exact he _ _ _

def U (i : Fin 3) := (W.main 0).axis (coin i)

theorem coin_frames (i : Fin 3) :
    Nested W.G.half W.d (W.U i) (W.main 0).full ∧
    Average W.G.std W.d (W.U i) (W.main 0).full := by
  obtain ⟨j,hj⟩ := exists_ne i
  obtain ⟨σ, hd, hh, ha⟩ := W.move 0 (Equiv.ofBijective _ (coin_pair hj.symm))
  have h (a : ℝ) : σ ((W.main 0).axis Prod.fst a) = W.U i a := ha _ _
  obtain ⟨n,g⟩ := (W.main 0).coordinates
  constructor
  · constructor
    · intro a; rw [← h,hd,n.unit]
    · exact n.full
    · intro a; rw [← h,hd,n.fst]
    · intro a b; rw [← h, ← hh b, ← InfHomClass.map_inf,hd,n.joint]
  · constructor
    · exact g.full
    · intro a b; rw [← h, ← hh b, ← InfHomClass.map_inf,hd,g.joint]

theorem strict :
    2 * (∫ a, Triangle.centered (fun x => W.d (W.U 0 x ⊔ W.U 1 x ⊔ W.U 2 x)) a)
      < 3 * (∫ a, Triangle.centered Compare.pair a) := by
  have anti (i : Fin 3) : Antitone (W.U i) :=
    (W.main 0).anti _ _ (Chain.pos 0)
  exact Compare.strict W.mono W.modular W.mass W.G.right
    (W.coin_frames 0).1 (W.coin_frames 1).1 (W.coin_frames 2).1
    (W.coin_frames 0).2 (W.coin_frames 1).2 (W.coin_frames 2).2
    (anti 0) (anti 1) (anti 2)

#print axioms move
#print axioms coin_frames
#print axioms strict

inductive Gen : Finset ℕ → L → Prop where
  | main (k n a) : Gen {3*k,3*k+1} ((W.main k).axis (report k n) a)
  | fst (k s a) : 0 < s → Gen {3*k} ((W.main k).cut (Setoid.ker Prod.fst) s a)
  | snd (k s a) : 0 < s → Gen {3*k+1} ((W.main k).cut (Setoid.ker Prod.snd) s a)
  | bit (k s a) : 0 < s → Gen {3*k+2} ((W.privateBit k).cut (Setoid.ker Prod.fst) s a)

inductive Con : Finset ℕ → L → Prop where
  | nil : Con ∅ ⊥
  | gen {s X} : W.Gen s X → Con s X
  | enlarge {s t X} : s ⊆ t → Con s X → Con t X
  | join {s X Y} : Con s X → Con s Y → Con s (X ⊔ Y)

def A2 : Prop := ∀ {s t X Y}, Disjoint s t → W.Con s X → W.Con t Y →
    W.d (X ⊓ Y) = W.d X * W.d Y

def Fresh : Prop := ∀ {s t X Y}, Disjoint s t → W.Gen s X → W.Con t Y →
    W.d (X ⊓ Y) = W.d X * W.d Y

theorem fresh_of_a2 (h : W.A2) : W.Fresh :=
  fun dis x y => h dis (Con.gen x) y

def fragment (h : W.Fresh) : Fragment L where
  d := W.d
  mono := W.mono
  zero := W.zero
  mass := W.mass
  modular := W.modular
  axis k := (W.main k).axis
  full k := (W.main k).full
  bit k := (W.privateBit k).axis Prod.fst
  bell := W.G.half
  o1 := W.move
  o2 k := (W.main k).coordinates.1
  bitLaw k := (W.privateBit k).coordinates.1.unit
  con := W.Con
  gen := W.Gen
  incl := Con.gen
  enlarge := Con.enlarge
  join := Con.join
  nil := Con.nil
  fst k a := Gen.fst k _ a (Chain.pos k)
  snd k a := Gen.snd k _ a (Chain.pos k)
  blockCut k n a := Gen.main k n a
  bitCut k a := Gen.bit k _ a (Chain.pos 0)
  fresh := h

theorem median (h : W.Fresh) :
    let X := W.U 0 0
    let Y := W.U 1 0
    let Z := W.U 2 0
    W.d (X ⊔ Y ⊔ Z) ≤ 5/6 ∧ 1/6 ≤ W.d (X ⊓ Y ⊓ Z) ∧
    1/12 ≤ W.d (Z ⊓ (X ⊔ Y)) - W.d ((Z ⊓ X) ⊔ (Z ⊓ Y)) :=
  (W.fragment h).coin_obstruction

def profile (i j : ℕ) (a b : ℝ) := if i = j then upper (max a b) else upper a * upper b

theorem same {F : ℝ → L} (anti : Antitone F) (unit : ∀ a, W.d (F a) = upper a)
    (a b : ℝ) : W.d (F a ⊓ F b) = upper (max a b) := by
  rcases le_total a b with h|h
  · rw [max_eq_right h,inf_eq_right.mpr (anti h),unit]
  · rw [max_eq_left h,inf_eq_left.mpr (anti h),unit]

theorem infinite_lists (h : W.Fresh) :
    ∃ F G : ℕ → ℝ → L,
      (∀ i, Antitone (F i) ∧ Antitone (G i)) ∧
      (∀ i a, W.d (F i a) = upper a ∧ W.d (G i a) = upper a) ∧
      (∀ i j a b, W.d (F i a ⊓ F j b) = profile i j a b ∧
        W.d (G i a ⊓ G j b) = profile i j a b ∧ W.d (F i a ⊓ G j b) = upper a * upper b) ∧
      ∀ α : ℝ, 1 < α → α < √2 →
        Tendsto (fun n => W.d (span F n (level α n))) atTop (𝓝 0) ∧
        Tendsto (fun n => W.d (span G n (level α n))) atTop (𝓝 1) := by
  let D := W.fragment h
  have af (i : ℕ) : Antitone (D.A i) := (W.main (block i)).anti _ _ (Chain.pos _)
  have ag (i : ℕ) : Antitone (D.bit i) := (W.privateBit i).anti _ _ (Chain.pos 0)
  refine ⟨D.A,D.bit,fun i => ⟨af i, ag i⟩,fun i a => ⟨(D.law i).unit a,D.bitLaw i a⟩,
    ?_,fun _ => D.limits⟩
  intro i j a b
  refine ⟨?_,?_,D.cross _ _ _ _⟩
  · by_cases eq : i = j
    · subst j; rw [profile,if_pos rfl]; exact W.same (af i) (D.law i).unit a b
    · rw [profile, if_neg eq]; exact D.pair_A eq a b
  · by_cases eq : i = j
    · subst j; rw [profile,if_pos rfl]; exact W.same (ag i) (D.bitLaw i) a b
    · rw [profile, if_neg eq]; exact D.pair_bit eq a b

#print axioms fresh_of_a2
#print axioms median
#print axioms infinite_lists
end World
end Gaussian.Indicator
