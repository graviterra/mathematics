import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith

/-! A rectangular core of a finite code and simultaneous matching.
Uniformity is an exact identity of fiber counts. The padding, products,
and permutations are actual finite maps. -/
namespace Graviterra.Alphabet
open Fintype
noncomputable section

structure Rectangle (A W : Type) where
  copies : ℕ
  place : W × Fin copies ↪ A
  read : A → W
  decode : ∀ z, read (place z) = z.1

namespace Rectangle
variable {A B W V : Type}

/-- Independent rectangles, with independent extra indices. -/
def product (r : Rectangle A W) (s : Rectangle B V) : Rectangle (A × B) (W × V) where
  copies := r.copies * s.copies
  place := ⟨fun z =>
    (r.place (z.1.1, (finProdFinEquiv.symm z.2).1),
     s.place (z.1.2, (finProdFinEquiv.symm z.2).2)), by
    rintro ⟨⟨w,v⟩,i⟩ ⟨⟨w',v'⟩,j⟩ h
    have l := r.place.injective (congrArg Prod.fst h)
    have d := s.place.injective (congrArg Prod.snd h)
    obtain ⟨l₁,l₂⟩ := Prod.mk.inj l
    obtain ⟨d₁,d₂⟩ := Prod.mk.inj d
    exact Prod.ext (Prod.ext l₁ d₁)
      (finProdFinEquiv.symm.injective (Prod.ext l₂ d₂))⟩
  read a := (r.read a.1, s.read a.2)
  decode z := by simp [r.decode,s.decode]

/-- Padding does not change the decoded observation. -/
def pad (r : Rectangle A W) (k : ℕ) : Rectangle (A × Fin k) W where
  copies := r.copies * k
  place := ⟨fun z =>
    (r.place (z.1, (finProdFinEquiv.symm z.2).1), (finProdFinEquiv.symm z.2).2), by
    rintro ⟨w,i⟩ ⟨w',j⟩ h
    have l := r.place.injective (congrArg Prod.fst h)
    obtain ⟨l₁,l₂⟩ := Prod.mk.inj l
    have d := congrArg Prod.snd h
    exact Prod.ext l₁ (finProdFinEquiv.symm.injective (Prod.ext l₂ d))⟩
  read a := r.read a.1
  decode z := by simp [r.decode]

variable [Fintype A] [Fintype B] [Fintype W] [Fintype V]

/-- Largest complete rectangle. The enumeration of the carrier and its
rows is arbitrary. Every remaining input is sent to the same word. -/
def pack (A W : Type) [Fintype A] [Fintype W] (fallback : W) : Rectangle A W :=
  let m := card A / card W
  let h : card (W × Fin m) ≤ card A := by
    rw [card_prod, card_fin]
    exact Nat.mul_div_le _ _
  let e := ((Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb h)).trans
    (Fintype.equivFin A).symm.toEmbedding
  ⟨m, e, Function.extend e Prod.fst (fun _ => fallback),
    e.injective.extend_apply Prod.fst (fun _ => fallback)⟩

def good (r : Rectangle A W) : Finset A := Finset.univ.map r.place

omit [Fintype A] in
theorem card_good (r : Rectangle A W) :
    r.good.card = card W * r.copies := by simp [good]

omit [Fintype A] in
/-- Each word has exactly the same number of good preimages. -/
theorem uniform [DecidableEq W] (r : Rectangle A W) (w : W) :
    (r.good.filter (fun a => r.read a = w)).card = r.copies := by
  let emb : Fin r.copies ↪ A :=
    ⟨fun i => r.place (w,i), fun i j h => congrArg Prod.snd (r.place.injective h)⟩
  have eq : r.good.filter (fun a => r.read a = w) = Finset.univ.map emb := by
    ext a
    constructor
    · intro h
      obtain ⟨m,g⟩ := Finset.mem_filter.mp h
      obtain ⟨⟨v,i⟩,_,rfl⟩ := Finset.mem_map.mp m
      rw [r.decode] at g
      change v = w at g
      subst v
      exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _,rfl⟩
    · intro h
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_map.mpr ⟨(w,i),Finset.mem_univ _,rfl⟩,r.decode (w,i)⟩
  simp [eq]

def loss (r : Rectangle A W) : ℕ := card A - card W * r.copies

theorem balance (r : Rectangle A W) :
    card W * r.copies + r.loss = card A := by
  have p := Finset.card_le_univ r.good
  rw [card_good] at p
  exact Nat.add_sub_of_le p

theorem loss_pack (fallback : W) :
    (pack A W fallback).loss = card A % card W := by
  exact Nat.mod_eq_sub_mul_div.symm

theorem loss_pad (r : Rectangle A W) (k : ℕ) :
    (r.pad k).loss = r.loss * k := by
  simp only [loss,pad,card_prod,card_fin,← mul_assoc,Nat.sub_mul]

theorem loss_product (r : Rectangle A W) (s : Rectangle B V) :
    (r.product s).loss ≤ card B * r.loss + card A * s.loss := by
  have h := (r.product s).balance
  rw [card_prod, card_prod] at h
  change card W * card V * (r.copies * s.copies) + (r.product s).loss = card A * card B at h
  have p := r.balance
  have q := s.balance
  have a := congrArg (fun z => card B * z) p
  have b := congrArg (fun z => card W * r.copies * z) q
  have t : card W * r.copies * s.loss ≤ card A * s.loss :=
    Nat.mul_le_mul_right _ (by omega)
  dsimp only at a b
  nlinarith only [a,b,h,t]

/-- Extend any matching between equal-sized subsets of two finite carriers. -/
theorem extend {T : Type} (size : card A = card B) (f : T ↪ A) (g : T ↪ B) :
    ∃ e : A ≃ B, ∀ z, e (f z) = g z := by
  classical
  let e := Fintype.equivOfCardEq size
  let h := f.trans e.toEmbedding
  let p := (Equiv.ofInjective h h.injective).symm.trans (Equiv.ofInjective g g.injective)
  refine ⟨e.trans p.extendSubtype, fun z => ?_⟩
  change p.extendSubtype (h z) = g z
  rw [p.extendSubtype_apply_of_mem _ (Set.mem_range_self z)]
  change (((Equiv.ofInjective g g.injective)
    ((Equiv.ofInjective h h.injective).symm (Equiv.ofInjective h h.injective z))) : B) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- A single full bijection for all readings of the same visible word.
The number of points omitted is the larger of the two exceptional
counts, improving the sum bound. -/
theorem matchWords (r : Rectangle A W) (s : Rectangle B V)
    (size : card A = card B) (labels : W ≃ V) :
    ∃ e : A ≃ B, ∃ G : Finset A,
      G.card + max r.loss s.loss = card A ∧
      ∀ a ∈ G, s.read (e a) = labels (r.read a) := by
  let m := min r.copies s.copies
  let f : W × Fin m ↪ A :=
    ((Function.Embedding.refl W).prodMap (Fin.castLEEmb (min_le_left _ _))).trans r.place
  let g : W × Fin m ↪ B :=
    (labels.toEmbedding.prodMap (Fin.castLEEmb (min_le_right _ _))).trans s.place
  obtain ⟨e,h⟩ := extend size f g
  refine ⟨e,Finset.univ.map f,?_,?_⟩
  · simp only [Finset.card_map,Finset.card_univ,card_prod,card_fin,m]
    have b := s.balance
    rw [← size, ← Fintype.card_congr labels] at b
    have a := r.balance
    rcases le_total r.copies s.copies with l | l
    · rw [min_eq_left l]
      have h₁ := Nat.mul_le_mul_left (card W) l
      omega
    · rw [min_eq_right l]
      have h₁ := Nat.mul_le_mul_left (card W) l
      omega
  · intro a ha
    obtain ⟨⟨w,i⟩,_,rfl⟩ := Finset.mem_map.mp ha
    rw [h]
    exact (s.decode (labels w,i.castLE (min_le_right _ _))).trans
      (congrArg labels (r.decode (w,i.castLE (min_le_left _ _))).symm)

#print axioms uniform
#print axioms loss_pack
#print axioms loss_product
#print axioms matchWords
end Rectangle
end
end Graviterra.Alphabet
