import TetraStereo.Combinatorics.AlphabetPlacementPaths
import TetraStereo.Combinatorics.AlphabetFlag

/-!
# Variation at every threshold, including the two padding clocks

Decode the active hidden index and the padding independently. The visible
word is needed only while the active detail is retained. The estimate uses
one common matching for all levels of the whole path.
-/
namespace Graviterra.AlphabetPlacement
open Alphabet Real Fintype
noncomputable section
namespace Format
variable {A X Y : Type} [Fintype A] [Nonempty A] (C : Format) {n w : ℕ}

private theorem wordInjective {f : C.space → X} (hf : Function.Injective f) :
    Function.Injective (observeWord f n) := by
  intro x y he
  funext i j
  exact congrFun (hf (congrFun he j)) i

theorem hidden (a : A ≃ C.storage n w) {v : ℝ → C.space → X} {first : ℝ}
    (h : LossPath v first) (t : ℝ) (other : A → Y) (predict : Y → Fin n → X)
    (S : Finset A) (agree : ∀ x ∈ S, predict (other x) = observeCode C.pos (v t) n (a x).1)
    (core : ∀ x ∈ S, (a x).1 ∈ (block C.pos n).good) :
    conditional (fun x => C.coded n w v first t (a x)) other ≤
      log (C.code n w).copies + delta S * (1 + log (card A)) := by
  let r := block C.pos n
  haveI : Nonempty (Fin r.copies) := ⟨⟨0,blockPos C.pos n⟩⟩
  haveI : Nonempty (Fin (2 ^ (w - C.need n))) := ⟨⟨0,by positivity⟩⟩
  haveI : Nonempty (Words C.radix n) := ⟨fun i _ => ⟨0,C.pos i⟩⟩
  let J := Fin r.copies × Fin (2 ^ (w - C.need n))
  have cnt : (C.code n w).copies = card J := by simp [J,code,Rectangle.pad,r]
  rw [cnt]
  let recover := Function.invFun (observeWord (v t) n)
  let decoder (y : Y) (j : J) :=
    detail first t (predict y) (r.place (recover (predict y),j.1),j.2)
  apply decodeBound _ _ _ decoder
  intro x hx
  obtain ⟨⟨u,k⟩,_,hk⟩ := Finset.mem_map.mp (core x hx)
  refine ⟨(k,(a x).2),?_⟩
  unfold decoder coded
  rw [detail_eq,agree x hx]
  refine ⟨rfl,?_,fun _ => rfl⟩
  intro ht
  have inj := C.wordInjective (n := n) (h.injective (ht.trans (min_le_left _ _)))
  change (a x).1 = r.place (recover (observeWord (v t) n (r.read (a x).1)),k)
  have left := Function.leftInverse_invFun inj
  change r.place (u,k) = (a x).1 at hk
  rw [show recover (observeWord (v t) n (r.read (a x).1)) = r.read (a x).1 from left _,
    ← hk,r.decode]

def sizeCost (K : ℕ) : ℝ :=
  1 + (∑ i, (logb 2 (C.radix i) + 3)) * log 2 + 3 * K * log 2

theorem paddedSize (hn : 1 ≤ n) {K : ℕ}
    (pad : ((w - C.need n : ℕ) : ℝ) ≤ K * (√(n:ℝ) + 2)) :
    1 + log (card (C.storage n w)) ≤ C.sizeCost K * n := by
  have h := blockSize C.pos hn
  have nn : (1:ℝ) ≤ n := by exact_mod_cast hn
  have sq : √(n:ℝ) ≤ n := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  have p : ((w - C.need n : ℕ) : ℝ) ≤ 3 * K * n := by
    nlinarith only [pad,mul_le_mul_of_nonneg_left
      (show √(n:ℝ)+2 ≤ 3*n by linarith only [nn,sq]) (Nat.cast_nonneg (α := ℝ) K)]
  have pos : 0 < card (Inputs C.radix n) := by rw [sizeBits]; positivity
  unfold storage sizeCost
  rw [card_prod,card_fin,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    log_mul (by positivity) (by positivity),Real.log_pow]
  nlinarith only [h,mul_le_mul_of_nonneg_right p (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

theorem paddedIndex (hn : 1 ≤ n) {K : ℕ} (ar : C.arity ≤ K)
    (pad : ((w - C.need n : ℕ) : ℝ) ≤ K * (√(n:ℝ) + 2)) :
    log (C.code n w).copies ≤ 6 * K * log 2 * √(n:ℝ) := by
  have p := blockCopies C.pos n
  rw [card_fin] at p
  have nn : (1:ℝ) ≤ √(n:ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    simpa using (show (1:ℝ) ≤ n by exact_mod_cast hn)
  have le : (C.arity:ℝ) * (√(n:ℝ) + 2) + ((w - C.need n : ℕ) : ℝ) ≤ 6*K*√(n:ℝ) := by
    have a : (C.arity:ℝ) ≤ K := by exact_mod_cast ar
    nlinarith only [pad,mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ √(n:ℝ)+2),
      mul_le_mul_of_nonneg_left nn (Nat.cast_nonneg (α := ℝ) K)]
  unfold code
  rw [padCopies _ (blockPos C.pos n)]
  nlinarith only [p,mul_le_mul_of_nonneg_right le (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

variable (B : Format)

def variationCost (K p : ℕ) : ℝ :=
  (12 * K * log 2 + 2 * (↑(p+(C.arity+B.arity)) : ℝ) * C.sizeCost K) / log 2

theorem compare (hn : 1 ≤ n) (a : A ≃ C.storage n w) (b : A ≃ B.storage n w)
    (e : C.space ≃ B.space) {v : ℝ → B.space → X} {first : ℝ}
    (h : LossPath v first) (t : ℝ) (G : Finset A)
    (words : ∀ x ∈ G, (B.code n w).read (b x) =
      C.powers B n e ((C.code n w).read (a x)))
    {K p : ℕ} (loss : (card A - G.card) * 2 ^ slack n ≤ p * card A)
    (ar : C.arity ≤ K) (br : B.arity ≤ K)
    (pad : ((w - C.need n : ℕ) : ℝ) ≤ K * (√(n:ℝ) + 2))
    (pad' : ((w - B.need n : ℕ) : ℝ) ≤ K * (√(n:ℝ) + 2)) :
    variation (fun x => C.coded n w (fun u => v u ∘ e) first t (a x))
      (fun x => B.coded n w v first t (b x)) ≤ C.variationCost B K p * √(n:ℝ) := by
  classical
  have agree (x : A) (hx : x ∈ G) :
      observeCode B.pos (v t) n (b x).1 = observeCode C.pos (v t ∘ e) n (a x).1 := by
    change observeWord (v t) n ((B.code n w).read (b x)) =
      observeWord (v t ∘ e) n ((C.code n w).read (a x))
    rw [words x hx]
    rfl
  obtain ⟨P,hp,ep⟩ := pullCore (block C.pos n) a (blockLoss C.pos n)
  obtain ⟨Q,hq,eq⟩ := pullCore (block B.pos n) b (blockLoss B.pos n)
  rw [card_fin] at hp hq
  let S := G ∩ (P ∩ Q)
  have sb : 1 + log (card A) ≤ C.sizeCost K * n := by
    rw [card_congr a]
    exact C.paddedSize hn pad
  have z := exceptionCost S (intersectLoss G _ loss (intersectLoss P Q hp hq)) sb
  have left := C.hidden a (h.pull e) t (fun x => B.coded n w v first t (b x)) Prod.fst S
    (fun x hx => agree x (Finset.mem_inter.mp hx).1)
    (fun x hx => ep x (Finset.mem_inter.mp (Finset.mem_inter.mp hx).2).1)
  have right := B.hidden b h t (fun x => C.coded n w (fun u => v u ∘ e) first t (a x))
    Prod.fst S (fun x hx => (agree x (Finset.mem_inter.mp hx).1).symm)
    (fun x hx => eq x (Finset.mem_inter.mp (Finset.mem_inter.mp hx).2).2)
  unfold variation variationCost
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  nlinarith only [left,right,z,C.paddedIndex hn ar pad,B.paddedIndex hn br pad']

end Format
#print axioms Format.hidden
#print axioms Format.paddedSize
#print axioms Format.paddedIndex
#print axioms Format.compare
end
end Graviterra.AlphabetPlacement
