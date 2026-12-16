import TetraStereo.Combinatorics.UniversalRecoverSparse
import Mathlib.Data.Nat.Basic

/-! # Sharp lower bound on the number of exact fixed readings -/
namespace TetraStereo.Combinatorics.Universal.Recover.Sparse
open Finset

variable {m p q d : ℕ} {L : Fin m → Fin p} {R : Fin m → Fin q}

variable {s : ℕ} {T : Fin m → Fin s}

theorem covered_pair (hp : 1 < p) (hq : 1 < q) (h : Separates 1 L R) :
    Function.Surjective L ∨ Function.Surjective R := by
  by_contra! miss
  obtain ⟨hL,hR⟩ := miss
  unfold Function.Surjective at hL hR
  push Not at hL hR
  obtain ⟨i,a⟩ := hL
  obtain ⟨j,b⟩ := hR
  have w := h.pair hp hq i j
  have f : fiber L i = ∅ := by ext; simp [mem_fiber,a]
  have g : fiber R j = ∅ := by ext; simp [mem_fiber,b]
  simp [deg,f,g] at w

theorem constant_of_agree (a : Function.Surjective L) (b : Function.Surjective R)
    (h : Separates 1 L R) (u : Fin p → Bool) (v : Fin q → Bool)
    (agree : ∀ i, u (L i) = v (R i)) (i : Fin p) :
    (∀ t, u t = u i) ∧ ∀ t, v t = u i := by
  have right (t : Fin q) : v t = u i := by
    by_contra ne
    obtain ⟨x,hx⟩ := a i
    obtain ⟨y,hy⟩ := b t
    have hx' : v (R x) = u i := (agree x).symm.trans (congrArg u hx)
    have hy' : u (L y) = v t := (agree y).trans (congrArg v hy)
    have c := h u v ⟨L y,i,by rwa [hy']⟩ ⟨t,R x,by rwa [hx']⟩
    obtain ⟨z,hz⟩ := card_pos.mp c
    exact (mem_filter.mp hz).2 (agree z)
  refine ⟨?_,right⟩
  intro t
  obtain ⟨x,rfl⟩ := a t
  exact (agree x).trans (right _)

/-- When all vertices occur, the disagreement vector and one fixed label
determine all vertex bits. Thus m edges record at least p+q−1 bits. -/
theorem both_covered (hp : 1 < p)
    (a : Function.Surjective L) (b : Function.Surjective R)
    (h : Separates 1 L R) : p+q ≤ m+1 := by
  let anchor : Fin p := ⟨0,by omega⟩
  let code : ((Fin p → Bool) × (Fin q → Bool)) → ((Fin m → Bool) × Bool) :=
    fun z => (fun i => z.1 (L i) ^^ z.2 (R i), z.1 anchor)
  have inj : Function.Injective code := by
    rintro ⟨u,v⟩ ⟨u',v'⟩ e
    have bit : u anchor = u' anchor := congrArg Prod.snd e
    have edge (i : Fin m) : (u (L i) ^^ v (R i)) = (u' (L i) ^^ v' (R i)) :=
      congrFun (congrArg Prod.fst e) i
    have shuffle : ∀ x y z w : Bool, (x ^^ y) = (z ^^ w) → (x ^^ z) = (y ^^ w) := by decide
    obtain ⟨left,right⟩ := constant_of_agree a b h
      (fun i => u i ^^ u' i) (fun j => v j ^^ v' j)
      (fun i => shuffle _ _ _ _ (edge i)) anchor
    have cancel (x y : Bool) (eq : (x ^^ y) = (u anchor ^^ u' anchor)) : x = y := by
      rw [bit] at eq
      exact (by decide : ∀ a b c : Bool, (a ^^ b) = (c ^^ c) → a = b) _ _ _ eq
    exact Prod.ext (funext fun i => cancel _ _ (left i)) (funext fun j => cancel _ _ (right j))
  have size := Fintype.card_le_of_injective code inj
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
    ← Nat.pow_add,← Nat.pow_succ] at size
  by_contra! lt
  exact size.not_gt (Nat.pow_lt_pow_right (by decide : 1 < 2) lt)

/-- No special arithmetic is required: for any three ordered candidate
sizes the two smallest already bound the length of a fixed schedule. -/
theorem exact_min (hp : 1 < p) (pq : p ≤ q) (qs : q ≤ s) (a : Separates 1 L R)
    (b : Separates 1 L T) (c : Separates 1 R T) : p+q-1 ≤ m := by
  have hq := hp.trans_le pq
  have hs := hq.trans_le qs
  rcases covered_pair hp hq a with x|y
  · rcases covered_pair hq hs c with y|z
    · have := both_covered hp x y a
      omega
    have := both_covered hp x z b
    omega
  rcases covered_pair hp hs b with x|z
  · have := both_covered hp x y a
    omega
  have := both_covered hq y z c
  omega

theorem lower_7 {L : Fin m → Fin 3} {R : Fin m → Fin 5} {T : Fin m → Fin 7}
    (a : Separates 1 L R) (b : Separates 1 L T) (c : Separates 1 R T) : 7 ≤ m :=
  exact_min (by decide) (by decide) (by decide) a b c

assert_kernel_only covered_pair
assert_kernel_only constant_of_agree
assert_kernel_only both_covered
assert_kernel_only exact_min
assert_kernel_only lower_7
end TetraStereo.Combinatorics.Universal.Recover.Sparse
