import TetraStereo.ZakharovSpokes

/-! Verifying the maxima and edge preparation by packed score layers. -/
namespace Zakharov.Face
open Spokes

def pos (x y s : ℕ) := 625*s + 25*x + y

def place (e : Edge) := if e.src < 25 ∧ e.dst < 25 then
    2 ^ pos e.src e.dst e.weight else 0

def bits : List Edge → ℕ
  | [] => 0
  | e :: es => place e ||| bits es

theorem witness {es : List Edge} {x y s : ℕ} (hx : x<25) (hy : y<25)
    (h : (bits es).testBit (pos x y s) = true) : ⟨x,y,s⟩ ∈ es := by
  induction es with
  | nil => simp [bits] at h
  | cons e es ih =>
    simp only [bits, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h|h
    · unfold place at h
      split at h
      · rw [Nat.testBit_two_pow, decide_eq_true_eq] at h
        unfold pos at h
        have e1 : e.src = x := by omega
        have e2 : e.dst = y := by omega
        have e3 : e.weight = s := by omega
        exact List.mem_cons.mpr (Or.inl (by rw [← e1,← e2,← e3]))
      · simp at h
    · exact List.mem_cons.mpr (Or.inr (ih h))

def fill (b : ℕ) : ℕ → ℕ
  | 0 => b
  | n+1 => let a := fill b n; a ||| (a >>> (625 * 2^n))

theorem down {b n x y s : ℕ} (h : (fill b n).testBit (pos x y s) = true) :
    ∃ t ≥ s, b.testBit (pos x y t) = true := by
  induction n generalizing s with
  | zero => exact ⟨_,le_rfl,h⟩
  | succ n ih =>
    simp only [fill,Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true] at h
    rcases h with h|h
    · exact ih h
    · rw [show 625 * 2^n + pos x y s = pos x y (2^n+s) by
        simp only [pos,Nat.mul_add]; omega] at h
      obtain ⟨t,h1,h2⟩ := ih h
      exact ⟨t,le_trans (Nat.le_add_left _ _) h1,h2⟩

def level (b : ℕ) : ℕ → ℕ
  | 0 => b
  | k+1 => if b < 2^(625*(k+1)) then min k (level b k) else b

def top (b : ℕ) := level b 25

theorem above {b x y s : ℕ} (h : b.testBit (pos x y s) = true) : s ≤ top b := by
  have ht : 2^pos x y s ≤ b := by
    by_contra! hlt
    rw [Nat.testBit_lt_two_pow hlt] at h
    contradiction
  have hs : s ≤ b := by
    have h' := (Nat.lt_two_pow_self (n := pos x y s))
    unfold pos at *
    omega
  have get (k : ℕ) : s ≤ level b k := by
    induction k with
    | zero => exact hs
    | succ k ih =>
      rw [level]
      split
      case isTrue h =>
        have := Nat.pow_lt_pow_iff_right (show 1 < 2 by decide) |>.mp (lt_of_le_of_lt ht h)
        apply le_min _ ih
        unfold pos at this
        omega
      exact hs
  exact get _

def preserved (G : List Edge) (b K : ℕ) : Bool :=
  let allow := fill (bits G) 5 ||| (2^(625*K)-1)
  b &&& allow == b

theorem yields {G : List Edge} {b K x y s : ℕ}
    (ok : preserved G b K = true) (hx : x<25) (hy : y<25)
    (wt : b.testBit (pos x y s) = true) (hk : K ≤ s) :
    ∃ t ≥ s, (⟨x,y,t⟩ : Edge) ∈ G := by
  have eq := congrArg (fun k : Nat => k.testBit (pos x y s)) (eq_of_beq ok)
  simp only [Nat.testBit_and, Nat.testBit_or, wt, Bool.true_and, Bool.or_eq_true,
    Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at eq
  rcases eq with hp|hp
  · obtain ⟨t,h1,h2⟩ := down hp
    exact ⟨t,h1,witness hx hy h2⟩
  · unfold pos at hp
    omega

def covers (G : Graph) (cut ab bc ca : ℕ) : Bool :=
  preserved G.ab ab (cut-top bc-top ca) &&
  preserved G.bc bc (cut-top ca-top ab) &&
  preserved G.ca ca (cut-top ab-top bc)

theorem covered {G : Graph} {cut ab bc ca i j k a b c : ℕ}
    (ok : covers G cut ab bc ca = true)
    (hi : i<25) (hj : j<25) (hk : k<25)
    (ha : ab.testBit (pos i j a) = true)
    (hb : bc.testBit (pos j k b) = true)
    (hc : ca.testBit (pos k i c) = true)
    (tot : cut ≤ a+b+c) : G.Hit cut := by
  simp only [covers,Bool.and_eq_true] at ok
  have A := above ha
  have B := above hb
  have C := above hc
  obtain ⟨_,_,he⟩ := yields ok.1.1 hi hj ha (by omega)
  obtain ⟨_,_,hf⟩ := yields ok.1.2 hj hk hb (by omega)
  obtain ⟨_,_,hg⟩ := yields ok.2 hk hi hc (by omega)
  exact ⟨_,he,_,hf,_,hg,rfl,rfl,rfl,by dsimp; omega⟩

assert_kernel_only covered
end Zakharov.Face
