import TetraStereo.Combinatorics.GeoTenMasks
import TetraStereo.ZakharovLower

/-!
# Direct affine witnesses for forbidden masks

An integer packs four site indices (five bits each), four positive
multiplicities minus one (six bits each), then one choice of signed
target. The selected indices may repeat. The average is either equal to
the first site, or to the first plus the second minus the fourth.
The mask need only contain the four selected indices.
-/
namespace Zakharov.Ten
open Finset
abbrev Point := Fin 3 → ℤ
variable {n : ℕ}

theorem weighted {X : Configuration (Fin n) 3} (h : UnitConfig X)
    (p : Fin 4 → Fin n) (mixed : p 0 ≠ p 1)
    (m : Fin 4 → ℕ) (hm : ∀ i, 0 < m i) (c : Fin 4 → ℤ)
    (hc : ∑ i, c i = 1)
    (eq : ∀ j, ∑ i, (m i : ℤ) * X (p i) j =
      ((∑ i, m i : ℕ) : ℤ) * ∑ i, c i * X (p i) j) : False := by
  let e := (Fintype.equivFin (Σ i, Fin (m i))).symm
  let len := Fintype.card (Σ i, Fin (m i))
  let w : Comparison (Fin n) := {
    len := len
    left := fun k => p (e k).1
    mixed := ⟨e.symm ⟨0,⟨0,hm 0⟩⟩,e.symm ⟨1,⟨0,hm 1⟩⟩,by simpa using mixed⟩
    terms := Fin 4
    right := p
    support := fun i => ⟨e.symm ⟨i,⟨0,hm i⟩⟩,by simp⟩
    coeff := c
    mass := hc
  }
  apply h w
  intro j
  change ∑ k : Fin len, X (p (e k).1) j = (len : ℤ) * ∑ i, c i * X (p i) j
  calc
    _ = ∑ k : (Σ i, Fin (m i)), X (p k.1) j := Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = _ := by simpa [Fintype.sum_sigma,len,Fintype.card_sigma,nsmul_eq_mul] using eq j

def site (P : List Point) (i : ℕ) : Point := P[i]?.getD 0
def idx (w j : ℕ) : ℕ := (w >>> (5*j)) % 32
def count (w j : ℕ) : ℕ := (w >>> (20+6*j)) % 64 + 1
def tag (w : ℕ) : ℤ := ((w >>> 44) % 2 : ℕ)
def hit (P : List Point) (e i : ℕ) : Bool := decide (i < P.length) && e.testBit i
def equal (w : ℕ) (a b c d : ℤ) : Bool :=
  ((count w 0 : ℤ)*a + (count w 1 : ℤ)*b + (count w 2 : ℤ)*c + (count w 3 : ℤ)*d) ==
    ((count w 0 + count w 1 + count w 2 + count w 3 : ℕ) : ℤ)*(a+tag w*(b-d))
def check (P : List Point) (e w : ℕ) : Bool :=
  let a := site P (idx w 0)
  let b := site P (idx w 1)
  let c := site P (idx w 2)
  let d := site P (idx w 3)
  hit P e (idx w 0) && hit P e (idx w 1) && hit P e (idx w 2) && hit P e (idx w 3) &&
    (!(a 0 == b 0 && a 1 == b 1 && a 2 == b 2)) &&
    equal w (a 0) (b 0) (c 0) (d 0) &&
    equal w (a 1) (b 1) (c 1) (d 1) &&
    equal w (a 2) (b 2) (c 2) (d 2)

def Valid (P : List Point) (s : ℕ) {n : ℕ} (X : Configuration (Fin n) 3) :=
  ∀ i : ℕ, i < P.length → s.testBit i → ∃ j, X j = P[i]?.getD 0

private theorem four {α : Type} [AddCommMonoid α] (x : Fin 4 → α) :
    ∑ i, x i = x 0 + x 1 + x 2 + x 3 := by
  simp [Fin.sum_univ_succ,add_assoc]

theorem forbid {P : List Point} {X : Configuration (Fin n) 3} {s e w : ℕ}
    (h : UnitConfig X) (hs : Valid P s X) (ok : check P e w = true) : s &&& e ≠ e := by
  intro he
  simp only [check,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,ne⟩,e0⟩,e1⟩,e2⟩ := ok
  have pick (i) (hi : hit P e i = true) : ∃ j, X j = site P i := by
    obtain ⟨hb,hm⟩ := Bool.and_eq_true _ _ |>.mp hi
    apply hs i (of_decide_eq_true hb)
    have b := congrArg (fun k : ℕ => k.testBit i) he
    simpa [Nat.testBit_and,hm] using b
  have all (i : Fin 4) : ∃ j, X j = site P (idx w i.val) := by
    fin_cases i
    · exact pick _ h0
    · exact pick _ h1
    · exact pick _ h2
    · exact pick _ h3
  choose p hp using all
  have mixed : p 0 ≠ p 1 := by
    intro eq
    have same : site P (idx w 0) = site P (idx w 1) :=
      (hp 0).symm.trans ((congrArg X eq).trans (hp 1))
    simp [same] at ne
  refine weighted h p mixed (fun i => count w i.val) (fun _ => Nat.succ_pos _)
    ![1,tag w,0,-tag w] (by simp [four]) ?_
  have coord (j : Fin 3) : equal w (site P (idx w 0) j) (site P (idx w 1) j)
      (site P (idx w 2) j) (site P (idx w 3) j) = true := by
    fin_cases j
    · exact e0
    · exact e1
    · exact e2
  intro j
  have heq := coord j
  simp only [equal,beq_iff_eq] at heq
  rw [four,four,four,hp,hp,hp,hp]
  simpa [sub_eq_add_neg,mul_add,add_assoc] using heq

def checkAll (P : List Point) : List ℕ → List ℕ → Bool
  | [], [] => true
  | e :: es, w :: ws => check P e w && checkAll P es ws
  | _, _ => false

theorem avoid_checked {P : List Point} {X : Configuration (Fin n) 3} {s : ℕ}
    (h : UnitConfig X) (hs : Valid P s X) (es ws : List ℕ)
    (ok : checkAll P es ws = true) : ∀ e ∈ es, s &&& e ≠ e := by
  induction es generalizing ws with
  | nil => simp
  | cons a es ih =>
    cases ws with
    | nil => simp [checkAll] at ok
    | cons w ws =>
      rw [checkAll,Bool.and_eq_true] at ok
      intro e he
      rcases List.mem_cons.mp he with rfl|hem
      · exact forbid h hs ok.1
      · exact ih ws ok.2 e hem

assert_kernel_only weighted
assert_kernel_only forbid
assert_kernel_only avoid_checked
end Zakharov.Ten
