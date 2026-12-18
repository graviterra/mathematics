import Mathlib.Algebra.Group.Basic

/-!
A complete presentation by one extra word for the ordered binary frames.
The letters multiply on the right of an ordered basis. The two local
symmetric groups agree on s. The certificate below fills the missing
transitions of a spanning tree, using cyclic rotations of the relations.
No matrices, dimensions or commutativity assumptions enter the proof.
-/

namespace Graviterra.OneWord

inductive Move | s | t | x deriving DecidableEq
open Move
abbrev Word := List Move
abbrev Frame := Nat × Nat × Nat
def start : Frame := (1,2,4)
def step (m : Frame) : Move → Frame
  | s => (m.1,m.2.2,m.2.1)
  | t => (m.2.1,m.1,m.2.2)
  | x => (m.1,m.2.1,m.2.1 ^^^ m.2.2)

def walk (m : Frame) (w : Word) := w.foldl step m
def loop : Word := [x,t,x,s,t,s,x,t,s,x,s,t,x,t,s]
def rel : Nat → Word
  | 0 => [s,t,s,t,s,t]
  | 1 => [s,x,s,x,s,x]
  | _ => loop

def alphabet : List Move := [s,t,x]
def pts := [1,2,3,4,5,6,7]
def good (m : Frame) : Bool :=
  let (a,b,c) := m
  pts.contains a && pts.contains b && pts.contains c &&
  a != b && b != c && a != c && (a ^^^ b ^^^ c) != 0

def frames : List Frame := pts.flatMap fun a => pts.flatMap fun b =>
  (pts.map fun c => (a,b,c)).filter good

private def table : List (List (List Word)) := [
  [[[],[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[],[]]],
  [[[],[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[],[]],
   [[],[],[],[],[],[t,x,t],[x],[x,t,x,t]],
   [[],[],[],[],[s,t,x,t,s],[x,s,t,x,t,s,x],[x,s,t,x,t,s],[s,t,x,t,s,x]],
   [[],[],[s],[s,t,x,t],[],[],[s,x],[s,x,t,x,t]],
   [[],[],[t,x,t,s],[t,x,t,s,t,x,t],[],[],[x,s,x,t,x,t,s],[t,x,t,s,x]],
   [[],[],[x,s],[x,s,t,x,t],[x,s,x],[x,s,x,t,x,t],[],[]],
   [[],[],[x,t,x,t,s],[s,x,t,x,t,s,x],[s,x,t,x,t,s],[x,t,x,t,s,x],[],[]]],
  [[[],[],[],[],[],[],[],[]],
   [[],[],[],[],[t],[t,x],[x,t],[x,t,x]],
   [[],[],[],[],[],[],[],[]],
   [[],[],[],[],[t,s,t,x,t,s],[t,x,s,t,x,t,s],[x,t,s,t,x,t,s],[t,s,t,x,t,s,x]],
   [[],[t,s],[],[t,s,t,x,t],[],[t,s,x],[],[t,s,x,t,x,t]],
   [[],[t,x,s],[],[t,x,s,t,x,t],[t,x,s,x],[],[t,x,s,x,t,x,t],[]],
   [[],[x,t,s],[],[x,t,s,t,x,t],[],[x,t,s,x,t,x,t],[],[x,t,s,x]],
   [[],[x,t,x,s],[],[x,t,x,s,t,x,t],[t,s,x,t,x,t,s],[],[x,t,x,s,x],[]]],
  [[[],[],[],[],[],[],[],[]],
   [[],[],[],[],[s,t,x,t,s,t],[s,t,x,t,s,t,x],[x,s,t,x,t,s,t],[s,t,x,t,s,x,t]],
   [[],[],[],[],[t,s,t,x,t,s,t],[t,x,s,t,x,t,s,t],[x,t,s,t,x,t,s,t],[t,s,t,x,t,s,x,t]],
   [[],[],[],[],[],[],[],[]],
   [[],[s,t,x,s,t],[t,s,t,x,s,t],[],[],[s,t,x,s,t,x],[t,s,t,x,s,t,x],[]],
   [[],[t,x,t,s,t,x,s,t],[t,x,s,t,x,s,t],[],[s,t,x,s,t,x,s],[],[],[t,x,s,t,x,s,t,x]],
   [[],[x,s,t,x,s,t],[x,t,s,t,x,s,t],[],[x,t,s,t,x,s,t,x],[],[],[x,s,t,x,s,t,x]],
   [[],[s,t,x,t,s,x,t,s],[x,t,x,s,t,x,s,t],[],[],[x,t,x,s,t,x,s,t,x],[x,s,t,x,s,t,x,s],[]]],
  [[[],[],[],[],[],[],[],[]],
   [[],[],[s,t],[s,t,x],[],[],[s,x,t],[s,x,t,x]],
   [[],[t,s,t],[],[t,s,t,x],[],[t,s,x,t],[],[t,s,x,t,x]],
   [[],[s,t,x,s],[t,s,t,x,s],[],[],[s,t,x,s,t,x,t],[t,s,t,x,s,t,x,t],[]],
   [[],[],[],[],[],[],[],[]],
   [[],[],[t,s,x,t,s],[s,t,x,s,t,x,t,s],[],[],[x,s,x,t,s,x,t,s],[t,s,x,t,s,x]],
   [[],[s,x,t,s],[],[x,s,x,t,s,x,t,x],[],[x,s,x,t,s,x,t],[],[s,x,t,s,x]],
   [[],[s,x,t,x,s],[t,s,x,t,x,s],[],[],[t,s,x,t,x,s,x],[s,x,t,x,s,x],[]]],
  [[[],[],[],[],[],[],[],[]],
   [[],[],[t,x,t,s,t],[t,x,t,s,t,x],[],[],[t,x,t,s,x,t,x],[t,x,t,s,x,t]],
   [[],[t,x,s,t],[],[t,x,s,t,x],[t,x,s,x,t],[],[t,x,s,x,t,x],[]],
   [[],[t,x,t,s,t,x,s],[t,x,s,t,x,s],[],[s,t,x,s,t,x,s,t],[],[],[t,x,s,t,x,s,t,x,t]],
   [[],[],[t,x,s,x,t,s],[t,s,x,t,s,x,t,x],[],[],[t,x,s,x,t,s,x],[t,s,x,t,s,x,t]],
   [[],[],[],[],[],[],[],[]],
   [[],[x,s,x,t,x,s,t],[t,x,s,x,t,x,s],[],[x,s,x,t,x,s,x,t],[],[],[x,s,x,t,x,s,t,x]],
   [[],[t,x,t,s,x,t,s],[],[t,s,x,t,s,x,t,s,x],[t,s,x,t,s,x,t,s],[],[t,x,t,s,x,t,s,x],[]]],
  [[[],[],[],[],[],[],[],[]],
   [[],[],[x,s,t],[x,s,t,x],[x,s,x,t],[x,s,x,t,x],[],[]],
   [[],[x,t,s,t],[],[x,t,s,t,x],[],[x,t,s,x,t,x],[],[x,t,s,x,t]],
   [[],[x,s,t,x,s],[x,t,s,t,x,s],[],[s,x,t,s,x,t,x,s],[],[],[x,s,t,x,s,t,x,t]],
   [[],[x,s,x,t,s],[],[s,x,t,s,x,t,x],[],[x,s,x,t,s,x],[],[s,x,t,s,x,t]],
   [[],[x,s,x,t,x,s],[x,t,s,x,t,x,s],[],[x,s,x,t,x,s,x],[],[],[x,t,s,x,t,x,s,x]],
   [[],[],[],[],[],[],[],[]],
   [[],[],[x,t,s,x,t,s],[s,x,t,s,x,t,s,x],[s,x,t,s,x,t,s],[x,t,s,x,t,s,x],[],[]]],
  [[[],[],[],[],[],[],[],[]],
   [[],[],[x,t,x,t,s,t],[x,t,x,t,s,t,x],[s,x,t,x,t,s,t],[x,t,x,t,s,x,t],[],[]],
   [[],[x,t,x,s,t],[],[x,t,x,s,t,x],[x,t,x,s,x,t,x],[],[x,t,x,s,x,t],[]],
   [[],[x,t,x,t,s,t,x,s],[x,t,x,s,t,x,s],[],[],[x,t,x,s,t,x,s,t,x,t],[x,s,t,x,s,t,x,s,t],[]],
   [[],[s,x,t,x,s,t],[t,s,x,t,x,s,t],[],[],[s,x,t,x,s,t,x],[s,x,t,x,s,x,t],[]],
   [[],[x,t,x,t,s,x,t,s],[],[x,t,s,x,t,s,x,t,s,x],[s,x,t,x,s,t,x,s],[],[x,t,s,x,t,s,x,t,s],[]],
   [[],[],[x,t,x,s,x,t,s],[x,t,s,x,t,s,x,t,x],[x,t,x,s,x,t,s,x],[x,t,s,x,t,s,x,t],[],[]],
   [[],[],[],[],[],[],[],[]]]]

private def cert : List (Frame × Nat × Nat) := [
  ((4,1,2),0,2),((6,1,2),0,2),((5,2,1),0,2),((7,2,1),0,2),((3,4,1),0,2),
  ((3,6,1),0,2),((3,4,2),0,2),((7,4,1),0,2),((3,6,2),0,2),((3,5,2),0,2),
  ((1,4,6),1,2),((6,4,1),0,3),((2,4,5),1,2),((5,4,2),0,3),((2,6,7),1,2),
  ((7,6,2),0,3),((4,3,2),1,3),((6,3,2),1,3),((4,6,7),1,2),((6,4,5),1,2),
  ((5,3,1),1,3),((4,5,7),1,2),((7,3,1),1,3),((6,7,5),1,2),((1,5,3),2,8),
  ((2,3,6),2,9),((1,2,7),2,2),((1,5,7),1,2),((7,5,1),0,3),((2,7,3),2,8),
  ((3,7,2),0,2),((7,1,4),2,6),((7,5,1),1,3),((5,6,1),2,5),((5,1,6),0,3),
  ((5,7,6),1,2),((7,4,2),2,5),((7,2,4),0,3),((6,5,2),2,4),((2,5,6),0,4),
  ((4,5,6),2,9),((1,4,7),2,2),((1,3,7),1,2),((7,1,3),2,7),((7,3,1),0,3),
  ((7,4,5),2,7),((7,5,4),0,3),((3,1,6),2,6),((3,7,1),1,3),((6,7,3),2,10),
  ((6,3,7),1,3),((1,6,5),2,2),((1,5,3),1,3),((3,1,5),2,7),((3,5,1),0,2),
  ((3,5,1),1,3),((5,6,7),2,7),((5,7,6),0,3),((2,5,3),2,2),((2,6,5),1,5),
  ((3,2,4),2,6),((3,6,4),1,4),((2,4,3),2,9),((2,7,3),1,3),((7,4,2),2,6),
  ((7,6,4),1,2),((7,6,4),0,3),((5,6,2),2,6),((5,4,6),1,2),((5,4,6),0,3),
  ((3,2,5),2,6),((3,7,5),1,4),((4,3,6),2,8),((4,3,5),1,3),((6,3,4),2,4),
  ((6,4,3),0,3),((5,3,7),2,8),((5,4,3),2,3),((5,4,3),0,3),((5,3,7),1,3),
  ((7,3,5),2,8),((7,5,3),0,3),((7,6,3),2,3),((7,6,3),0,3),((7,3,5),1,3)]

def name (m : Frame) : Word :=
  ((table[m.1]?.getD [])[m.2.1]?.getD [])[m.2.2]?.getD []

private abbrev Keys := List (Frame × Move)

private def known (k : Keys) (m : Frame) (a : Move) : Bool :=
  let n := step m a
  (name m ++ [a] == name n) || (name n ++ [a] == name m) ||
    k.contains (m,a) || k.contains (n,a)

private def route (k : Keys) (m : Frame) : Word → Bool
  | [] => true
  | a :: w => known k m a && route k (step m a) w

private def fill (k : Keys) : List (Frame × Nat × Nat) → Bool
  | [] => frames.all fun m => alphabet.all fun a =>
      (frames.contains (step m a) && known k m a)
  | (m,r,i)::tail =>
      match (rel r).drop i ++ (rel r).take i with
      | [] => false
      | a :: w => (walk (step m a) w == m) && route k (step m a) w &&
          fill ((m,a)::k) tail

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem enumeration : frames.length = 168 ∧ start ∈ frames ∧
    frames.all (fun m => walk start (name m) == m) = true := by decide +kernel

private theorem certificate : fill [] cert = true := by decide +kernel

variable {G : Type*} [Group G]

def value (g : Move → G) : Word → G
  | [] => 1
  | a::w => g a * value g w

def LocalLaws (g : Move → G) : Prop :=
  (∀ a, g a * g a = 1) ∧ value g (rel 0) = 1 ∧ value g (rel 1) = 1

def Consistent (g : Move → G) : Prop :=
  ∀ u v, walk start u = walk start v → value g u = value g v

private theorem cat (g : Move → G) (u v : Word) :
    value g (u ++ v) = value g u * value g v := by
  induction u with
  | nil => simp [value]
  | cons a w ih => simp [value,ih,mul_assoc]

private theorem rotate (g : Move → G) (w : Word) (i : Nat) (h : value g w = 1) :
    value g (w.drop i ++ w.take i) = 1 := by
  have he : value g (w.take i) * value g (w.drop i) = 1 := by
    rw [← cat, List.take_append_drop, h]
  rw [cat]
  apply mul_left_cancel (a := value g (w.take i))
  rw [← mul_assoc,he,one_mul,mul_one]

private def OK (g : Move → G) (m : Frame) (a : Move) :=
  value g (name m) * g a = value g (name (step m a))

private theorem twice (m : Frame) (a : Move) : step (step m a) a = m := by
  rcases m with ⟨i,j,k⟩
  cases a <;> simp [step,← Nat.xor_assoc]

private theorem recover {g : Move → G} (hl : LocalLaws g) {m : Frame} {a : Move}
    (he : value g (name (step m a)) * g a = value g (name m)) : OK g m a := by
  unfold OK
  rw [← he,mul_assoc,hl.1,mul_one]

private def Valid (g : Move → G) (k : Keys) :=
  ∀ m a, (m,a) ∈ k → OK g m a

private theorem readKey {g : Move → G} (hl : LocalLaws g) {k : Keys}
    (hk : Valid g k) {m : Frame} {a : Move} (h : known k m a = true) :
    OK g m a := by
  simp only [known,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at h
  rcases h with ((h|h)|h)|h
  · unfold OK
    rw [← h,cat,value,value,mul_one]
  · apply recover hl
    rw [← h,cat,value,value,mul_one]
  · exact hk _ _ h
  · have en := hk _ _ h
    unfold OK at en
    rw [twice] at en
    exact recover hl en

private theorem along {g : Move → G} (hl : LocalLaws g) {k : Keys}
    (hk : Valid g k) (m : Frame) (w : Word) (h : route k m w = true) :
    value g (name m) * value g w = value g (name (walk m w)) := by
  induction w generalizing m with
  | nil => simp [walk,value]
  | cons a w ih =>
    obtain ⟨ha,hw⟩ := Bool.and_eq_true_iff.mp h
    have eh : OK g m a := readKey hl hk ha
    rw [value,←mul_assoc,eh]
    exact ih _ hw

private theorem close {g : Move → G} (hl : LocalLaws g) (hd : value g loop = 1)
    (k : Keys) (hk : Valid g k) (c : List (Frame × Nat × Nat)) (h : fill k c = true) :
    ∀ m ∈ frames, ∀ a, step m a ∈ frames ∧ OK g m a := by
  induction c generalizing k with
  | nil =>
    intro m hm a
    have ha : a ∈ alphabet := by cases a <;> simp [alphabet]
    have he := List.all_eq_true.mp (List.all_eq_true.mp h m hm) a ha
    exact ⟨List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp he).1,
      readKey hl hk (Bool.and_eq_true_iff.mp he).2⟩
  | cons hd' c ih =>
    rcases hd' with ⟨m,r,i⟩
    have hr : value g (rel r) = 1 := by
      match r with
      | 0 => exact hl.2.1
      | 1 => exact hl.2.2
      | _+2 => exact hd
    have rot := rotate g (rel r) i hr
    rw [fill] at h
    split at h
    · contradiction
    next a w hw =>
      rw [hw,value] at rot
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨back,goodPath⟩,ht⟩ := h
      have eqn := along hl hk (step m a) w goodPath
      rw [back] at eqn
      have ha : OK g m a := by
        unfold OK
        apply mul_right_cancel (b := value g w)
        rw [mul_assoc,rot,mul_one,eqn]
      refine ih _ ?_ ht
      intro n b hb
      rcases List.mem_cons.mp hb with hn|hn
      · cases hn
        exact ha
      · exact hk _ _ hn

/-- The five plane moves in one closed walk suffice for every word,
    in every group. They are also necessary. -/
theorem one_word (g : Move → G) (hl : LocalLaws g) :
    Consistent g ↔ value g loop = 1 := by
  constructor
  · intro hc
    exact hc loop [] (by decide +kernel)
  · intro hd
    have h := close hl hd [] (by intro m a ha; simp at ha) cert certificate
    have path (w : Word) (m : Frame) (hm : m ∈ frames) :
        value g (name m) * value g w = value g (name (walk m w)) := by
      induction w generalizing m with
      | nil => simp [walk,value]
      | cons a w ih =>
        obtain ⟨hh,he⟩ := h m hm a
        rw [value,←mul_assoc,he]
        exact ih _ hh
    have norm (w : Word) : value g w = value g (name (walk start w)) := by
      simpa only [show value g (name start) = 1 from rfl,one_mul] using
        path w start enumeration.2.1
    intro u v he
    exact (norm u).trans (by rw [he, ← norm v])


/-!
Two order-four tests suffice up to a central correction. With a polarity
intertwiner, one implies the other. The 15-letter word has odd length.
Its value is a central involution in the generated subgroup (possibly 1).
Multiplying each generator by it closes the word without changing the
marked axes.
-/
def square : Word := [x,t,x,t,x,t,x,t]
def other : Word := [x,s,t,s,x,s,t,s,x,s,t,s,x,s,t,s]
private def rules : Nat → Word
  | 0 => [s,s]
  | 1 => [t,t]
  | 2 => [x,x]
  | 3 => rel 0
  | 4 => rel 1
  | 5 => square
  | _ => other

private abbrev Instruction := Nat × Nat × Nat × Nat

/- Each instruction replaces a consecutive segment by the inverse
   of the rest of a cyclically rotated defining relation. -/
private def reduce (w : Word) : List Instruction → Bool
  | [] => w.isEmpty
  | (p,r,i,n)::l =>
    let u := (rules r).drop i ++ (rules r).take i
    let a := w.take p
    let b := w.drop (p+n)
    (w == a ++ u.take n ++ b) && reduce (a ++ (u.drop n).reverse ++ b) l

private def proofTrace : Option Move → List Instruction
  | none => [
    (7,3,1,2),(2,6,0,8),(1,3,1,4),(4,3,0,3),(6,5,1,4),
    (9,3,1,3),(18,3,0,3),(15,5,0,4),(13,3,1,3),(8,6,0,9),
    (7,3,1,4),(10,3,0,4),(17,4,0,3),(14,5,1,4),(11,4,0,4),
    (8,5,1,4),(5,4,0,4),(9,3,1,3),(15,5,0,4),(13,3,1,3),
    (8,6,0,9),(6,3,0,5),(2,5,1,6),(3,3,1,5),(0,4,1,6)]
  | some x => [
    (15,2,0,2),(13,3,1,3),(12,6,0,9),(16,3,0,5),(10,3,0,5),
    (9,5,0,5),(7,3,1,3),(2,6,0,9),(6,3,0,6),(1,3,1,4),
    (3,2,0,2),(2,1,0,2),(1,0,0,2),(0,2,0,2)]
  | some t => [
    (19,3,0,3),(15,5,1,5),(8,4,0,3),(10,5,0,4),(13,4,1,3),
    (22,4,0,3),(19,5,1,4),(17,4,1,3),(12,6,2,9),(11,4,1,4),
    (14,4,0,4),(18,5,0,4),(15,3,0,4),(12,5,0,4),(9,3,0,4),
    (6,5,0,4),(3,3,0,4),(7,4,1,3),(11,4,1,3),(6,6,2,9),
    (10,4,0,5),(4,4,0,5),(0,5,0,8)]
  | some s => [
    (30,0,0,2),(14,0,0,2),(11,5,1,6),(12,3,1,4),(8,4,0,5),
    (6,5,0,6),(7,4,1,4),(3,3,0,5),(0,5,0,8)]

private def attempt (o : Option Move) :=
  loop ++ o.toList ++ loop ++ o.toList

private theorem small_cert (o : Option Move) :
    reduce (attempt o) (proofTrace o) = true := by
  cases o with
  | none => decide +kernel
  | some a => cases a <;> decide +kernel

private theorem inverse {g : Move → G} (hl : LocalLaws g) (u : Word) :
    value g u * value g u.reverse = 1 := by
  induction u with
  | nil => simp [value]
  | cons a u ih =>
    rw [value,List.reverse_cons,cat,value,value,mul_one,mul_assoc,
      ← mul_assoc (value g u),ih,one_mul,hl.1]

private theorem verified {g : Move → G} (hl : LocalLaws g)
    (h1 : value g square = 1) (h2 : value g other = 1)
    (w : Word) (l : List Instruction) (ok : reduce w l = true) : value g w = 1 := by
  induction l generalizing w with
  | nil => cases w <;> first | rfl | contradiction
  | cons h l ih =>
    rcases h with ⟨p,r,i,n⟩
    let u := (rules r).drop i ++ (rules r).take i
    have hr : value g (rules r) = 1 := by
      match r with
      | 0 => simpa [value,rules] using hl.1 s
      | 1 => simpa [value,rules] using hl.1 t
      | 2 => simpa [value,rules] using hl.1 x
      | 3 => exact hl.2.1
      | 4 => exact hl.2.2
      | 5 => exact h1
      | _+6 => exact h2
    have he : value g (u.take n) * value g (u.drop n) = 1 := by
      rw [←cat,List.take_append_drop]
      exact rotate g _ i hr
    have hx : value g (u.take n) = value g (u.drop n).reverse := by
      calc
        _ = value g (u.take n) * (value g (u.drop n) * value g (u.drop n).reverse) := by
          rw [inverse hl,mul_one]
        _ = _ := by rw [←mul_assoc,he,one_mul]
    obtain ⟨part,rem⟩ := Bool.and_eq_true_iff.mp ok
    specialize ih _ rem
    have eq : w = w.take p ++ u.take n ++ w.drop (p+n) := beq_iff_eq.mp part
    change value g (w.take p ++ (u.drop n).reverse ++ w.drop (p+n)) = 1 at ih
    rw [eq]
    rw [cat,cat,hx,←cat,←cat]
    exact ih

theorem central {g : Move → G} (hl : LocalLaws g)
    (h1 : value g square = 1) (h2 : value g other = 1) :
    value g loop * value g loop = 1 ∧ ∀ a, value g loop * g a = g a * value g loop := by
  have h := verified hl h1 h2 _ _ (small_cert none)
  have sq : value g loop * value g loop = 1 := by
    simpa [attempt,cat] using h
  refine ⟨sq,?_⟩
  intro a
  have m := verified hl h1 h2 _ _ (small_cert (some a))
  have cyc : value g loop * g a * value g loop * g a = 1 := by
    simpa only [attempt,cat,Option.toList,value,mul_one] using m
  apply mul_right_cancel (b := value g loop * g a)
  rw [←mul_assoc,cyc,←mul_assoc, mul_assoc (g a),sq,mul_one,hl.1]

def repair (g : Move → G) (a : Move) := value g loop * g a

private theorem repair_pair {g : Move → G} (hl : LocalLaws g)
    (h1 : value g square = 1) (h2 : value g other = 1) (a b : Move) (u : Word) :
    value (repair g) (a::b::u) = g a * (g b * value (repair g) u) := by
  obtain ⟨sq,comm⟩ := central hl h1 h2
  rw [value,value,repair,repair,comm a, mul_assoc,←mul_assoc (value g loop),
      ←mul_assoc (value g loop),sq,one_mul]

theorem repaired {g : Move → G} (hl : LocalLaws g)
    (h1 : value g square = 1) (h2 : value g other = 1) :
    LocalLaws (repair g) ∧ Consistent (repair g) := by
  have hp := repair_pair hl h1 h2
  have h : LocalLaws (repair g) := by
    refine ⟨fun a => ?_,?_,?_⟩
    · simpa only [value,mul_one,hl.1] using
        ((hp a a []).trans (by rw [value,mul_one,hl.1]))
    · rw [rel,hp,hp,hp,value]
      exact hl.2.1
    · rw [rel,hp,hp,hp,value]
      exact hl.2.2
  refine ⟨h,(one_word _ h).2 ?_⟩
  obtain ⟨sq,_⟩ := central hl h1 h2
  change value (repair g) (x::[t,x,s,t,s,x,t,s,x,s,t,x,t,s]) = 1
  rw [value,hp,hp,hp,hp,hp,hp,hp,value,repair,mul_assoc]
  exact sq

#print axioms repaired

/-- A single conjugacy witness exchanges the two octagons.
In the application it is the composition of polarity with s. -/
theorem polar {g : Move → G} (k : G) (hx : k * g x * k⁻¹ = g x)
    (ht : k * g t * k⁻¹ = g s * g t * g s)
    (h : value g square = 1) : value g other = 1 := by
  have hh : k * value g square * k⁻¹ = 1 := by rw [h,mul_one,mul_inv_cancel]
  have f (a b : G) : k * (a * b) * k⁻¹ = (k * a * k⁻¹) * (k * b * k⁻¹) := by
    simp only [mul_assoc,inv_mul_cancel_left]
  simp only [square,value,f,hx,ht,mul_one,mul_assoc] at hh
  simpa only [other,value,mul_one,mul_assoc] using hh

variable {A : Type*}

/-- Stated directly for an action, so the six objects may be flags,
    individual cuts, or other marked data. -/
structure Marks (g : Move → G) (act : G → A → A) (p q r u v w : A) : Prop where
  mul : ∀ a b m, act (a*b) m = act a (act b m)
  one : ∀ m, act 1 m = m
  sp : act (g s) p = p
  sq : act (g s) q = r
  sr : act (g s) r = q
  su : act (g s) u = u
  sv : act (g s) v = w
  sw : act (g s) w = v
  tp : act (g t) p = q
  tq : act (g t) q = p
  tr : act (g t) r = r
  tu : act (g t) u = v
  tv : act (g t) v = u
  tw : act (g t) w = w
  xp : act (g x) p = p
  xq : act (g x) q = q
  xu : act (g x) u = u
  xw : act (g x) w = w

/-- Exact closure from just one order-four equation. The corrected
    generators give the same images of the original six marks, even
    for words of arbitrary length. -/
theorem one_octagon {g : Move → G} (hl : LocalLaws g)
    (k : G) (hx : k * g x * k⁻¹ = g x) (ht : k * g t * k⁻¹ = g s * g t * g s)
    (h : value g square = 1)
    {act : G → A → A} {p q r u v w : A} (a : Marks g act p q r u v w) :
    LocalLaws (repair g) ∧ Consistent (repair g) ∧
    ∀ m ∈ [p,q,r,u,v,w], ∀ l : Word, act (value (repair g) l) m = act (value g l) m := by
  have hd := polar k hx ht h
  obtain ⟨hr,hc⟩ := repaired hl h hd
  obtain ⟨_,comm⟩ := central hl h hd
  have hp : act (value g loop) p = p := by
    simp only [loop,value,a.mul,a.one,a.sp,a.sq,a.sr,a.tp,a.tq,a.tr,a.xp,a.xq]
  have hw : act (value g loop) w = w := by
    simp only [loop,value,a.mul,a.one,a.su,a.sv,a.sw,a.tu,a.tv,a.tw,a.xu,a.xw]
  have shift (b : Move) (m n : A) (e : act (g b) m = n) (he : act (value g loop) m = m) :
      act (value g loop) n = n := by
    rw [←e,←a.mul,comm,a.mul,he]
  have hq := shift t p q a.tp hp
  have hv := shift s w v a.sw hw
  have fr := shift s q r a.sq hq
  have fu := shift t v u a.tv hv
  refine ⟨hr,hc,?_⟩
  intro m hm l
  have fixed : act (value g loop) m = m := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with h|h|h|h|h|h <;> subst m <;> assumption
  have fix_word (j : Word) :
      act (value g loop) (act (value g j) m) = act (value g j) m := by
    induction j with
    | nil => rw [value,a.one,fixed]
    | cons b j ih => rw [value,a.mul,←a.mul (value g loop),comm,a.mul,ih]
  induction l with
  | nil => rfl
  | cons b j ih =>
    rw [value,a.mul,ih,repair,a.mul,value,a.mul]
    simpa only [value,a.mul] using fix_word (b::j)

#print axioms one_octagon
#print axioms one_word
#print axioms enumeration

end Graviterra.OneWord
