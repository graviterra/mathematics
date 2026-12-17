import TetraStereo.Combinatorics.GeoFaceCore

/-! The side scores when the side mass is at most 18. -/
namespace Zakharov.Face

def join (n : ℕ) (f : ℕ → ℕ) := (List.range n).foldr (fun i acc => f i ||| acc) 0

theorem join_mem {n k p : ℕ} {f : ℕ → ℕ} (hk : k<n) (h : (f k).testBit p = true) :
    (join n f).testBit p = true := by
  have aux (l : List ℕ) (hl : k ∈ l) :
      (l.foldr (fun i acc => f i ||| acc) 0).testBit p = true := by
    induction l with
    | nil => simp at hl
    | cons i l ih =>
      rw [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true]
      rcases List.mem_cons.mp hl with e|e
      · exact Or.inl (by rw [← e];exact h)
      · exact Or.inr (ih e)
  exact aux _ (List.mem_range.mpr hk)

def center (x y c : ℕ) : Bool :=
  x+y+c ≤ 8 || (c==4 && x+y==5 && (x==1 || y==1))

def long (w x y v : ℕ) : Bool :=
  w+x+y+v ≤ 8 || [(1,4,4,0),(2,1,4,2),(3,3,3,0),(2,2,2,3),(1,2,2,4),
    (0,3,3,3),(3,0,3,3),(4,4,1,0),(3,1,4,1),(2,3,3,1),
    (0,4,4,1),(2,4,1,2),(3,3,0,3),(0,1,4,4),(4,2,2,1),
    (3,2,2,2),(1,3,3,2),(1,4,1,3)].contains (w,x,y,v)

def s (i : ℕ) := i / 5 + i % 5

def left (i : ℕ) := join 25 fun j => 2^pos i j (s i+s j)
def right (j : ℕ) := join 25 fun i => 2^pos i j (s i+s j)
def select (side : ℕ → ℕ) (p : ℕ → Bool) :=
  join 25 fun i => if p i then side i else 0

def meet (c : ℕ) := join 25 fun i => join 25 fun j =>
  if center (i/5) (j/5) c then 2^pos i j (s i+s j) else 0

structure Side where
  w : ℕ
  u : ℕ
  p : ℕ
  v : ℕ

def Side.mass (e : Side) (a : ℕ) := e.w+e.u+e.p+e.v+a

def small (e : Side) (a : ℕ) :=
  let L := select left (fun i => long e.w (i/5) (i%5) a)
  let R := select right (fun j => long e.v (j/5) (j%5) a)
  join 5 fun c =>
    let Y := select left (fun i => center (i%5) e.p c)
    let Z := select right (fun j => center (j%5) e.u c)
    let maxMask := 2^(625*(19-e.mass a-c)) - 1
    (L &&& R &&& Y &&& Z &&& meet c &&& maxMask) <<< (1250*c)

def H (i j c : ℕ) := s i+s j+2*c

theorem small_ok (e : Side) {a i j c : ℕ} (hi : i<25) (hj : j<25) (hc : c<5)
    (hL : long e.w (i/5) (i%5) a = true)
    (hR : long e.v (j/5) (j%5) a = true)
    (hY : center (i%5) e.p c = true)
    (hZ : center (j%5) e.u c = true)
    (hM : center (i/5) (j/5) c = true)
    (hT : e.mass a + s i + s j + c ≤ 18) :
    (small e a).testBit (pos i j (H i j c)) = true := by
  let r := pos i j (s i+s j)
  have l : (left i).testBit r = true := by
    apply join_mem hj
    exact Nat.testBit_two_pow_self
  have t : (right j).testBit r = true := by
    apply join_mem hi
    exact Nat.testBit_two_pow_self
  have hleft {p : ℕ → Bool} (hp : p i = true) : (select left p).testBit r = true := by
    apply join_mem hi
    simpa only [hp,if_true] using l
  have hright {p : ℕ → Bool} (hp : p j = true) : (select right p).testBit r = true := by
    apply join_mem hj
    simpa only [hp,if_true] using t
  have m : (meet c).testBit r = true := by
    apply join_mem hi
    apply join_mem hj
    rw [if_pos hM]
    exact Nat.testBit_two_pow_self
  have e1 : pos i j (H i j c) = 1250*c + r := by
    unfold r H pos
    omega
  have e2 : r < 625 * (19-e.mass a-c) := by unfold r pos;omega
  unfold small
  apply join_mem hc
  rw [Nat.testBit_shiftLeft,e1, Nat.add_sub_cancel_left]
  simp only [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  exact ⟨Nat.le_add_right _ _,⟨⟨⟨⟨⟨hleft hL,hright hR⟩,hleft hY⟩,hright hZ⟩,m⟩,e2⟩⟩

assert_kernel_only small_ok
end Zakharov.Face
