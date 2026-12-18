import TetraStereo.Combinatorics.LiftZSorted
/-! Each atom records its integer coefficients in the four face centers.
They sum to one, so every affine output can be read with the same coefficients. -/
namespace Zakharov.Family.LiftZ.Eight
open Ten Finset Face Columns
variable {Y : Array} {a b c d : I}

def atoms (a b c d : I) : List (Point × Q) :=
  [
  (ptV a,(-2,1,1,1)),
  (ptV b,(1,-2,1,1)),
  (ptV c,(1,1,-2,1)),
  (ptV d,(1,1,1,-2)),
  (ptO a,(1,0,0,0)),
  (ptO b,(0,1,0,0)),
  (ptO c,(0,0,1,0)),
  (ptO d,(0,0,0,1)),
  (ptX a b,(-1,0,1,1)),
  (ptX a c,(-1,1,0,1)),
  (ptX a d,(-1,1,1,0)),
  (ptX b a,(0,-1,1,1)),
  (ptX b c,(1,-1,0,1)),
  (ptX b d,(1,-1,1,0)),
  (ptX c a,(0,1,-1,1)),
  (ptX c b,(1,0,-1,1)),
  (ptX c d,(1,1,-1,0)),
  (ptX d a,(0,1,1,-1)),
  (ptX d b,(1,0,1,-1)),
  (ptX d c,(1,1,0,-1))]

abbrev Hist := List (ℕ × Q)
def freq {n : ℕ} (Y : Configuration (Fin n) 3) (a b c d : I) : Hist :=
  (atoms a b c d).map fun k => (wt Y k.1,k.2)
def raw (a b c d x y z w : ℕ) : Hist :=
  [
  (v a,(-2,1,1,1)),
  (v b,(1,-2,1,1)),
  (v c,(1,1,-2,1)),
  (v d,(1,1,1,-2)),
  (o a,(1,0,0,0)),
  (o b,(0,1,0,0)),
  (o c,(0,0,1,0)),
  (o d,(0,0,0,1)),
  (A y,(-1,0,1,1)),
  (A z,(-1,1,0,1)),
  (A w,(-1,1,1,0)),
  (A x,(0,-1,1,1)),
  (B z,(1,-1,0,1)),
  (B w,(1,-1,1,0)),
  (B x,(0,1,-1,1)),
  (B y,(1,0,-1,1)),
  (C w,(1,1,-1,0)),
  (C x,(0,1,1,-1)),
  (C y,(1,0,1,-1)),
  (C z,(1,1,0,-1))]

def outcomes : List Hist :=
  [raw 6 6 6 6 13 13 13 13,raw 6 6 6 8 4 13 13 2,
   raw 6 6 6 8 13 4 13 6,raw 6 6 6 8 13 13 4 18]

private theorem cases4 {a b c d x y z w : ℕ} (r : forms a b c d x y z w) :
    raw a b c d x y z w ∈ outcomes ∧ o a = 2 ∧ o b = 2 ∧ o c = 2 ∧ o d = 2 := by
  simp only [forms,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,or_assoc] at r
  obtain ⟨⟨⟨u,v⟩,w0⟩,t⟩ := r
  simp only [u,v,w0]
  rcases t with ⟨⟨⟨⟨j,x1⟩,y1⟩,z1⟩,q⟩ | ⟨j,⟨⟨⟨x1,y1⟩,z1⟩,q⟩ | ⟨⟨⟨x1,y1⟩,z1⟩,q⟩ | ⟨⟨⟨x1,y1⟩,z1⟩,q⟩⟩ <;>
    simp only [j,x1,y1,z1,q] <;> decide +kernel

theorem frequency {n : ℕ} {Y : Configuration (Fin n) 3} (h : CutRules Y) : freq Y a b c d =
      raw (root Y a) (root Y b) (root Y c) (root Y d)
        (pack Y b c d a) (pack Y a c d b) (pack Y a b d c) (pack Y a b c d) := by
    simp only [raw,fun i j k l => (pdecode h i j k l).2.1,
      fun i j k l => (pdecode h i j k l).2.2.1,fun i j k l => (pdecode h i j k l).2.2.2,
      fun j => (rdecode h j).2.1,fun j => (rdecode h j).2.2]
    rfl

set_option maxHeartbeats 800000 in
theorem support (h : CutRules Y) (r : recognized Y a b c d) :
    freq Y a b c d ∈ outcomes ∧
    O Y a = 2 ∧ O Y b = 2 ∧ O Y c = 2 ∧ O Y d = 2 := by
  have eq := frequency (Y:=Y) (a:=a) (b:=b) (c:=c) (d:=d) h
  simp only [eq,← (rdecode h a).2.1,← (rdecode h b).2.1,← (rdecode h c).2.1,← (rdecode h d).2.1]
  exact cases4 r

def dot (v q : Q) : ℤ :=
  v.1*q.1 + v.2.1*q.2.1 + v.2.2.1*q.2.2.1 + v.2.2.2*q.2.2.2
def correct (a b c d : I) (u : Point × Q) := decide (
  dot u.2 (1,1,1,1)=1 ∧ ∀ i, dot u.2 (ptO a i,ptO b i,ptO c i,ptO d i)=u.1 i)

set_option maxHeartbeats 2000000 in
theorem coordinates (hd : Distinct a b c d) {u : Point × Q} (hu : u ∈ atoms a b c d) :
    correct a b c d u := by
  have test : ∀ a b c d : I, a≠b → a≠c → a≠d → b≠c → b≠d → c≠d →
      (atoms a b c d).all (correct a b c d) = true := by decide +kernel
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hd
  exact List.all_eq_true.mp (test a b c d h1 h2 h3 h4 h5 h6) _ hu

set_option maxHeartbeats 3000000 in
theorem one (hd : Distinct a b c d) {p : Point} (hp : p ∈ model7) :
    ((atoms a b c d).map fun u => hit u.1 p).sum = 1 := by
  have test : all fun a b c d p => decide (
      ((atoms a b c d).map fun u => hit u.1 p).sum = 1) := by decide +kernel
  exact of_decide_eq_true (test.atSite hd hp)
assert_kernel_only support
assert_kernel_only one
assert_kernel_only coordinates
end Zakharov.Family.LiftZ.Eight
