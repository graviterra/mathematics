import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Action.Defs

/-! Noncommutative gluing on the binary rank-three frame–chart graph.
    The elimination is over actual group elements, with no abelianization.
    A chart is an outside point paired with its complementary binary plane. -/
namespace Graviterra.CycleGluing

abbrev Base := Nat × Nat × Nat
abbrev Edge := Nat × Nat
def points := [1,2,3,4,5,6,7]

def basis (t : Base) : Bool :=
  let (x,y,z) := t
  points.contains x && points.contains y && points.contains z &&
  x != y && x != z && y != z && (x ^^^ y ^^^ z) != 0

def frames : List Base :=
  points.flatMap fun x => points.flatMap fun y =>
    (points.filter fun z => x < y && y < z && basis (x,y,z)).map fun z => (x,y,z)

/-- The three bits in this mask represent the three nonzero vector names. -/
def frame (x y z : Nat) := 2^x + 2^y + 2^z

/-- The lower eight bits record the nonzero points of the complementary plane. -/
def chart (x y z : Nat) := 256*x + frame y z (y ^^^ z)

def edges : List Edge :=
  frames.flatMap fun (x,y,z) =>
    let f := frame x y z
    [(f,chart x y z),(f,chart y x z),(f,chart z x y)]

/-- A single word under the 168 choices of ordered binary basis. -/
def decagon (t : Base) : List Edge :=
  let (x,y,z) := t
  let s := x ^^^ y
  let r := y ^^^ z
  let w := x ^^^ r
  let a := frame x y z
  let b := frame x y r
  let c := frame x y w
  let d := frame x s w
  let e := frame x s z
  let i := chart x y z
  let j := chart y x r
  let k := chart w x y
  let l := chart x s z
  let m := chart z x y
  [(a,i),(i,b),(b,j),(j,c),(c,k),(k,d),(d,l),(l,e),(e,m),(m,a)]

/-- Reversed order of discovery, edges oriented towards newly added vertices. -/
def tree : List Edge := [
  (224,1896),(932,168),(962,200),(1700,224),(176,1432),(44,932),
  (112,1128),(98,1474),(208,1688),(146,1842),(76,616),(74,962),
  (74,360),(196,1876),(196,1700),(134,1806),(852,88),(664,140),
  (818,56),(408,138),(1364,100),(1188,176),(1188,148),(1294,44),
  (1294,42),(420,162),(1586,112),(1586,98),(1218,208),(1218,146),
  (1550,76),(1550,74),(706,196),(706,134),(28,852),(28,664),
  (26,818),(26,408),(52,1364),(52,1188),(38,1294),(38,420),
  (82,1586),(82,1218),(70,1550),(70,706),(1038,28),(1038,26),
  (562,52),(562,38),(340,82),(340,70),(22,1038),(22,562),
  (22,340)]

def steps : List (Base × Nat) := [
  ((1,2,4),5),((1,2,6),6),((1,2,5),1),((1,3,4),2),((1,3,6),2),
  ((1,4,2),5),((1,4,6),7),((1,4,3),1),((1,5,2),2),((2,1,4),5),
  ((2,1,5),7),((2,3,4),2),((2,3,5),2),((2,4,1),4),((2,4,5),7),
  ((2,4,3),1),((2,5,1),4),((4,1,2),5),((4,1,3),7),((3,5,4),8),
  ((4,2,1),5),((4,2,3),5),((4,3,1),4),((3,4,1),5),((4,3,2),4),
  ((3,4,2),5),((5,2,1),6),((5,3,1),4),((3,5,1),5)]

def fresh : List Edge → Bool
  | [] => true
  | (a,b)::s => a != b && (s.all fun e => b != e.1 && b != e.2) && fresh s

def known (s : List Edge) (e : Edge) := s.contains e || s.contains e.swap

def target (t : Base) (i : Nat) := (decagon t)[i]?.getD (0,0)

/-- Every prescribed test has a single remaining edge to establish. -/
def validate (s : List Edge) : List (Base × Nat) → Bool
  | [] => edges.all (known s)
  | (t,i)::r =>
    let w := decagon t
    let e := target t i
    basis t &&
    (w == w.take i ++ (e :: w.drop (i+1))) &&
    (w.take i).all (known s) &&
    (w.drop (i+1)).all (known s) &&
    validate (e :: s) r

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

theorem counts :
    (edges.map Prod.fst).eraseDups.length = 28 ∧
    (edges.map Prod.snd).eraseDups.length = 28 ∧
    edges.eraseDups.length = 84 ∧ tree.length = 55 ∧ steps.length = 29 := by
  decide +kernel

theorem tree_fresh : fresh tree = true := by decide +kernel
theorem certificate : validate tree steps = true := by decide +kernel

section
variable {G : Type*} [Group G]

def word (A : Edge → G) : List Edge → G
  | [] => 1
  | e :: l => A e * word A l

def change (A : Edge → G) (v : Nat → G) (e : Edge) :=
  v e.1 * A e * (v e.2)⁻¹

def fits (A : Edge → G) (v : Nat → G) (s : List Edge) : Prop :=
  ∀ e ∈ s, change A v e = 1

theorem fitTree (A : Edge → G) (l : List Edge) (h : fresh l = true) :
    ∃ v, fits A v l := by
  induction l with
  | nil => exact ⟨fun _ => 1, by simp [fits]⟩
  | cons e l ih =>
    rcases e with ⟨a,b⟩
    simp only [fresh, Bool.and_eq_true, bne_iff_ne, List.all_eq_true] at h
    obtain ⟨v,hv⟩ := ih h.2
    refine ⟨fun i => if i = b then v a * A (a,b) else v i, ?_⟩
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · simp [change,h.1.1,mul_assoc]
    · obtain ⟨h₁,h₂⟩ := h.1.2 f hf
      simp only [change, if_neg (Ne.symm h₁), if_neg (Ne.symm h₂)]
      exact hv f hf

theorem useEdge {A : Edge → G} (rev : ∀ e, A e.swap = (A e)⁻¹)
    {v : Nat → G} {s : List Edge} (h : fits A v s)
    (e : Edge) (u : known s e = true) : change A v e = 1 := by
  simp only [known,Bool.or_eq_true,List.contains_iff_mem] at u
  rcases u with u|u
  · exact h e u
  · have he := h e.swap u
    rw [show change A v e = (change A v e.swap)⁻¹ by
      simp [change,rev,mul_assoc], he, inv_one]

theorem wordOne {A : Edge → G} {w : List Edge}
    (h : ∀ e ∈ w, A e = 1) : word A w = 1 := by
  induction w with
  | nil => rfl
  | cons a l ih =>
    rw [word, h a (by simp), one_mul, ih (fun e he => h e (List.mem_cons_of_mem _ he))]

theorem wordAppend (A : Edge → G) (u w : List Edge) :
    word A (u ++ w) = word A u * word A w := by
  induction u with
  | nil => simp [word]
  | cons a u ih => simp only [List.cons_append,word,ih,mul_assoc]

theorem conjugate (A : Edge → G) (v : Nat → G) (t : Base) :
    word (change A v) (decagon t) =
    v (frame t.1 t.2.1 t.2.2) * word A (decagon t) * (v (frame t.1 t.2.1 t.2.2))⁻¹ := by
  simp [word,change,decagon,mul_assoc]

theorem extend {A : Edge → G} (rev : ∀ e, A e.swap = (A e)⁻¹)
    (test : ∀ t, basis t = true → word A (decagon t) = 1)
    (v : Nat → G) (s : List Edge) (r : List (Base × Nat))
    (hs : fits A v s) (ok : validate s r = true) : fits A v edges := by
  induction r generalizing s with
  | nil => exact fun e he => useEdge rev hs e (List.all_eq_true.mp ok e he)
  | cons p r ih =>
    obtain ⟨t,i⟩ := p
    simp only [validate,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at ok
    obtain ⟨⟨⟨⟨ht,hw⟩,hl⟩,hr⟩,tail⟩ := ok
    apply ih _ _ tail
    intro e he
    rcases List.mem_cons.mp he with rfl|he
    · have hh : word (change A v) (decagon t) = 1 := by
        rw [conjugate, test t ht, mul_one,mul_inv_cancel]
      rw [hw, wordAppend, word, wordOne (fun a ha => useEdge rev hs a (hl a ha)),
        wordOne (fun a ha => useEdge rev hs a (hr a ha)), one_mul, mul_one] at hh
      exact hh
    · exact hs e he

/-- All 84 transitions come from one choice of gauges on the 56 vertices.
    This holds in any group, including a projective linear group. -/
theorem globalGauges {A : Edge → G} (rev : ∀ e, A e.swap = (A e)⁻¹)
    (test : ∀ t, basis t = true → word A (decagon t) = 1) :
    ∃ v : Nat → G, ∀ e ∈ edges, v e.1 * A e = v e.2 := by
  obtain ⟨v,hv⟩ := fitTree A tree tree_fresh
  refine ⟨v, fun e he => ?_⟩
  have h := extend rev test v tree steps hv certificate e he
  exact mul_inv_eq_one.mp h

#print axioms globalGauges
#print axioms counts
end

/-! The two shorter octagon templates leave one involution. -/
def octagon (k : Nat) (t : Base) : List Edge :=
  let (x,y,z) := t
  let s := x ^^^ y
  let r := y ^^^ z
  let a := frame x y z
  let b := frame x y r
  let i := chart x y z
  if k == 0 then
    let u := x ^^^ z
    let c := frame x y (x ^^^ r)
    let d := frame x y u
    let j := chart y x r
    let l := chart x y u
    let m := chart y x z
    [(a,i),(i,b),(b,j),(j,c),(c,l),(l,d),(d,m),(m,a)]
  else
    let c := frame y s r
    let d := frame y s z
    let j := chart r x y
    let l := chart s y z
    let m := chart z x y
    [(a,i),(i,b),(b,j),(j,c),(c,l),(l,d),(d,m),(m,a)]

def cut : Edge := (42, 360)
def steps8 : List (Nat × Base × Nat) := [
  (0,(2,1,7),7),(0,(4,1,7),7),(0,(6,1,5),7),(0,(4,2,7),7),
  (1,(6,2,3),7),(1,(6,4,5),7),(1,(7,6,4),0),(1,(5,1,3),7),
  (0,(3,1,7),0),(0,(5,1,7),0),(1,(6,3,2),6),(0,(3,2,7),0),
  (0,(5,2,6),7),(0,(6,2,7),1),(0,(6,5,7),7),(1,(7,2,3),0),
  (0,(7,2,6),1),(0,(7,4,6),4),(1,(7,3,2),1),(0,(7,1,5),0),
  (1,(7,4,5),6),(0,(5,3,7),0),(0,(5,4,7),2),(0,(4,3,6),0),
  (0,(6,4,7),1),(0,(6,3,7),0),(0,(7,5,6),1),(0,(7,3,6),0)]
def positive : List Edge := [
  (42,360),(138,962),(162,1474),(44,616),(932,140),(100,616),
  (100,1700),(1474,224),(1806,140),(1876,148),(1842,176),(1806,138),
  (162,1842),(56,1432),(168,1432),(56,1128),(88,1128),(88,1688),
  (200,1688),(168,1896),(1896,200)]

def coeff (e : Edge) : ℤ :=
  (if positive.contains e then 1 else 0) -
  (if positive.contains e.swap then 1 else 0)

def degree : List Edge → ℤ
  | [] => 0
  | e :: r => coeff e + degree r

def validate8 (s : List Edge) : List (Nat × Base × Nat) → Bool
  | [] => edges.all (known s)
  | (k,t,i)::r =>
    let w := octagon k t
    let e := w[i]?.getD (0,0)
    basis t &&
    (w == w.take i ++ (e :: w.drop (i+1))) &&
    (degree w == 0) &&
    (w.take i).all (known s) &&
    (w.drop (i+1)).all (known s) &&
    validate8 (e :: s) r

def fibre (x : Nat) : List Base :=
  points.flatMap fun y =>
    (points.filter fun z => basis (x,y,z)).map fun z => (x,y,z)

def ordered := points.flatMap fibre

def oddTest (t : Base) : Bool :=
  let n := degree (decagon t)
  [1,-1,3,-3].contains n

def evenTest (k : Nat) (t : Base) : Bool :=
  let n := degree (octagon k t)
  [0,2,-2].contains n

theorem eight_certificate :
    validate8 (cut :: tree) steps8 = true ∧
    tree.all (fun e => coeff e == 0) = true ∧ coeff cut = 1 ∧
    basis (6,7,2) = true ∧ degree (octagon 0 (6,7,2)) = 2 ∧
    (octagon 0 (6,7,2)).all (known edges) = true := by
  decide +kernel

def tests (t : Base) : Bool :=
  (decagon t).all (known edges) && oddTest t && evenTest 0 t && evenTest 1 t

theorem fibre1 : (fibre 1).all tests = true := by decide +kernel
theorem fibre2 : (fibre 2).all tests = true := by decide +kernel
theorem fibre3 : (fibre 3).all tests = true := by decide +kernel
theorem fibre4 : (fibre 4).all tests = true := by decide +kernel
theorem fibre5 : (fibre 5).all tests = true := by decide +kernel
theorem fibre6 : (fibre 6).all tests = true := by decide +kernel
theorem fibre7 : (fibre 7).all tests = true := by decide +kernel

theorem parity_certificate :
    ordered.length = 168 ∧ ordered.all tests = true := by
  constructor
  · decide +kernel
  · simp only [ordered,points,List.flatMap_cons,List.flatMap_nil,List.all_append,
      fibre1,fibre2,fibre3,fibre4,fibre5,fibre6,fibre7, List.all_nil, Bool.and_true]

theorem memOrdered {t : Base} (h : basis t = true) : t ∈ ordered := by
  obtain ⟨x,y,z⟩ := t
  have b := h
  simp only [basis,Bool.and_eq_true,List.contains_iff_mem] at b
  exact List.mem_flatMap.mpr ⟨x,b.1.1.1.1.1.1,List.mem_flatMap.mpr
    ⟨y,b.1.1.1.1.1.2,List.mem_map.mpr ⟨z,List.mem_filter.mpr ⟨b.1.1.1.1.2,h⟩,rfl⟩⟩⟩

section
variable {G : Type*} [Group G]

def patternOf (h : G) (e : Edge) := h ^ coeff e

theorem patternReverse (h : G) (e : Edge) :
    patternOf h e.swap = (patternOf h e)⁻¹ := by
  have hs : coeff e.swap = -coeff e := by
    simp only [coeff,Prod.swap_swap]
    split <;> split <;> decide
  rw [patternOf,hs,zpow_neg,patternOf]

theorem patternWord (h : G) (s : List Edge) :
    word (patternOf h) s = h ^ degree s := by
  induction s with
  | nil => simp [word,degree]
  | cons e s ih => rw [word,ih,degree,zpow_add,patternOf]

theorem reverseChange {A : Edge → G} (rev : ∀ e, A e.swap = (A e)⁻¹)
    (v : Nat → G) (e : Edge) :
    change A v e.swap = (change A v e)⁻¹ := by
  simp [change,rev,mul_assoc]

theorem agree {A : Edge → G} (rev : ∀ e, A e.swap = (A e)⁻¹)
    {s : List Edge} {h : G} (hs : ∀ e ∈ s, A e = patternOf h e)
    (e : Edge) (u : known s e = true) : A e = patternOf h e := by
  simp only [known,Bool.or_eq_true,List.contains_iff_mem] at u
  rcases u with u|u
  · exact hs e u
  · have he := hs e.swap u
    rw [rev,patternReverse] at he
    exact inv_injective he

theorem wordAgree {A : Edge → G} (rev : ∀ e, A e.swap = (A e)⁻¹)
    {s : List Edge} {h : G} (hs : ∀ e ∈ s, A e = patternOf h e)
    (l : List Edge) (u : l.all (known s) = true) :
    word A l = word (patternOf h) l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.all_cons,Bool.and_eq_true] at u
    obtain ⟨ha,hl⟩ := u
    rw [word,word,agree rev hs a ha,ih hl]

theorem conjugate8 (A : Edge → G) (v : Nat → G) (k : Nat) (t : Base) :
    word (change A v) (octagon k t) =
    v (frame t.1 t.2.1 t.2.2) * word A (octagon k t) * (v (frame t.1 t.2.1 t.2.2))⁻¹ := by
  by_cases hk : k = 0 <;> simp [word,change,octagon,hk,mul_assoc]

theorem extend8 {A : Edge → G} (rev : ∀ e, A e.swap = (A e)⁻¹)
    (test : ∀ k t, basis t = true → word A (octagon k t) = 1)
    (h : G) (s : List Edge) (r : List (Nat × Base × Nat))
    (hs : ∀ e ∈ s, A e = patternOf h e) (ok : validate8 s r = true) :
    ∀ e ∈ edges, A e = patternOf h e := by
  induction r generalizing s with
  | nil => exact fun e he => agree rev hs e (List.all_eq_true.mp ok e he)
  | cons p r ih =>
    obtain ⟨k,t,i⟩ := p
    simp only [validate8,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨⟨ht,hw⟩,hd⟩,hl⟩,hr⟩,tail⟩ := ok
    apply ih _ _ tail
    intro e he
    rcases List.mem_cons.mp he with rfl|he
    · have hh : word A (octagon k t) = word (patternOf h) (octagon k t) := by
        rw [test k t ht, patternWord, hd, zpow_zero]
      rw [hw,wordAppend,wordAppend,word,word,wordAgree rev hs _ hl,
        wordAgree rev hs _ hr] at hh
      exact mul_right_cancel (mul_left_cancel hh)
    · exact hs e he

theorem normalForm {A : Edge → G} (rev : ∀ e, A e.swap = (A e)⁻¹)
    (test : ∀ k t, basis t = true → word A (octagon k t) = 1) :
    ∃ (v : Nat → G) (h : G), h ^ (2 : ℤ) = 1 ∧
      ∀ e ∈ edges, change A v e = patternOf h e := by
  obtain ⟨cert,tr,ct,ht,hd,hw⟩ := eight_certificate
  obtain ⟨v,hv⟩ := fitTree A tree tree_fresh
  let H := change A v cut
  have test' (k : Nat) (t : Base) (ht : basis t = true) :
      word (change A v) (octagon k t) = 1 := by
    rw [conjugate8,test k t ht,mul_one,mul_inv_cancel]
  have init : ∀ e ∈ cut :: tree, change A v e = patternOf H e := by
    intro e he
    rcases List.mem_cons.mp he with rfl|he
    · rw [patternOf, ct,zpow_one]
    · rw [hv e he,patternOf,beq_iff_eq.mp (List.all_eq_true.mp tr e he),zpow_zero]
  have all := extend8 (reverseChange rev v) test' H _ _ init cert
  refine ⟨v,H,?_,all⟩
  have u := wordAgree (reverseChange rev v) all _ hw
  rw [patternWord, hd, test' _ _ ht] at u
  exact u.symm

theorem simplifyEven {h : G} (h₂ : h ^ (2 : ℤ) = 1)
    (t : Base) (k : Nat) (ht : evenTest k t = true) :
    word (patternOf h) (octagon k t) = 1 := by
  rw [patternWord]
  simp only [evenTest,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with ht|ht|ht
  · rw [ht,zpow_zero]
  · rw [ht,h₂]
  · rw [ht,zpow_neg,h₂,inv_one]

theorem simplifyOdd {h : G} (h₂ : h ^ (2 : ℤ) = 1)
    (t : Base) (ht : oddTest t = true) :
    word (patternOf h) (decagon t) = h := by
  have hi : h⁻¹ = h := by
    rw [show (2:ℤ) = 1 + 1 from rfl, zpow_add, zpow_one] at h₂
    exact inv_eq_of_mul_eq_one_right h₂
  have h₃ : h ^ (3:ℤ) = h := by
    rw [show (3:ℤ) = 2+1 from rfl,zpow_add,h₂,zpow_one,one_mul]
  rw [patternWord]
  simp only [oddTest,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with ht|ht|ht|ht
  · rw [ht,zpow_one]
  · rw [ht,zpow_neg,zpow_one,hi]
  · rw [ht,h₃]
  · rw [ht,zpow_neg,h₃,hi]

/-- For every involution, the canonical connection passes both octagon tests
    and reads out that same involution around every translated decagon. -/
theorem involutionExample {h : G} (h₂ : h ^ (2 : ℤ) = 1)
    (t : Base) (ht : basis t = true) :
    (∀ k, word (patternOf h) (octagon k t) = 1) ∧
    word (patternOf h) (decagon t) = h := by
  have hb := List.all_eq_true.mp parity_certificate.2 t (memOrdered ht)
  simp only [tests,Bool.and_eq_true] at hb
  refine ⟨?_,simplifyOdd h₂ t hb.1.1.2⟩
  intro k
  by_cases hk : k = 0
  · exact hk.symm ▸ simplifyEven h₂ t 0 hb.1.2
  · rw [show octagon k t = octagon 1 t by simp [octagon,hk]]
    exact simplifyEven h₂ t 1 hb.2

/-- The residual operation is the same at all 168 ordered frames. -/
theorem commonInvolution {A : Edge → G} (rev : ∀ e, A e.swap = (A e)⁻¹)
    (test : ∀ k t, basis t = true → word A (octagon k t) = 1) :
    ∃ (v : Nat → G) (h : G), h ^ (2 : ℤ) = 1 ∧
      (∀ e ∈ edges, change A v e = patternOf h e) ∧
      ∀ t, basis t = true → word (change A v) (decagon t) = h := by
  obtain ⟨v,h,h₂,all⟩ := normalForm rev test
  refine ⟨v,h,h₂,all,fun t ht => ?_⟩
  have hb := List.all_eq_true.mp parity_certificate.2 t (memOrdered ht)
  simp only [tests,Bool.and_eq_true] at hb
  exact (wordAgree (reverseChange rev v) all _ hb.1.1.1).trans
    (involutionExample h₂ t ht).2

variable {X : Type*} [MulAction G X]

/-- A mark carried by every edge of one decagon is fixed by its word. -/
theorem wordFixes (A : Edge → G) (t : Base) (m : Nat → X)
    (hm : ∀ e ∈ decagon t, A e • m e.2 = m e.1) :
    let f := frame t.1 t.2.1 t.2.2
    word A (decagon t) • m f = m f := by
  simp only [decagon,List.mem_cons,List.not_mem_nil,or_false] at hm
  simp only [decagon,word,mul_smul,one_smul]
  repeat rw [hm (_,_) (by simp)]

theorem patternFixes {h : G} {x : X} (hf : h • x = x) (e : Edge) :
    patternOf h e • x = x := by
  have hi : h⁻¹ • x = x := by rw [← hf, inv_smul_smul, hf]
  simp only [patternOf,coeff]
  split <;> split
  · simp
  · simp [hf]
  · simp [hi]
  · simp

/-- Simultaneous gluing of local marks. Pick any mark m, an incident frame f,
    and an ordering whose decagon carries m. Equality along the chart edge
    survives after passing to the common gauges. No scalar assumption on h. -/
theorem markedGluing {A : Edge → G} (rev : ∀ e, A e.swap = (A e)⁻¹)
    (test : ∀ k t, basis t = true → word A (octagon k t) = 1) :
    ∃ v : Nat → G, ∀ (t : Base), basis t = true →
      ∀ (e : Edge), e ∈ edges → e.1 = frame t.1 t.2.1 t.2.2 →
      ∀ m : Nat → X, (∀ a ∈ decagon t, A a • m a.2 = m a.1) →
      A e • m e.2 = m e.1 → v e.1 • m e.1 = v e.2 • m e.2 := by
  obtain ⟨v,h,_,all,loops⟩ := commonInvolution rev test
  refine ⟨v, fun t ht e he heq m hm hm' => ?_⟩
  have hf : h • v e.1 • m e.1 = v e.1 • m e.1 := by
    rw [← loops t ht,conjugate,heq,mul_smul,inv_smul_smul,mul_smul,wordFixes A t m hm]
  have hz := patternFixes hf e.swap
  rw [patternReverse,← all e he,change,mul_inv_rev,inv_inv,mul_smul,
    mul_inv_rev,mul_smul,inv_smul_smul,← hm',inv_smul_smul] at hz
  rw [hm'] at hz
  exact hz.symm

/-- Even without symmetry of the input, one additional decagon identity
    suffices to turn the octagon tests into simultaneous strict gluing. -/
theorem oneMoreTest {A : Edge → G} (rev : ∀ e, A e.swap = (A e)⁻¹)
    (test : ∀ k t, basis t = true → word A (octagon k t) = 1)
    (one : word A (decagon (1,2,4)) = 1) :
    ∃ v : Nat → G, ∀ e ∈ edges, v e.1 * A e = v e.2 := by
  obtain ⟨v,h,_,all,loops⟩ := commonInvolution rev test
  have u := loops (1,2,4) (by decide +kernel)
  rw [conjugate,one,mul_one,mul_inv_cancel] at u
  refine ⟨v,fun e he => ?_⟩
  have z := all e he
  rw [patternOf,← u,one_zpow] at z
  exact mul_inv_eq_one.mp z

#print axioms commonInvolution
#print axioms involutionExample
#print axioms markedGluing
#print axioms oneMoreTest
end
end Graviterra.CycleGluing
