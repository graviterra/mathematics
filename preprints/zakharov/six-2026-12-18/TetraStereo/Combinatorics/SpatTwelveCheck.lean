import TetraStereo.Combinatorics.SpatTwelveCodes

/-!
# Filter before taking triples

A and C determine the projected populations on the base plane. Check
the rest of the model on the rows that survive those tests.
-/
namespace Zakharov.Family.SpatialLift.Twelve
open Ten ModelFilter

set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

def weak : List ℤ → List ℤ → Bool
| [],[] => true
| i::x,j::y => (i == 0 || i == j) && weak x y
| _,_ => false

theorem passes_part {s : Sites} {x y : List ℤ} {r : Form4}
    (h : weak x y) (p : passes s y F r) : passes s x F r := by
  unfold passes at *
  simp only [Bool.and_eq_true] at p ⊢
  refine ⟨p.1,?_⟩
  replace p := p.2
  induction s generalizing x y with
  | nil => simp
  | cons u s ih =>
    cases x with
    | nil => simp
    | cons i x =>
      cases y with
      | nil => simp [weak] at h
      | cons j y =>
        simp only [weak,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
        simp only [List.zip_cons_cons,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at p ⊢
        refine ⟨?_,ih h.2 p.2⟩
        rcases h.1 with e|e
        · left;exact le_of_eq e
        · rw [e]; exact p.1

def zA : A := (0,0,0,0,0,0,0)
def zB : B := (0,0,0,0)
def zC : C := (0,0,0,0,0)

def rowsAC (a : A) (c : C) :=
  (eligible model11 (pack a zB zC) F).filter (passes model11 (pack zA zB c) F)

theorem rows_ok {r : Form4} {a : A} {b : B} {c : C}
    (h : r ∈ eligible model11 (pack a b c) F) :
    r ∈ rowsAC a c ∧ passes model11 (pack zA b zC) F r := by
  obtain ⟨hr,hp⟩ := List.mem_filter.mp h
  refine ⟨List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hr,passes_part ?_ hp⟩,passes_part ?_ hp⟩,
    passes_part ?_ hp⟩ <;> simp [pack,weak,zA,zB,zC]

def digit (r t : Form4) (p : Point) :=
  let n := fun (u v : ℤ) => if F r p = u ∧ F t p = v then (1:ℤ) else 0
  n 3 0+5*(n 2 1+5*(n 1 2+5*(n 0 3+5*(n 2 0+5*(n 1 1+5*(n 0 2+5*(n 1 0+5*(n 0 1+5*n 0 0))))))))

theorem digit_ok (s : Sites) (x : List ℤ) (r t : Form4) :
    value s x (digit r t) = code s x F r t := by
  induction s generalizing x with
  | nil => simp [value,code,projected]
  | cons p s ih =>
    cases x with
    | nil => simp [value,code,projected]
    | cons i x =>
      have h := ih x
      simp only [code,projected,value,List.zip_cons_cons,List.map_cons,List.sum_cons] at h ⊢
      change i*digit r t p + _ = _
      unfold digit at *
      linear_combination h

def fast (a : A) := listC.all fun c => !ac a c ||
  let L := rowsAC a c
  L.all fun r => L.all fun t => !(L.any fun u => LiftZ.adds r t u) ||
    listB.all fun b => !abc a b c ||
      let test := passes model11 (pack zA b zC) F
      !test r || !test t || !(L.any fun u => LiftZ.adds r t u && test u) ||
        codes.contains (value model11 (pack a b c) (digit r t)).toNat

theorem fast_sound {a : A} {c : C} {b : B}
    (test : fast a) (hc : c ∈ listC) (hb : b ∈ listB)
    (h : ac a c) (k : abc a b c) :
    checking model11 (pack a b c) F codes := by
  have fil := List.all_eq_true.mp test c hc
  simp only [h,Bool.not_true,Bool.false_or] at fil
  apply List.all_eq_true.mpr
  intro r hr
  apply List.all_eq_true.mpr
  intro t ht
  obtain ⟨rf,rp⟩ := rows_ok hr
  obtain ⟨tf,tp⟩ := rows_ok ht
  have pair := List.all_eq_true.mp (List.all_eq_true.mp fil r rf) t tf
  by_cases e : (eligible model11 (pack a b c) F).any (fun u => LiftZ.adds r t u) = true
  · obtain ⟨u,hu,hu'⟩ := List.any_eq_true.mp e
    obtain ⟨uf,up⟩ := rows_ok hu
    have a1 : (rowsAC a c).any (fun u => LiftZ.adds r t u) = true :=
      List.any_eq_true.mpr ⟨u,uf,hu'⟩
    have a2 : (rowsAC a c).any (fun u => LiftZ.adds r t u &&
        passes model11 (pack zA b zC) F u) = true :=
      List.any_eq_true.mpr ⟨u,uf,by simp [hu',up]⟩
    simp only [a1,Bool.not_true,Bool.false_or] at pair
    have v := List.all_eq_true.mp pair b hb
    simp only [k,rp,tp,a2,digit_ok,Bool.not_true,Bool.false_or] at v
    rw [Bool.or_eq_true]; exact .inr v
  · rw [Bool.or_eq_true]; exact .inl (by simp [e])

end Zakharov.Family.SpatialLift.Twelve
