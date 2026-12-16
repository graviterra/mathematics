import TetraStereo.Combinatorics.GeoColumnDet

/-!
# A certificate for the compact planar charts

Branch on whether one site occurs. In the absent branch remove the
site from the candidate list. In the present branch keep its label
available to certify a triangle. Leaves either give a width-two
direction or exhibit a strict integer barycenter in such a triangle.
-/
namespace Zakharov.Slice.Tiny
open Family
variable {m : ℕ} {b : Fin 3 → Row (Fin m)}

abbrev Pt := ℤ × ℤ

def det (o i j : Pt) := (i.1-o.1)*(j.2-o.2) - (i.2-o.2)*(j.1-o.1)

def test (o i j : Pt) (a c d u v : ℤ) : Bool :=
  let D := det o i j
  decide (0 < D ∧ D ≤ 18 ∧ 0 < a ∧ 0 < c ∧ 0 < d ∧ a+c+d = D ∧
      a*o.1+c*i.1+d*j.1 = D*u ∧ a*o.2+c*i.2+d*j.2 = D*v)

inductive Tree where
  | thin (x y r s t : ℤ)
  | hit (o i j : Pt) (a c d u v : ℤ)
  | cut (p : Pt) (left right : Tree)

def Tree.check (may must : List Pt) : Tree → Bool
  | .thin x y r s t => decide (x*t-y*s=1) && may.all fun p =>
      decide (0 ≤ x*p.1+y*p.2+r ∧ x*p.1+y*p.2+r ≤ 2)
  | .hit o i j a c d u v => decide (o ∈ must ∧ i ∈ must ∧ j ∈ must) &&
      (test o i j a c d u v && may.all fun r =>
        decide (det r i j ≤ 7*a ∧ det o r j ≤ 7*c ∧ det o i r ≤ 7*d))
  | .cut p l r => l.check (may.filter (· != p)) must && r.check may (p::must)

def Result (b : Fin 3 → Row (Fin m)) :=
  (∃ M : Move, M.ok ∧ ∀ i, 0 ≤ M.rows b 0 i ∧ M.rows b 0 i ≤ 2) ∨
    ∃ (o i j : Fin m) (a c d u v : ℤ), 0 < minor b o i j ∧ minor b o i j ≤ 18 ∧
      0 < a ∧ 0 < c ∧ 0 < d ∧ a+c+d = minor b o i j ∧
      a*b 0 o+c*b 0 i+d*b 0 j = minor b o i j*u ∧
      a*b 1 o+c*b 1 i+d*b 1 j = minor b o i j*v ∧
      ∀ r, minor b r i j ≤ 7*a ∧ minor b o r j ≤ 7*c ∧ minor b o i r ≤ 7*d

theorem Tree.sound (tree : Tree) (may must : List Pt)
    (inside : ∀ i, (b 0 i,b 1 i) ∈ may)
    (haveSite : ∀ p ∈ must, ∃ i, (b 0 i,b 1 i) = p)
    (ok : tree.check may must = true) : Result b := by
  induction tree generalizing may must with
  | thin x y r s t =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨unit,small⟩ := ok
    let M : Move := ⟨![![x,y,0],![s,t,0],![0,0,1]],![r,0,0],
      ![![t,-y,0],![-s,x,0],![0,0,1]]⟩
    refine Or.inl ⟨M,?_,fun i => ?_⟩
    · simp only [M,Move.ok,Bool.and_eq_true,decide_eq_true_eq]
      constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;>
        simp [Fin.sum_univ_succ] <;> first | ring1 | linear_combination unit
    · have h := List.all_eq_true.mp small _ (inside i)
      simp [M,Move.rows,Move.apply,Fin.sum_univ_succ] at h ⊢
      omega
  | hit o i j a c d u v =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨ho,hi,hj⟩,good,cap⟩ := ok
    obtain ⟨O,rfl⟩ := haveSite o ho
    obtain ⟨I,rfl⟩ := haveSite i hi
    obtain ⟨J,rfl⟩ := haveSite j hj
    simp only [test,decide_eq_true_eq] at good
    obtain ⟨pos,bound,ha,hc,hd,total,X,Y⟩ := good
    refine Or.inr ⟨O,I,J,a,c,d,u,v,pos,bound,ha,hc,hd,total,X,Y,fun r => ?_⟩
    exact of_decide_eq_true (List.all_eq_true.mp cap _ (inside r))
  | cut p l r ihl ihr =>
    simp only [check,Bool.and_eq_true] at ok
    by_cases seen : ∃ i, (b 0 i,b 1 i) = p
    · apply ihr _ _ inside _ ok.2
      intro q hq
      rcases List.mem_cons.mp hq with rfl|h
      · exact seen
      · exact haveSite q h
    · apply ihl _ _ _ haveSite ok.1
      intro i
      exact List.mem_filter.mpr ⟨inside i,by
        simp [show (b 0 i,b 1 i) ≠ p from fun e => seen ⟨i,e⟩]⟩

def candidates (k : Kind) : List Pt :=
  ((List.range 7).flatMap fun (i : ℕ) => (List.range 7).map fun (j : ℕ) => ((i:ℤ)-2,(j:ℤ)-2)).filter
    fun p => decide (accept k p.1 p.2)

theorem solve (k : Kind) (ne : k ≠ .strip) (mem : ∀ i, accept k (b 0 i) (b 1 i))
    (tree : Tree) (ok : tree.check (candidates k) [] = true) : Result b := by
  refine tree.sound _ _ (fun i => ?_) (by simp) ok
  obtain ⟨hx,hy⟩ := compact_box k ne (mem i)
  refine List.mem_filter.mpr ⟨?_,decide_eq_true (mem i)⟩
  apply List.mem_flatMap.mpr
  refine ⟨(b 0 i+2).toNat,List.mem_range.mpr (show (b 0 i+2).toNat < 7 by omega),?_⟩
  exact List.mem_map.mpr ⟨(b 1 i+2).toNat,List.mem_range.mpr (show (b 1 i+2).toNat < 7 by omega),
    Prod.ext (show ((b 0 i+2).toNat:ℤ)-2 = b 0 i by omega)
      (show ((b 1 i+2).toNat:ℤ)-2 = b 1 i by omega)⟩

assert_kernel_only Tree.sound
assert_kernel_only solve
end Zakharov.Slice.Tiny
