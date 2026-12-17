import TetraStereo.Combinatorics.GeoTinyMaskCheck

/-!
# Adapting a triangle to one distinguished label

The selected label can be used as an occupied vertex. At a non-strip
leaf, every remaining position for it has an explicit triangle with
three signed minors bounded above by three times the respective
barycentric numerators. The triangle can depend on this position.
-/
namespace Zakharov.Slice.PointMask
open Family
variable {m : ℕ} {b : Fin 3 → Row (Fin m)}

abbrev Pt := Tiny.Pt
abbrev candidates := Tiny.candidates
open Tiny (det)

structure Hit where
  o : Pt
  i : Pt
  j : Pt
  a : ℤ
  c : ℤ
  d : ℤ
  u : ℤ
  v : ℤ

def Hit.check (must : List Pt) (r : Pt) (h : Hit) : Bool :=
  (decide (h.o ∈ r::must ∧ h.i ∈ r::must ∧ h.j ∈ r::must) &&
    Tiny.test h.o h.i h.j h.a h.c h.d h.u h.v) &&
    decide (det r h.i h.j ≤ 3*h.a ∧ det h.o r h.j ≤ 3*h.c ∧ det h.o h.i r ≤ 3*h.d)

inductive Tree where
  | thin (x y r s t : ℤ)
  | hits (hs : List Hit)
  | cut (p : Pt) (left right : Tree)

def Tree.check (may must : List Pt) : Tree → Bool
  | .thin x y r s t => decide (x*t-y*s=1) && may.all fun p =>
      decide (0 ≤ x*p.1+y*p.2+r ∧ x*p.1+y*p.2+r ≤ 2)
  | .hits hs => may.all fun r => hs.any (Hit.check must r)
  | .cut p l r => l.check (may.filter (· != p)) must && r.check may (p::must)

def Result (b : Fin 3 → Row (Fin m)) (r : Fin m) :=
  (∃ M : Move, M.ok ∧ ∀ i, 0 ≤ M.rows b 0 i ∧ M.rows b 0 i ≤ 2) ∨
    ∃ (o i j : Fin m) (a c d u v : ℤ), 0 < minor b o i j ∧ minor b o i j ≤ 18 ∧
      0 < a ∧ 0 < c ∧ 0 < d ∧ a+c+d = minor b o i j ∧
      a*b 0 o+c*b 0 i+d*b 0 j = minor b o i j*u ∧
      a*b 1 o+c*b 1 i+d*b 1 j = minor b o i j*v ∧
      minor b r i j ≤ 3*a ∧ minor b o r j ≤ 3*c ∧ minor b o i r ≤ 3*d

theorem Tree.sound (tree : Tree) (may must : List Pt)
    (inside : ∀ i, (b 0 i,b 1 i) ∈ may)
    (haveSite : ∀ p ∈ must, ∃ i, (b 0 i,b 1 i) = p)
    (ok : tree.check may must = true) (t : Fin m) : Result b t := by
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
  | hits hs =>
    simp only [check] at ok
    obtain ⟨⟨o,i,j,a,c,d,u,v⟩,_,hit⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok _ (inside t))
    have haveMore : ∀ p ∈ (b 0 t,b 1 t)::must, ∃ i, (b 0 i,b 1 i) = p := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl|h
      · exact ⟨t,rfl⟩
      · exact haveSite p h
    simp only [Hit.check,Bool.and_eq_true,Tiny.test,decide_eq_true_eq] at hit
    obtain ⟨⟨⟨ho,hi,hj⟩,good⟩,cap⟩ := hit
    obtain ⟨O,rfl⟩ := haveMore o ho
    obtain ⟨I,rfl⟩ := haveMore i hi
    obtain ⟨J,rfl⟩ := haveMore j hj
    obtain ⟨pos,bound,ha,hc,hd,total,X,Y⟩ := good
    exact Or.inr ⟨O,I,J,a,c,d,u,v,pos,bound,ha,hc,hd,total,X,Y,cap⟩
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

theorem solve (k : Kind) (ne : k ≠ .strip) (mem : ∀ i, accept k (b 0 i) (b 1 i))
    (tree : Tree) (ok : tree.check (candidates k) [] = true) (r : Fin m) : Result b r := by
  refine tree.sound _ _ (fun i => ?_) (by simp) ok r
  obtain ⟨hx,hy⟩ := compact_box k ne (mem i)
  refine List.mem_filter.mpr ⟨?_,decide_eq_true (mem i)⟩
  apply List.mem_flatMap.mpr
  refine ⟨(b 0 i+2).toNat,List.mem_range.mpr (show (b 0 i+2).toNat < 7 by omega),?_⟩
  exact List.mem_map.mpr ⟨(b 1 i+2).toNat,List.mem_range.mpr (show (b 1 i+2).toNat < 7 by omega),
    Prod.ext (show ((b 0 i+2).toNat:ℤ)-2 = b 0 i by omega)
      (show ((b 1 i+2).toNat:ℤ)-2 = b 1 i by omega)⟩

assert_kernel_only Tree.sound
assert_kernel_only solve
end Zakharov.Slice.PointMask
