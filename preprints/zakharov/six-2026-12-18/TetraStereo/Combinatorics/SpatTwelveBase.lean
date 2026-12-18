import TetraStereo.Combinatorics.SpatProject

/-!
# Three line populations for model 12

Five sites are forced. The remaining arrays split into three horizontal
lines with masses two, four and four, constrained by the base moment.
-/
namespace Zakharov.Family.SpatialLift.Twelve
open Ten ModelFilter

set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

abbrev A := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ

def listA : List A := [(0, 0, 0, 0, 0, 0, 2), (0, 0, 0, 0, 0, 1, 1), (0, 0, 0, 0, 0, 2, 0), (0, 0, 0, 0, 1, 0, 1), (0, 0, 0, 0, 1, 1, 0), (0, 0, 0, 0, 2, 0, 0), (0, 0, 0, 1, 0, 0, 1), (0, 0, 0, 1, 0, 1, 0), (0, 0, 0, 1, 1, 0, 0), (0, 0, 0, 2, 0, 0, 0), (0, 0, 1, 0, 0, 0, 1), (0, 0, 1, 0, 0, 1, 0), (0, 0, 1, 0, 1, 0, 0), (0, 0, 1, 1, 0, 0, 0), (0, 0, 2, 0, 0, 0, 0), (0, 1, 0, 0, 0, 0, 1), (0, 1, 0, 0, 0, 1, 0), (0, 1, 0, 0, 1, 0, 0), (0, 1, 0, 1, 0, 0, 0), (0, 1, 1, 0, 0, 0, 0), (0, 2, 0, 0, 0, 0, 0), (1, 0, 0, 0, 0, 0, 1), (1, 0, 0, 0, 0, 1, 0), (1, 0, 0, 0, 1, 0, 0), (1, 0, 0, 1, 0, 0, 0), (1, 0, 1, 0, 0, 0, 0), (1, 1, 0, 0, 0, 0, 0), (2, 0, 0, 0, 0, 0, 0)]

theorem inA {x0 x1 x2 x3 x4 x5 x6 : ℤ}
    (h0 : 0 ≤ x0 ∧ x0 ≤ 2) (h1 : 0 ≤ x1 ∧ x1 ≤ 2) (h2 : 0 ≤ x2 ∧ x2 ≤ 2) (h3 : 0 ≤ x3 ∧ x3 ≤ 2) (h4 : 0 ≤ x4 ∧ x4 ≤ 2) (h5 : 0 ≤ x5 ∧ x5 ≤ 2) (h6 : 0 ≤ x6 ∧ x6 ≤ 2)
    (total : x0+x1+x2+x3+x4+x5+x6 = 2) : (x0,x1,x2,x3,x4,x5,x6) ∈ listA := by
  have all : ∀ x0 x1 x2 x3 x4 x5 x6 : Fin 3,
      x0.val+x1.val+x2.val+x3.val+x4.val+x5.val+x6.val = 2 →
      ((x0.val:ℤ),(x1.val:ℤ),(x2.val:ℤ),(x3.val:ℤ),(x4.val:ℤ),(x5.val:ℤ),(x6.val:ℤ)) ∈ listA := by decide +kernel
  have hit := all ⟨x0.toNat,by omega⟩ ⟨x1.toNat,by omega⟩ ⟨x2.toNat,by omega⟩ ⟨x3.toNat,by omega⟩ ⟨x4.toNat,by omega⟩ ⟨x5.toNat,by omega⟩ ⟨x6.toNat,by omega⟩
  simp only [ Int.toNat_of_nonneg h0.1,Int.toNat_of_nonneg h1.1,Int.toNat_of_nonneg h2.1,Int.toNat_of_nonneg h3.1,Int.toNat_of_nonneg h4.1,Int.toNat_of_nonneg h5.1,Int.toNat_of_nonneg h6.1 ] at hit
  exact hit (by omega)

abbrev B := ℤ × ℤ × ℤ × ℤ

def listB : List B := [(0, 0, 2, 2), (0, 1, 1, 2), (0, 1, 2, 1), (0, 2, 0, 2), (0, 2, 1, 1), (0, 2, 2, 0), (1, 0, 1, 2), (1, 0, 2, 1), (1, 1, 0, 2), (1, 1, 1, 1), (1, 1, 2, 0), (1, 2, 0, 1), (1, 2, 1, 0), (2, 0, 0, 2), (2, 0, 1, 1), (2, 0, 2, 0), (2, 1, 0, 1), (2, 1, 1, 0), (2, 2, 0, 0)]

theorem inB {x0 x1 x2 x3 : ℤ}
    (h0 : 0 ≤ x0 ∧ x0 ≤ 2) (h1 : 0 ≤ x1 ∧ x1 ≤ 2) (h2 : 0 ≤ x2 ∧ x2 ≤ 2) (h3 : 0 ≤ x3 ∧ x3 ≤ 2)
    (total : x0+x1+x2+x3 = 4) : (x0,x1,x2,x3) ∈ listB := by
  have all : ∀ x0 x1 x2 x3 : Fin 3,
      x0.val+x1.val+x2.val+x3.val = 4 →
      ((x0.val:ℤ),(x1.val:ℤ),(x2.val:ℤ),(x3.val:ℤ)) ∈ listB := by decide +kernel
  have hit := all ⟨x0.toNat,by omega⟩ ⟨x1.toNat,by omega⟩ ⟨x2.toNat,by omega⟩ ⟨x3.toNat,by omega⟩
  simp only [ Int.toNat_of_nonneg h0.1,Int.toNat_of_nonneg h1.1,Int.toNat_of_nonneg h2.1,Int.toNat_of_nonneg h3.1 ] at hit
  exact hit (by omega)

abbrev C := ℤ × ℤ × ℤ × ℤ × ℤ

def listC : List C := [(0, 0, 0, 2, 2), (0, 0, 1, 1, 2), (0, 0, 1, 2, 1), (0, 0, 2, 0, 2), (0, 0, 2, 1, 1), (0, 0, 2, 2, 0), (0, 1, 0, 1, 2), (0, 1, 0, 2, 1), (0, 1, 1, 0, 2), (0, 1, 1, 1, 1), (0, 1, 1, 2, 0), (0, 1, 2, 0, 1), (0, 1, 2, 1, 0), (0, 2, 0, 0, 2), (0, 2, 0, 1, 1), (0, 2, 0, 2, 0), (0, 2, 1, 0, 1), (0, 2, 1, 1, 0), (0, 2, 2, 0, 0), (1, 0, 0, 1, 2), (1, 0, 0, 2, 1), (1, 0, 1, 0, 2), (1, 0, 1, 1, 1), (1, 0, 1, 2, 0), (1, 0, 2, 0, 1), (1, 0, 2, 1, 0), (1, 1, 0, 0, 2), (1, 1, 0, 1, 1), (1, 1, 0, 2, 0), (1, 1, 1, 0, 1), (1, 1, 1, 1, 0), (1, 1, 2, 0, 0), (1, 2, 0, 0, 1), (1, 2, 0, 1, 0), (1, 2, 1, 0, 0), (2, 0, 0, 0, 2), (2, 0, 0, 1, 1), (2, 0, 0, 2, 0), (2, 0, 1, 0, 1), (2, 0, 1, 1, 0), (2, 0, 2, 0, 0), (2, 1, 0, 0, 1), (2, 1, 0, 1, 0), (2, 1, 1, 0, 0), (2, 2, 0, 0, 0)]

theorem inC {x0 x1 x2 x3 x4 : ℤ}
    (h0 : 0 ≤ x0 ∧ x0 ≤ 2) (h1 : 0 ≤ x1 ∧ x1 ≤ 2) (h2 : 0 ≤ x2 ∧ x2 ≤ 2) (h3 : 0 ≤ x3 ∧ x3 ≤ 2) (h4 : 0 ≤ x4 ∧ x4 ≤ 2)
    (total : x0+x1+x2+x3+x4 = 4) : (x0,x1,x2,x3,x4) ∈ listC := by
  have all : ∀ x0 x1 x2 x3 x4 : Fin 3,
      x0.val+x1.val+x2.val+x3.val+x4.val = 4 →
      ((x0.val:ℤ),(x1.val:ℤ),(x2.val:ℤ),(x3.val:ℤ),(x4.val:ℤ)) ∈ listC := by decide +kernel
  have hit := all ⟨x0.toNat,by omega⟩ ⟨x1.toNat,by omega⟩ ⟨x2.toNat,by omega⟩ ⟨x3.toNat,by omega⟩ ⟨x4.toNat,by omega⟩
  simp only [ Int.toNat_of_nonneg h0.1,Int.toNat_of_nonneg h1.1,Int.toNat_of_nonneg h2.1,Int.toNat_of_nonneg h3.1,Int.toNat_of_nonneg h4.1 ] at hit
  exact hit (by omega)

def pack (a : A) (b : B) (c : C) : List ℤ :=
  [a.1,b.1,2,c.1,2,0,2,a.2.1,b.2.1,c.2.1,2,1,a.2.2.1,b.2.2.1,c.2.2.1,0,a.2.2.2.1,b.2.2.2,c.2.2.2.1,a.2.2.2.2.1,c.2.2.2.2,a.2.2.2.2.2.1,a.2.2.2.2.2.2]

def ac (a : A) (c : C) :=
  decide (c.2.2.1+a.2.2.2.1 ≤ 1 ∧ a.2.1+c.2.1 ≤ 3 ∧ c.2.2.2.1+a.2.2.2.2.2.1 ≤ 3 ∧
    3 ∣ 1*a.2.1+2*a.2.2.1+3*a.2.2.2.1+4*a.2.2.2.2.1+5*a.2.2.2.2.2.1+6*a.2.2.2.2.2.2+1*c.2.1+2*c.2.2.1+3*c.2.2.2.1+4*c.2.2.2.2+1)

def abc (a : A) (b : B) (c : C) :=
  decide (a.1+b.1+c.1 ≤ 2 ∧ a.2.2.2.2.2.2+b.2.2.2+c.2.2.2.2 ≤ 2 ∧
    b.2.1+a.2.2.1 ≤ 2 ∧ b.2.2.1+a.2.2.2.2.1 ≤ 2)

def Source (xs : List ℤ) :=
  ∃ a ∈ listA, ∃ c ∈ listC, ac a c ∧ ∃ b ∈ listB, abc a b c ∧ xs = pack a b c

end Zakharov.Family.SpatialLift.Twelve
