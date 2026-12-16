import TetraStereo.Combinatorics.GeoSliceTrianglePlane
namespace Zakharov.Slice

def shape (t x y : ℤ) :=
  if t = 0 then 0 ≤ x+y ∧ x+y ≤ 4 ∧ -2 ≤ x-y ∧ x-y ≤ 2
  else 0 ≤ y ∧ -2 ≤ t*x-y ∧ t*x+y ≤ 2+2*t

def params (t e k l : ℤ) :=
  if t = 0 then 0 ≤ e ∧ e ≤ 1 ∧ 0 ≤ k ∧ k ≤ 4 ∧ 0 ≤ l ∧ l ≤ 4
  else (t = 1 ∨ t = 2) ∧ 0 ≤ e ∧ e < t ∧ 0 ≤ k ∧ k ≤ 5+2*t ∧ l = 0

def region (t e k l x y z : ℤ) :=
  0 ≤ z ∧ z ≤ 2 ∧
  (z = 1 → shape t (2*x) (2*y)) ∧
  (z = 0 → if t = 0 then 0 ≤ x+y ∧ x+y ≤ k ∧ e ≤ x-y ∧ x-y ≤ l+e
    else 0 ≤ y ∧ e ≤ t*x-y ∧ t*x+y ≤ k) ∧
  (z = 2 → if t = 0 then 0 ≤ x+y ∧ x+y ≤ 4-k ∧ -2-e ≤ x-y ∧ x-y ≤ 2-l-e
    else 0 ≤ y ∧ -2-e ≤ t*x-y ∧ t*x+y ≤ 2+2*t-k)

instance (t e k l x y z : ℤ) : Decidable (region t e k l x y z) := by
  unfold region shape
  split <;> infer_instance

end Zakharov.Slice
