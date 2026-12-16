import TetraStereo.Combinatorics.GeoActualLarge
import TetraStereo.Combinatorics.GeoLineCap

/-! The raw centered line cap allows (3,3,3), unlike the earlier
  three-level test. To avoid a structural classification of all nines,
  we account for the extra unit in three exceptional columns. -/
namespace Zakharov.Actual
open Face Face.Chart

def Lines (X : Face.Chart) := ∀ i j k l, Distinct i j k l →
  (X.o l).val ≤ Cover.limit (X.x i j) (X.x k j)

theorem simple {X : Face.Chart} (h : Lines X) {i j k l : I} (hd : Distinct i j k l) :
    Simple (X.face i j k l) := by
  have lim (x y c : Fin 5) (h : c.val ≤ Cover.limit x y) :
      x.val+y.val+c.val ≤ 9 := by
    unfold Cover.limit at h
    split at h <;> omega
  exact ⟨lim _ _ _ (h k i j l (by unfold Distinct at *;grind)),lim _ _ _
    (h k j i l (by unfold Distinct at *;grind)),lim _ _ _ (h i k j l (by unfold Distinct at *;grind))⟩

def excess (s x y z a b c : ℕ) : Prop :=
  (s ≤ 42 ∨ (s=43 ∧ a+b+c=11)) ∧
    (s=43 → a=3 → y+z=6) ∧ (s=43 → b=3 → x+z=6) ∧ (s=43 → c=3 → x+y=6)

instance (s x y z a b c : ℕ) : Decidable (excess s x y z a b c) := by unfold excess; infer_instance

set_option maxHeartbeats 4000000 in
theorem col : ∀ x y z a b c : Fin 5,
    a.val ≤ Cover.limit y z → b.val ≤ Cover.limit x z → c.val ≤ Cover.limit x y →
    10 ≤ a.val+b.val+c.val →
    excess (3*(x.val+y.val+z.val)+2*(a.val+b.val+c.val)) x y z a b c := by decide +kernel

variable {X : Face.Chart}

def score (X : Face.Chart) (i k l j : I) :=
   3*((X.x i j).val+(X.x k j).val+(X.x l j).val) +
    2*((X.o i).val+(X.o k).val+(X.o l).val)

theorem column (h : Lines X) {i k l j : I} (hd : Distinct i k l j)
    (hc : 10 ≤ (X.o i).val + (X.o k).val + (X.o l).val) :
    excess (score X i k l j) (X.x i j) (X.x k j) (X.x l j) (X.o i) (X.o k) (X.o l) :=
  col _ _ _ _ _ _ (h _ _ _ _ (by unfold Distinct at *;grind))
    (h _ _ _ _ (by unfold Distinct at *;grind)) (h _ _ _ _ (by unfold Distinct at *;grind)) hc

theorem forced {a b c d : Fin 5} {w x y z : ℕ}
    (h0 : w≤42 ∨ w=43 ∧ b.val+c.val+d.val=11)
    (h1 : x≤42 ∨ x=43 ∧ a.val+c.val+d.val=11)
    (h2 : y≤42 ∨ y=43 ∧ a.val+b.val+d.val=11)
    (h3 : z≤42 ∨ z=43 ∧ a.val+b.val+c.val=11)
    (lo : 171 ≤ w+x+y+z) :
    (a.val=3 ∧ x=43 ∧ y=43 ∧ z=43) ∨ (b.val=3 ∧ w=43 ∧ y=43 ∧ z=43) ∨
    (c.val=3 ∧ w=43 ∧ x=43 ∧ z=43) ∨ (d.val=3 ∧ w=43 ∧ x=43 ∧ y=43) := by
  rcases h0 with h0|h0 <;> rcases h1 with h1|h1 <;>
    rcases h2 with h2|h2 <;> rcases h3 with h3|h3 <;> omega

assert_kernel_only column
assert_kernel_only forced
end Zakharov.Actual
