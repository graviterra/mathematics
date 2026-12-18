import TetraStereo.Combinatorics.LiftZFour

/-! Incidence constraints in the third dilate of the unit tetrahedron. -/
namespace Zakharov.Family.LiftZ.Eight
open Ten Finset Face Cover
variable {n : ℕ} {Y : Configuration (Fin n) 3} {a b c d : I}

def unit (a : I) (j : Fin 3) : ℤ := if a.val = j.val then 1 else 0
def ptV (a : I) : Point := fun j => 3 * unit a j
def ptO (a : I) : Point := fun j => 1 - unit a j
def ptX (a b : I) : Point := fun j => 2 * unit a j + unit b j
def hit (q p : Point) : ℕ := if p = q then 1 else 0
def wt (Y : Configuration (Fin n) 3) (q : Point) : ℕ := ∑ i, hit q (Y i)
def V (Y : Configuration (Fin n) 3) (a : I) := wt Y (ptV a)
def O (Y : Configuration (Fin n) 3) (a : I) := wt Y (ptO a)
def X (Y : Configuration (Fin n) 3) (a b : I) := wt Y (ptX a b)

def all (f : I → I → I → I → Point → Bool) :=
  ∀ a b c d : I, a≠b → a≠c → a≠d → b≠c → b≠d → c≠d →
    (model7.all (f a b c d)) = true
instance (f : I → I → I → I → Point → Bool) : Decidable (all f) := by
  unfold all
  infer_instance

theorem all.atSite {f} (h : all f) (hd : Distinct a b c d) {p : Point} (mem : p ∈ model7) :
    f a b c d p = true := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hd
  exact List.all_eq_true.mp (h a b c d h1 h2 h3 h4 h5 h6) _ mem

def line (p q : Point) : Ticket :=
  ⟨1,1,1,p,fun j _ => q j-p j,[![0],![1],![2],![3]]⟩

theorem cap (h : CutRules Y) (p : Point) : wt Y p ≤ 2 := by
  let t : Ticket := ⟨0,1,1,p,fun _ _ => 0,[![]]⟩
  have ht := h.1 t (by simp [Ticket.good,t])
  have eq (i) : t.hit (Y i) = true ↔ Y i = p := by
    simp [t,Ticket.hit,funext_iff]
  simp only [eq] at ht
  simpa [wt,hit,FourCover.cap,t] using ht

theorem lineCap (h : CutRules Y) (p q : Point) :
    (∑ i, if (line p q).hit (Y i) then 1 else 0) ≤ 4 := by
  simpa only [Finset.sum_boole,Nat.cast_id] using h.1 (line p q) (by simp [Ticket.good,line])

set_option maxHeartbeats 4000000 in
theorem edge (h : CutRules Y) (mem : ∀ i, Y i ∈ model7) (hd : Distinct a b c d) :
    V Y a + V Y b + X Y a b + X Y b a ≤ 4 := by
  have cert : all fun a b _ _ p => decide (
      hit (ptV a) p + hit (ptV b) p + hit (ptX a b) p + hit (ptX b a) p =
        if (line (ptV a) (ptX a b)).hit p then 1 else 0) := by decide +kernel
  refine le_trans (le_of_eq ?_) (lineCap h (ptV a) (ptX a b))
  simp only [V,X,wt,← sum_add_distrib]
  exact sum_congr rfl fun i _ => of_decide_eq_true (cert.atSite hd (mem i))

set_option maxHeartbeats 4000000 in
theorem middle (h : CutRules Y) (mem : ∀ i, Y i ∈ model7) (hd : Distinct a b c d) :
    X Y a b + X Y c b + O Y d ≤ 4 := by
  have cert : all fun a b c d p => decide (
      hit (ptX a b) p + hit (ptX c b) p + hit (ptO d) p =
        if (line (ptX a b) (ptO d)).hit p then 1 else 0) := by decide +kernel
  refine le_trans (le_of_eq ?_) (lineCap h (ptX a b) (ptO d))
  simp only [X,O,wt,← sum_add_distrib]
  exact sum_congr rfl fun i _ => of_decide_eq_true (cert.atSite hd (mem i))

assert_kernel_only cap
assert_kernel_only middle
assert_kernel_only edge
end Zakharov.Family.LiftZ.Eight
