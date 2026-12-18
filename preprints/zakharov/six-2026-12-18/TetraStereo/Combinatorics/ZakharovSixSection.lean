import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Three levels on the cube with six square centers

For the nineteen- and twenty-label cube cases of `docs/papers/zakharov-descent/section19.md`,
the inputs here are point and diagonal capacities and equations for the averages of
an affine reading on the cube. The classification reducing a hollow spatial
projection to this model is a separate input.
-/

namespace Zakharov.Six.Section

/-- The blue vertex of index i is opposite the red vertex of index i.
Faces are ordered by the red pair 01, 02, 03, 12, 13, 23. -/
@[ext] structure Table where
  red : Fin 4 → ℕ
  blue : Fin 4 → ℕ
  center : Fin 6 → ℕ

def redPair (r : Fin 4 → ℕ) : Fin 6 → ℕ :=
  ![r 0 + r 1, r 0 + r 2, r 0 + r 3, r 1 + r 2, r 1 + r 3, r 2 + r 3]

def bluePair (b : Fin 4 → ℕ) : Fin 6 → ℕ :=
  ![b 2 + b 3, b 1 + b 3, b 1 + b 2, b 0 + b 3, b 0 + b 2, b 0 + b 1]

def four (r : Fin 4 → ℕ) := r 0 + r 1 + r 2 + r 3

def six (m : Fin 6 → ℕ) := m 0 + m 1 + m 2 + m 3 + m 4 + m 5

def Table.total (n : Table) := four n.red + four n.blue + six n.center

/-- Point caps are needed only at the centers. -/
def Caps (n : Table) : Prop :=
  ∀ j, n.center j ≤ 2 ∧ redPair n.red j + n.center j ≤ 4 ∧
    bluePair n.blue j + n.center j ≤ 4

def standard : Table := ⟨fun _ => 1, fun _ => 1, fun _ => 2⟩

variable {n t : Table}

private theorem four_le {a b c d : ℕ}
    (h₀ : a+b ≤ 2) (h₁ : a+c ≤ 2) (h₂ : a+d ≤ 2)
    (h₃ : b+c ≤ 2) (h₄ : b+d ≤ 2) (h₅ : c+d ≤ 2) :
    a+b+c+d ≤ 4 ∧ (a+b+c+d = 4 → a=1 ∧ b=1 ∧ c=1 ∧ d=1) := by omega

private theorem center_caps (hn : Caps n) (hm : n.total = 20) :
    ∀ i, n.center i = 2 := by
  obtain ⟨p₀, r₀, b₀⟩ := hn 0
  obtain ⟨p₁, r₁, b₁⟩ := hn 1
  obtain ⟨p₂, r₂, b₂⟩ := hn 2
  obtain ⟨p₃, r₃, b₃⟩ := hn 3
  obtain ⟨p₄, r₄, b₄⟩ := hn 4
  obtain ⟨p₅, r₅, b₅⟩ := hn 5
  simp [redPair, bluePair] at r₀ r₁ r₂ r₃ r₄ r₅ b₀ b₁ b₂ b₃ b₄ b₅
  have hc : 12 ≤ six n.center := by
    unfold Table.total four six at *
    linarith only [hm, r₀, r₁, r₂, r₃, r₄, r₅, b₀, b₁, b₂, b₃, b₄, b₅]
  clear r₀ r₁ r₂ r₃ r₄ r₅ b₀ b₁ b₂ b₃ b₄ b₅
  unfold six at hc
  intro i
  fin_cases i <;> simp <;> omega

/-- Equality in the incidence bound forces a single load table. -/
theorem incidence (hn : Caps n) (hm : n.total = 20) : n = standard := by
  have hc := center_caps hn hm
  have hr : ∀ j, redPair n.red j ≤ 2 := fun j => by
    have := (hn j).2.1
    rw [hc j] at this
    omega
  have hb : ∀ j, bluePair n.blue j ≤ 2 := fun j => by
    have := (hn j).2.2
    rw [hc j] at this
    omega
  obtain ⟨lr, er⟩ := four_le (a := n.red 0) (b := n.red 1) (c := n.red 2) (d := n.red 3)
    (hr 0) (hr 1) (hr 2) (hr 3) (hr 4) (hr 5)
  obtain ⟨lb, eb⟩ := four_le (a := n.blue 0) (b := n.blue 1) (c := n.blue 2) (d := n.blue 3)
    (hb 5) (hb 4) (hb 3) (hb 2) (hb 1) (hb 0)
  simp only [Table.total, four, six, hc] at hm
  obtain ⟨r₀, r₁, r₂, r₃⟩ := er (by omega)
  obtain ⟨b₀, b₁, b₂, b₃⟩ := eb (by omega)
  apply Table.ext
  · funext i
    fin_cases i <;> simp [standard, r₀, r₁, r₂, r₃]
  · funext i
    fin_cases i <;> simp [standard, b₀, b₁, b₂, b₃]
  · exact funext hc

/-- Evaluation on either diagonal gives twice the reading at the center. -/
def Midpoints (t : Table) : Prop :=
  ∀ j, redPair t.red j = 2 * t.center j ∧ bluePair t.blue j = 2 * t.center j

def profile (n t : Table) (k : ℕ) : ℕ :=
  four (fun i => if t.red i = k then n.red i else 0) +
  four (fun i => if t.blue i = k then n.blue i else 0) +
  six (fun i => if t.center i = k then n.center i else 0)

private def complete (a b c d : ℕ) : Table :=
  let r : Fin 4 → ℕ := ![a, b, c, d]
  ⟨r, fun i => (four r - 2 * r i) / 2, fun j => redPair r j / 2⟩

/-- The four red readings determine all fourteen readings, including integrality
constraints. -/
private theorem reconstruct (ht : Midpoints t) :
    t = complete (t.red 0) (t.red 1) (t.red 2) (t.red 3) := by
  obtain ⟨r₀, b₀⟩ := ht 0
  obtain ⟨r₁, b₁⟩ := ht 1
  obtain ⟨r₂, b₂⟩ := ht 2
  obtain ⟨r₃, b₃⟩ := ht 3
  obtain ⟨r₄, b₄⟩ := ht 4
  obtain ⟨r₅, b₅⟩ := ht 5
  simp [redPair, bluePair] at r₀ r₁ r₂ r₃ r₄ r₅ b₀ b₁ b₂ b₃ b₄ b₅
  apply Table.ext
  · funext i
    fin_cases i <;> rfl
  · funext i
    fin_cases i <;> simp [complete, four] <;> omega
  · funext j
    fin_cases j <;> simp [complete, redPair] <;> omega

/-- The eighty-one red quadruples include all possible affine readings.
The midpoint equations enforce parity before any populations are counted. -/
private theorem readings :
    ∀ a b c d : Fin 3, let t := complete a b c d
    (∀ j, redPair t.red j = 2 * t.center j ∧ bluePair t.blue j = 2 * t.center j) →
    (∀ i, t.blue i ≤ 2) →
    0 < profile standard t 0 → 0 < profile standard t 2 →
    profile standard t 0 = 6 ∧ profile standard t 1 = 8 ∧ profile standard t 2 = 6 := by
  decide +kernel

/-- On the cube model a reading with three levels has masses six, eight and
six. We use only the two extreme levels being attained. -/
theorem twenty_cube (hn : Caps n) (hm : n.total = 20) (ht : Midpoints t)
    (hr : ∀ i, t.red i ≤ 2) (hb : ∀ i, t.blue i ≤ 2)
    (h₀ : 0 < profile n t 0) (h₂ : 0 < profile n t 2) :
    profile n t 0 = 6 ∧ profile n t 1 = 8 ∧ profile n t 2 = 6 := by
  rw [incidence hn hm] at h₀ h₂ ⊢
  let q (j : Fin 4) : Fin 3 := ⟨t.red j, Nat.lt_succ_of_le (hr j)⟩
  have e : complete (q 0) (q 1) (q 2) (q 3) = t := (reconstruct ht).symm
  have h := readings (q 0) (q 1) (q 2) (q 3)
  dsimp only at h
  rw [e] at h
  exact h ht hb h₀ h₂

/-- Sum the six diagonals incident to an antipodal pair. Every site counts
once, with two extra copies of the chosen vertices. -/
theorem opposite_cap (hn : Caps n) (hm : 19 ≤ n.total) (i : Fin 4) :
    n.red i + n.blue i ≤ 2 := by
  obtain ⟨_, r₀, b₀⟩ := hn 0
  obtain ⟨_, r₁, b₁⟩ := hn 1
  obtain ⟨_, r₂, b₂⟩ := hn 2
  obtain ⟨_, r₃, b₃⟩ := hn 3
  obtain ⟨_, r₄, b₄⟩ := hn 4
  obtain ⟨_, r₅, b₅⟩ := hn 5
  simp [redPair, bluePair] at r₀ r₁ r₂ r₃ r₄ r₅ b₀ b₁ b₂ b₃ b₄ b₅
  have he : n.total + 2 * (n.red i + n.blue i) ≤ 24 := by
    unfold Table.total four six
    fin_cases i <;> simp
    · linarith only [r₀, r₁, r₂, b₃, b₄, b₅]
    · linarith only [r₀, r₃, r₄, b₁, b₂, b₅]
    · linarith only [r₁, r₃, r₅, b₀, b₂, b₄]
    · linarith only [r₂, r₄, r₅, b₀, b₁, b₃]
  omega

private theorem center_lower (hn : Caps n) (hm : 19 ≤ n.total) :
    11 ≤ six n.center := by
  have h₀ := opposite_cap hn hm 0
  have h₁ := opposite_cap hn hm 1
  have h₂ := opposite_cap hn hm 2
  have h₃ := opposite_cap hn hm 3
  unfold Table.total four at hm
  omega

private theorem four_caps (hn : Caps n) (hm : 19 ≤ n.total) :
    four n.red ≤ 4 ∧ four n.blue ≤ 4 := by
  have hc := center_lower hn hm
  obtain ⟨_, r₀, b₀⟩ := hn 0
  obtain ⟨_, r₁, b₁⟩ := hn 1
  obtain ⟨_, r₂, b₂⟩ := hn 2
  obtain ⟨_, r₃, b₃⟩ := hn 3
  obtain ⟨_, r₄, b₄⟩ := hn 4
  obtain ⟨_, r₅, b₅⟩ := hn 5
  simp [redPair, bluePair] at r₀ r₁ r₂ r₃ r₄ r₅ b₀ b₁ b₂ b₃ b₄ b₅
  have h : 3 * four n.red + six n.center ≤ 24 ∧
      3 * four n.blue + six n.center ≤ 24 := by
    unfold four six
    constructor
    · linarith only [r₀, r₁, r₂, r₃, r₄, r₅]
    · linarith only [b₀, b₁, b₂, b₃, b₄, b₅]
  omega

/-- At nineteen, the table is obtained by deleting just one standard label.
In particular there is a complete color class of vertices to use as a basis. -/
theorem incidence_nineteen (hn : Caps n) (hm : 19 ≤ n.total) :
    (∀ i, n.red i ≤ 1) ∧ (∀ i, n.blue i ≤ 1) ∧ (∀ j, 1 ≤ n.center j) ∧
    ((∀ i, n.red i = 1) ∨ (∀ i, n.blue i = 1)) := by
  have hc := center_lower hn hm
  obtain ⟨lr, lb⟩ := four_caps hn hm
  obtain ⟨p₀, r₀, b₀⟩ := hn 0
  obtain ⟨p₁, r₁, b₁⟩ := hn 1
  obtain ⟨p₂, r₂, b₂⟩ := hn 2
  obtain ⟨p₃, r₃, b₃⟩ := hn 3
  obtain ⟨p₄, r₄, b₄⟩ := hn 4
  obtain ⟨p₅, r₅, b₅⟩ := hn 5
  simp [redPair, bluePair] at r₀ r₁ r₂ r₃ r₄ r₅ b₀ b₁ b₂ b₃ b₄ b₅
  have hr (i : Fin 4) : 2 * n.red i + four n.red + six n.center ≤ 18 := by
    unfold four six
    fin_cases i <;> simp
    · linarith only [r₀, r₁, r₂, p₃, p₄, p₅]
    · linarith only [r₀, r₃, r₄, p₁, p₂, p₅]
    · linarith only [r₁, r₃, r₅, p₀, p₂, p₄]
    · linarith only [r₂, r₄, r₅, p₀, p₁, p₃]
  have hb (i : Fin 4) : 2 * n.blue i + four n.blue + six n.center ≤ 18 := by
    unfold four six
    fin_cases i <;> simp
    · linarith only [b₃, b₄, b₅, p₀, p₁, p₂]
    · linarith only [b₁, b₂, b₅, p₀, p₃, p₄]
    · linarith only [b₀, b₂, b₄, p₁, p₃, p₅]
    · linarith only [b₀, b₁, b₃, p₂, p₄, p₅]
  clear r₀ r₁ r₂ r₃ r₄ r₅ b₀ b₁ b₂ b₃ b₄ b₅
  unfold Table.total at hm
  have er (i) : n.red i ≤ 1 := by have := hr i; omega
  have eb (i) : n.blue i ≤ 1 := by have := hb i; omega
  refine ⟨er, eb, ?_, ?_⟩
  · unfold six at hc
    intro j
    fin_cases j <;> simp <;> omega
  · have hfull (r : Fin 4 → ℕ) (h : ∀ i, r i ≤ 1) (hs : four r = 4) : ∀ i, r i = 1 := by
      have h₀ := h 0
      have h₁ := h 1
      have h₂ := h 2
      have h₃ := h 3
      unfold four at hs
      intro i
      fin_cases i <;> simp <;> omega
    have htop : six n.center ≤ 12 := by unfold six; omega
    have either : four n.red = 4 ∨ four n.blue = 4 := by omega
    exact either.imp (hfull _ er) (hfull _ eb)


/-- Exchange the two colors and relabel the faces using their opposite pair. -/
def Table.swap (n : Table) : Table :=
  ⟨n.blue, n.red, fun j => n.center (![5, 4, 3, 2, 1, 0] j)⟩

private theorem profile_swap (n t : Table) (k : ℕ) :
    profile n.swap t.swap k = profile n t k := by
  simp [profile, Table.swap, six]
  ac_rfl

/-- The affine equations using a complete red tetrahedron. They only constrain
the blue readings at occupied vertices. All face centers are occupied at mass
nineteen. The tetrahedron centroid bisects each red-blue long diagonal. -/
def FromRed (n t : Table) : Prop :=
  (∀ i, t.red i ≤ 2) ∧ (∀ j, redPair t.red j = 2 * t.center j) ∧
    (∀ i, 0 < n.blue i → 2 * (t.red i + t.blue i) = four t.red)

/-- Number of labels of value k in the full model by affine continuation.
Testing the equations directly handles a negative or out-of-range reading at
the one missing vertex. -/
private def predicted (r : Fin 4 → ℕ) (k : ℕ) :=
  four (fun i => if r i = k then 1 else 0) +
  four (fun i => if 2 * (r i + k) = four r then 1 else 0) +
  six (fun j => if redPair r j = 2 * k then 2 else 0)

private theorem four_mono {r s : Fin 4 → ℕ} (h : ∀ i, r i ≤ s i) : four r ≤ four s :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (h 0) (h 1)) (h 2)) (h 3)

private theorem six_mono {r s : Fin 6 → ℕ} (h : ∀ i, r i ≤ s i) : six r ≤ six s :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (h 0) (h 1)) (h 2)) (h 3)) (h 4)) (h 5)

private theorem profile_le (ha : FromRed n t)
    (hr : ∀ i, n.red i ≤ 1) (hb : ∀ i, n.blue i ≤ 1) (hc : ∀ j, n.center j ≤ 2)
    (k : ℕ) : profile n t k ≤ predicted t.red k := by
  refine Nat.add_le_add (Nat.add_le_add (four_mono ?_) (four_mono ?_)) (six_mono ?_)
  · intro i
    have := hr i
    split_ifs <;> omega
  · intro i
    have := hb i
    have := ha.2.2 i
    split_ifs <;> omega
  · intro j
    have := hc j
    have := ha.2.1 j
    split_ifs <;> omega

private theorem extrapolated :
    ∀ a b c d : Fin 3, let r : Fin 4 → ℕ := ![a, b, c, d]
    (∀ j, redPair r j % 2 = 0) →
    0 < predicted r 0 → 0 < predicted r 2 →
    (predicted r 0 = 6 ∧ predicted r 1 = 8 ∧ predicted r 2 = 6) ∨
    (predicted r 0 = 9 ∧ predicted r 1 = 9 ∧ predicted r 2 = 1) ∨
    (predicted r 0 = 1 ∧ predicted r 1 = 9 ∧ predicted r 2 = 9) := by
  decide +kernel

/-- The only possibilities on the cube, including both orientations. -/
def Cube19 (a b c : ℕ) : Prop :=
  (a = 5 ∧ b = 8 ∧ c = 6) ∨ (a = 6 ∧ b = 8 ∧ c = 5) ∨
  (a = 6 ∧ b = 7 ∧ c = 6) ∨ (a = 1 ∧ b = 9 ∧ c = 9) ∨ (a = 9 ∧ b = 9 ∧ c = 1)

private theorem nineteen_red (ha : FromRed n t)
    (hr : ∀ i, n.red i ≤ 1) (hb : ∀ i, n.blue i ≤ 1) (hc : ∀ j, n.center j ≤ 2)
    (h₀ : 0 < profile n t 0) (h₂ : 0 < profile n t 2)
    (hs : profile n t 0 + profile n t 1 + profile n t 2 = 19) :
    Cube19 (profile n t 0) (profile n t 1) (profile n t 2) := by
  let q (j : Fin 4) : Fin 3 := ⟨t.red j, Nat.lt_succ_of_le (ha.1 j)⟩
  have e : (![q 0, q 1, q 2, q 3] : Fin 4 → ℕ) = t.red := by
    funext i
    fin_cases i <;> rfl
  have h := extrapolated (q 0) (q 1) (q 2) (q 3)
  dsimp only at h
  rw [e] at h
  have he (j) : redPair t.red j % 2 = 0 := by rw [ha.2.1 j]; omega
  have a := profile_le ha hr hb hc 0
  have b := profile_le ha hr hb hc 1
  have c := profile_le ha hr hb hc 2
  have ht := h he (lt_of_lt_of_le h₀ a) (lt_of_lt_of_le h₂ c)
  unfold Cube19
  omega

/-- Three levels on the nineteen-label cube. The equations are imposed only
when the corresponding basis is present. The sum hypothesis says the levels
exhaust the labels, leaving readings on missing sites unrestricted. -/
theorem nineteen_cube (hn : Caps n) (hm : n.total = 19)
    (ha : (∀ i, n.red i = 1) → FromRed n t)
    (hd : (∀ i, n.blue i = 1) → FromRed n.swap t.swap)
    (h₀ : 0 < profile n t 0) (h₂ : 0 < profile n t 2)
    (hs : profile n t 0 + profile n t 1 + profile n t 2 = 19) :
    Cube19 (profile n t 0) (profile n t 1) (profile n t 2) := by
  obtain ⟨hr, hb, _, h⟩ := incidence_nineteen hn hm.ge
  rcases h with h | h
  · exact nineteen_red (ha h) hr hb (fun j => (hn j).1) h₀ h₂ hs
  · have hc (j) : n.swap.center j ≤ 2 := (hn _).1
    have h' := nineteen_red (hd h) hb hr hc
    simp only [profile_swap] at h'
    exact h' h₀ h₂ hs

end Zakharov.Six.Section
