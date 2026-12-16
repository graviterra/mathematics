import TetraStereo.Combinatorics.CarrierBudget

/-!
# Weighted parity counts for the dimension-five candidate

Local inequalities in this module record hypotheses from the written geometric
argument. No geometric realization, face localization or reflection graph bound
is assumed as a Lean axiom. We derive the numerical obstruction conditionally.
-/
namespace Zakharov.CarrierWeights
open Finset

/-- Positive pair-site counts. -/
def Pairs (n D e H b : ℕ) : Prop :=
  (e = 1 ∧ ((n ≤ 3 ∧ 4*n+2 ≤ D+8 ∧ (n = 3 → D = 6 → 1 ≤ H)) ∨
    (n = 4 ∧ 10 ≤ D ∧ (D = 10 → 2 ≤ H ∧ 1 ≤ b)))) ∨
  (e = 2 ∧ n ≤ 2 ∧ 4*n+4 ≤ D+8) ∨ (e = 3 ∧ n ≤ 1 ∧ n*3 ≤ D)

/-- Small slots, including the possible triangle of degree-one vertices. -/
def Small (n D H b c t : ℕ) : Prop :=
  n ≤ 2 ∨
  (n = 3 ∧ (5 ≤ D ∨ (4 ≤ D ∧ 3 ≤ c) ∨ (3 ≤ D ∧ 3 ≤ c ∧ t = 1))) ∨
  (n = 4 ∧ (10 ≤ D ∨ (9 ≤ D ∧ (1 ≤ H ∨ 3 ≤ c)) ∨
    (8 ≤ D ∧ 1 ≤ H ∧ 2 ≤ b))) ∨
  (n = 5 ∧ (14 ≤ D ∨ (13 ≤ D ∧ (3 ≤ H+b ∨ (4 ≤ H+b+c ∧ 2 ≤ H+b))) ∨
    (12 ≤ D ∧ (6 ≤ H+b ∨ (3 ≤ b ∧ 3 ≤ c)))))

def Six (D H b c : ℕ) : Prop :=
  (18 ≤ D ∧ 1 ≤ b ∧ 2 ≤ c) ∨
  (17 ≤ D ∧ 2 ≤ b ∧ 1 ≤ H ∧ (18 ≤ D ∨ 2 ≤ H ∨ 4 ≤ c)) ∨
  (16 ≤ D ∧ 4 ≤ b ∧ 2 ≤ H ∧ (17 ≤ D ∨ 3 ≤ H)) ∨
  (15 ≤ D ∧ 6 ≤ b ∧ 3 ≤ H ∧ (16 ≤ D ∨ 6 ≤ H))

def Triples (n D H b c : ℕ) : Prop :=
  6 ≤ n ∧ n ≤ 13 ∧ ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
    4*n ≤ D+m ∧ m*n ≤ 2*H+b+c+7*m ∧
    (m = 5 → 51 ≤ 64*H+51*b+33*c) ∧
    (6 ≤ m → m*m ≤ 2*H+b+c+4*m ∨
      (m = 6 ∧ (n ≤ 8 → 8 ≤ 2*H+b+c ∧ 2 ≤ b)))

def Higher (n D H b c : ℕ) : Prop :=
  ∃ z : ℕ, 4*n+z ≤ D ∧ n ≤ H+b+z+10 ∧
    (18 ≤ n → (n-z)*(n-17) ≤ 2*H+b+c)

def Ordinary (n D e H b c t : ℕ) : Prop :=
  Pairs n D e H b ∨
  (e = 0 ∧ (Small n D H b c t ∨ (n = 6 ∧ Six D H b c) ∨
    Triples n D H b c ∨ Higher n D H b c))

theorem triple_bound {n D H b c : ℕ} (h : Triples n D H b c) :
    648*n ≤ 1346+137*D+64*H+51*b+33*c := by
  obtain ⟨_,_,m,_,_,_,_,_,_⟩ := h
  have : m=1 ∨ m=2 ∨ m=3 ∨ m=4 ∨ m=5 ∨ m=6 ∨ m=7 ∨ m=8 ∨ m=9 ∨
      m=10 ∨ m=11 ∨ m=12 ∨ m=13 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (by_cases hn : n ≤ 7 <;> omega)

theorem higher_bound {n D H b c : ℕ} (h : Higher n D H b c) :
    648*n ≤ 1346+137*D+64*H+51*b+33*c := by
  obtain ⟨z,_,_,hz⟩ := h
  by_cases ht : n ≤ 17
  · omega
  specialize hz (by omega)
  by_cases hs : n ≤ 20
  · have : n=18 ∨ n=19 ∨ n=20 := by omega
    rcases this with rfl|rfl|rfl <;> omega
  have : (n-z)*4 ≤ 2*H+b+c :=
    le_trans (Nat.mul_le_mul_left _ (show 4 ≤ n-17 by omega)) hz
  omega

theorem ordinary_bound {n D e H b c t : ℕ} (h : Ordinary n D e H b c t) :
    648*n+256*e ≤ 1346+137*D+64*H+51*b+33*c+88*t := by
  rcases h with p | ⟨rfl,sm|⟨rfl,s⟩|tr|hi⟩
  · unfold Pairs at p
    omega
  · unfold Small at sm
    omega
  · unfold Six at s
    omega
  · have := triple_bound tr
    omega
  · have := higher_bound hi
    omega

/-- Surplus from one or two retained private-color slots of one carrier.
The private groups together must pay for all the b,c,t counted in ordinary slots. -/
def Private (s n D e b c t : ℕ) : Prop :=
  (s = 1 ∧ n ≤ D ∧ c = 0 ∧ t = 0 ∧ n+e ≤ 2 ∧ b ≤ 16 ∧
    (n = 1 → b ≤ 10) ∧ (n = 2 → b = 0)) ∨
  (s = 1 ∧ n ≤ D ∧ e = 0 ∧ b = 0 ∧ t = 0 ∧ n ≤ 2 ∧ c ≤ 32 ∧
    (n = 1 → c ≤ 10) ∧ (n = 2 → c = 0)) ∨
  (s = 2 ∧ e = 0 ∧ b = 0 ∧ c ≤ 32 ∧ t ≤ 1 ∧ 648*n+1159 ≤ 2692+137*D)

theorem private_bound {s n D e b c t : ℕ} (h : Private s n D e b c t) :
    648*n+256*e+51*b+33*c+88*t ≤ 1346*s+137*D := by
  unfold Private at h
  omega

/-- Sum over ordinary colors and paid private groups (each containing s colors
after reservations). Reflection and incidence estimates are supplied separately. -/
theorem general_thirteen {ι κ : Type} [Fintype ι] [Fintype κ]
    (M : ℕ) (n D e H b c t : ι → ℕ) (s N I E B C T : κ → ℕ)
    (ord : ∀ i, Ordinary (n i) (D i) (e i) (H i) (b i) (c i) (t i))
    (priv : ∀ k, Private (s k) (N k) (I k) (E k) (B k) (C k) (T k))
    (colors : Fintype.card ι + ∑ k, s k + M = 32)
    (vertices : 123 ≤ (∑ i, n i) + ∑ k, N k)
    (inc : (∑ i, D i) + ∑ k, I k ≤ 32*M)
    (support : ∑ i, H i ≤ 4 * ((∑ i, e i) + ∑ k, E k))
    (doubles : ∑ i, b i ≤ ∑ k, B k) (extras : ∑ i, c i ≤ ∑ k, C k)
    (triangle : ∑ i, t i ≤ ∑ k, T k) :
    13 ≤ M := by
  have ho := sum_le_sum (s := univ) (fun i _ => ordinary_bound (ord i))
  have hp := sum_le_sum (s := univ) (fun k _ => private_bound (priv k))
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul] at ho hp
  omega

/-- Stronger global accounting given the unique-private local inequalities.
u counts sites on carrier pairs with no second site. f flags the five-letter exception. -/
theorem unique_fifteen {ι : Type} [Fintype ι] (M : ℕ) (n D e H u f : ι → ℕ)
    (colors : Fintype.card ι + M = 32)
    (vertices : 123 ≤ ∑ i, n i)
    (inc : ∑ i, D i ≤ 32*M)
    (support : ∑ i, H i ≤ 3 * (∑ i, e i) + ∑ i, u i)
    (exceptions : ∑ i, f i ≤ 4)
    (slots : ∀ i, 15*n i+6*e i+2*u i ≤ 27+3*D i+2*H i+3*f i) :
    15 ≤ M := by
  have h := sum_le_sum (s := univ) (fun i _ => slots i)
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul] at h
  omega

/-- Uncapped incidence test, applied to a large coplanar family of normals. -/
theorem polygon {M D : ℕ} (budget : 648*123 ≤ 1346*(32-M)+137*D)
    (hm : M ≤ 32) (poly : D ≤ 261+9*M) : False := by omega

/-- The special slot pays all but 37 thirds per double carrier. -/
theorem special {n D e u B : ℕ} (hn : n+e ≤ 2) (hd : n ≤ D) (hu : u ≤ e)
    (h : B ≤ 16) (h1 : n = 1 → B ≤ 10) (h2 : n = 2 → B = 0) :
    15*n+6*e+2*u+3*B ≤ 64+3*D := by omega

/-- The final aggregate obstruction. Inputs are the geometric bounds in hex.md.
The first index type consists of ordinary slots and the second of special slots. -/
theorem hexagon {ι κ : Type} [Fintype ι] [Fintype κ]
    (M : ℕ) (n D e H u b f : ι → ℕ) (N I E U B : κ → ℕ)
    (ord : ∀ i, 15*n i+6*e i+2*u i ≤ 28+3*D i+2*H i+3*b i+3*f i)
    (priv : ∀ k, N k+E k ≤ 2 ∧ N k ≤ I k ∧ U k ≤ E k ∧ B k ≤ 16 ∧
      (N k = 1 → B k ≤ 10) ∧ (N k = 2 → B k = 0))
    (colors : Fintype.card ι + Fintype.card κ + M = 32)
    (vertices : 123 ≤ (∑ i, n i) + ∑ k, N k)
    (support : ∑ i, H i ≤ 3 * ((∑ i, e i) + ∑ k, E k) + (∑ i, u i) + ∑ k, U k)
    (doubles : ∑ i, b i ≤ ∑ k, B k) (exceptions : ∑ i, f i ≤ 4)
    (cases : (M = 13 ∧ Fintype.card κ ≤ 1 ∧ (∑ i, D i) + ∑ k, I k ≤ 416) ∨
      (M = 13 ∧ Fintype.card κ ≤ 2 ∧ (∑ i, D i) + ∑ k, I k ≤ 401) ∨
      (M = 14 ∧ Fintype.card κ ≤ 2 ∧ (∑ i, D i) + ∑ k, I k ≤ 418)) :
    False := by
  have ho := sum_le_sum (s := univ) (fun i _ => ord i)
  have hp := sum_le_sum (s := univ) (fun k _ => by
    obtain ⟨a,c,d,g,h,j⟩ := priv k
    exact special a c d g h j)
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul] at ho hp
  omega

assert_kernel_only general_thirteen
assert_kernel_only unique_fifteen
assert_kernel_only polygon
assert_kernel_only hexagon
#print axioms Zakharov.CarrierWeights.general_thirteen
#print axioms Zakharov.CarrierWeights.unique_fifteen
#print axioms Zakharov.CarrierWeights.hexagon
end Zakharov.CarrierWeights
