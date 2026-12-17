import TetraStereo.Combinatorics.GeoClassBasis
import TetraStereo.Combinatorics.WideRank

/-! # Intrinsic lift in codimension one, in every dimension -/
namespace Zakharov.Family
open Filter Finset Specialize
open scoped Classical

variable {d n : ℕ}

def layers (b : Fin d → Fin n → ℤ) : Option (Fin d) → Fin n → ℤ :=
  extra b (fun _ => 1)

def extend (b : Fin d → Fin n → ℤ) (y : Fin n → ℤ) : Configuration (Fin n) (d+1) :=
  fun i => Fin.cons (y i) (fun k => b k i)

theorem generated_of_span (b : Fin d → Fin n → ℤ) (y : Fin n → ℤ)
    (I : Support (Fin n)) (r : Row (Fin n)) (h : Span (extra (layers b) y) I r) :
    Generated (extend b y) I r := by
  obtain ⟨c,hc,a,ha⟩ := h
  refine ⟨c,a (some none),hc, Fin.cons (a none) (fun k => a (some (some k))), ?_⟩
  intro i hi
  rw [ha i hi,Fin.sum_univ_succ]
  simp only [Fintype.sum_option,layers,extra,extend,Fin.cons_zero,Fin.cons_succ,mul_one]
  ac_rfl

/-- A shared modular height can be replaced by one integer height working
simultaneously for every support and every eventual row. -/
theorem lift_one (f : Family (d+1) n) (b : Fin d → Fin n → ℤ)
    (h : ∀ i, f.data (fun _ => True) (b i))
    (hi : ∀ᶠ j in (u : Filter ℕ), ∀ c : ZMod (f.p j), ∀ a : Fin d → ZMod (f.p j),
      (∀ i, c + ∑ k, a k * (b k i : ZMod (f.p j)) = 0) → c = 0 ∧ ∀ k, a k = 0) :
    ∃ y : Fin n → ℤ, Patch (extend b y) f.data (fun _ => True) := by
  have big (M : ℕ) : ∀ᶠ j in (u : Filter ℕ), M < f.p j :=
    ((eventually_gt_atTop M).filter_mono (Ultrafilter.of_le _)).mono
      fun j hj => lt_of_lt_of_le hj (f.grows j)
  let complete (j : ℕ) (y : Fin n → ZMod (f.p j)) :=
    ∀ r : Fin n → ZMod (f.p j),
      (∃ c : ZMod (f.p j), ∃ a : Fin (d+1) → ZMod (f.p j), ∀ i, r i = c + ∑ k, a k * f.X j i k) →
      ∃ t c : ZMod (f.p j), ∃ a : Fin d → ZMod (f.p j),
        ∀ i, r i = t * y i + (c + ∑ k, a k * (b k i : ZMod (f.p j)))
  let Y (j : ℕ) := if h : ∃ y, complete j y then Classical.choose h else 0
  have hc : ∀ᶠ j in (u : Filter ℕ), complete j (Y j) := by
    refine (f.complement b h hi).mono fun j hj => ?_
    rw [show Y j = Classical.choose hj from dif_pos hj]
    exact Classical.choose_spec hj
  have via (I : Support (Fin n)) (r : Row (Fin n)) (hr : f.data I r) :
      ∀ᶠ j in (u : Filter ℕ), Via (layers b) (Y j) I r := by
    refine (hc.and ((f.affine I r).mp hr)).mono ?_
    rintro j ⟨hj,c,a,ha⟩
    obtain ⟨t,e,g,hg⟩ := hj (fun i => c + ∑ k, a k * f.X j i k) ⟨c,a,fun _ => rfl⟩
    refine ⟨t,fun k => k.elim e g,?_⟩
    intro i hI
    rw [ha i hI,hg]
    simp [layers,extra]
  obtain ⟨y,hy⟩ := synchronize (layers b) f.data u f.p f.prime big Y via
  exact ⟨y,fun I _ r hr => generated_of_span b y I r (hy I r hr)⟩

theorem highRank (f : Family (d+1) n) (b : Fin d → Fin n → ℤ)
    (h : ∀ i, f.data (fun _ => True) (b i))
    (hi : ∀ᶠ j in (u : Filter ℕ), ∀ c : ZMod (f.p j), ∀ a : Fin d → ZMod (f.p j),
      (∀ i, c + ∑ k, a k * (b k i : ZMod (f.p j)) = 0) → c = 0 ∧ ∀ k, a k = 0) :
    n ≤ L (d+1) := by
  obtain ⟨_,hP⟩ := f.lift_one b h hi
  exact f.covered hP.covers

theorem chart (f : Family 5 n) (b : Fin 4 → Fin n → ℤ)
    (h : ∀ i, f.data (fun _ => True) (b i))
    (hi : ∀ᶠ j in (u : Filter ℕ), ∀ c : ZMod (f.p j), ∀ a : Fin 4 → ZMod (f.p j),
      (∀ i, c + ∑ k, a k * (b k i : ZMod (f.p j)) = 0) → c = 0 ∧ ∀ k, a k = 0) :
    Chart f := by
  obtain ⟨_,hP⟩ := f.lift_one b h hi
  exact .patched _ hP.covers

assert_kernel_only lift_one
assert_kernel_only highRank
assert_kernel_only chart
end Zakharov.Family
