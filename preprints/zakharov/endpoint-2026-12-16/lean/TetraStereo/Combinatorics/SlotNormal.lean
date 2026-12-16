import TetraStereo.Combinatorics.SlotNormalPeak
import TetraStereo.Combinatorics.SlotRankCap

/-! # Simultaneous positive exposing forms for all nontrivial peaks

Each chosen form vanishes exactly on its own peak and is positive at
every private site of every other peak. Evaluating any three forms on
their three sites gives a positive determinant, so these choices
satisfy all triple independence tests simultaneously.
-/
namespace Zakharov.Lattice
open Finset Family
open scoped Classical
variable {n : ℕ} {b : Fin 5 → Row (Fin n)} {F G : Finset (Fin n)}
  {f : Form5} {q : Fin 5 → ℤ}

theorem Site.value_pos (hq : Site b G q) (hf : Peak b F) (fg : F ≠ G)
    (zero : ∀ i ∈ F, valueAt (fun l => b l i) f = 0)
    (pos : ∀ i ∉ F, 0 < valueAt (fun l => b l i) f) : 0 < valueAt q f := by
  obtain ⟨A,⟨θ,nn,mem,mass,eq⟩,_,uniq⟩ := hq.private_support
  have out : ¬ A ⊆ F := fun sub => fg (uniq F hf sub)
  obtain ⟨k,hk,off⟩ := Set.not_subset.mp out
  have total : 0 < ∑ i, θ i * ((valueAt (fun l => b l i) f : ℚ) : ℝ) := by
    refine sum_pos' (fun i _ => mul_nonneg (nn i) ?_) ⟨k,mem_univ _,mul_pos
      ((mem k).mp hk) (by exact_mod_cast pos k off)⟩
    by_cases hi : i ∈ F
    · simp [zero i hi]
    exact_mod_cast (pos i hi).le
  change 0 < ∑ i, θ i * ((f none + ∑ j, f (some j) * (b j i : ℚ) : ℚ) : ℝ) at total
  push_cast at total
  simp only [mul_add,sum_add_distrib,←sum_mul,mass,one_mul,mul_sum] at total
  rw [sum_comm] at total
  simp only [mul_left_comm (θ _),←mul_sum,eq] at total
  change 0 < f none + ∑ j, f (some j) * (q j : ℚ)
  exact_mod_cast total

theorem exists_normal_rules (b : Fin 5 → Row (Fin n)) :
    ∃ f, NormalRules b f ∧
      (∀ F ∈ nontrivialPeaks b, ∀ i, 0 ≤ valueAt (fun l => b l i) (f F)) := by
  have get (F : Finset (Fin n)) :
      ∃ f : Form5, F ∈ nontrivialPeaks b →
        (∀ i ∈ F, valueAt (fun l => b l i) f = 0) ∧
        (∀ i ∉ F, 0 < valueAt (fun l => b l i) f) := by
    by_cases h : F ∈ nontrivialPeaks b
    · obtain ⟨f,hf⟩ := peak_positive (mem_nontrivialPeaks.mp h).1
      exact ⟨f,fun _ => hf⟩
    exact ⟨0,fun hF => (h hF).elim⟩
  choose f sep using get
  have site (F) (hF : F ∈ nontrivialPeaks b) : ∃ q, Site b F q := by
    obtain ⟨peak,big⟩ := mem_nontrivialPeaks.mp hF
    obtain ⟨q,hq⟩ := peak.1
    exact ⟨q,full_site peak hq big⟩
  have cross (F) (hF : F ∈ nontrivialPeaks b) {G q} (hq : Site b G q) (fg : F ≠ G) :
      0 < valueAt q (f F) :=
    hq.value_pos (mem_nontrivialPeaks.mp hF).1 fg (sep F hF).1 (sep F hF).2
  refine ⟨f,⟨?_,?_⟩,?_⟩
  · intro F hF i
    exact ⟨fun eq => by_contra fun off => ((sep F hF).2 i off).ne' eq,(sep F hF).1 i⟩
  · intro F hF G hG H hH fg fh gh
    obtain ⟨q,hq⟩ := site F hF
    obtain ⟨r,hr⟩ := site G hG
    obtain ⟨s,hs⟩ := site H hH
    exact three_normals_independent (hq.value_zero (sep F hF).1) (hr.value_zero (sep G hG).1)
      (hs.value_zero (sep H hH).1) (cross F hF hr fg) (cross F hF hs fh)
      (cross G hG hq fg.symm) (cross G hG hs gh) (cross H hH hq fh.symm)
      (cross H hH hr gh.symm)
  intro F hF i
  by_cases hi : i ∈ F
  · exact ((sep F hF).1 i hi).ge
  exact ((sep F hF).2 i hi).le

assert_kernel_only Site.value_pos
assert_kernel_only exists_normal_rules
#print axioms Zakharov.Lattice.exists_normal_rules
end Zakharov.Lattice
