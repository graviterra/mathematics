import TetraStereo.Combinatorics.LeapGermDrawing
import TetraStereo.Combinatorics.LeapGermResults

/-! # A single rational chain with pairwise distinct sites and no crossing
of nonincident segments witnesses the strict-carrier obstruction. -/
namespace TetraStereo.Combinatorics.Universal.LeapGerm
open HexagonStrip Drawing
noncomputable section

variable {n : ℕ} {v : ℚ}

theorem vertex_repr (v : ℚ) (a : Block n) (j : Fin 8) :
    ∃ (e : Fin 8) (t : ℝ), t ∈ Set.Icc (0:ℝ) 1 ∧ edgePt v a e t = pt v (a,j) := by
  have ex : ∃ e, src e = j ∨ dst e = j := by
    fin_cases j <;> decide
  obtain ⟨e,rfl|rfl⟩ := ex
  · exact ⟨e,0,by simp,by funext i; simp [edgePt,interp]⟩
  · exact ⟨e,1,by simp,by funext i; simp [edgePt,interp]⟩

theorem positions_injective (h : Window n v) : Function.Injective (positions n v) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ hxy
  have eq : pt v (a,i) = pt v (b,j) := funext fun l => congrArg (fun p : V => p l) hxy
  obtain ⟨e,t,ht,he⟩ := vertex_repr v a i
  obtain ⟨f,u,hu,hf⟩ := vertex_repr v b j
  obtain rfl := blocks_eq h a b e f ht hu (he.trans (eq.trans hf.symm))
  obtain ⟨x,y⟩ := projected v a i
  rw [eq,(projected v a j).1] at x
  rw [eq,(projected v a j).2] at y
  suffices j = i by rw [this]
  fin_cases i <;> fin_cases j <;> first | rfl | (norm_num [X] at x; done) | norm_num [Y] at y

def Clear (n : ℕ) (v : ℚ) : Prop :=
  ∀ {x y a b : Atom n}, Edge x y → Edge a b →
    ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ u ∈ Set.Icc (0:ℝ) 1,
    (1-t) • positions n v x + t • positions n v y =
      (1-u) • positions n v a + u • positions n v b → Shared x y a b

theorem clear (h : Window n v) : Clear n v := by
  intro x y a b e f t ht u hu eq
  apply nonintersection h e f ht hu
  funext j
  exact congrArg (fun p : V => p j) eq

theorem embedded (n : ℕ) (hn : 3 ≤ n) :
    Fintype.card (Block n) = n+1 ∧
    (∀ a b : Atom n, Relation.ReflTransGen Adj a b) ∧
    (∀ k : Block n, let s := site k
      Edge s.a s.b ∧ Adj s.a s.l₀ ∧ Adj s.a s.l₁ ∧ Adj s.b s.r₀ ∧ Adj s.b s.r₁) ∧
    ∃ v : ℚ, Window n v ∧ Function.Injective (positions n v) ∧ Clear n v ∧
      (∀ a b : Block n, level b = level a + 1 → pose n v b 5 = pose n v a (leave a) + Z) ∧
      (∀ k : Block n, positions n v (site k).b - positions n v (site k).a ≠ 0 ∧
        ∀ j, (site k).normals .Z (positions n v) j ≠ 0) ∧
      (¬ ∃ m : V, ∀ k : Block n, (reading k).Holds (positions n v) m) ∧
      (∀ i : Fin n, ∃ m : V, Omit v i m ∧
        ¬ Strict ((site (some i)).normals .Z (positions n v) 1) m) ∧
      Fintype.card (Row n) = n+2 ∧
      (¬ ∃ m : V, ‖m‖^2 = 1 ∧ ∀ r : Row n, chosen n v m r) ∧
      (∀ T : Finset (Row n), T.card < n+2 →
        ∃ m : V, ‖m‖^2 = 1 ∧ ∀ r ∈ T, chosen n v m r) := by
  obtain ⟨v,w⟩ := rational_tilt hn
  exact ⟨by simp [Block],connected,site_edges,v,w,positions_injective w,clear w,bridge_exact v,
    nonzero_frame v,obstruction_for hn w⟩

assert_kernel_only positions_injective
assert_kernel_only clear
assert_kernel_only embedded
end
end TetraStereo.Combinatorics.Universal.LeapGerm
