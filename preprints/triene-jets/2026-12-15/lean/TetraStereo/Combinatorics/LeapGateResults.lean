import TetraStereo.Combinatorics.LeapGateAffine

namespace TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.LeapGate
open HexagonStrip FM
open scoped InnerProductSpace
noncomputable section

/-! # Exact computation, motion and uniform error transfer on a connected chain

Circuit counts multiplication gates and permits arbitrary rational affine
rewiring. The atom positions are fixed. Each independent direction varies
on its own unit sphere. The affine rows are observer equations.

The empty circuit with no inputs and no products has zero sites. Its
pairwise connectivity assertion is vacuous. -/

variable {n m b : ℕ} {F : Vec n → Vec m}

theorem Circuit.chain (c : Circuit n b F) :
    (∀ a b' : Chain.Address (n+2*b), Chain.Present a → Chain.Present b' →
      Relation.ReflTransGen (fun x y => 0 < Chain.bond x y) a b') ∧
    ∃ D : Layout n (n+2*b), ∃ v : Fin m → Wire (n+2*b),
      Realizes D v F ∧
      (∀ i, Raw _ (D.input i)) ∧ (∀ i, Raw _ (v i)) ∧
      (∀ i, Raw _ (fun z => H (z i)-9/25) ∧ Raw _ (fun z => X (z i)-D.drive i z)) ∧
      (∀ x, Box x → ∀ i j a,
        (63/100 : ℝ) <
          ⟪D.encode x i,(Chain.probe i j).normals .E Chain.point a⟫_ℝ /
            ‖(Chain.probe i j).normals .E Chain.point a‖) ∧
      (∀ x, Box x → ∀ p, Valid p ∧ D.Rows p 0 ∧ D.read p = x ↔ p = D.encode x) ∧
      (∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ x y, Box x → Box y →
        ‖D.encode x - D.encode y‖ ≤ A*‖x-y‖ ∧
        ‖x-y‖ ≤ B*‖D.encode x - D.encode y‖) ∧
      (∃ K L : ℝ, 0 ≤ K ∧ 0 ≤ L ∧ ∀ x, Box x → ∀ p, Valid p →
        ∀ d : ℝ, 0 ≤ d → D.Test x p d →
          ‖p - D.encode x‖ ≤ K*d ∧ ‖report v p - F x‖ ≤ L*d) ∧
      (∀ {T : Type} [TopologicalSpace T] (I : Set T) (Q : (T → Vec n) → (T → Vec m) → Prop),
        (∃ x : T → Vec n, ContinuousOn x I ∧ (∀ t, Box (x t)) ∧ Q x (F ∘ x)) ↔
        (∃ p : T → Field (n+2*b), ContinuousOn p I ∧ (∀ t, D.Legal (p t)) ∧
          Q (D.read ∘ p) (report v ∘ p))) ∧
      ∀ α : ℝ, 0 < α → α ≤ 1 →
        (∀ A, Rate (PairGap A F) α ↔ Rate (NoisyPair D v A) α) ∧
        (∀ C A z, FiberBound C A F z α ↔ NoisyFiber D v C A z α) := by
  obtain ⟨D,v,h⟩ := c.realize
  exact ⟨fun _ _ => Chain.connected,D,v,h,fun i => (h.layout.input i).raw,
    fun i => (h.affine i).raw,h.layout.raw_rows,fun _ => h.layout.margin,
    fun _ => h.layout.unique,h.layout.bilipschitz,h.correct,
    fun I Q => h.motion I Q,fun _ ha hu =>
      ⟨fun A => h.pair_rate A ha hu,fun C A z => h.fiber_rate C A z ha hu⟩⟩

assert_kernel_only Circuit.chain
assert_kernel_only Realizes.query

end
end TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.LeapGate
