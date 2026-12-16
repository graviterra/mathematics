import TetraStereo.Combinatorics.LeapGateMotion

namespace TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.LeapGate
open HexagonStrip FM
open scoped InnerProductSpace
noncomputable section

/-! Error exponents with noisy structural equations. The two fields
in the pair test must each satisfy the structural tolerance. A domain
restriction is imposed on the exact decoded signals. -/

variable {n k m : ℕ} {D : Layout n k} {F : Vec n → Vec m} {v : Fin m → Wire k}

/-- A bound for all sufficiently small nonnegative tolerances. -/
def Rate (P : ℝ → ℝ → Prop) (α : ℝ) :=
  ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ d, 0 ≤ d → d ≤ δ → ∀ r, P d r → r ≤ C * d^α

theorem Rate.pull {P Q : ℝ → ℝ → Prop} {α a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 < c) (hα : 0 < α) (hu : α ≤ 1) (h : Rate P α)
    (link : ∀ d, 0 ≤ d → ∀ r, Q d r → ∃ s, P (c*d) s ∧ r ≤ a*d + b*s) :
    Rate Q α := by
  obtain ⟨C,δ,hC,hδ,hp⟩ := h
  refine ⟨a + b*C*c^α,min 1 (δ/c),by positivity,by positivity,fun d hd hd' r hr => ?_⟩
  obtain ⟨s,hs,hb'⟩ := link d hd r hr
  have hδ' : c*d ≤ δ := by
    rw [mul_comm]
    exact (le_div_iff₀ hc).mp (le_min_iff.mp hd').2
  have e := hp _ (mul_nonneg hc.le hd) hδ' s hs
  rw [Real.mul_rpow hc.le hd] at e
  have f : d ≤ d^α := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge' hd (le_min_iff.mp hd').1 hα.le hu
  linarith [mul_le_mul_of_nonneg_left e hb,mul_le_mul_of_nonneg_left f ha]

def PairGap (A : Vec n → Vec n → Prop) (F : Vec n → Vec m) (d r : ℝ) :=
  ∃ x y, Box x ∧ Box y ∧ A x y ∧ ‖F x-F y‖ ≤ d ∧ r = ‖x-y‖

def NoisyPair (D : Layout n k) (v : Fin m → Wire k) (A : Vec n → Vec n → Prop)
    (d r : ℝ) :=
  ∃ p q, Valid p ∧ Valid q ∧ Box (D.read p) ∧ Box (D.read q) ∧
    A (D.read p) (D.read q) ∧ D.Rows p d ∧ D.Rows q d ∧
    ‖report v p-report v q‖ ≤ d ∧ r = ‖p-q‖

theorem Layout.Good.rows (h : D.Good) {x : Vec n} (hx : Box x) {d : ℝ}
    (hd : 0 ≤ d) : D.Rows (D.encode x) d :=
  fun i => ⟨(h.exactRows x hx i).1.trans hd,(h.exactRows x hx i).2.trans hd⟩

theorem Layout.Rows.test {p : Field k} {d : ℝ} (h : D.Rows p d) (hd : 0 ≤ d) :
    D.Test (D.read p) p d :=
  ⟨h,fun _ => by rw [sub_self,abs_zero]; exact hd⟩

theorem Realizes.pair_rate (h : Realizes D v F) (A : Vec n → Vec n → Prop)
    {α : ℝ} (hα : 0 < α) (hu : α ≤ 1) :
    Rate (PairGap A F) α ↔ Rate (NoisyPair D v A) α := by
  obtain ⟨B,E,hb,he,hl⟩ := h.layout.bilipschitz
  obtain ⟨K,L,hk,hl',hc⟩ := h.correct
  constructor
  · intro hs
    refine Rate.pull (a := 2*K) (by positivity) hb (c := 1+2*L) (by positivity)
      hα hu hs ?_
    rintro d hd _ ⟨p,q,hp,hq,hx,hy,ha,pr,qr,hr,rfl⟩
    obtain ⟨p₁,p₂⟩ := hc _ hx _ hp d hd (pr.test hd)
    obtain ⟨q₁,q₂⟩ := hc _ hy _ hq d hd (qr.test hd)
    refine ⟨_,⟨D.read p,D.read q,hx,hy,ha,?_,rfl⟩,?_⟩
    · rw [norm_sub_rev] at p₂
      linarith [norm_sub_le_norm_sub_add_norm_sub (F (D.read p)) (report v p) (report v q),
        norm_sub_le_norm_sub_add_norm_sub (F (D.read p)) (report v q) (F (D.read q))]
    · rw [norm_sub_rev] at q₁
      linarith [(hl _ _ hx hy).1,
        norm_sub_le_norm_sub_add_norm_sub p (D.encode (D.read p)) (D.encode (D.read q)),
        norm_sub_le_norm_sub_add_norm_sub p (D.encode (D.read q)) q]
  intro ht
  refine Rate.pull (a := 0) le_rfl he (c := 1) zero_lt_one hα hu ht ?_
  rintro d hd _ ⟨x,y,hx,hy,ha,hr,rfl⟩
  rw [one_mul]
  refine ⟨_,⟨D.encode x,D.encode y,h.layout.valid hx,h.layout.valid hy,
    ?_,?_,?_,h.layout.rows hx hd,h.layout.rows hy hd,?_,rfl⟩,?_⟩
  · rwa [h.layout.extract x hx]
  · rwa [h.layout.extract y hy]
  · rwa [h.layout.extract x hx,h.layout.extract y hy]
  · rwa [h.values x hx,h.values y hy]
  · simpa using (hl _ _ hx hy).2

assert_kernel_only Rate.pull
assert_kernel_only Realizes.pair_rate

end
end TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.LeapGate
