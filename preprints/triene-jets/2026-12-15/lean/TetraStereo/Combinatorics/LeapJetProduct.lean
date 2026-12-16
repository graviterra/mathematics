import TetraStereo.Combinatorics.LeapJetSystem

namespace TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.LeapGate.Jet
open HexagonStrip FM
open scoped InnerProductSpace
noncomputable section

/-! Polarization over a common rational syntax. The bound on the
real drive chooses one nonzero rational scale for all base algebras. -/

variable {n k : ℕ} {R : Type} [CommRing R] [Algebra ℚ R]

def centered (f : Row k) : Row k := f.sub (.const f.base)
def plus (f g : Row k) := (centered f).add (centered g)
def minus (f g : Row k) := (centered f).sub (centered g)

def drives (f g : Row k) (q : ℚ) : Fin 2 → Row k :=
  ![(plus f g).scale q,(minus f g).scale q]

def recover (f g : Row k) (q : ℚ) : Row (k+2) :=
  let v : Row (k+2) := Term.sub (.var (headIx k 0,false)) (.var (headIx k 1,false))
  (((v.scale ((4*q^2)⁻¹)).add ((old g).scale f.base)).add
    ((old f).scale g.base)).sub (.const (f.base * g.base))

private theorem scale_bound (f g : Row k) :
    ∃ q : ℚ, q ≠ 0 ∧ ∀ p, Valid p →
      |(q : ℝ) * realWire f (obs p)| ≤ 1/8 ∧ |(q : ℝ) * realWire g (obs p)| ≤ 1/8 := by
  obtain ⟨A,ha⟩ := (real_aff f).bound
  obtain ⟨B,hb⟩ := (real_aff g).bound
  obtain ⟨m,hm⟩ := exists_nat_gt (max 0 (max (8*A) (8*B)))
  have h₀ : (0:ℝ) < m := lt_of_le_of_lt (le_max_left _ _) hm
  have h₁ := lt_of_le_of_lt (le_max_right _ _) hm
  have h₂ := lt_of_le_of_lt (le_max_left _ _) h₁
  have h₃ := lt_of_le_of_lt (le_max_right _ _) h₁
  have h₄ : 0 < m := by exact_mod_cast h₀
  refine ⟨(m : ℚ)⁻¹,by positivity,fun p hp => ?_⟩
  push_cast
  rw [abs_mul,abs_mul,abs_of_pos (inv_pos.mpr h₀),inv_mul_le_iff₀ h₀,inv_mul_le_iff₀ h₀]
  constructor <;> linarith [ha p hp,hb p hp]

theorem choose_scale (f g : Row k) :
    ∃ q : ℚ, q ≠ 0 ∧ Layout.Drives (fun i => realWire (drives f g q i)) := by
  obtain ⟨q,hq,hb⟩ := scale_bound (plus f g) (minus f g)
  refine ⟨q,hq,fun _ => real_aff _,?_,?_⟩
  · intro i
    rw [real_base]
    fin_cases i <;> simp [drives,plus,minus,centered,Term.sub,Term.base]
  intro p hp i
  fin_cases i
  · exact (hb p hp).1
  · exact (hb p hp).2

theorem polar (x y : R) (A B q : ℚ) (hq : q ≠ 0) :
    algebraMap ℚ R ((4*q^2)⁻¹) *
      ((algebraMap ℚ R q*((x-algebraMap ℚ R A)+(y-algebraMap ℚ R B)))^2 -
        (algebraMap ℚ R q*((x-algebraMap ℚ R A)-(y-algebraMap ℚ R B)))^2) +
      algebraMap ℚ R A*y + algebraMap ℚ R B*x - algebraMap ℚ R (A*B) = x*y := by
  have he : algebraMap ℚ R ((4*q^2)⁻¹) * (4*(algebraMap ℚ R q)^2) = 1 := by
    have en := congrArg (algebraMap ℚ R) (inv_mul_cancel₀ (show (4:ℚ)*q^2 ≠ 0 by positivity))
    simpa only [map_mul,map_pow,map_ofNat,map_one] using en
  rw [map_mul]
  linear_combination (x-algebraMap ℚ R A)*(y-algebraMap ℚ R B)*he

theorem recover_eval (f g : Row k) (q : ℚ) (hq : q ≠ 0)
    (z : Fin (k+2) × Bool → R) (y : Fin k × Bool → R)
    (ho : ∀ i : Fin k × Bool, z (i.1.succ.succ,i.2) = y i)
    (hh : ∀ i, z (headIx k i,false) = Term.eval y (drives f g q i)^2) :
    Term.eval z (recover f g q) = Term.eval y f * Term.eval y g := by
  have e : (fun i : Fin k × Bool => Term.eval z (Term.var (i.1.succ.succ,i.2))) = y :=
    funext ho
  simp only [recover,Term.eval_sub,Term.eval,old,Term.eval_bind]
  simp only [Term.eval] at e
  rw [e,hh,hh]
  simp only [drives,Matrix.cons_val_zero,Matrix.cons_val_one,plus,minus,centered,
    Term.eval_sub,Term.eval]
  exact polar _ _ _ _ _ hq

theorem recover_formal {s : System n k} (f g : Row k) (q : ℚ) (hq : q ≠ 0)
    (p : Sites R (k+2)) (hp : (s.extend (drives f g q)).Fits p) :
    applyRow p (recover f g q) = applyRow (drop p) f * applyRow (drop p) g := by
  have hh := ((System.fits_extend _).mp hp).2
  apply recover_eval f g q hq (values p) (values (drop p)) (fun _ => rfl)
  intro i
  change (p (headIx k i)).square = applyRow (drop p) (drives f g q i)^2
  rw [(hh i).1.square_eq,(hh i).2]

theorem recover_real (D : Layout n k) (f g : Row k) (q : ℚ) (hq : q ≠ 0)
    (x : Vec n) :
    realWire (recover f g q)
      (obs ((D.extend (fun i => realWire (drives f g q i))).encode x)) =
        realWire f (obs (D.encode x)) * realWire g (obs (D.encode x)) := by
  let w := fun i => realWire (drives f g q i)
  let p := (D.extend w).encode x
  apply recover_eval f g q hq (readings (obs p)) (readings (obs (D.encode x)))
  · intro i
    simp only [p,readings,obs_apply,Layout.encode_old]
  intro i
  change S (obs p (headIx k i)) = w i (obs (D.encode x))^2
  simp only [p,obs_apply,Layout.encode_head,chart_S]

assert_kernel_only choose_scale
assert_kernel_only recover_formal
assert_kernel_only recover_real

end
end TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.LeapGate.Jet
