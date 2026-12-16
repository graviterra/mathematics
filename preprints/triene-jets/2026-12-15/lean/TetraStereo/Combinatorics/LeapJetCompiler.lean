import TetraStereo.Combinatorics.LeapJetProduct

namespace TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.LeapGate.Jet
open HexagonStrip FM
open scoped InnerProductSpace
noncomputable section

/-! A straight-line syntax common to all rational algebras. Conversion
from Circuit preserves both the real function and the product count. -/

inductive Script (n : ℕ) : ℕ → ℕ → Type
  | start : Script n n 0
  | affine {m b l} (s : Script n m b) (u : Fin l → Term (Fin m)) : Script n l b
  | product {m b} (s : Script n m b) (i j : Fin m) : Script n (m+1) (b+1)

variable {n k m b l : ℕ} {R : Type} [CommRing R] [Algebra ℚ R]

def Script.run {m b : ℕ} (s : Script n m b) (x : Fin n → R) : Fin m → R :=
  match s with
  | .start => x
  | .affine t u => fun i => Term.eval (t.run x) (u i)
  | .product t i j => Fin.cons (t.run x i * t.run x j) (t.run x)

theorem term_of_lin {f : Vec m → ℝ} (h : Lin m f) :
    ∃ e : Term (Fin m), ∀ x : Vec m, Term.eval x e = f x := by
  induction h with
  | coord i => exact ⟨.var i,fun _ => rfl⟩
  | const q => exact ⟨.const q,fun _ => rfl⟩
  | add _ _ ih jh =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨v,hv⟩ := jh
    exact ⟨.add u v,fun x => congrArg₂ (· + ·) (hu x) (hv x)⟩
  | scale q _ ih =>
    obtain ⟨u,hu⟩ := ih
    exact ⟨.scale q u,fun x => congrArg (fun a => (q:ℝ)*a) (hu x)⟩

theorem script_of_circuit {F : Vec n → Vec m} (c : Circuit n b F) :
    ∃ t : Script n m b, t.run = F := by
  induction c with
  | start => exact ⟨.start,rfl⟩
  | affine a _ ha ih =>
    obtain ⟨t,rfl⟩ := ih
    choose u hu using fun i => term_of_lin (ha i)
    exact ⟨.affine t u,funext fun x => funext fun i => hu i (t.run x)⟩
  | product i j _ ih =>
    obtain ⟨t,rfl⟩ := ih
    exact ⟨.product t i j,rfl⟩

structure Correct (t : Script n m b) (D : Layout n k) (s : System n k)
    (v : Fin m → Row k) : Prop where
  real : Realizes D (fun i => realWire (v i)) t.run
  coeff : s.Matches D
  regular : s.Regular
  formal : ∀ {R : Type} [CommRing R] [Algebra ℚ R] {p : Sites R k},
    s.Fits p → output v p = t.run (s.read p)

variable {t : Script n m b} {D : Layout n k} {s : System n k} {v : Fin m → Row k}

theorem correct_start (n : ℕ) :
    Correct (.start : Script n n 0) (.start n) (.start n) (System.start n).input :=
  ⟨⟨Layout.start_good n,fun _ => real_aff _,(Layout.start_good n).extract⟩,
    System.matches_start n,System.start_regular n,fun _ => rfl⟩

theorem Correct.affine (h : Correct t D s v) (u : Fin l → Term (Fin m)) :
    Correct (t.affine u) D s (fun i => Term.bind v (u i)) := by
  refine ⟨⟨h.real.layout,fun _ => real_aff _,?_⟩,h.coeff,h.regular,?_⟩
  · intro x hx
    funext i
    change Term.eval _ (Term.bind v (u i)) = Term.eval (t.run x) (u i)
    rw [Term.eval_bind]
    exact congrArg (fun y => Term.eval y (u i)) (h.real.values x hx)
  intro R _ _ p hp
  funext i
  change Term.eval _ (Term.bind v (u i)) = Term.eval (t.run (s.read p)) (u i)
  rw [Term.eval_bind]
  exact congrArg (fun y => Term.eval y (u i)) (h.formal hp)

theorem Correct.product (h : Correct t D s v) (i j : Fin m) :
    ∃ E : Layout n (k+2), ∃ r : System n (k+2), ∃ u : Fin (m+1) → Row (k+2),
      Correct (t.product i j) E r u := by
  obtain ⟨q,hq,hw⟩ := choose_scale (v i) (v j)
  let w := drives (v i) (v j) q
  let u : Fin (m+1) → Row (k+2) := Fin.cons (recover (v i) (v j) q) (fun r => old (v r))
  refine ⟨D.extend (fun i => realWire (w i)),s.extend w,u,
    ⟨h.real.layout.extend hw,fun _ => real_aff _,?_⟩,h.coeff.extend w,h.regular.extend hw,?_⟩
  · intro x hx
    have e (a) : realWire (v a) (obs (D.encode x)) = t.run x a :=
      congrFun (h.real.values x hx) a
    funext r
    refine Fin.cases ?_ ?_ r
    · simp only [u,w,report,Fin.cons_zero,Script.run,recover_real D _ _ q hq,e]
    intro l
    simp only [u,report,Fin.cons_succ,Script.run,old_real,← obs_drop,Layout.encode_tail,e]
  intro R _ _ p hp
  have z := h.formal ((System.fits_extend _).mp hp).1
  have e (a) : applyRow (drop p) (v a) = t.run (s.read (drop p)) a := congrFun z a
  rw [System.read_extend]
  funext r
  refine Fin.cases ?_ ?_ r
  · simp only [u,output,Fin.cons_zero,Script.run,recover_formal _ _ q hq p hp,e]
  intro l
  simp only [u,output,Fin.cons_succ,Script.run,old_row,e]

theorem Script.compile (t : Script n m b) :
    ∃ D : Layout n (n+2*b), ∃ s : System n (n+2*b), ∃ v : Fin m → Row (n+2*b),
      Correct t D s v := by
  induction t with
  | start => exact ⟨_,_,_,correct_start n⟩
  | affine _ u ih =>
    obtain ⟨D,s,v,h⟩ := ih
    exact ⟨D,s,_,h.affine u⟩
  | product _ i j ih =>
    obtain ⟨D,s,v,h⟩ := ih
    exact h.product i j

assert_kernel_only script_of_circuit
assert_kernel_only Script.compile

end
end TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.LeapGate.Jet
