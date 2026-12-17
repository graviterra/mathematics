import TetraStereo.Combinatorics.UniversalMolJointSourceWidth

/-!
# Exact recovery by adding one signed ratio to the optimal scalar

Write a and b for the squared diagonals. The labelled determinant v
satisfies 4 v² = a b (4−a−b). At fixed a−b the signed ratio v/(a b)
therefore fixes both diagonals and the orientation, including the flat
configuration. The division is continuous on the injective poses.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four
open HexagonStrip HexagonCage

noncomputable def vol (p : Map4) := volumeAt 0 p 1 2 3

noncomputable def code (p : Map4) : ℝ × ℝ :=
  (A p - B p, vol p / (A p * B p))

variable {p q : Map4}

theorem metric (hp : Realizes rows p) (hq : Realizes rows q)
    (a : A p = A q) (b : B p = B q) :
    ∀ i j, ‖p i-p j‖^2 = ‖q i-q j‖^2 := by
  have u := hp.2
  have v := hq.2
  simp only [rows,List.forall_mem_cons,Constraint.Holds,Band.exactly_iff,Rat.cast_one] at u v
  obtain ⟨x,_,y,z,_,w,_⟩ := u
  obtain ⟨x',_,y',z',_,w',_⟩ := v
  have e01 := congrArg (fun t : ℝ => t^2) (x.trans x'.symm)
  have e03 := congrArg (fun t : ℝ => t^2) (y.trans y'.symm)
  have e12 := congrArg (fun t : ℝ => t^2) (z.trans z'.symm)
  have e23 := congrArg (fun t : ℝ => t^2) (w.trans w'.symm)
  unfold A at a
  unfold B at b
  intro i j
  fin_cases i <;> fin_cases j <;>
    first | assumption | (rw [sub_self,sub_self]) | (rw [norm_sub_rev,norm_sub_rev (q _)]; assumption)

theorem volume_frame (x y z : ℝ) : vol (frame x y z) = -4*x*y*z := by
  simp [vol,frame,volumeAt,det,Matrix.cons_val_two]
  ring

theorem volume_law (hp : Realizes rows p) :
    4 * vol p ^ 2 = A p * B p * (4 - A p - B p) := by
  have h : Feasible (A p) (B p) := necessary hp
  obtain ⟨u,v,w⟩ := sample_spec h
  have sq := Atlas.volume_product (metric hp u v.symm w.symm) 0 1 2 3 0 1 2 3
  change vol p * vol p = vol (sample _ _) * vol (sample _ _) at sq
  rw [pow_two,sq,← pow_two,sample,volume_frame]
  simp only [mul_pow,Real.sq_sqrt (by linarith only [h.1] : 0 ≤ A p / 4),
    Real.sq_sqrt (by linarith only [h.2.1] : 0 ≤ B p / 4),
    Real.sq_sqrt (by linarith only [h.2.2] : 0 ≤ 1-A p/4-B p/4)]
  ring

private theorem flat (h : Realizes rows p) (v : vol p = 0) (i j k : Fin 4) :
    volumeAt 0 p i j k = 0 := by
  have pos : Feasible (A p) (B p) := necessary h
  obtain ⟨fit,u,w⟩ := sample_spec pos
  have gap : 1 - A p/4 - B p/4 = 0 := by
    have r := volume_law h
    rw [v,zero_pow (by decide),mul_zero] at r
    have e := (mul_eq_zero.mp r.symm).resolve_left (mul_pos pos.1 pos.2.1).ne'
    linarith only [e]
  have sq := Atlas.volume_product (metric h fit u.symm w.symm) 0 i j k 0 i j k
  have z (a : Fin 4) : sample (A p) (B p) a 2 = 0 := by
    fin_cases a <;> simp [sample,gap,frame,Matrix.cons_val_two]
  have zero : volumeAt 0 (sample (A p) (B p)) i j k = 0 := by
    simp [volumeAt,det,z]
  rw [zero,mul_zero] at sq
  exact mul_self_eq_zero.mp sq

theorem proper (hp : Realizes rows p) (hq : Realizes rows q)
    (a : A p = A q) (b : B p = B q) (v : vol p = vol q) : Proper p q := by
  have m := metric hp hq a b
  rcases Atlas.proper_or_neg m with pr|pr
  · exact pr
  have neg := ((sameShape_iff 0 _ _).mpr pr).2 1 2 3
  rw [Atlas.volume_neg] at neg
  change vol p = -vol q at neg
  have z : vol p = 0 := by linarith only [v,neg]
  exact (sameShape_iff 0 _ _).mp ⟨m,fun i j k =>
    (flat hp z i j k).trans (flat hq (v.symm.trans z) i j k).symm⟩

theorem code_equation (h : Realizes rows p) :
    4*(code p).2^2 * (A p * B p) = 4 - A p - B p := by
  have pos : Feasible (A p) (B p) := necessary h
  have nz := (mul_pos pos.1 pos.2.1).ne'
  change 4*(vol p / (A p * B p))^2 * (A p * B p) = _
  rw [div_pow,mul_div_assoc',volume_law h]
  field_simp [pos.1.ne',pos.2.1.ne']

theorem code_iff (hp : Realizes rows p) (hq : Realizes rows q) :
    code p = code q ↔ Proper p q := by
  constructor
  · intro eq
    have x : A p - B p = A q - B q := congrArg Prod.fst eq
    have y : (code p).2 = (code q).2 := congrArg Prod.snd eq
    have e := code_equation hp
    rw [y] at e
    have z := code_equation hq
    have f : (A p - A q) * (4*(code q).2^2*(B p+A q) + 2) = 0 := by
      linear_combination e - z + (1 + 4*(code q).2^2*A q)*x
    have u : Feasible (A p) (B p) := necessary hp
    have v : Feasible (A q) (B q) := necessary hq
    have pos : 0 < 4*(code q).2^2*(B p+A q) + 2 :=
      add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) (add_pos u.2.1 v.1).le) (by norm_num)
    have a := sub_eq_zero.mp ((mul_eq_zero.mp f).resolve_right pos.ne')
    have b : B p = B q := by linarith only [a,x]
    refine proper hp hq a b ?_
    change vol p / (A p * B p) = vol q / (A q * B q) at y
    rw [a,b] at y
    exact (div_left_inj' (mul_pos v.1 v.2.1).ne').mp y
  intro pr
  obtain ⟨m,v⟩ := (sameShape_iff 0 _ _).mpr pr
  simp only [code,A,B,vol,m,v]

theorem code_continuous : ContinuousOn code (Realizes rows) := by
  have nz (p : Map4) (h : Realizes rows p) : A p * B p ≠ 0 :=
    (mul_pos (necessary h).1 (necessary h).2.1).ne'
  unfold code
  apply ContinuousOn.prodMk
  · unfold A B
    fun_prop
  apply ContinuousOn.div _ _ nz
  · unfold vol volumeAt det
    fun_prop
  unfold A B
  fun_prop

assert_kernel_only metric
assert_kernel_only volume_frame
assert_kernel_only volume_law
assert_kernel_only proper
assert_kernel_only code_equation
assert_kernel_only code_iff
assert_kernel_only code_continuous
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four
