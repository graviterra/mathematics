import TetraStereo.Combinatorics.LeapGermLayers

/-! # No two nonincident line segments intersect at the rational pose -/
namespace TetraStereo.Combinatorics.Universal.LeapGerm.Drawing
noncomputable section
variable {n : ℕ} {v : ℚ}

def Shared {α : Type} (x y a b : α) : Prop := x = a ∨ x = b ∨ y = a ∨ y = b

theorem blocks_eq (h : Window n v) (a b : Block n) (e f : Fin 8)
    {t u : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (eq : edgePt v a e t = edgePt v b f u) : a = b := by
  obtain ⟨ea,la,_⟩ := edge_range h a e ht
  obtain ⟨eb,lb,_⟩ := edge_range h b f hu
  rw [eq] at ea la
  rcases lt_trichotomy (level a) (level b) with lt|he|gt
  · obtain ⟨z,ne⟩ := separate lt
    linarith [lb ne]
  · exact level_inj he
  · obtain ⟨z,ne⟩ := separate gt
    linarith [la ne]

theorem shared_inside (h : Window n v) (a b : Block n) (e f : Fin 8)
    {t u : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (eq : edgePt v a e t = edgePt v b f u) :
    Shared (a,src e) (a,dst e) (b,src f) (b,dst f) := by
  obtain rfl := blocks_eq h a b e f ht hu eq
  simpa [meet,Shared] using same_block v a e f ht hu eq

theorem meets_vertex (a : Block n) (e j : Fin 8) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hx : linX a (edgePt v a e t) = linX a (pt v (a,j)))
    (hy : linY a (edgePt v a e t) = linY a (pt v (a,j))) :
    src e = j ∨ dst e = j := by
  obtain ⟨ex,ey⟩ := project_edge v a e t
  obtain ⟨ix,iy⟩ := projected v a j
  rw [hx] at ex
  rw [hy] at ey
  exact at_vertex e j ht (ex.symm.trans ix) (ey.symm.trans iy)

theorem shared_connector (h : Window n v) (a b c : Block n) (e : Fin 8)
    (hc : level c = level b + 1) {t u : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (eq : edgePt v a e t = connector v b c u) :
    Shared (a,src e) (a,dst e) (b,leave b) (c,5) := by
  obtain ⟨lo,up,base⟩ := edge_range h a e ht
  rw [eq,connector_height v b c hc] at lo up base
  have step : floorZ c = floorZ b + 1 := by simp [floorZ,hc]; ring
  obtain ⟨hu₀,hu₁⟩ := hu
  have ab : level b ≤ level a := by
    by_contra! lt
    linarith [(separate lt).1]
  have ac : level a ≤ level c := by
    by_contra! lt
    obtain ⟨z,ne⟩ := separate lt
    linarith [up ne]
  rcases show level a = level b ∨ level a = level c by omega with hb|ha
  · obtain rfl := level_inj hb
    have p : src e = leave a ∨ dst e = leave a := by
      cases a with
      | none =>
        have u0 : u = 0 := by linarith [base rfl]
        rw [u0,at_start] at eq
        exact meets_vertex _ _ _ ht (congrArg _ eq) (congrArg _ eq)
      | some i =>
        apply meets_vertex (v := v) (some i) e _ ht <;> rw [eq] <;>
          simp [linX,linY,connector_eq v _ _ hc,Z]
    simp [Shared]
    tauto
  · obtain rfl := level_inj ha
    have ne : a ≠ none := by intro ha; simp [ha,level] at hc
    have u1 : u = 1 := by linarith [up ne]
    rw [u1,at_end] at eq
    have p := meets_vertex (v := v) a e 5 ht (congrArg _ eq) (congrArg _ eq)
    simp [Shared]
    tauto

theorem before {a b c d : Block n} (hb : level b = level a + 1)
    (hd : level d = level c + 1) (lt : level a < level c)
    {t u : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (eq : connector v a b t = connector v c d u) : False := by
  have hh := congrFun eq 2
  rw [connector_height v a b hb,connector_height v c d hd] at hh
  have z := (separate lt).1
  have t1 : t = 1 := by linarith [ht.2,hu.1]
  have u0 : u = 0 := by linarith [ht.2,hu.1]
  have step : floorZ b = floorZ a + 1 := by simp [floorZ,hb]; ring
  have bc : b = c := by
    apply level_inj
    have same : floorZ b = floorZ c := by linarith
    simpa [floorZ] using same
  subst c
  rw [t1,u0,at_end,at_start] at eq
  cases b with
  | none => simp [level] at hb
  | some j =>
    have r := (projected v (some j) 5).1
    rw [eq, (projected v (some j) (leave (some j))).1] at r
    exact (by norm_num : (3:ℝ) ≠ -1) r

theorem nonintersection (h : Window n v) {x y a b : Atom n} (e : Edge x y) (f : Edge a b)
    {t u : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (eq : interp (pt v x) (pt v y) t = interp (pt v a) (pt v b) u) : Shared x y a b := by
  cases e with
  | inside c i =>
    cases f with
    | inside d j => exact shared_inside h c d i j ht hu eq
    | bridge a b hb => exact shared_connector h c a b i hb ht hu eq
  | bridge c d hd =>
    cases f with
    | inside a j =>
      rcases shared_connector h a c d j hd hu ht eq.symm with e|e|e|e
      · exact .inl e.symm
      · exact .inr (.inr (.inl e.symm))
      · exact .inr (.inl e.symm)
      · exact .inr (.inr (.inr e.symm))
    | bridge a b hb =>
      rcases lt_trichotomy (level c) (level a) with lt|he|gt
      · exact (before hd hb lt ht hu eq).elim
      · rw [level_inj he]
        exact .inl rfl
      · exact (before hb hd gt hu ht eq.symm).elim

assert_kernel_only nonintersection
end
end TetraStereo.Combinatorics.Universal.LeapGerm.Drawing
