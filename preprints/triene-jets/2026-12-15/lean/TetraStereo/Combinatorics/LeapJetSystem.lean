import TetraStereo.Combinatorics.LeapJetTerm

namespace TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.LeapGate.Jet
open HexagonStrip FM
open scoped InnerProductSpace
noncomputable section

/-! Formal rows with the same coefficients as the real observation
system. The structural equations consist of the local unit and axis
conditions and equality of X with its designated affine drive. -/

structure System (n k : ℕ) where
  input : Fin n → Row k
  drive : Fin k → Row k

variable {n k m : ℕ} {R : Type} [CommRing R] [Algebra ℚ R]

def nilVec (x : Fin n → R) := ∀ i, IsNilpotent (x i)
def output (v : Fin m → Row k) (p : Sites R k) : Fin m → R := fun i => applyRow p (v i)

theorem Frame.input_inj {p q : Frame R} (hp : p.Local) (hq : q.Local)
    (e : p.input = q.input) : p=q := by
  have hn := hp.near_u
  rw [← hp.input_eq] at hn
  exact (Frame.unique hn).unique ⟨hp,rfl⟩ ⟨hq,e.symm⟩

namespace System

def Matches (s : System n k) (D : Layout n k) : Prop :=
  (∀ i, D.input i = realWire (s.input i)) ∧ (∀ i, D.drive i = realWire (s.drive i))

def Fits (s : System n k) (p : Sites R k) : Prop :=
  (∀ i, (p i).Local) ∧ ∀ i, (p i).input = applyRow p (s.drive i)

def read (s : System n k) (p : Sites R k) := output s.input p

def Fiber (s : System n k) (x : Fin n → R) (p : Sites R k) := s.Fits p ∧ s.read p = x

structure Regular (s : System n k) : Prop where
  localInput : ∀ {R : Type} [CommRing R] [Algebra ℚ R] {p : Sites R k},
    s.Fits p → nilVec (s.read p)
  solve : ∀ {R : Type} [CommRing R] [Algebra ℚ R] {x : Fin n → R},
    nilVec x → ∃! p, s.Fiber x p

def start (n : ℕ) : System n n where
  input i := Term.scale 8 (.var (i,true))
  drive i := .var (i,true)

theorem matches_start (n : ℕ) : (start n).Matches (Layout.start n) :=
  ⟨fun _ => rfl,fun _ => rfl⟩

theorem start_read (p : Sites R n) (i : Fin n) :
    (start n).read p i = 8 * (p i).input := by
  change algebraMap ℚ R 8 * (p i).input = _
  rw [map_ofNat]

theorem start_regular (n : ℕ) : (start n).Regular where
  localInput := by
    intro R _ _ p hp i
    rw [start_read,(hp.1 i).input_eq]
    exact nil_mul (hp.1 i).near_u _
  solve := by
    intro R _ _ x hx
    have hu : IsUnit (8:R) := by simpa using unit_num R 8 (by decide)
    obtain ⟨r,hr⟩ := hu.exists_right_inv
    choose p hp using fun i => (Frame.unique (nil_mul (hx i) r)).exists
    have he : (start n).read p = x := by
      funext i
      rw [start_read,(hp i).2,← mul_assoc,hr,one_mul]
    refine ⟨p,⟨⟨fun i => (hp i).1,fun _ => rfl⟩,he⟩,?_⟩
    rintro q ⟨hq,hq'⟩
    funext i
    apply Frame.input_inj (hq.1 i) (hp i).1
    apply hu.mul_left_cancel
    rw [← start_read,← start_read,hq',he]

def extend (s : System n k) (w : Fin 2 → Row k) : System n (k+2) where
  input i := old (s.input i)
  drive := pair (fun i => old (w i)) (fun i => old (s.drive i))

variable {s : System n k} {D : Layout n k} {w : Fin 2 → Row k}

theorem Matches.extend (h : s.Matches D) (w : Fin 2 → Row k) :
    (s.extend w).Matches (D.extend (fun i => realWire (w i))) := by
  constructor
  · intro i
    funext z
    simp only [Layout.extend,System.extend,h.1,old_real]
  apply pair_all
  · intro i
    funext z
    simp only [Layout.drive_head,System.extend,pair_head,old_real]
  · intro i
    funext z
    simp only [Layout.drive_old,System.extend,pair_old,old_real,h.2]

theorem read_extend (p : Sites R (k+2)) :
    (s.extend w).read p = s.read (drop p) := by
  funext i
  simp only [read,output,extend,old_row]

theorem fits_extend (p : Sites R (k+2)) :
    (s.extend w).Fits p ↔ s.Fits (drop p) ∧
      ∀ i, (p (headIx k i)).Local ∧ (p (headIx k i)).input = applyRow (drop p) (w i) := by
  constructor
  · rintro ⟨hp,hd⟩
    refine ⟨⟨fun i => hp i.succ.succ,fun i => ?_⟩,fun i => ⟨hp _,?_⟩⟩
    · simpa only [extend,pair_old,old_row] using hd i.succ.succ
    simpa only [extend,pair_head,old_row] using hd (headIx k i)
  rintro ⟨hp,hh⟩
  constructor
  · exact pair_all (fun i => (hh i).1) (fun i => hp.1 i)
  apply pair_all
  · intro i
    simpa only [extend,pair_head,old_row] using (hh i).2
  intro i
  simpa only [extend,pair_old,old_row] using hp.2 i

theorem Regular.extend (h : s.Regular)
    (hw : Layout.Drives (fun i => realWire (w i))) : (s.extend w).Regular where
  localInput := by
    intro R _ _ p hp
    rw [read_extend]
    exact h.localInput ((fits_extend _).mp hp).1
  solve := by
    intro R _ _ x hx
    obtain ⟨p,⟨hp,he⟩,hu⟩ := h.solve hx
    choose q hq using fun i =>
      (Frame.unique (row_nil hp.1 (w := w i) (hw.center i))).exists
    refine ⟨pair q p,⟨?_,?_⟩,?_⟩
    · rw [fits_extend,drop_pair]
      exact ⟨hp,fun i => by rw [pair_head]; exact hq i⟩
    · rw [read_extend,drop_pair,he]
    rintro y ⟨hy,hy'⟩
    rw [fits_extend] at hy
    rw [read_extend] at hy'
    have ht := hu (drop y) ⟨hy.1,hy'⟩
    apply funext
    apply pair_all
    · intro i
      rw [pair_head]
      exact Frame.input_inj (hy.2 i).1 (hq i).1 (by rw [(hy.2 i).2,(hq i).2,ht])
    intro i
    rw [pair_old]
    exact congrFun ht i

end System

assert_kernel_only System.start_regular
assert_kernel_only System.Regular.extend
assert_kernel_only System.Matches.extend

end
end TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.LeapGate.Jet
