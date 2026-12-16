import TetraStereo.Combinatorics.ThreeLayerCap

/-! # Recovering cubic moments from quadratic restrictions

A maximal quadratically independent set of size d containing an affine
frame records all quadratic readings. For each coordinate multiple of
a weight vector, knowing the d−5 coefficients outside the frame suffices
once the original quadratic readings are fixed.
-/
namespace Zakharov.Lattice
open Finset EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {ι : Type} [Fintype ι] {p : ℕ} [Fact p.Prime] {v : ι → Space p 4}

def SupportedOn (A : Finset ι) (w : ι → ZMod p) : Prop := ∀ i, i ∉ A → w i = 0
def Determines (v : ι → Space p 4) (A : Finset ι) (d : ℤ) : Prop :=
  ∀ w : ι → ZMod p, Kills v w d → SupportedOn A w → ∀ i, w i = 0

theorem layer_basis (hv : Hollow p v) (big : 11 < Fintype.card ι) :
    ∃ A B : Finset ι, A ⊆ B ∧ A.card = 5 ∧ Determines v A 2 ∧ Determines v B 3 ∧
      ∀ w : ι → ZMod p, ∃ u, SupportedOn B u ∧ Kills v (w-u) 3 := by
  obtain ⟨A,_,size,ind⟩ := layer_frame hv univ (by simpa)
  let T := univ.filter fun B : Finset ι => A ⊆ B ∧ Determines v B 3
  have mem (B) : B ∈ T ↔ A ⊆ B ∧ Determines v B 3 := by simp [T]
  have hA : A ∈ T := (mem _).mpr ⟨Subset.rfl,
    fun w kw wz => ind w (fun l hl => kw l (by omega)) wz⟩
  obtain ⟨B,hb,mx⟩ := T.exists_max_image card ⟨A,hA⟩
  obtain ⟨sub,ib⟩ := (mem B).mp hb
  refine ⟨A,B,sub,size,ind,ib,?_⟩
  have pick (x : ι) : ∃ u : ι → ZMod p, SupportedOn B u ∧
      ∀ l : List (Fin 4), (l.length : ℤ) < 3 → ∑ i, u i * mon l (v i) = mon l (v x) := by
    by_cases hx : x ∈ B
    · refine ⟨fun i => if i = x then 1 else 0,fun i hi => if_neg (by rintro rfl; contradiction),
        fun l _ => by simp [ite_mul]⟩
    have no : ¬Determines v (insert x B) 3 := by
      intro h
      have le := mx _ ((mem _).mpr ⟨sub.trans (subset_insert _ _),h⟩)
      rw [card_insert_of_notMem hx] at le
      omega
    unfold Determines at no
    push_neg at no
    obtain ⟨w,kw,sz,i,ne⟩ := no
    have nz : w x ≠ 0 := by
      intro he
      apply ne
      refine ib w kw ?_ i
      intro j hj
      by_cases e : j = x
      · rwa [e]
      exact sz j (by simp [e,hj])
    refine ⟨fun j => (if j = x then 1 else 0) - (w x)⁻¹ * w j,?_,?_⟩
    · intro j hj
      by_cases e : j = x
      · simp [e,nz]
      simp [e,sz j (by simp [e,hj])]
    · intro l hl
      simp only [sub_mul,sum_sub_distrib,ite_mul,one_mul,zero_mul,mul_assoc,←mul_sum,
        kw l hl,mul_zero,sub_zero]
      simp
  choose t spec using pick
  intro w
  refine ⟨fun i => ∑ x, w x * t x i,?_,?_⟩
  · intro i hi
    exact sum_eq_zero fun x _ => by rw [(spec x).1 i hi,mul_zero]
  · intro l hl
    simp only [Pi.sub_apply,sub_mul,sum_sub_distrib,sum_mul]
    rw [sum_comm (s:=univ) (t:=univ) (f:=fun i x => w x * t x i * mon l (v i))]
    simp only [mul_assoc,←mul_sum,fun x => (spec x).2 l hl,sub_self]

theorem frame_rank (hv : Hollow p v) (big : 20 < Fintype.card ι)
    {A B : Finset ι} (sub : A ⊆ B) (size : A.card = 5) (ia : Determines v A 2)
    (rep : ∀ w : ι → ZMod p, ∃ u, SupportedOn B u ∧ Kills v (w-u) 3) :
    Fintype.card ι ≤ B.card + 4 * (B.card - 5) := by
  choose t spec using rep
  let X (w : ι → ZMod p) (j : Fin 4) (i : ι) := w i * v i j
  let code (w : ι → ZMod p) := (fun b : ↥B => t w b.val,
    fun (j : Fin 4) (d : ↥(B \ A)) => t (X w j) d.val)
  have replace (w z : ι → ZMod p) (l : List (Fin 4)) (hl : (l.length : ℤ) < 3) :
      ∑ i, (w-z) i * mon l (v i) = ∑ i, (t w - t z) i * mon l (v i) := by
    have hw := (spec w).2 l hl
    have hz := (spec z).2 l hl
    simp only [Pi.sub_apply,sub_mul,sum_sub_distrib] at hw hz ⊢
    rw [sub_eq_zero.mp hw,sub_eq_zero.mp hz]
  have inj : Function.Injective code := by
    intro w z h
    have eq (i) : t w i = t z i := by
      by_cases hi : i ∈ B
      · exact congrFun (congrArg Prod.fst h) (⟨i,hi⟩ : ↥B)
      · rw [(spec w).1 i hi,(spec z).1 i hi]
    have kw : Kills v (w-z) 3 := by
      intro l hl
      rw [replace w z l hl]
      simp [eq]
    have same (j : Fin 4) : Kills v (X w j - X z j) 3 := by
      have kt : Kills v (t (X w j) - t (X z j)) 2 := by
        intro l hl
        rw [← replace _ _ l (by omega)]
        simpa [X,mon,sub_mul,mul_assoc] using kw (j::l) (by simp; omega)
      have off : SupportedOn A (t (X w j) - t (X z j)) := by
        intro i hi
        rw [Pi.sub_apply,sub_eq_zero]
        by_cases hb : i ∈ B
        · exact congrFun (congrFun (congrArg Prod.snd h) j) (⟨i,mem_sdiff.mpr ⟨hb,hi⟩⟩ : ↥(B \ A))
        · rw [(spec _).1 i hb,(spec _).1 i hb]
      intro l hl
      rw [replace _ _ l hl]
      simp only [ia _ kt off,zero_mul,sum_const_zero]
    have full : Kills v (w-z) 4 := by
      intro l hl
      cases l with
      | nil => exact kw [] (by simp)
      | cons j l => simpa [X,mon,sub_mul,mul_assoc] using same j l (by simp at hl; omega)
    exact sub_eq_zero.mp (Classical.byContradiction fun ne => big.not_ge (layer_cubic_small hv full ne))
  have le := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_fun,Fintype.card_prod,Fintype.card_coe,ZMod.card,
    Fintype.card_fin,←pow_mul,←pow_add] at le
  rw [card_sdiff_of_subset sub,size,Nat.mul_comm (B.card-5) 4] at le
  exact (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp le

theorem three_quadratic_24 (hv : Hollow p v) :
    ∃ E : Finset ι, E.card ≤ 24 ∧
      ∀ w : ι → ZMod p, Kills v w 3 → (∀ i ∈ E, w i = 0) → ∀ i, w i = 0 := by
  by_cases small : Fintype.card ι ≤ 24
  · exact ⟨univ,by simpa,fun _ _ z i => z i (mem_univ i)⟩
  obtain ⟨A,B,sub,size,ia,ib,rep⟩ := layer_basis hv (by omega)
  have r := frame_rank hv (by omega) sub size ia rep
  have := layer_cap_35 hv
  exact ⟨Bᶜ,by rw [card_compl]; omega,fun w kw z => ib w kw (fun i hi => z i (mem_compl.mpr hi))⟩

assert_kernel_only layer_basis
assert_kernel_only frame_rank
assert_kernel_only three_quadratic_24
#print axioms Zakharov.Lattice.three_quadratic_24
end Zakharov.Lattice
