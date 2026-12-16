import TetraStereo.Combinatorics.ShortExactCapsRoot

/-!
# Compressing a flat without losing any restricted affine reading

On a subset where t fixed coordinates are parametrized over the
rationals by r integer rows, replace them by r prime-field rows.
There is no size bound on the parametrization, and the remaining
coordinates are retained. Every affine reading on each smaller
restriction is still available, including all nine-point moments.
-/

namespace Zakharov.Transport
open Short Last Family Finset EmptySimplexPacking ShortDimension
open scoped Classical

variable {m n d t r e q : ℕ} {K : Type} [Field K]

/-- Affine containment between arrays of possibly different dimensions. -/
def Carries (X : Fin n → Fin t → K) (Z : Fin n → Fin d → K) : Prop :=
  LinearMap.range (ev X) ≤ LinearMap.range (ev Z)

theorem Carries.affine {X : Fin n → Fin t → K} {Z : Fin n → Fin d → K}
    (h : Carries X Z) {H : Type} {f : H → Fin n} {a : Row H}
    (ha : Short.affine (X ∘ f) a) : Short.affine (Z ∘ f) a := by
  obtain ⟨c,u,hu⟩ := ha
  obtain ⟨⟨b,v⟩,eq⟩ := h (show ev X (c,u) ∈ LinearMap.range (ev X) from ⟨_,rfl⟩)
  exact ⟨b,v,fun i => (hu i).trans (congrFun eq.symm (f i))⟩

variable [Fact q.Prime]

theorem Carries.hollow {X : Fin m → Fin t → ZMod q} {Z : Fin n → Fin d → ZMod q}
    {f : Fin n ↪ Fin m} (h : Carries (X ∘ f) Z) (hx : Hollow q X) : Hollow q Z := by
  intro g hg i j
  apply f.injective
  apply hx (f ∘ g) _ i j
  funext l
  have entry : (fun a => X (f a) l) ∈ LinearMap.range (ev (X ∘ f)) := by
    refine ⟨(0,Pi.single l 1),?_⟩
    funext a
    simp [ev, Pi.single_apply,ite_mul]
  obtain ⟨⟨c,u⟩,e⟩ := h entry
  have he (a) : X (f a) l = c + ∑ j, u j * Z a j := congrFun e.symm a
  have hz (l) : ∑ a, Z (g a) l = 0 := by simpa [sum_apply] using congrFun hg l
  simp only [sum_apply,Function.comp_apply,he,sum_add_distrib,Pi.zero_apply]
  rw [sum_comm]
  simp [← mul_sum,hz,nsmul_eq_mul]

theorem flat_chart {Y : Fin m → Fin (t+d) → ZMod q}
    (hY : Hollow q Y) {A : Matrix (Fin (t+1)) (Fin m) ℤ}
    (one : ∀ i, A 0 i = 1)
    (hi : LinearIndependent (ZMod q) (A.map (Int.castRingHom (ZMod q))).row)
    (ha : ∀ i, Short.affine Y (A.row i))
    (f : Fin n ↪ Fin m) (o : Fin n) (v : Configuration (Fin n) r)
    (gen : ∀ j : Fin t, Generated v (fun _ => True) (fun i => A j.succ (f i))) :
    ∃ Z : Fin n → Fin (d+r) → ZMod q, Hollow q Z ∧ Carries (Y ∘ f) Z := by
  letI : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  obtain ⟨W,hw⟩ := many_fields (d:=t) (e:=d) Y (fun j i => (A j.succ i : ZMod q))
    (fun j => ha j.succ) (fun c u he => by
      have zero := Fintype.linearIndependent_iff.mp hi (Fin.cons c u) (by
        funext i
        simpa [Fin.sum_univ_succ,sum_apply,Matrix.row,one] using he i)
      exact ⟨zero 0,fun l => zero l.succ⟩)
  obtain ⟨z,hz⟩ := axis_rows (p:=q) o (fun j : Fin t => fun i => A j.succ (f i))
    (fun j i => v i j) gen
  choose a ea using hz
  let Z (i : Fin n) : Fin (d+r) → ZMod q :=
    Fin.append (fun j => W j (f i)) (fun j => z j i)
  have incl : Carries (Y ∘ f) Z := by
    rintro _ ⟨⟨c,u⟩,rfl⟩
    obtain ⟨s,b,w,eq⟩ := hw (ev Y (c,u)) ⟨c,u,fun _ => rfl⟩
    refine ⟨(b + ∑ j, w j * (A j.succ (f o) : ZMod q),
      Fin.append s (fun k => ∑ j, w j * a j k)),?_⟩
    funext i
    change _ = ev Y (c,u) (f i)
    rw [eq]
    change (b + ∑ j, w j * (A j.succ (f o) : ZMod q)) +
      (∑ l, (Fin.append s (fun k => ∑ j, w j * a j k) l) * Z i l) = _
    rw [Fin.sum_univ_add]
    have expand : ∑ j, w j * (A j.succ (f i) : ZMod q) =
        (∑ j, w j * (A j.succ (f o) : ZMod q)) +
        ∑ k, (∑ j, w j * a j k) * z k i := by
      conv_lhs =>
        enter [2, j]
        rw [ea j i]
      simp only [mul_add, sum_add_distrib, mul_sum, sum_mul, mul_assoc]
      rw [sum_comm (s:=univ) (t:=univ) (f:=fun j k => w j * (a j k * z k i))]
    rw [expand]
    simp only [Z,Fin.append_left,Fin.append_right]
    ac_rfl
  exact ⟨Z,incl.hollow hY,incl⟩

theorem flat_bound {Y : Fin m → Fin (t+d) → ZMod q} (hq : 2^1048576 < q)
    (hY : Hollow q Y) {A : Matrix (Fin (t+1)) (Fin m) ℤ}
    (one : ∀ i, A 0 i = 1)
    (hi : LinearIndependent (ZMod q) (A.map (Int.castRingHom (ZMod q))).row)
    (ha : ∀ i, Short.affine Y (A.row i))
    (f : Fin n ↪ Fin m) (v : Configuration (Fin n) r)
    (gen : ∀ j : Fin t, Generated v (fun _ => True) (fun i => A j.succ (f i)))
    (small : d+r ≤ 4) : n ≤ L (d+r) := by
  by_cases hn : n = 0
  · simp [hn]
  obtain ⟨Z,hZ,_⟩ := flat_chart hY one hi ha f ⟨0,by omega⟩ v gen
  rw [← Last.through_four Fact.out hq _ small]
  exact (wSizes_iff Fact.out).mp ⟨Z,hZ⟩

theorem flat_nine {Y : Fin m → Fin (t+d) → ZMod q} (hq : 2^1048576 < q)
    (hY : Hollow q Y) {A : Matrix (Fin (t+1)) (Fin m) ℤ}
    (one : ∀ i, A 0 i = 1)
    (hi : LinearIndependent (ZMod q) (A.map (Int.castRingHom (ZMod q))).row)
    (ha : ∀ i, Short.affine Y (A.row i))
    (f : Fin 9 ↪ Fin m) (v : Configuration (Fin 9) r)
    (gen : ∀ j : Fin t, Generated v (fun _ => True) (fun i => A j.succ (f i)))
    (three : d+r = 3) :
    ∃ a b c : Fin 9, ∀ w : Row (Fin 9), Short.affine (Y ∘ f) w →
      (∀ i, (w i).natAbs ≤ 2^2685) → ∑ i, w i = 3 * (w a + w b + w c) := by
  obtain ⟨Z,hZ,h⟩ := flat_chart hY one hi ha f 0 v gen
  have go {k : ℕ} (hk : k = 3) {Z : Fin 9 → Fin k → ZMod q}
      (hZ : Hollow q Z) (h : Carries (Y ∘ f) Z) :
      ∃ a b c : Fin 9, ∀ w : Row (Fin 9), Short.affine (Y ∘ f) w →
        (∀ i, (w i).natAbs ≤ 2^2685) → ∑ i, w i = 3 * (w a + w b + w c) := by
    subst k
    obtain ⟨a,b,c,e⟩ := nine_prime_rows hq hZ
    exact ⟨a,b,c,fun w hw => e w (h.affine (f:=id) hw)⟩
  exact go three hZ h

assert_kernel_only Carries.affine
assert_kernel_only Carries.hollow
assert_kernel_only flat_chart
assert_kernel_only flat_bound
assert_kernel_only flat_nine
#print axioms Zakharov.Transport.flat_nine
end Zakharov.Transport
