import TetraStereo.Combinatorics.GeoClassNormals

/-!
# Three hyperplanes have only finitely many projective types

If the three normals are independent, take the dual axes. Otherwise a
common vector survives, and modding it out gives three lines in a plane.
This includes all coincidences and works in characteristic two.
-/
namespace Zakharov.Specialize.Triple
open scoped Classical
variable {K : Type} [Field K] [Fintype K]

def Shape (Y : Fin 3 → E K) (c : Fin 3 → K) (H : E K) : Prop :=
  (∃ k : Fin 3, ∃ a : K, H = a • Y k) ∨
    (∃ a : K, H = a • (c 0 • Y 0 + c 1 • Y 1 + c 2 • Y 2))

omit [Fintype K] in
theorem Shape.axis (Y : Fin 3 → E K) (c : Fin 3 → K) (k : Fin 3) : Shape Y c (Y k) :=
  Or.inl ⟨k,1,by simp⟩

omit [Fintype K] in
private theorem Frame.first {x y z : E K} (h : Frame x y z) : Frame y z x := by
  intro r
  obtain ⟨a,b,c,h⟩ := h r
  exact ⟨b,c,a,by rw [h]; abel⟩

omit [Fintype K] in
private theorem Frame.second {x y z : E K} (h : Frame x y z) : Frame x z y := by
  intro r
  obtain ⟨a,b,c,h⟩ := h r
  exact ⟨a,c,b,by rw [h]; abel⟩

theorem position (n : Fin 3 → E K →ₗ[K] K) (hn : ∀ g, ∃ w, n g w ≠ 0) :
    ∃ (Y : Fin 3 → E K) (c : Fin 3 → K), ∀ g, ∃ p q r : E K,
      Shape Y c p ∧ Shape Y c q ∧ Shape Y c r ∧
      Frame p q r ∧ n g p = 0 ∧ n g q = 0 := by
  let N (v : E K) : E K := fun g => n g v
  by_cases hi : Function.Injective N
  · have hs := Finite.surjective_of_injective hi
    choose Y hY using fun j : Fin 3 => hs (fun i => if j = i then 1 else 0)
    have he (j i : Fin 3) : n i (Y j) = if j = i then 1 else 0 := congrFun (hY j) i
    have f : Frame (Y 0) (Y 1) (Y 2) := by
      intro v
      refine ⟨n 0 v,n 1 v,n 2 v,hi ?_⟩
      funext i
      fin_cases i <;> simp [N,he]
    refine ⟨Y,0,?_⟩
    intro g
    fin_cases g
    · exact ⟨_,_,_,Shape.axis Y 0 1,Shape.axis Y 0 2,Shape.axis Y 0 0,f.first,
        by change n 0 _ = _; simp [he],by change n 0 _ = _; simp [he]⟩
    · exact ⟨_,_,_,Shape.axis Y 0 0,Shape.axis Y 0 2,Shape.axis Y 0 1,f.second,
        by change n 1 _ = _; simp [he],by change n 1 _ = _; simp [he]⟩
    · exact ⟨_,_,_,Shape.axis Y 0 0,Shape.axis Y 0 1,Shape.axis Y 0 2,f,
        by change n 2 _ = _; simp [he],by change n 2 _ = _; simp [he]⟩
  · unfold Function.Injective at hi
    push_neg at hi
    obtain ⟨s,t,hst,hne⟩ := hi
    let z := s - t
    have hz (g : Fin 3) : n g z = 0 :=
      (map_sub (n g) s t).trans (sub_eq_zero.mpr (congrFun hst g))
    obtain ⟨x,y,f⟩ := complete (show z ≠ 0 from sub_ne_zero.mpr hne)
    let a (g : Fin 3) := n g y
    let b (g : Fin 3) := -(n g x)
    have nz (g : Fin 3) : a g ≠ 0 ∨ b g ≠ 0 := by
      by_contra! h
      have hx : n g x = 0 := neg_eq_zero.mp h.2
      have hy : n g y = 0 := h.1
      obtain ⟨w,hw⟩ := hn g
      obtain ⟨u,v,t,e⟩ := f w
      exact hw (by simp [e,hx,hy,hz])
    obtain ⟨X,Y,c,d,v,hv,hh,hs⟩ := Family.normalize_three x y a b nz
    let U := ![X,Y,z]
    let A := ![c,d,(0:K)]
    let H (g : Fin 3) := a g • x + b g • y
    have hH (g : Fin 3) : Shape U A (H g) := by
      rcases hh g with ⟨k,h⟩|⟨k,h⟩|⟨k,h⟩
      · exact Or.inl ⟨0,k,funext h⟩
      · exact Or.inl ⟨1,k,funext h⟩
      · refine Or.inr ⟨k,?_⟩
        change H g = k • (c • X + d • Y + (0:K) • z)
        rw [zero_smul,add_zero]
        exact funext h
    have hV (g : Fin 3) : Shape U A (v g) := by
      rcases hv g with he|he
      · rw [he]; exact Shape.axis U A 0
      · rw [he]; exact Shape.axis U A 1
    refine ⟨U,A,fun g => ⟨z,H g,v g,Shape.axis U A 2,hH g,hV g,?_,hz g,?_⟩⟩
    · intro w
      obtain ⟨e,p,q,hw⟩ := f w
      obtain ⟨r,s,hs⟩ := hs g p q
      have h : p • x + q • y = r • H g + s • v g := funext hs
      exact ⟨e,r,s,by rw [hw,add_assoc,h,←add_assoc]⟩
    · simp only [H,map_add,map_smul,smul_eq_mul,a,b]
      ring

theorem coordinate_planes (x y : Fin 3 → E K) (h : ∀ g, Indep (x g) (y g)) :
    ∃ (Y : Fin 3 → E K) (c : Fin 3 → K) (P Q R : Fin 3 → E K), ∀ g,
      Shape Y c (P g) ∧ Shape Y c (Q g) ∧ Shape Y c (R g) ∧
      Frame (P g) (Q g) (R g) ∧ (∀ t, Pair (x g) (y g) t ↔ Pair (P g) (Q g) t) := by
  choose n hn he using fun g => normal (h g)
  obtain ⟨Y,c,hY⟩ := position n hn
  choose P Q R hp hq hr hf hz hw using hY
  exact ⟨Y,c,P,Q,R,fun g => ⟨hp g,hq g,hr g,hf g,fun t =>
    (he g t).symm.trans (reduce (hf g) (n g) (hn g) (hz g) (hw g) t)⟩⟩

assert_kernel_only coordinate_planes
end Zakharov.Specialize.Triple
