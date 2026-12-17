import TetraStereo.Combinatorics.GeoFaceLift

/-! Actual twenty-site weights on the integer tetrahedron 3Δ₃. -/
namespace Zakharov.Face
abbrev I := Fin 4

def Distinct (a b c d : I) := a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d

structure Chart where
  v : I → Fin 5
  x : I → I → Fin 5
  o : I → Fin 5

namespace Chart
variable (X : Chart)
def face (a b c d : I) : Facet :=
  ⟨X.v a,X.x a b,X.x b a,X.v b,X.x a c,X.o d,X.x b c,X.x c a,X.x c b,X.v c⟩

def size := ∑ i, ((X.v i).val+(X.o i).val + ∑ j, if i=j then 0 else (X.x i j).val)

def Valid := ∀ a b c d, Distinct a b c d → (X.face a b c d).Valid

theorem sum4 {a b c d : I} (h : Distinct a b c d) (f : I → ℕ) :
    ∑ i, f i = f a + f b + f c + f d := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := h
  have e : ({a,b,c,d} : Finset I) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp [h1,h2,h3,h4,h5,h6,I]
  rw [← e]
  simp [h1,h2,h3,h4,h5,h6,Nat.add_assoc]

theorem total {a b c d : I} (h : Distinct a b c d) :
    X.size = (X.face a b c d).mass + (X.v d).val +
     s (5*(X.x a d).val + (X.x d a).val) +
     s (5*(X.x b d).val + (X.x d b).val) +
     s (5*(X.x c d).val + (X.x d c).val) +
     (X.o c).val + (X.o a).val + (X.o b).val := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := h
  simp only [size, sum4 (a:=a) (b:=b) (c:=c) (d:=d) ⟨h1,h2,h3,h4,h5,h6⟩,
    h1,h2,h3,h4,h5,h6,Ne.symm h1,Ne.symm h2,Ne.symm h3,Ne.symm h4,Ne.symm h5,
    Ne.symm h6,if_true,if_false,face,Facet.mass,s]
  omega

variable {X}
def Maximal (X : Chart) (f : Facet) :=
  ∀ a b c d, Distinct a b c d → (X.face a b c d).mass ≤ f.mass

theorem maximum (h : X.Valid) : ∃ a b c d, Distinct a b c d ∧ X.Maximal (X.face a b c d) := by
  let S : Set ℕ := {m | ∃ a b c d, Distinct a b c d ∧ (X.face a b c d).mass = m}
  have ub : BddAbove S := by
    refine ⟨20,?_⟩
    rintro _ ⟨a,b,c,d,hd,rfl⟩
    exact (h a b c d hd).le
  have ne : S.Nonempty :=
    ⟨_,0,1,2,3,by simp [Distinct],rfl⟩
  obtain ⟨a,b,c,d,hd,he⟩ := Nat.sSup_mem ne ub
  refine ⟨a,b,c,d,hd,fun i j k l hij => ?_⟩
  rw [he]
  exact le_csSup ub ⟨i,j,k,l,hij,rfl⟩

theorem normalize {a b c d : I} (ha : Distinct a b c d)
    (hm : X.Maximal (X.face a b c d)) (h : (X.face a b c d).Valid)
    (hl : 19 ≤ (X.face a b c d).mass) :
    ∃ i j k, Distinct i j k d ∧ X.Maximal (X.face i j k d) ∧ Anchor (X.face i j k d).code := by
  obtain ⟨g,hg,hk⟩ := (h.large hl).2.2
  have aux {i j k : I} (hd : Distinct i j k d)
      (eq : (X.face i j k d).mass = (X.face a b c d).mass)
      (e : Anchor (X.face i j k d).code) :
      Distinct i j k d ∧ X.Maximal (X.face i j k d) ∧ Anchor (X.face i j k d).code :=
    ⟨hd,fun i' j' k' l' hd' => by rw [eq];exact hm _ _ _ _ hd',e⟩
  simp only [Facet.orientations,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨a,b,c,ha,hm,hk⟩
  · refine ⟨b,c,a,aux (by unfold Distinct at *;grind) (by simp only [face,Facet.mass];omega) hk⟩
  · refine ⟨c,a,b,aux (by unfold Distinct at *;grind) (by simp only [face,Facet.mass];omega) hk⟩
  · refine ⟨b,a,c,aux (by unfold Distinct at *;grind) (by simp only [face,Facet.mass];omega) hk⟩
  · refine ⟨a,c,b,aux (by unfold Distinct at *;grind) (by simp only [face,Facet.mass];omega) hk⟩
  · refine ⟨c,b,a,aux (by unfold Distinct at *;grind) (by simp only [face,Facet.mass];omega) hk⟩

theorem layers {a b c d : I} (ha : Distinct a b c d) (h : X.Valid)
    (hm : X.Maximal (X.face a b c d)) :
    let k := (X.face a b c d).code
    Nonempty (Layers X.size (population k) k) := by
  let f := X.face a b c d
  have H : f.Bounded := by
    unfold f face
    exact ⟨(X.v a).isLt,(X.x a b).isLt,(X.x b a).isLt,(X.v b).isLt,(X.x a c).isLt,
      (X.o d).isLt,(X.x b c).isLt,(X.x c a).isLt,(X.x c b).isLt,(X.v c).isLt⟩
  have k1 : sideAB f.code = (X.face a b d c).edge := by
    change (Facet.read f.code).edge = _
    rw [Facet.decode H]
    rfl
  have k2 : sideBC f.code = (X.face b c d a).edge := by
    change (Facet.read f.code).rotate.edge = _
    rw [Facet.decode H]
    rfl
  have k3 : sideCA f.code = (X.face c a d b).edge := by
    change (Facet.read f.code).rotate.rotate.edge = _
    rw [Facet.decode H]
    rfl
  change Nonempty (Layers X.size (population f.code) f.code)
  rw [Facet.pop,Facet.decode H]
  let sp (i : I) := 5*(X.x i d).val + (X.x d i).val
  have lt (i : I) : sp i < 25 := by unfold sp; omega
  refine ⟨⟨X.v d,sp a,sp b,sp c,X.o c,X.o a,X.o b,(h _ _ _ _ ha).le,(X.v d).isLt,
    lt _,lt _,lt _,?_,?_,?_,X.total ha⟩⟩
  · rw [k1]
    have hd : Distinct a b d c := by unfold Distinct at *;grind
    exact (h _ _ _ _ hd).row (hm _ _ _ _ hd) (X.o c).isLt (X.x d a).isLt (X.x d b).isLt
  · rw [k2]
    have hd : Distinct b c d a := by unfold Distinct at *;grind
    exact (h _ _ _ _ hd).row (hm _ _ _ _ hd) (X.o a).isLt (X.x d b).isLt (X.x d c).isLt
  · rw [k3]
    have hd : Distinct c a d b := by unfold Distinct at *;grind
    exact (h _ _ _ _ hd).row (hm _ _ _ _ hd) (X.o b).isLt (X.x d c).isLt (X.x d a).isLt

assert_kernel_only layers
assert_kernel_only normalize

end Chart
end Zakharov.Face
