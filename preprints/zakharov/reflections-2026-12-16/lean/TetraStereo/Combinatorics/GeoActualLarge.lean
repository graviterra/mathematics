import TetraStereo.Combinatorics.GeoActualAll
import TetraStereo.Combinatorics.GeoActualLocal
import TetraStereo.Combinatorics.GeoFaceChart

namespace Zakharov.Actual
open Face Face.Chart

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem ordered : registry.edges = batches.flatten.map (·.key) := by decide +kernel

theorem certified {k a : ℕ} (hk : k∈registry.edges) (ha : a<5) :
    ∃ t, test k a t = true := by
  rw [ordered] at hk
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hk
  obtain ⟨rs,hg,hi⟩ := List.mem_flatten.mp hr
  have ok : valid r=true := List.all_eq_true.mp (List.all_eq_true.mp passed _ hg) _ hi
  unfold valid at ok
  exact ⟨_, List.all_eq_true.mp ok _ (List.mem_range.mpr ha)⟩

def All (X : Chart) := ∀ a b c d, Distinct a b c d → Legal (X.face a b c d)

variable {X : Chart}
theorem maximum (h : All X) : ∃ a b c d, Distinct a b c d ∧ X.Maximal (X.face a b c d) := by
  let S : Set ℕ := {m | ∃ a b c d, Distinct a b c d ∧ (X.face a b c d).mass = m}
  have ub : BddAbove S := by
    refine ⟨20,?_⟩
    rintro _ ⟨a,b,c,d,hd,rfl⟩
    exact le (h a b c d hd)
  have ne : S.Nonempty :=
    ⟨_,0,1,2,3,by simp [Distinct],rfl⟩
  obtain ⟨a,b,c,d,hd,he⟩ := Nat.sSup_mem ne ub
  refine ⟨a,b,c,d,hd,fun i j k l hij => ?_⟩
  rw [he]
  exact le_csSup ub ⟨i,j,k,l,hij,rfl⟩

theorem normalize {a b c d : I} (ha : Distinct a b c d)
    (hm : X.Maximal (X.face a b c d)) (h : Legal (X.face a b c d))
    (hl : 19 ≤ (X.face a b c d).mass) :
    ∃ i j k, Distinct i j k d ∧ X.Maximal (X.face i j k d) ∧ (X.face i j k d).code ∈ registry.edges := by
  obtain ⟨g,hg,hk⟩ := (large (h.2 hl)).2.2
  have aux {i j k : I} (hd : Distinct i j k d)
      (eq : (X.face i j k d).mass = (X.face a b c d).mass)
      (e : (X.face i j k d).code ∈ registry.edges) :
      Distinct i j k d ∧ X.Maximal (X.face i j k d) ∧ (X.face i j k d).code ∈ registry.edges :=
    ⟨hd,fun i' j' k' l' hd' => by rw [eq];exact hm _ _ _ _ hd',e⟩
  simp only [Facet.orientations,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨a,b,c,ha,hm,hk⟩
  · refine ⟨b,c,a,aux (by unfold Distinct at *;grind) (by simp only [face,Facet.mass];omega) hk⟩
  · refine ⟨c,a,b,aux (by unfold Distinct at *;grind) (by simp only [face,Facet.mass];omega) hk⟩
  · refine ⟨b,a,c,aux (by unfold Distinct at *;grind) (by simp only [face,Facet.mass];omega) hk⟩
  · refine ⟨a,c,b,aux (by unfold Distinct at *;grind) (by simp only [face,Facet.mass];omega) hk⟩
  · refine ⟨c,b,a,aux (by unfold Distinct at *;grind) (by simp only [face,Facet.mass];omega) hk⟩


theorem bounded (X : Chart) (a b c d : I) : (X.face a b c d).Bounded :=
  ⟨(X.v a).isLt,(X.x a b).isLt,(X.x b a).isLt,(X.v b).isLt,(X.x a c).isLt,
    (X.o d).isLt,(X.x b c).isLt,(X.x c a).isLt,(X.x c b).isLt,(X.v c).isLt⟩

theorem oriented {a b c d : I} (ha : Distinct a b c d) (h : All X)
    (hm : X.Maximal (X.face a b c d))
    (hk : (X.face a b c d).code ∈ registry.edges) : X.size ≤ 42 := by
  have hf := bounded X a b c d
  have k1 : sideAB (X.face a b c d).code = (X.face a b d c).edge := by
    change (Facet.read (X.face a b c d).code).edge = _
    rw [Facet.decode hf]
    rfl
  have k2 : sideBC (X.face a b c d).code = (X.face b c d a).edge := by
    change (Facet.read (X.face a b c d).code).rotate.edge = _
    rw [Facet.decode hf]
    rfl
  have k3 : sideCA (X.face a b c d).code = (X.face c a d b).edge := by
    change (Facet.read (X.face a b c d).code).rotate.rotate.edge = _
    rw [Facet.decode hf]
    rfl
  let sp (i : I) := 5*(X.x i d).val + (X.x d i).val
  have lt (i : I) : sp i < 25 := by unfold sp; omega

  have hd1 : Distinct a b d c := by unfold Distinct at ha ⊢;grind
  have hd2 : Distinct b c d a := by unfold Distinct at ha ⊢;grind
  have hd3 : Distinct c a d b := by unfold Distinct at ha ⊢;grind
  have A := legal_bit (h _ _ _ _ hd1) (bounded X _ _ _ _) (hm _ _ _ _ hd1) (le (h _ _ _ _ ha))
  have B := legal_bit (h _ _ _ _ hd2) (bounded X _ _ _ _) (hm _ _ _ _ hd2) (le (h _ _ _ _ ha))
  have C := legal_bit (h _ _ _ _ hd3) (bounded X _ _ _ _) (hm _ _ _ _ hd3) (le (h _ _ _ _ ha))
  obtain ⟨t,ok⟩ := certified hk (X.v d).isLt
  simp only [test,Facet.decode hf,k1,k2,k3] at ok
  have lh (i j : I) (c : Fin 5) : H (sp i) (sp j) c <25 := by unfold H s sp;omega
  have lc := Tree.sound ok (lt a) (lt b) (lt c) (lh a b (X.o c)) (lh b c (X.o a))
    (lh c a (X.o b)) A B C
  have total := X.total ha
  clear * - lc total
  unfold H sp at lc
  omega

assert_kernel_only oriented
end Zakharov.Actual
