import TetraStereo.Combinatorics.LeapGateProduct

namespace TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.LeapGate
open HexagonStrip FM
open scoped InnerProductSpace
noncomputable section

/-! Rational straight-line programs. An affine stage can select, duplicate
or discard any wires, including the original inputs. A multiplication
retains all preceding wires and appends the product, so the same value can
feed many later stages. The realization uses exactly n + 2b ring slots. -/

inductive Lin (m : ℕ) : (Vec m → ℝ) → Prop
  | coord (i : Fin m) : Lin m (fun y => y i)
  | const (q : ℚ) : Lin m (fun _ => q)
  | add {f g : Vec m → ℝ} : Lin m f → Lin m g → Lin m (fun y => f y + g y)
  | scale (q : ℚ) {f : Vec m → ℝ} : Lin m f → Lin m (fun y => q * f y)

inductive Circuit (n : ℕ) : {m : ℕ} → ℕ → (Vec n → Vec m) → Prop
  | start : Circuit n 0 (fun x => x)
  | affine {b m l : ℕ} {F : Vec n → Vec m} (a : Fin l → Vec m → ℝ) :
      Circuit n b F → (∀ i, Lin m (a i)) → Circuit n b (fun x i => a i (F x))
  | product {b m : ℕ} {F : Vec n → Vec m} (i j : Fin m) :
      Circuit n b F →
      Circuit n (b+1) (fun x => Fin.cons (F x i * F x j) (F x) : Vec n → Vec (m+1))

variable {n k b m : ℕ} {D : Layout n k} {F : Vec n → Vec m} {v : Fin m → Wire k}

def report (v : Fin m → Wire k) (p : Field k) : Vec m := fun i => v i (obs p)

structure Realizes (D : Layout n k) (v : Fin m → Wire k) (F : Vec n → Vec m) : Prop where
  layout : D.Good
  affine : ∀ i, Aff k (v i)
  values : ∀ x, Box x → report v (D.encode x) = F x

theorem Lin.bind {f : Vec m → ℝ} (hf : Lin m f) (hv : ∀ i, Aff k (v i)) :
    Aff k (fun z => f (fun i => v i z)) := by
  induction hf with
  | coord i => exact hv i
  | const q => exact .const q
  | add _ _ ih jh => exact ih.add jh
  | scale q _ ih => exact ih.scale q

theorem Realizes.map (h : Realizes D v F) {l : ℕ} (a : Fin l → Vec m → ℝ)
    (ha : ∀ i, Lin m (a i)) :
    Realizes D (fun i z => a i (fun j => v j z)) (fun x i => a i (F x)) := by
  refine ⟨h.layout,fun i => (ha i).bind h.affine,fun x hx => ?_⟩
  funext i
  exact congrArg (a i) (h.values x hx)

theorem Realizes.product (h : Realizes D v F) (i j : Fin m) :
    ∃ E : Layout n (k+2), ∃ u : Fin (m+1) → Wire (k+2),
      Realizes E u (fun x => Fin.cons (F x i * F x j) (F x)) := by
  obtain ⟨w,hw,g,hg,he⟩ := product_pair (h.affine i) (h.affine j)
  let u : Fin (m+1) → Wire (k+2) := Fin.cons g (fun l z => v l (drop z))
  refine ⟨D.extend w,u,h.layout.extend hw,?_,?_⟩
  · intro l
    refine Fin.cases ?_ ?_ l
    · simpa only [u,Fin.cons_zero] using hg
    · intro r
      simpa only [u,Fin.cons_succ] using (h.affine r).drop
  intro x hx
  have ho (l) : v l (obs (D.encode x)) = F x l := congrFun (h.values x hx) l
  funext l
  refine Fin.cases ?_ ?_ l
  · simp only [report,u,Fin.cons_zero,he D x,ho]
  intro r
  simp only [report,u,Fin.cons_succ,← obs_drop,Layout.encode_tail,ho]

theorem Circuit.realize (c : Circuit n b F) :
    ∃ D : Layout n (n+2*b), ∃ v : Fin m → Wire (n+2*b), Realizes D v F := by
  induction c with
  | start =>
    exact ⟨Layout.start n,(Layout.start n).input,Layout.start_good n,
      (Layout.start_good n).input,(Layout.start_good n).extract⟩
  | affine a _ ha ih =>
    obtain ⟨D,v,h⟩ := ih
    exact ⟨D,_,h.map a ha⟩
  | product i j _ ih =>
    obtain ⟨D,v,h⟩ := ih
    exact h.product i j

assert_kernel_only Realizes.product
assert_kernel_only Circuit.realize

end
end TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.LeapGate
