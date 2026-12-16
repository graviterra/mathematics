"""Emit cached line predicates and their kernel equalities for GeoFaceFast."""
from generate_face import emit, source

_, sp = source()

print('''import TetraStereo.Combinatorics.GeoFaceSmall
namespace Zakharov.Face
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
''')
for label, pred, expr in [
    ("L",lambda d,a,x,y,X,Y: sp.long((d,x,y,a)), "select left (fun i => long d (i/5) (i%5) a)"),
    ("R",lambda d,a,x,y,X,Y: sp.long((d,X,Y,a)), "select right (fun i => long d (i/5) (i%5) a)"),
    ("Y",lambda d,a,x,y,X,Y: sp.centered(y,d,a), "select left (fun i => center (i%5) d a)"),
    ("Z",lambda d,a,x,y,X,Y: sp.centered(Y,d,a), "select right (fun i => center (i%5) d a)"),
    ("M",lambda d,a,x,y,X,Y: sp.centered(x,X,a), "meet a")]:
    masks=[]
    for k in range(25 if label!='M' else 5):
        mask=0
        for i in range(25):
            for j in range(25):
                x,y=divmod(i,5)
                X,Y=divmod(j,5)
                if pred(*divmod(k,5),x,y,X,Y):
                    mask |= 1<<(625*(x+y+X+Y)+25*i+j)
        masks.append((k,mask))
    print(f"def fast{label} (k : ℕ) : ℕ :=\n  {emit(masks, 'k')}\n")
    v = "d a" if label!="M" else "a"
    k = "(5*d.val+a.val)" if label!="M" else "a.val"
    t = "(5*d+a)" if label!="M" else "a"
    e = "d < 5 ∧ a < 5" if label!="M" else "a < 5"
    checked = "⟨d,h.1⟩ ⟨a,h.2⟩" if label!="M" else "⟨a,h⟩"
    print(f"""theorem cache{label} : ∀ {v} : Fin 5, fast{label} {k} = {expr.replace(' d ', ' d.val ').replace(' a)', ' a.val)').replace('meet a','meet a.val')} := by decide +kernel
def tab{label} ({v} : ℕ) := if {e} then fast{label} {t} else {expr}
theorem tab{label}_eq ({v} : ℕ) : tab{label} {v} = {expr} := by
  unfold tab{label}
  split
  case isTrue h => exact cache{label} {checked}
  rfl
""")
print("""def fastSmall (e : Side) (a : ℕ) :=
  let L := tabL e.w a
  let R := tabR e.v a
  join 5 fun c =>
    let Y := tabY e.p c
    let Z := tabZ e.u c
    let maxMask := 2^(625*(19-e.mass a-c)) - 1
    (L &&& R &&& Y &&& Z &&& tabM c &&& maxMask) <<< (1250*c)

theorem fast_eq (e : Side) (a : ℕ) : fastSmall e a = small e a := by
  simp only [fastSmall,small,tabL_eq,tabR_eq,tabY_eq,tabZ_eq,tabM_eq]

assert_kernel_only fast_eq
end Zakharov.Face""")
