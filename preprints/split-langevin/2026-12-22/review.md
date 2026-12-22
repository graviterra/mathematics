# Adversarial checks on the two arguments

These checks were carried out by collaborating AI agents. They complement Lean replay. They do not constitute external human review.

| Attempt to break the result | What survives |
|---|---|
| A turn lies exactly at a grid point. | The incoming convention counts the left end and excludes the right end. Grid approximation is from below. An individual deterministic range has zero probability of a turn. |
| The earlier extremum range is selected from the future. | It is never used as an adapted stop. First test at deterministic lower levels, extend through later signs, and then select in a countable partition. |
| The curves and sequences are only equivalent after discarding null sets. | One measurable event gives equality of trace fields for every positive terminal range. The forecast theorem explicitly supplies curve-measurable versions. |
| The single-time transforms do not imply independence of the final duration. | Weighted future tests give the joint transform. Positivity permits cancellation. Separate uniqueness arguments and extension from rectangles yield independence of the gap from the **joint** field. |
| Near zero a mesh estimate may cease to be uniform. | First work above a fixed positive lower range. Then use summable squared turns and the Euler product to remove that cutoff. Each finite likelihood weight is at most one. |
| Truncation loses the terminal sign or biases the omitted sum. | Only the maximum-time forecast uses the sign. The omitted contribution has conditional mean half the square of the last retained range. With zero turns the reference range is the prescribed upper cutoff. |
| A first-order concavity bound need not control both sides of the slope. | The proof uses the polarized lower inequality as well as the upper support. It handles unbounded tail inputs with separate estimates. |
| Matching two unordered lists may already determine the halving gain. | The two words have equal visited-height multisets as well as equal row multisets and comparison sums. Their normalized baselines differ. This is not a matched-baseline experiment. |
| The exit moment equations might be vacuous. | An explicit table inhabits the recurrence. The discrete earlier gain equals 5/7 at range five and reaches its minimum at ten. A stochastic derivation of the recursions remains separate. |

## Reproduce the additional arithmetic checks

The following standalone calculation uses the original information recursion on exact fractions, checks the residual-risk conversion and integrates the two Volterra equations from both pure signs. The last integral checks the Poisson product average against the unconditional completion transform. These numerical checks use finite examples. They cannot certify an invariance principle. Compare the output to `verification/crosscheck.log` in the export.

~~~python
from fractions import Fraction as Q
import mpmath as mp
mp.mp.dps = 70

def test_order(a,z):
    u,v = 1/z,z
    e = z**4/(1+a*a)
    def gain(ratios):
        w = q = Q(0)
        p = Q(1)
        levels = []
        for r in ratios:
            w += p**2*(a+r)**2
            p *= r
            q += e/(p*p)
            levels.append(p)
        def information(t):
            x = Q(0)
            for r in reversed(ratios):
                x = ((r+a)**2+(r*r+(e/t)*a*a)*x)/(1+(e/t)*(1+x))
            return x
        return (w,q,sorted(levels),sorted(ratios)), information(4)/information(1)
    def excursions(word):
        return [r for x in word for r in (x,1/x)]
    lhs,h = gain(excursions([u,v,u*u,v*v]))
    rhs,l = gain(excursions([v,u,v*v,u*u]))
    assert lhs == rhs and l < 2 < h
    return float(h),float(l)

for n in (1,2,4,8):
    print("a=7/10, z=10^(-%d), gains" % n, test_order(Q(7,10),Q(1,10**n)))
for n in (0,1,2,10):
    extras = [Q(1,36*5**n)/v for v in (Q(1,12),Q(7,180),Q(4,45))]
    gains = [g-e for g,e in zip((Q(1,3),Q(5,7),Q(5,8)),extras)]
    assert gains == [(1-Q(1,5**n))/3,Q(5,7)*(1-Q(1,5**n)),Q(5,8)-Q(5,16*5**n)]
    print("turns",n,"gains",*(str(g) for g in gains))
for k in map(mp.mpf, ('1e-4','0.7','14')):
    c,d = mp.mpf('0.2'),mp.mpf('1.7')
    # Solve u' + (exp(-kx)*v)' = -ku and the equation for -k.
    for u,v in [(1,0),(0,1)]:
        def uv(x):
            a = (mp.cosh(k*c/2)/mp.cosh(k*x/2))**2
            b = (mp.sinh(k*c/2)/mp.sinh(k*x/2))**2
            return (a*(u+v)+b*(u-v))/2,(a*(u+v)-b*(u-v))/2
        for z in (k,-k):
            err = uv(d)[0]+mp.exp(z*d)*uv(d)[1]-u-mp.exp(z*c)*v-z*mp.quad(lambda x:uv(x)[0],[c,d])
            assert abs(err) < mp.mpf('1e-55')
    f = lambda x: k*x/mp.sinh(k*x)
    ell = mp.quad(lambda x:(f(x)-1)/x,[0,d])
    assert abs(mp.exp(ell)*f(d)-2/(1+mp.cosh(k*d))) < mp.mpf('1e-55')
    print("k",k,"two signs, both tilts and integrated product pass")
~~~
