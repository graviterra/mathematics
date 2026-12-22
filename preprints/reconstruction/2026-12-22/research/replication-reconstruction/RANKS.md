# Recovering intersections from replicated ranks

**Graviterra** · Independent composition

[Overview](README.md) · [Subspace theorem](SUBSPACES.md) · [Finite checks](CHECKS.md)

Suppose we can measure dimensions of sums of replicated subspaces. How
much of the original arrangement can we read from those numbers?

* With a test space $C$, the exponential growth rate of its replicated
  overlap with the sum gives the largest individual intersection dimension.
* With ranks for all labelled subfamilies, a finite number of degrees
  determines **every intersection dimension**, even when ordinary
  inclusion–exclusion for dimensions fails.
* Both statements hold in expectation for independent, identically
  distributed draws of the entire arrangement. The recovered quantities
  are then expectations of intersection dimensions on **one** draw.

These are written proofs. The second result uses established theorems on
linear ideals. The [earlier two-factor argument](../gaussian-noise/RIGIDITY.md)
has a separate Lean replay. No formal verification of the extensions here
is claimed.

## 1. The overlap with a test space

Let $V$ be finite dimensional over any field $K$. Fix $C,A_1,\ldots,A_m$
in $V$, all linear subspaces, with $m\ge1$. Tensor products of subspaces
denote their images in the ambient tensor product. For $S\subseteq[m]$ put

$$
R_n(S)=\sum_{i\in S} A_i^{\otimes n},\qquad
h_n(S)=\dim\left(C^{\otimes n}\cap R_n(S)\right).
$$

Set $h_n=h_n([m])$, $c=\dim C$, $b_i=\dim(C\cap A_i)$ and $b=\max_i b_i$.
At degree zero every tensor power is $K$, including the zeroth power of
the zero space. Empty sums are zero. Thus $h_0(S)=1$ for $S\ne\varnothing$
and $h_n(\varnothing)=0$. We use $0^0=1$.

An observer with access to ranks can compute $h_n(S)$ by subtracting
the rank of $C^{\otimes n}+R_n(S)$ from $c^n+\dim R_n(S)$.

**Theorem 1.** For $n\ge1$,

$$
 b^n\ \le\ h_n\ \le\
 \sum_{j=0}^{\min(n,m-1)}\binom nj(c-b)^j b^{n-j},
 \qquad
 \boxed{\lim_{n\to\infty}h_n^{1/n}=\max_i\dim(C\cap A_i).}
 \tag{1}
$$

In particular, if no single $A_i$ contains $C$, the fraction $h_n/c^n$
tends to zero. If $b=0$, the overlap is exactly zero for $n\ge m$.

**Proof.** The lower bound uses $(C\cap A_i)^{\otimes n}$ for a maximizing
$i$. For the upper bound fix $i\in S$ and quotient the first factor by
$A_i$. Write $\pi_i:V\to V/A_i$. On the intersection defining $h_n(S)$,
the kernel is contained in

$$
 (C\cap A_i)\otimes\left(C^{\otimes(n-1)}\cap R_{n-1}(S)\right),
$$

and the image is contained in

$$
 \pi_i(C)\otimes
 \left(C^{\otimes(n-1)}\cap R_{n-1}(S\setminus\{i\})\right).
$$

Indeed the first space before taking the quotient lies in
$C\otimes C^{\otimes(n-1)}$ and $V\otimes R_{n-1}(S)$. Quotienting removes
summand $i$. These inclusions use the identity
$(U\otimes W)\cap(U'\otimes W')=(U\cap U')\otimes(W\cap W')$,
seen by choosing bases adapted to each pair. Rank–nullity gives

$$
 h_n(S)\le b_i h_{n-1}(S)+(c-b_i)h_{n-1}(S\setminus\{i\}).
 \tag{2}
$$

The right side increases weakly with $b_i$ by monotonicity in $S$.
Replace $b_i$ by $b$ and use induction on $n$ with Pascal's identity,
using $|S|$ in place of $m$. This gives (1). For $b>0$ the upper bound
is $b^n$ times a polynomial in $n$ for $n\ge m-1$. The case $b=0$ follows
directly. $\square$

Keep the individual $b_i$ in (2) and write $g_n(S)=c^n-h_n(S)$ for the
rank gained by adjoining the test space. Then

$$
 g_n(S)\ge b_i g_{n-1}(S)+(c-b_i)g_{n-1}(S\setminus\{i\}).
$$

Dropping the nonnegative first term successively, with
$g_0(\varnothing)=1$, gives

$$
 \boxed{g_m([m])\ge\prod_{i=1}^m\dim\big(C/(C\cap A_i)\big).}
 \tag{3}
$$

The vanishing of this gain is equivalent to containment in a single
member. The reverse implication follows by tensoring the inclusion.

### Sharpness

Let $V=U\oplus P$ with $\dim U=b$ and $\dim P=2$. Take $m+1$ distinct
lines $L,L_1,\ldots,L_m$ in $P$, whenever the field has enough lines.
Put $C=U\oplus L$ and $A_i=U\oplus L_i$. Decompose the tensor product by
the set of slots occupied by $P$. If that set has size $j$, the line
$L^{\otimes j}$ lies in $\sum_i L_i^{\otimes j}$ precisely for $j<m$.

Indeed, any $j+1$ distinct line powers of degree $j$ are independent.
For each chosen line use one linear form per other line, vanishing on
that other line and nonzero on the chosen one. Their tensor product
separates the chosen power. All line powers lie in a space of dimension
at most $j+1$ since their word coordinates depend only on the number of
occurrences of the second basis vector. This works in every characteristic.
For $j\ge m$, one can separate the chosen power from the other $m$ by
padding the $m$ forms with additional forms nonzero on the chosen line.

Thus $h_n=\sum_{j=0}^{\min(n,m-1)}\binom nj b^{n-j}$, attaining the upper
bound at every degree. In particular the polynomial factor of degree
$m-1$ can be necessary when $b>0$.

## 2. Independent random draws

On a probability space let each draw $u$ specify the whole tuple
$(C(u),A_1(u),\ldots,A_m(u))$ in a fixed finite-dimensional $V$. Allow
arbitrary dependence within one draw. For independent draws
$u_1,\ldots,u_n$ of the same law, form

$$
 C_{[n]}=\bigotimes_{s=1}^n C(u_s),\qquad
 R_n(S)=\sum_{i\in S}\bigotimes_{s=1}^n A_i(u_s).
$$

Each summand uses one index across every slot. Assume all dimensions
used below are measurable on the indicated product spaces, including
ranks of quotient arrangements when those are used. They are bounded
at each fixed degree. Define

$$
 h_n(S)=\mathbb E\dim(C_{[n]}\cap R_n(S)),\qquad
 c=\mathbb E\dim C(u),\qquad b_i=\mathbb E\dim(C(u)\cap A_i(u)).
$$

Equations (1)–(3) hold with these values, using $c-b_i$ for the factors
on the right of (3). Indeed, the proof of (2) works pointwise with the
first factor taken from $u_1$ and the remaining factors from the other
draws. Independence factors the expectations. For the lower bound in
(1), fix the same maximizing index before drawing the tuple.

In particular, writing $p_i=\Pr(C(u)\nsubseteq A_i(u))$,

$$
 \mathbb E\!\left[\dim(C_{[m]}+R_m([m]))-\dim R_m([m])\right]
 \ge \prod_i (c-b_i)\ge\prod_i p_i.
$$

Zero expected gain is equivalent to **one fixed index** containing the
test space almost surely. More generally, expected gain at most
$\varepsilon$ implies $p_i\le\varepsilon^{1/m}$ for some $i$. The gain
is unnormalized. The result uses exact products of the specified cuts.
A filtration combined by adding grades may have other terms in its cuts,
and would require a separate argument. The earlier
[rectangular bound](../gaussian-noise/TetraStereo/Gaussian/TensorCost.lean#L39)
allows more general local inclusions in the two-factor case.

## 3. The full sequence from finitely many ranks

From here on use a labelled family $A_1,\ldots,A_m$ and let
$r_n(I)=\mathbb E\dim R_n(I)$ for $I\subseteq[m]$. A deterministic family
is the special case of a one-point probability space. Define, for each
nonempty $J$,

$$
 T_J(u)=\bigcap_{i\in J} A_i(u),\qquad t_J=\mathbb E\dim T_J(u),
 \qquad
 D_n(J)=\sum_{I\subseteq J}(-1)^{|J|-|I|}r_n(I).
$$

For $I\subseteq J$, let $r_k^J(I)$ be the corresponding expected rank
using the subspaces $A_i(u)/T_J(u)$ in $V/T_J(u)$ at each draw. Write

$$
 d_k(J)=\sum_{I\subseteq J}(-1)^{|J|-|I|} r_k^J(I),\qquad
 s_J=\max(1,|J|-1).
$$

**Theorem 2.** For all $n\ge0$,

$$
 \boxed{
 D_n(J)=\sum_{k=0}^{\min(n,s_J-1)}
 \binom nk\,t_J^{\,n-k}d_k(J),\qquad
 r_n([m])=\sum_{\varnothing\ne J\subseteq[m]}D_n(J).
 }
 \tag{4}
$$

In particular $d_0(J)=(-1)^{|J|+1}$. For $|J|=2$ this gives
$D_n(J)=-t_J^n$, the usual two-space dimension formula. With three labels
one gets $D_n(J)=t_J^n+n\,t_J^{n-1}d_1(J)$ for $n\ge1$. The second term
measures failure of ordinary inclusion–exclusion.

### Why the quotient coefficients stop

We first prove a deterministic lemma allowing the slots to differ.
Let $q\ge2$ and $k\ge q-1$. For each slot $a=1,\ldots,k$ take subspaces
$B_{i,a}\subseteq W_a$ for $1\le i\le q$, such that
$\bigcap_{i=1}^q B_{i,a}=0$ in every slot. Then

$$
 \sum_{I\subseteq[q]}(-1)^{q-|I|}
 \dim\left(\sum_{i\in I}\bigotimes_{a=1}^k B_{i,a}\right)=0.
 \tag{5}
$$

**Proof.** We use two results about homogeneous polynomial rings.
For linear subspaces with zero common intersection, the alternating sum
of the Hilbert series of the intersections of their linear ideals is a
polynomial by [Derksen, Corollary 6.2](https://arxiv.org/pdf/math/0510584#page=9).
Consequently the corresponding alternating sum of Hilbert *polynomials*
of the quotient rings vanishes. The second input is the bound on the
regularity of an intersection of $p$ linear ideals by $p$ from
[Derksen and Sidman, Theorem 2.1](https://arxiv.org/pdf/math/0109035#page=3).
We use ideals generated by annihilating linear forms, so the argument
concerns polynomial restrictions, even over finite fields. One may extend
scalars to an infinite field without changing any dimension or intersection
here.

For any subset $F\subseteq[k]$ of retained slots set
$W=\bigoplus_{a\in F}W_a$, $B_i=\bigoplus_{a\in F}B_{i,a}$,
$S=\operatorname{Sym}(W^*)$ and let $P_i$ be the linear ideal of $B_i$.
Put $M_I=S/\bigcap_{i\in I}P_i$ with $M_\varnothing=0$.
The $B_i$ have zero common intersection.

For clarity, the alternating Hilbert polynomial identity applies even
to repeated labels or nested subspaces. Form the complex whose term at
index $j$ is the direct sum of the $M_I$ for $|I|=j$, with alternating
quotient maps deleting one index. Away from the homogeneous maximal
ideal some $P_i$ becomes the unit ideal, since the sum of the $P_i$ is
the ideal of zero. There deletion of $i$ identifies the two halves of
the complex by isomorphisms. Their mapping cone is contractible.
Thus the homology modules are supported only at the origin, hence have
finite length. Taking the Euler characteristic in large degree gives
the claimed zero polynomial. This is the localization argument behind
the cited identity.

We check the precise degree where the Hilbert functions agree with
their polynomials. If $I$ is nonempty and all $B_i$ in $I$ are zero,
$M_I=K$ and agreement holds in all positive degrees. Otherwise discard
the zero subspaces in $I$. Write $N=\dim W\ge1$. Regularity gives a
minimal graded free resolution of $M_I$ whose shifts $e$ at step $j$
satisfy $e\le |I|-1+j$. This also holds when $M_I=S$. Its length is
at most $N-1$. Indeed $M_I$ embeds in the direct sum of the coordinate
rings of the nonzero subspaces in $I$. No nonzero element is killed by
all variables, so top Koszul homology vanishes. The Koszul resolution of
the residue field then gives zero Tor in degrees $N$ and above, proving
the length claim by minimality.

Thus $e\le q+N-2$. In degree $k\ge q-1$, the dimension of every
$S(-e)_k$ agrees with the polynomial $\binom{k-e+N-1}{N-1}$, since
the upper argument is nonnegative even when $k<e$. Taking alternating
sums in the resolution gives agreement for $M_I$. Derksen's result
therefore gives

$$
 \sum_{I\subseteq[q]}(-1)^{q-|I|}\dim (M_I)_k=0
$$

for each retained set $F$, including $W=0$ by the zero case.

Finally take the alternating sum over $F$ with signs $(-1)^{k-|F|}$.
The rings are graded separately in every slot. Retaining $F$ takes the
pieces supported on $F$, as seen by restricting polynomials to each
$B_i$ separately. Inclusion–exclusion keeps exactly the pieces using
all slots. At total degree $k$ only multidegree $(1,\ldots,1)$ survives.
In that degree $M_I$ is the image of

$$
 \bigotimes_{a=1}^k W_a^*\longrightarrow
 \bigoplus_{i\in I}\bigotimes_{a=1}^k B_{i,a}^*.
$$

The dual map sums the tensor inclusions. Its rank is the summand
dimension in (5), proving the lemma. $\square$

### Proof of Theorem 2

Apply (5) in each tuple of quotient spaces. It gives $d_k(J)=0$ for
$k\ge |J|-1$ when $|J|\ge2$. For a singleton the only quotient subspace
is zero, so $d_k(J)=0$ for $k\ge1$.

Fix $J$. At each slot split $V$ as $T_J(u)$ plus a complement. For every
$i\in J$, the same splitting writes $A_i(u)$ as the common part plus
a copy of its quotient. Decomposing the tensor space according to the
set of slots in the complement gives a direct sum. For any $I\subseteq J$,
a block with $k$ quotient slots contributes the quotient rank there
times the product of the dimensions of $T_J$ in the other slots.
Independence makes its expectation $r_k^J(I)t_J^{n-k}$. The dimensions
are independent of the chosen complements, so no measurable choice of
splittings is required. Summing over the $\binom nk$ blocks, then taking
the alternating sum over $I$, proves the first formula in (4). The
second is Boolean inversion. $\square$

## 4. What the rank data determine

**Intersection dimensions.** For every nonempty labelled $J$,

$$
 \boxed{\displaystyle
 \lim_{n\to\infty}|D_n(J)|^{1/n}=t_J.}
$$

If $t_J>0$, (4) gives $D_n(J)=t_J^n P_J(n)$ with $\deg P_J<s_J$ and
$P_J(0)=(-1)^{|J|+1}\ne0$. If $t_J=0$, the sequence vanishes for
$n\ge s_J$.

**A finite decoder.** Only degrees through $2s_J-1$ are needed. Fix $J$
and suppress it in the notation. Use real arithmetic on the rank data,
regardless of the field of the original spaces. Form the Hankel matrices

$$
 H_p=(D_{i+j})_{0\le i,j<p},\qquad
 H_p^+=(D_{i+j+1})_{0\le i,j<p},\qquad q=\operatorname{rank}H_s.
$$

Then $q\ge1$, $H_q$ is invertible and

$$
 \boxed{t=\frac{1}{q}\operatorname{tr}(H_q^+H_q^{-1}).}
$$

To see this, let $r=1+\max\{k:d_k\ne0\}$, which exists since $d_0\ne0$.
For $0\le i<p$, $0\le a<r$ put $L_{ia}=\binom ia t^{i-a}$ if $i\ge a$
and zero otherwise. With $B=(d_{a+b})_{0\le a,b<r}$, Vandermonde's
binomial identity gives $H_p=LBL^{\mathsf T}$. The first $r$ rows of $L$
are unit lower triangular for $p\ge r$, and $B$ is invertible since
its antidiagonal is $d_{r-1}$ and all entries beyond it vanish.
Consequently $q=r$ and $H_q$ is invertible. With $p=q$, shifting the
row index by one replaces $L$ by $L(tI+N)$, where $N$ has ones just
above the diagonal and zeros elsewhere, by Pascal's identity. Thus
$H_q^+H_q^{-1}=L(tI+N)L^{-1}$, proving the formula even for $t=0$.
This exact decoder gives no conditioning bound for noisy data.

**All higher ranks.** If $E$ is the forward shift, Pascal's identity
gives $(E-t_J)^{s_J}D(J)=0$. The same finite data therefore determine
all subsequent ranks. Formula (4) expresses $r_n([m])$ as a sum of
polynomials times exponentials for $n\ge\max(1,m-1)$, with bases among
the positive $t_J$. The same argument gives an exact formula for
$h_n([m])$. Adjoin the label $0$ for $C$ and use

$$
 h_n([m])=c^n+r_n([m])-r_n(\{0\}\cup[m])
 =-\sum_{\varnothing\ne J\subseteq[m]}D_n(\{0\}\cup J).
$$

For $n\ge m$ its possible bases are the positive values of
$\mathbb E\dim(C\cap\bigcap_{i\in J} A_i)$.
Theorem 1 identifies the largest surviving base when $b>0$. For a fixed
base $b$ the polynomial degree is at most one less than the number of
indices with $b_i=b$, since each index in a contributing $J$ must attain
that maximum.

**Scope.** Subfamily ranks carry more information than the single sequence
$\dim R_n([m])$. Even every subfamily rank is invariant under simultaneous
changes of basis, so recovering the actual subspaces in $V$ requires more
information. Conversely, intersection dimensions alone need not determine
the low-degree coefficients. Three distinct lines in a plane and three
independent lines in a three-dimensional ambient space have identical
intersection dimensions for all nonempty subfamilies, while their total
ranks in degree one differ. The correction terms in (4) retain precisely
the additional coefficients needed to compute the replicated ranks.
