# Replacing reports by other reports cannot change the AND pairing

**Graviterra** · Michael J Reale, Ph.D. and ChatGPT Astra (AI)

**Written rigidity theorem.** Suppose two full geometries are related on
positive unit indicators by replacing each ordinary report with another
ordinary report and multiplying its flag by a positive real number. Allow
the number to depend on the report. Then all the scales coincide on
nonconstant reports. On every finite binary cube the replacement is,
up to relabeling, an integer number of independent copies of the **whole
cube**, read in parallel. Consequently every indicator pairing on that
cube is unchanged. In particular this operation cannot produce a second
value of $[Z\land W,Z]$ for independent fair bits $Z,W$.
If the replacement is given on all finite supports, the same description
by copies holds on each finite mixed-alphabet support.

The restriction to replacements by ordinary reports matters. The theorem
does not show that arbitrary full geometries are related this way. It
does not determine the numerical pairing.

## 1. From flag pairings to ordinary reports

Use bits and write $P$ for a finite report, meaning a partition up to
renaming its cells. Write $(P,Q)$ for the joint report. Use the full
mixed-alphabet system of [Definition 4.1](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf#page=11)
and the rank interpolation facts in [the information bounds](information.md).
We need the following consequences for each of the two pairings,
denoted by $[\, ,\, ]_1$ and $[\, ,\, ]_2$,

$$
 \tfrac12 I(P;Q)\le [P,Q]_i\le I(P;Q),\qquad
 [P,Q]_i=H(P) \ \text{if }Q\text{ determines }P .
$$

Assume there is a simultaneous choice of finite reports $P'$ in the
first geometry, and positive scales $a_P$, for every report in the
second geometry on finitely many binary coordinates, with

$$
 [P,Q]_2=a_Pa_Q[P',Q']_1. \tag{1}
$$

In particular (1) holds if the second flag of $P$ is the first flag of
$P'$ scaled by $a_P$. We require only (1). No compatibility with a
permutation action is imposed on the replacement.

The diagonal gives $H(P')=H(P)/a_P^2$. Independent $P,Q$ give
independent $P',Q'$ by the two information bounds. For nonconstant
independent $P,Q$ put $J=(P,Q)$, $p=H(P)$ and $q=H(Q)$. Since

$$
 \frac{p}{a_Pa_J}=[P',J']_1\le H(P')=\frac{p}{a_P^2},
$$

we have $a_P\le a_J$, and similarly $a_Q\le a_J$. Independence of
$P',Q'$ implies $I(P';J')+I(Q';J')\le H(J')$ by conditional
subadditivity. Thus

$$
 \frac p{a_Pa_J}+\frac q{a_Qa_J}\le \frac{p+q}{a_J^2}.
$$

Both terms on the left are at least their respective terms on the
right. Equality forces $a_P=a_Q=a_J$. A fresh independent bit connects
any two nonconstant reports. Put $c=a_P^{-2}>0$ for the resulting
common scale. Constants have constant replacements.

If $Q$ determines $P$, then $[P',Q']_1=cH(P)=H(P')$ forces
$I(P';Q')=H(P')$. Thus $Q'$ determines $P'$. We have reduced the
question to a theorem about ordinary finite random variables.

## 2. The finite theorem

Take $n$ independent fair bits $X=(X_1,\ldots,X_n)$ and ten more
independent fair bits. Suppose every report $P$ on these $n+10$ bits
has an assigned finite report $P'$ on one common probability space.
Remove null cells. Assume only the following three properties.

* If $Q$ determines $P$, then $Q'$ determines $P'$.
* If $P,Q$ are independent, so are $P',Q'$.
* $H(P')=c H(P)$ with the same real $c>0$ for all reports.

Then $c$ is a positive integer. There are $c$ independent uniform
$n$-bit words $X^{(1)},\ldots,X^{(c)}$ on the output space such that,
for **every** report $P$ on $X$, the output partition $P'$ is exactly
the partition of

$$
 \big(P(X^{(1)}),\ldots,P(X^{(c)})\big).
$$

The ten extra bits provide room for the proof. No minimality is claimed.
For independent $P,Q$ the output $(P,Q)'$ determines $(P',Q')$, and
the two have equal entropy by independence. Thus the two partitions
agree. We will use this observation repeatedly, also by induction for
mutually independent lists.

## 3. Two independent masks supply a common group

Reserve two of the extra bits, called $T,R$, and let $U$ denote the
other $n+8$ bits. Write $S=T+R$, with addition modulo two. Each two
of $T,R,S$ are independent and determine the third. Hence

$$
 S'=q(T',R')
$$

where every row and every column of $q$ is a bijection. Indeed,
recoverability gives injectivity and independence gives surjectivity.
All three output variables are uniform. For fixed $r$, as $t$ varies,
the values $q(t,r)$ run through all possible values of $S'$. The
probability of each such value equals $\Pr(R'=r)$ by conditioning on
$T'=t$. Interchanging the two inputs proves the remaining assertion.

For any Boolean function $f$ of $U$ write $T_f=T+f$, $R_f=R+f$ and
$S_f=S+f$. The pairs $(T_f,U)$ and $(T,U)$ are independent-coordinate
descriptions of the same partition. Thus at fixed $u=U'$ the variable
$T_f'$ is obtained from $T'$ by a permutation $\alpha_{f,u}$. The
analogous permutations for $R,S$ are $\beta_{f,u},\gamma_{f,u}$.
Choose a fixed value $u_0$ of $U'$ and label all these alphabets so
their permutations at $u_0$ are identities. Every combination of
$t,r,u$ occurs by the independent-list observation.

Since $T_f,R_f$ are independent and determine $S$, their output table
for $S'$ is fixed by its values at $u_0$. It follows that

$$
 q(\alpha_{f,u}t,\beta_{f,u}r)=q(t,r).
$$

Let $G$ be the group of all pairs of permutations preserving $q$ in
this way. Its action on the first alphabet is free. Fixing one $t$
forces the second permutation to be the identity, which then forces
the first to be the identity. Its action is transitive since for any
fair $f$, the variables $T_f'$ and $T'$ are independent, so
$\alpha_{f,u}t$ attains every value. The same holds for the second
alphabet.

Choose an origin on each alphabet and identify both with $G$ via
these free transitive actions. In these coordinates $G$ acts by left
multiplication. Label $S'$ by setting $q(1,r)=r$. Then
$q(t,r)=t^{-1}r$. There is a group element $\phi_f(u)$ with

$$
 T_f'=\phi_f(u)t,\qquad R_f'=\phi_f(u)r .
$$

Now $T_f,R_g$ are independent for **any** two Boolean functions and
determine $S_{f+g}$. Reading their output table at $u_0$ gives

$$
 \gamma_{f+g,u}(t^{-1}r)=
 t^{-1}\phi_f(u)^{-1}\phi_g(u)r.
$$

Set $r=t$ and $g=0$. Since $\phi_0=1$, every $\phi_f(u)$ is central.
Interchanging $f$ and $0$ shows each is its own inverse. For fair $f$
these elements exhaust $G$ by the transitivity argument. Hence $G$ is
a finite vector space $V$ over $\mathbb F_2$, of dimension
$\log_2|G|=H(T')=c$. In additive notation the same identity gives

$$
 \phi_{f+g}=\phi_f+\phi_g,\qquad \phi_f(u_0)=0. \tag{2}
$$

Each $\phi_f$ is a function of $f'$. Indeed $T_f'$ is determined by
$(T',f')$ since $T,f$ are independent, and $T'$ can be fixed at zero
for every $u$. If $f$ is fair, $\phi_f$ is uniform by independence of
$T_f'$ and $T'$, and is a relabeling of $f'$ by equality of entropies.
For constant $f$ it is zero.

## 4. Products of fair bits determine a Boolean ring

Name the remaining eight extra bits $J,L,M,B,C,D,E,F$. Write
$A=(X,J,L,M)$ and $K=(A,B,C,D)$. First take independent fair Boolean
functions $f,g$ of $U$. Their product $fg$ is AND. By the
independent-join observation and the preceding paragraph there is a
unique table

$$
 \phi_{fg}=C_{f,g}(\phi_f,\phi_g),\qquad C_{f,g}(0,0)=0.
$$

For mutually independent fair $f,g,h$, write
$(x,y,z)=(\phi_f,\phi_g,\phi_h)$. This triple ranges over $V^3$.
Distributivity on the input bits and (2) yield

$$
 C_{f,g+h}(x,y+z)=C_{f,g}(x,y)+C_{f,h}(x,z). \tag{3}
$$

Three consequences give a common table for all independent fair
$f,g$ on $K$.

1. Put $x=0$ in (3), then set $y$ or $z$ equal to zero. The functions
   $C_{f,g}(0,\cdot)$ and $C_{f,h}(0,\cdot)$ coincide and are additive.
   Taking $h=E$ gives a linear map $U_f$ independent of the partner.
   By symmetry $C_{f,g}(x,0)=U_g(x)$. Also
   $U_{f+g}=U_f+U_g$ for independent fair $f,g$ on $K$, by applying
   (3) with $E$ in the first slot and setting $y=z=0$.
2. Subtract the two axis functions from each table, writing the result
   as $D_{f,g}(x,y)$. Identity (3) still holds for these residual
   tables, by subtracting its specializations on the axes. Since they
   vanish on the axes, setting $z=0$ or $y=0$ shows that
   $D_{f,g}=D_{f,h}$ and that the table is additive in its second
   argument. The same argument in the first slot gives
   $D_{f,g}=D_{f,E}=D_{F,E}$ for $f,g$ on $K$. Thus the common table
   is a symmetric bilinear map $V\times V\to V$. Write it as $xy$.
3. The table is now

   $$
   \phi_{fg}=xy+U_f(y)+U_g(x). \tag{4}
   $$

   Compare $(f+g)g=fg+g$ using (4) and $U_{f+g}=U_f+U_g$. Cancellation
   gives $yy=y$ for every $y\in V$.

To prove associativity, take any fair $f$ on $A$, put $g=B$, $h=C$,
and use $d=D$ as a mask. The four are mutually independent. Write
$x=\phi_f,y=\phi_g,z=\phi_h$. Expand
$fgh=(fg+d)h+dh$ using (4) on the two independent fair pairs. This gives

$$
 \phi_{fgh}=(\phi_{fg})z+U_h(\phi_{fg})+(U_{fg+d}+U_d)(z).
$$

Expanding instead as $f(gh+d)+fd$ gives

$$
 \phi_{fgh}=x(\phi_{gh})+U_f(\phi_{gh})+(U_{gh+d}+U_d)(x).
$$

Substitute (4) for $\phi_{fg},\phi_{gh}$. Sum the identity over the
eight replacements that independently keep each of $x,y,z$ or set it
to zero. In characteristic two all terms missing an argument cancel.
The surviving identity is $(xy)z=x(yz)$. Next set $x=0$ and sum over
the four replacements of $y,z$. This gives

$$
 U_f(y)z=U_f(yz). \tag{5}
$$

The multiplication on $V$ is commutative, associative and idempotent.
Here is a direct identification. All operators $M_x(y)=xy$ commute
and satisfy $M_x^2=M_x$. They are simultaneously diagonalizable over
$\mathbb F_2$ by successively splitting into kernel and image, both
invariant under the other operators. The map sending $x$ to the
diagonal of $M_x$ is linear and multiplicative. It is injective since
$M_x(x)=x$, and both spaces have dimension $c$. Hence $V$ is
$\mathbb F_2^c$ with coordinatewise multiplication and unit $\mathbf1$.
Equation (5) implies $U_f(y)=u_f y$ with $u_f=U_f(\mathbf1)$ for
every fair $f$ on $A$.

## 5. Remove the masks

For any Boolean $f$ on $(X,J)$ define

$$
 b_f=u_{f+L}+u_L.
$$

The same value is obtained with $M$ in place of $L$, since the
independent fair pair $f+L,f+M$ sums to $L+M$ and the maps $U$
add on independent fair pairs. For arbitrary $f,g$ on $(X,J)$ expand

$$
 fg=(f+L)(g+M)+L(g+M)+(f+L)M+LM.
$$

Each product on the right uses an independent fair pair. Apply
(2) and (4) to get

$$
 \phi_{fg}=\phi_f\phi_g+b_f\phi_g+b_g\phi_f. \tag{6}
$$

For functions on $X$ alone the constants $b_f$ themselves preserve
the Boolean operations. Compare $(f+g)J=fJ+gJ$ using (6). This gives
$(b_{f+g}+b_f+b_g)\phi_J=0$. Since $\phi_J$ attains $\mathbf1$,
$b_{f+g}=b_f+b_g$. Similarly $1J=J$ gives $b_1=\mathbf1$. Finally,
computing $(fg)J=f(gJ)$ by (6) yields

$$
 (b_{fg}+b_fb_g)\phi_J=(b_{gJ}+b_gb_J)\phi_f .
$$

We can simultaneously have $\phi_J=\mathbf1$ and $\phi_f=0$ because
$J',f'$ are independent, $\phi_J$ is uniform, and $\phi_f$ vanishes at
$u_0$. Hence $b_{fg}=b_fb_g$.

Thus $\psi_f=\phi_f+b_f$ preserves zero, one, addition and
multiplication for all Boolean functions on $X$. Every Boolean
function is a polynomial in the input bits over $\mathbb F_2$,
as is seen by summing the products specifying its true rows. Therefore
each coordinate of $\psi_f$ evaluates the original function on the
same coordinate of $\psi_{X_1},\ldots,\psi_{X_n}$. These $n$ vectors
are independent and uniform, giving the claimed $c$ independent words.

For a general report $P$ on $X$, apply this to the indicator of each
cell. Its vector $\psi_f$ is determined by $P'$ because $P$ determines
$f$ and $\phi_f$ is a function of $f'$. Collectively the vectors tell
which cell occurred in each of the $c$ words. This list has entropy
$cH(P)=H(P')$, so $P'$ and the list determine each other. This proves
the simultaneous assertion of the finite theorem.

## 6. A finite mixed-alphabet support

Suppose the replacement is given on all finite supports. The three
properties of §2 follow as in §1, using an independent bit to compare
scales. Fix a finite uniform report $Y$ on $q$ labels. We will show
that the replacement of every function of $Y$ comes from a single
list of $c$ independent copies of $Y$.

The argument of §§3–5 through the Boolean identities for $\psi$ works
unchanged with an arbitrary finite block in place of $X$, provided
the ten extra bits are independent of the block and one another. The
only use of the binary coordinates of $X$ was to supply independent
uniform vectors at the end of §5. In particular, any mutually
independent fair bits in the block still give independent uniform
vectors. For any Boolean $f$ in the block, $\psi_f$ is determined by
$f'$, so $H(\psi_f)\le cH(f)$.

Use a block consisting of $Y$, an independent uniform $m$-bit word
and one further independent fair bit $H_0$. First partition the
$q2^m$ possible pairs of $Y$ and the word into $2^m$ bins of size
$q$, in an order keeping each $Y$-cell contiguous. Let $B_m$ be the
bin number, written in $m$ bits. Label each bin by a value $Y_m$ of
$Y$ occurring in it. At most $q-1$ bins meet a boundary of $Y$-cells,
so $\Pr(Y_m\ne Y)\le(q-1)2^{-m}$. The bits of $B_m$ are independent
and fair.

Apply the Boolean identities to the cell indicators of $Y$. In each
coordinate of $V$, exactly one of their images under $\psi$ equals
one, since their products in pairs vanish and their sum is one. This
gives a $q$-valued word of length $c$, denoted by $D_m$, determined
by $Y'$. The same construction for $Y_m$ gives $E_m$. The word
$E_m$ has the law of $c$ independent copies of $Y_m$, by polynomial
evaluation on the independent fair bits of $B_m$.

To compare these words, let $d$ be the sum modulo two of corresponding
cell indicators of $Y,Y_m$. The bit $H_0$ is independent of $d$.
Consequently $\psi_{H_0}$ is uniform and independent of $\psi_d$.
Conditioning on $\psi_d$ gives

$$
 \Pr(\psi_d\ne 0)
 \le H(\psi_d\psi_{H_0}\mid\psi_d)
 \le H(\psi_{dH_0})\le c H(dH_0)\longrightarrow 0 .
$$

Indeed the conditional entropy in bits is the expected number of
ones of $\psi_d$. Summing over the $q$ labels proves
$\Pr(D_m\ne E_m)\to0$. Thus the law of $D_m$ tends to $c$ independent
copies of $Y$. There are only finitely many functions of the fixed
finite report $Y'$ into $q^c$ words. Some such function occurs
infinitely often, so its law is exactly that limit.

Use this function and the Boolean identities from one corresponding
stage. For every coarsening of $Y$, the cell indicators are sums of
cell indicators of $Y$. Their vectors therefore read the same $c$
copies. Equality of entropies gives the entire output partition as
in §5. Taking $Y$ to be the full report on any chosen finite support
proves the claim.

One can even choose the ordering of the copies coherently. Exhaust the
coordinates by increasing finite supports. At each level there are
only finitely many valid lists of copies as functions of the full
output report there. Projecting each word of a list to a smaller
support gives a valid list at that level, since the smaller full
report is one of the coarsenings. These lists form a finitely
branching tree with nodes at every level. Following a child with
descendants at arbitrarily large levels gives one consistent choice.

## 7. Returning to the two geometries

Take any two reports $P,Q$ on a finite binary cube, or on a finite
mixed-alphabet support under the assumption of §6. Their output pair
has the joint law of $c$ independent copies, up to relabeling of each
report. Such joint laws give the same pairing by (O1) after adjoining
unused coordinates and matching equal-sized joint cells. Axiom (O7)
with two equal scalar columns on one common input block preserves the
rank of the sum of the two threshold spaces under normalized
replication. Their separate ranks are preserved too, so modularity
preserves the intersection ranks at all thresholds. By (O4) this gives

$$
 [P',Q']_1=c[P,Q]_1.
$$

Substitution in (1) gives $[P,Q]_2=[P,Q]_1$.

This excludes even report-dependent positive rescalings and simultaneous
nonlinear recodings as ways to change the AND pairing. A deformation
for which no simultaneous representation (1) exists is outside the
theorem. This is a written proof with no Lean verification.
