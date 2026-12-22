# Exact plateaus below the full margin

**Graviterra** · Quantitative convex geometry

The first loss of performance on removing a rival can be much smaller than a single count unit. At a large balanced budget we can compute the **entire top 39 percent** of the row-count range asymptotically, with exact finite thresholds. No coding or numerical optimization is needed for this part.

## 1. The formula

Write $G(d,m,N)$ for the maximum margin loss multiplied by the budget $N$, as in [the small-count note](small-margins.md). Here $m$ is an upper bound on the number of rival rows, each of range at most one. Put
$$
 k=\min(N,\lfloor d/2\rfloor),\qquad
 K_j=\frac{j(d-j)}d,\qquad B_j=\binom dj,\qquad 0\le j\le k .
$$
For $d\ge2$ let
$$
 U=
 \begin{cases}
 k^2/(2k+1),&d=2k,\\[2pt]
 k(d-1-k)/(d-1),&d\ge2k+1 .
 \end{cases}
$$

**Theorem 1.** Suppose $\ell$ is the largest $j\le k$ with $B_j\le m$. Then
$$
            K_\ell\le G(d,m,N)\le\max(K_\ell,U).
 \tag{1}
$$
In particular $K_\ell\ge U$ gives the exact value $K_\ell$. The same bounds hold for loss computed only at length $N$. For positive $K_\ell$ the lower example works with every shorter length, only the full rival set generating the root at $N$, and all labels exposed at $N+1$.

Whenever $K_\ell>U$, every table attaining this optimum has a unique continuous optimizer $w$. The fractional parts of $Nw$ are all $t/d$ where $t=\ell$ or $d-\ell$. After subtracting the individual row minima, the rows include **every** $t$-subset indicator. Thus the full-layer rigidity persists below the global maximum.

For $d=2k$ and $\ell=k-r$, the strict inequality is precisely $r^2<k^2/(2k+1)$. For $d=2k+1$ it is $r(r+1)<k/2$. In either balanced case take the largest such integer $r$. Then
$$
      \frac{B_{k-r}}{B_k}\ \longrightarrow\ e^{-1/2}.
$$
Indeed $r=\sqrt d/2+O(1)$ and the log ratio is the sum of
$\log((k-i)/(d-k+i+1))$ for $0\le i<r$. Expanding gives $-2r^2/d+o(1)$. Hence the strict result already covers a fraction approaching $1-e^{-1/2}$ of the positive rival limits through $B_k$.

For example with $d=100$ and $N\ge50$ one has $U=2500/101$. If $B_{46}\le m<B_{47}$ the exact maximum is $46\cdot54/(100N)$. The next three plateaus use $47,48,49$ in place of 46. Removing just one row from $B_{50}$ reduces the largest loss by precisely $1/(100N)$.

## 2. Why sharing a row costs a fixed amount

At a continuous optimizer $w$ write $Nw=f+r$ with $0\le r_j<1$, $t=\sum r_j$ integral. Suppose the exact-length loss is at least $L/N$. For each $t$-set $T$ a row shifted into $[0,1]^d$ by subtracting its minimum must satisfy
$$
                   b(T)-b\cdot r\ge L .
 \tag{2}
$$
Indeed compare the word $f+\mathbf1_T$ with the real optimizer. Thus $r(T)\le t-L$ for every $T$. Replace $r,b,T$ by $\mathbf1-r,\mathbf1-b,T^c$ together when $t>d/2$, allowing unit remainders after this replacement. We may assume $t\le k$. If $L>0$ then $t>0$.

**Sharing lemma.** If any one row satisfies (2) on two different $t$-sets, then
$$
 L\le U_t=
 \begin{cases}
 t^2/(2t+1),&d=2t,\\
 t(d-1-t)/(d-1),&d\ge2t+1 .
 \end{cases}
 \tag{3}
$$

To prove this choose the largest and second largest $t$-sums of this row. There are such sets differing by a single exchange, even in the presence of ties. Equivalently sort the row and take the first $t$ indices, then interchange the $t$th and $(t+1)$st indices. Denote the common $(t-1)$-set by $P$, the two alternatives by $i,j$ and their union with $P$ by $Q$. We obtain
$$
 L\le t-1-r(P)+(1-r_i-r_j)_+
      =\max\big(t-1-r(P),\,t-r(Q)\big).
 \tag{4}
$$
Indeed the contribution from the alternatives to the smaller sum is at most $\min(b_i,b_j)(1-r_i-r_j)$.

Every set of size $a\ge t$ has mass at most $a(t-L)/t$ by averaging the $t$-subset bound. If the first term of (4) suffices, apply this to $P^c$. Then
$$
 L\le r(P^c)-1\le (d-t+1)(t-L)/t-1,
 \qquad L\le t(d-t)/(d+1).
$$
If the second term suffices and $d\ge2t+1$, apply the same argument to $Q^c$. Thus
$$
 L\le r(Q^c)\le (d-t-1)(t-L)/t,\qquad
 L\le t(d-t-1)/(d-1).
$$
The second upper bound dominates for $d\ge2t+1$. For $d=2t$, complementation reduces the second case to the first with the same $t$. This proves (3).

**Proof of Theorem 1.** The bounds $U_t$ increase in $t$ for $1\le t\le k$, including the last step from $t=k-1$ to $k$ when $d=2k$. For $L>U$, no row can serve two $t$-sets, so $B_t\le m$ and $t\le\ell$. The usual averaging bound on the largest $t$ remainders gives $L\le K_t\le K_\ell$. Conversely the complete $\ell$-layer in [the matching constructions](small-margins.md#5-matching-constructions) gives $K_\ell$ when $\ell>0$. At $\ell=0$ the lower bound is immediate.

If $L=K_\ell>U$, strict increase of $K_j$ forces the original remainder total to be $\ell$ or $d-\ell$. The largest $t$-sum must equal the average, forcing all remainders equal. At each $T$, equality in (2) then requires ones on $T$ and zeros elsewhere. The corresponding row must be tight at $w$ because no slack was left in comparing the two scores. Any second optimizer $w'$ must satisfy $w'(T)\le w(T)$ on every such set. Summing gives equality for every set and exchanging single indices gives $w'=w$. ∎

## 3. How many rows attain the first lower value?

Write $B=B_k$ and $V=\max(K_{k-1},U)$. For $d\ge 2k+1$ let $D=\binom{d-1}k$.

**Theorem 2.** Over $m<B$ the highest attainable loss in units of $1/N$ is $V$, except at $d=2$ where it is zero. The following table gives the exact minimum number $m_0$ of rows attaining that value. Thus $G=V$ throughout $m_0\le m<B$, with $G<V$ below $m_0$.

| Condition | $m_0$ |
|---|---:|
| $d\ge2k+1$ and $K_{k-1}<U$ | $D$ |
| $d\ge2k+1$ and $K_{k-1}=U$ | $\min(D,B_{k-1})$ |
| $K_{k-1}>U$ | $B_{k-1}$ |
| $d=4$, $k=2$ | $4$ |
| $d=2$ | $1$ |

The same values and thresholds apply to the exact-length problem. Each positive example has the one-step transition of Theorem 1. In particular, for $d\ge2k+1$, losing just one row from $B$ decreases the optimum by
$$
 \frac{1}{N}\min\!\left(\frac{d-2k+1}{d},
                         \frac{k^2}{d(d-1)}\right).
$$
When $d=2k$ and $k\ge3$ the decrease is $1/(dN)$.

**Proof.** The upper bound follows from (1). If $K_{k-1}>U$, (1) also gives the required minimum. For $d=2k$ this condition holds for $k\ge3$. The [small-count theorem](small-margins.md) handles the two remaining balanced cases. For $d\ge2k+1$, the complete $k$-layer on $d-1$ probes, with a duplicated probe, realizes $U$ using $D$ rows, and the complete $(k-1)$-layer on $d$ probes realizes $K_{k-1}$ when $k\ge2$.

It remains to prove necessity for $V=U$ and $d\ge2k+1$. Use (2) with $L=U$ and $t\le k$ after possible complementation. If $t<k$, then $U\le K_t\le K_{k-1}\le U$, so the tie holds and $t=k-1$. The sharing lemma forces at least $B_{k-1}$ rows since $U_{k-1}<U$.

Suppose $t=k$. Choose a coordinate $e$ of smallest remainder. We seek at least $D$ rows. This follows by injection from the $k$-sets avoiding $e$ unless one row serves two such sets. In that event, select the top two $k$-sets of this row on the domain excluding $e$ as in (4). Thus $e\notin Q$. Put $\alpha=k/(d-1)$, so $k-L=k\alpha$ and $r_e\le k/d<\alpha$.

The first term of (4) cannot suffice. When $d>2k+1$ its bound is strictly smaller than $U$. At $d=2k+1$, equality in the mass bound on $P^c$ forces every coordinate there equal to $\alpha$, since $|P^c|>k$ and all its $k$-sums must coincide. This contradicts $e\in P^c$. The second term must attain equality. When $d>2k+1$ the same reasoning on $Q^c$ contradicts $e\in Q^c$.

Only $d=2k+1$ remains. Here $Q^c$ is a maximum-mass $k$-set containing the minimum coordinate $e$. Every point of $Q$ is therefore also minimal. Their common mass is $\lambda=k/[2(k+1)]$ because $r(Q)=k-L=k/2$. The set $Z$ of minimal points has size $n$ satisfying $k+2\le n\le2k$, as the mean exceeds $\lambda$.

Apply (4) now to any sharing row on the full domain. Its first term cannot suffice because $P^c$ meets $Z$. Its second term forces a maximum-mass $k$-set outside its union $Q$, so every point of $Q$ belongs to $Z$. Equality in (4) forces the row to equal $\mathbf1_Q$. Indeed the two alternatives have combined mass $2\lambda<1$, each common coordinate has mass below one, and every outside coordinate has positive mass. Consequently the row can serve at most $k+1$ sets, all within $Z$. All other $k$-sets need individual rows. Hence
$$
 m\ \ge\ \binom{2k+1}k-\frac{k}{k+1}\binom nk
 \ \ge\ \binom{2k+1}k-\frac{k}{k+1}\binom{2k}k
 \ =\ \binom{2k}k .
$$
This proves necessity, including the possible tie. ∎

## 4. Why one fewer probe is enough

There is a rigidity statement also at the boundary $L=U$. Suppose $d\ge2k+2$, $U>K_{k-1}$ and exactly $D$ rows give this optimum. For any real optimizer, complement if necessary to have $t=k$. Put $\alpha=k/(d-1)$ as above. Then one of the following must hold.

* One remainder is zero and the others equal $\alpha$. On deleting the zero coordinate, the normalized rows are exactly the complete $k$-layer. The deleted column takes the value one in at least one row extending each $(k-1)$-subset of the other points.
* Two remainders are strictly between zero and $\alpha$, sum to $\alpha$, and all others equal $\alpha$. The corresponding two columns are identical. Identifying the two points gives exactly the complete $k$-layer.

The description applies to the complemented rows when complementation was used. Every row is tight at the real optimizer. These are necessary statements. The complete layer with a duplicated probe supplies an example.

**Proof.** The proof of Theorem 2 gives $t=k$ and a sharing row exists since $D<B$. By (4), for every sharing row the complementary set $Q^c$ has all remainders equal to $\alpha$. This is a set of more than $k$ points, with all $k$-subsets of largest possible mass. Exchanging an element shows $r_j\le\alpha$ on $Q$ as well. The deficits $\alpha-r_j$ therefore sum to $\alpha$ and their positive support $F$ lies in every such $Q$. Since $2\alpha<1$, equality in (4) forces a sharing row to be exactly $\mathbf1_Q$. Any $k$-set it serves is a subset of $Q$, so it omits at most one element of $F$.

Fix $e\in F$. No row serves two $k$-sets both avoiding $e$, since this would require a sharing row whose $(k+1)$-set has more than one $k$-subset avoiding $e$. Thus the $D$ rows each serve exactly one set avoiding $e$. If $|F|\ge3$, a $k$-set containing $e$ but omitting two other elements of $F$ could not share a row and is impossible.

When $F=\{a\}$, each $k$-set $T$ avoiding $a$ has $r(T)=k\alpha$. Its row must be $\mathbf1_T$ off $a$ and tight. Serving a set $P\cup\{a\}$ then requires $P\subset T$ and value one at $a$. When $F=\{a,b\}$, apply the injection for both points. A set avoiding both is of maximum mass and its row must be exactly its indicator, since all remainders are positive. A set avoiding $a$ but containing $b$ has to share its row with a set avoiding $b$. That row is the indicator of the union of the first set and $\{a\}$. All these witnesses attain equality in (2), so the underlying score rows are tight. ∎

## 5. Near-optimal layers

Fix $\ell\ge1$ as in Theorem 1 and assume the exact-length loss is at least $L/N$, where
$$
     L=K_\ell-\epsilon>\max(U,K_{\ell-1}),\qquad \epsilon\ge0 .
$$
The proof of Theorem 1 forces $t=\ell$ after possible complementation. There are distinct witnesses for all $t$-sets. Every coordinate satisfies
$$
 \frac td-\frac{d-1}{t}\epsilon\ \le\ r_i
       \ \le\ \frac td+\frac{d-1}{d-t}\epsilon .
$$
For the lower bound average $r(T)\le t-L$ over sets avoiding $i$. For the upper bound average over those containing $i$.

For each $T$ choose an actual maximizing rival $i(T)$ at the corresponding rounded word. Denote its normalized, possibly complemented row by $b_T$ and its slack at the real optimizer by
$$
     s_T=N(\max_i v_i\cdot w-v_{i(T)}\cdot w).
$$
The total error obeys
$$
 E_T=s_T+\sum_{j\in T}(1-r_j)(1-b_{T,j})
                  +\sum_{j\notin T}r_j b_{T,j}
       \ \le\ t-L-r(T).
$$
Indeed (2) holds with $L+s_T$ for this witness. Averaging gives
$$
             \frac1{B_t}\sum_T E_T\le\epsilon,\qquad
             \max_T E_T\le (d/t)\epsilon .
$$
For the second inequality use $r(T^c)\le(d-t)(t-L)/t$ from the sharing lemma's mass bound. Thus a small loss deficit forces an entire collection of nearly binary, nearly tight rows. On any range where $\min_j\{r_j,1-r_j\}\ge c>0$, the row distance $\|b_T-\mathbf1_T\|_1$ is at most $E_T/c$.

These proofs are for arbitrary real score entries of row range at most one and use deterministic averaging. They require no asymptotics except in the stated limiting fraction, and have no separate Lean verification. The [entropy estimate](entropy.md) treats smaller rival counts at fixed proportional loss. The [six-probe table](six-probes.md) includes intermediate values for which (1) alone leaves a gap.
