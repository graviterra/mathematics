# Eliminating one state subspace in total-map approximation

**Graviterra · Gaussian flags and quantitative reconstruction · Written proofs**

The [state-space formula](CONTROLLED.md) reduces optimal total-map agreement with an arbitrary rational matrix to an optimization over a pair of old subspaces $L\subseteq Y$. Here we solve the optimization in $L$ for every $Y$, including attainment and a uniform truncation estimate. The remaining supremum is over a single old subspace. The argument uses [polynomial sections](POLYNOMIAL-SECTIONS.md) and [the exterior annihilator](DUALITY.md#1-a-duality-on-the-actual-gaussian-labels).

## 1. The general compression problem

Use the old labels $D$, the hidden scalar $t$ and the enlarged completed labels $D_1$. Let $W=V^d$. Suppose
$$
           F\subseteq E\subseteq W,\qquad
           E=\ker(M_0+t M_1)
$$
where $M_i$ are old rectangular maps with common source $W$ and common target. The subspace $F$ may be any completed label. We want an **old** $P\subseteq W$ of local rank at most $h$ maximizing
$$
                 r(P\cap E)-r(P\cap F).                           \tag{1}
$$
The parameter $h\ge0$ can be real. Ranks are normalized by $r(V)=1$.

For any completed subspace $Z\subseteq W$ let
$$
               Z_{\le j}=\operatorname{ev}_t H_{j+1}(Z)
                    \quad(j\ge0),\qquad Z_{\le -1}=0 ,
$$
the image of the largest old space of degree-at-most-$j$ polynomial lists evaluating in $Z$. Define the following profiles, writing $r_x$ for old central local rank.
$$
          g_j=r_x(E_{\le j}+F)-r_x(F),\qquad
          a_j=g_j-g_{j-1}\quad(j\ge0),\qquad g_{-1}=0 .
$$
Then $a_j\ge0$. Define
$$
       G_h(E,F;x)=
          \inf_{n\ge1}\frac{h+\sum_{j+1<n}(n-j-1)a_j(x)}{n}.
                                                                    \tag{2}
$$

**Theorem.** The maximum in (1) is $\int_X G_h(E,F;x)\,d\mu(x)$. One old $P$ realizes the maximum simultaneously on all central restrictions. Equivalently, at each point retain the ranks $a_j$ in increasing order of $j$, charging $j+1$ per unit of retained rank, until the budget $h$ is exhausted or all are retained. The retained total is (2). In fact
$$
             \sum_j (j+1)a_j\le d .
$$
Ignoring indices $j>N$ changes the answer by at most $\min(d,h)/(N+2)$.

## 2. Proof of the compression theorem

For any $Z$ use the old sections $P_i(t)B_i$ from [the polynomial generator construction](POLYNOMIAL-SECTIONS.md#3-recovering-the-polynomial-generators). Then
$$
                         Z_{\le j}=\bigoplus_{i\le j}P_i(t)B_i .    \tag{3}
$$
Indeed the inclusion from right to left follows by zero padding. To see the converse, the leading coefficient of any list in $H_{j+1}$ is the sum of elements in the leading summands $B_i$ for $i\le j$. Subtract their section lists shifted to degree $j$. The remainder has top coefficient zero and belongs to $H_j$ after truncation. Induction gives the desired inclusion since multiplication by a power of $t$ preserves the image of each section. Directness is the polynomial generator theorem.

Let $P$ be old and $S=P\cap E$. This is finite. Put $b_j=r_x(S_{\le j})-r_x(S_{\le j-1})$. Then
$$
                         \sum_{j\ge0}(j+1)b_j\le r_x(P).          \tag{4}
$$
To verify this sharper degree estimate for pencil kernels, write $p=r_x(P)$ and $s=r_x(S)$. The coefficient map multiplying a polynomial of length $n$ with coefficients in $P$ by $M_0+zM_1$ has output length $n+1$. Evaluate that output at $n+1$ distinct rational translates of $t$. This change of output coordinates is invertible by interpolation. Each evaluated output belongs to the image of the translated pencil on $P$, of local rank $p-s$ by translation symmetry. Thus the coefficient map has rank at most $(n+1)(p-s)$. Its kernel is old and contained in $H_n(S)$, giving
$$
                  r_x(H_n(S))\ge np-(n+1)(p-s)=ns-(p-s).
$$
For finite $S$, the polynomial section theorem and (3) give $\sum_j b_j=s$ and $\sum_j j b_j=\sup_n(ns-r_x(H_n(S)))$. This proves (4).

For each $j$ measure the increment $u_j$ of $r_x(S_{\le j}+F)-r_x(F)$ from index $j-1$ to $j$. These increments are at most $b_j$ by modularity. Their cumulative sums are at most $g_j$ by inclusion, and their total is $r_x(P\cap E)-r_x(P\cap F)$ since the section images fill $S$. Hence for every integer $n\ge1$,
$$
 n\sum_j u_j\le h+\sum_{j+1<n}(n-j-1)u_j
                \le h+\sum_{j+1<n}(n-j-1)a_j .
$$
The first inequality uses (4), the second the cumulative bounds with decreasing nonnegative weights. This proves the upper bound. Taking $P=W$ in the increment estimate gives $\sum(j+1)a_j\le d$.

For attainment choose $0\le v_j\le a_j$ by the increasing-cost rule in Section 1. The weighted total $\sum(j+1)v_j$ is at most $h$, and the unweighted total equals (2). If a first block is cut short use $n=j+1$ at that block to see equality. If no block is cut short send $n$ to infinity.

In the old space $H_{j+1}(E)$ the enlarged kernel of evaluation modulo $E_{\le j-1}+F$ has an **old complement** by [old transversality](NONAMBIENT.md#3-exact-transversality-by-old-maps). For complementation inside an old summand add an old ambient complement to the kernel, take an old complement in the full power and project back. The complement has profile $a_j$. Choose inside it an old subspace of profile $v_j$. Its $j+1$ coefficient images together span an old space of profile at most $(j+1)v_j$ in $W$. Take $P$ to be the closed sum of all these coefficient images. It is old and has profile at most $h$.

The selected evaluations belong to $P\cap E$ by scalar stability of $P$. They contribute independent images modulo $F$ because at each step the new evaluation is injective modulo $E_{\le j-1}+F$. Thus (1) reaches the required profile. The omitted tail estimate follows from $\sum(j+1)v_j\le\min(d,h)$.

## 3. Returning to total maps

In [the state-space formula](CONTROLLED.md) write the target as
$$
                    D+C(tI-A)^{-1}B
$$
on a state space $W=V^d$, with old matrices. For each old $Y\subseteq W$ satisfying $AY\subseteq Y+\operatorname{im} B$, put
$$
   Y_0=Y\cap A^{-1}Y,\quad J=Y_0\cap\ker C,\quad
   \mathcal U=(A-tI)Y_0,\quad \mathcal J=(A-tI)J .
$$
Take the annihilators in the entire state space,
$$
                       E=\mathcal J^\perp,\qquad F=\mathcal U^\perp .
$$
Both are old pencil kernels of the required kind. For instance $z\in E$ exactly when $(tA^*-I)z\in J^\perp$, using $t^*=t^{-1}$ and scalar stability of the old $J^\perp$. Compose with an old projection with kernel $J^\perp$ to put this in the form of Section 1. Here “old pencil” means that its two coefficient maps are old.

**Corollary.** For integer budget $h$ the supremum of total-map agreement ranks is
$$
   \boxed{\displaystyle
     \sup_{Y:\ AY\subseteq Y+\operatorname{im}B}
       \left[\,r(B^{-1}Y)-r(CY_0)+
                    \int_X G_h(\mathcal J^\perp,\mathcal U^\perp;x)
                                                   \,d\mu(x)\right].}          \tag{5}
$$
Here $Y$ ranges over old labels. For each fixed $Y$ the expression is attained as the best value for that $Y$ in the two-subspace optimization. The uniform truncation bound also applies after taking the supremum.

Indeed an eligible $L\subseteq Y$ is the kernel on $Y$ of some old $\phi:W\to V^h$, by old comparison and extension along an old complement. Write $H=\{z\in Y:(A-tI)z\in L\}$. It lies in $Y_0$ and equals the kernel on $Y_0$ of $\phi(A-tI)$. Therefore
$$
      r(C H)=r(CY_0)-\big( r(\phi\mathcal U)-r(\phi\mathcal J)\big)
$$
by subtracting the nullities on $Y_0$ and on $J$. The state-space objective is $r(B^{-1}Y)-r(CH)$. For $P=\operatorname{im}\phi^*$ the adjoint identities give
$$
          r(\phi\mathcal U)-r(\phi\mathcal J)
                         =r(P\cap E)-r(P\cap F).
$$
For example the first image rank is $r(P)-r(P\cap\mathcal U^\perp)$ by taking the kernel of $\phi^*$ modulo $\mathcal U^\perp$. All old $P$ of local rank at most $h$ occur by mapping $V^h$ onto $P$ and taking the adjoint. This establishes (5). The argument uses **global** ranks in the adjoint identity, so it requires no assumption that an adjoint preserves each central event.

## 4. Evaluation using old data

For (5), write $E=\ker M(t)$ and $F=\ker N(t)$ with old pencils. Then $H_{j+1}(E)$ is the old kernel of coefficient multiplication by $M(z)$ on length-$j+1$ lists. The forward inclusion holds because any old solution at $t$ is a solution at all translates, forcing every coefficient to vanish by interpolation. The reverse inclusion follows by evaluation. The value $g_j$ is the generic image rank on this old kernel of the polynomial map
$$
                    (v_i)\longmapsto N(z)\sum_{i=0}^j z^i v_i .
$$
Consequently its integral and its restrictions are obtained from distinct rational specializations by [polynomial interpolation](SPECIALIZATION.md#2-the-interpolation-bound), or by linearizing powers as successive multiplications. The same computation gives the increment profiles by subtraction. Thus no choice of a second old subspace is needed to evaluate the objective for $Y$.

The uniform truncation concerns the inner computation. It does not assert compactness or attainment of the remaining optimization in $Y$. All results here are written arguments.
