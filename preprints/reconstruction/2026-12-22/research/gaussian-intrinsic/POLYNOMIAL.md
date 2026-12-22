# Finite polynomial witnesses for differences between tests

**Graviterra · Gaussian flags and reconstruction · Written proof**

Let $A$ be the graph algebra of the completed Gaussian diagram, $U$ the original shear, $W$ the original model and $R=A[t]$. Let $\ell$ denote old matrix image rank, without dividing by arity. The [polynomial image theorem](INJECTIVE.md#1-polynomial-equations-detect-the-exact-image) describes images using left relations. Here is the corresponding use of **right** solutions. It supplies a second proof that finite inclusions are reflected on every faithful summand in [the classification](ENVELOPES.md).

## 1. A uniform coefficient estimate

Let $M(t)=\sum_{i=0}^d M_i t^i$ be a polynomial matrix with $a$ input slots and $b$ outputs. Let $C_n(M)$ be its ordinary coefficient convolution from $n$ input coefficients to $n+d$ output coefficients, each with the indicated number of slots. For all $n\ge1$,
$$
             \left|\ell(C_n(M))-n\,r(M(U))\right|\le 2ad .          \tag{1}
$$

Indeed use the [coefficient transfer](VARIABLE.md#2-a-coefficient-calculation-without-conjugators) with spaces of powers of $t$ of lengths $n+d$ and $n+2d$. With old matrix entries allowed, the same readout proof applies since $U$ commutes with every old entry. The resulting old map is
$$
            (x_h)_{0\le h<n+2d}\longmapsto
          \left(\sum_{i=0}^d M_i x_{j+i}\right)_{0\le j<n+d}
$$
of rank between $(n+d)r(M(U))$ and $(n+2d)r(M(U))$. Set to zero all inputs except those with $d\le h<n+d$. The rank loss is at most $2ad$. Reading the retained inputs with exponent $n+d-1-h$ and the outputs with exponent $n+d-1-j$ gives $C_n(M)$. Use $0\le r(M(U))\le a$ to get (1).

For matrices $M,F$ on the same $a$ inputs of degrees at most $d$, subtract the kernel ranks for $M$ and $\binom M F$. It follows that
$$
  \left|\ell\big(C_n(F)|_{\ker C_n(M)}\big)
        -n\,r\big(F(U)|_{\ker M(U)}\big)\right|\le 4ad.           \tag{2}
$$
All old kernels here are distinguished and split.

## 2. Detecting an actual failure of inclusion

If $F(U)$ is nonzero on $\ker M(U)$ with image rank $\delta>0$, there is a column $z\in R^a$ of degree below $n$ with
$$
                     Mz=0,\qquad Fz\ne0
$$
for **every** $n>4ad/\delta$ (with a choice of column for that bound). Indeed by (2) the finite old convolution readout is nonzero on the old kernel. Take an old projection onto this kernel. At least one column of its matrix survives the readout. This gives the required polynomial column. The converse follows by evaluating at $U$ since $R$ acts faithfully on $W$. The same column works for every larger bound by zero padding.

Express two finite terms as
$$
                   P=F(U)\ker M(U),\qquad Q=G(U)\ker N(U).
$$
This uses old idempotent descriptions and rational witnesses. If $P\nsubseteq Q$, some vector $(0,F(U)x)$ with $M(U)x=0$ is outside the image of the stacked matrix $\binom N G$ at $U$. By the polynomial image theorem there is a polynomial row $(a,b)$ with $aN+bG=0$ and $b(U)F(U)x\ne0$. Apply the preceding argument to $M,bF$ to obtain
$$
                    Mz=0,\quad bFz\ne0,\quad aN+bG=0.             \tag{3}
$$
These are exact finite identities and a nonvanishing test over $R$. They imply $P\nsubseteq Q$ in **any** faithful left $R$-module interpreting the tests by these equations. Choose a vector $v$ on which $bFz$ acts nontrivially. Then $Fzv$ belongs to $P$ while $b$ kills $Q$. No old transversality of the new labels is used.

In particular the summands of [the classification](ENVELOPES.md#4-the-sum-inside-the-envelope) are faithful over $R$. On the essential sum of the $Rp_i$, a polynomial killing every summand has coefficients killing every $Ap_i$, hence zero by old faithfulness. Every failed inclusion thus persists. Positive inclusions pass by projection onto the summand. For arbitrary faithful modules we only assert the persistence of failures. For example, on the regular module $R$ the test $tR$ can be proper even though $U$ is onto.
