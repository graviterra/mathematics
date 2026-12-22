# A bound from the original deletion witnesses

**Graviterra** · Independent composition

[Research guide](CONVEXITY.md) · [Bounds for the relaxed system](PROJECTIONS.md) · [First winning layer](FIRST-WINS.md)

Suppose $m$ rivals are all required to prevent a strict win by the root through budget $N$ on $d$ additive probes. For each $i$ take a nonzero count vector $w_i$ through $N$ on which the root strictly beats every rival other than $i$. These are witnesses for the **original scores**. Let $W$ be the matrix with these columns.

For nonnegative integers $a,b$ write
$$
 S_j(a,b)=\{z\in\mathbb Z^j:|z^+|_1\le a,\ |z^-|_1\le b\},\qquad
 F_j(a,b)=\sum_{r+s\le j}\binom jr\binom{j-r}s\binom ar\binom bs.
$$
Here $z=z^+-z^-$ with disjoint nonnegative parts, $r,s$ range over nonnegative integers and invalid binomial choices count as zero. The count $|S_j|=F_j$ follows by choosing the positive and negative supports and distributing positive amounts with the given sum bounds.

**Proposition.** If $F_m(a,b)>F_d(aN,bN)$, a strict win exists through $(a+b)N$ copies.

**Proof.** The map $z\mapsto Wz$ sends $S_m(a,b)$ to $S_d(aN,bN)$. Take a collision and subtract the two inputs. Its nonzero difference has positive and negative parts $u,v$ of sizes at most $a+b$ each. They have disjoint supports and $Wu=Wv$. Both are nonzero because the columns are nonnegative and nonzero. For each rival, at least one representation omits its index entirely, so on that side every summand beats it strictly. Consequently the same word $Wu$ beats all rivals and has cost at most $(a+b)N$. ∎

With six probes and 58 necessary rivals at budget ten, $a=b=3$ works,
$$
 F_{58}(3,3)=1{,}119{,}295{,}137>1{,}037{,}005{,}243=F_6(30,30).
$$
Thus any such table gives the root a strict win by cost 60. In [one particular table](checks/six-probes-ten.json) it already wins at eleven.

For fixed $m>d$, take $a=b=\lceil K N^{d/(m-d)}\rceil$. Since $F_j(t,t)$ is a polynomial of degree $j$ with positive leading coefficient, sufficiently large $K=K(m,d)$ works uniformly. This gives an $O_{m,d}(N^{m/(m-d)})$ upper bound. When $m\le d$, even a permanent implication is possible. The proof requires neither a gap in the scores nor a restriction on their denominators.
