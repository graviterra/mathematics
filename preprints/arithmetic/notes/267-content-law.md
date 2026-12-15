# Exactly when dividing a point changes its local signs

Research derivation and finite checks • 15 December 2026

A known point lets us parametrize a conic. What would make the new point expose an independent local sign? For the coordinates of [note 266](266-branch-coordinates.md), the answer is an exact gcd on the original parameter pair.

## 1. Content before division

Use $D=(a,b,c)$ and $U_D$ as there. Fix $\gcd(x,y)=1$ and put
$$
       (\bar u,\bar v,\bar w)^t=U_D(x^2,xy,y^2)^t,\qquad
       d=\gcd(\bar u,\bar v,\bar w).
$$
Then
$$
             \boxed{d=\gcd(M,2ax+by,bx+2cy).}                       \tag{1}
$$
Indeed the adjugate identity and primitivity give $d\mid M$. At each $p^i\mid M$ with $i>0$, either $a$ or $c$ is a unit. Work before reduction since the row operations are invertible. If $a$ is a unit then $g$ and $A$ from note 266 are units locally. The kernel of the top two rows modulo $p^i$ is the span of $(r^2,r,1)$ where $r=-b/(2a)$. The minor $2a$ is a unit, and substitution gives second coordinate zero, first coordinate $-gM/(4a^2)$ and height $M/(4a)$. Thus all three rows vanish on the kernel. For a primitive pair its monomials lie in this kernel exactly when $y$ is a unit and $x=ry$ modulo $p^i$. That condition is equivalent to both derivatives vanishing there by $4ac-b^2=M$.

If $c$ is a unit, use the minor $2c$ and $(1,r,r^2)$ with $r=-b/(2c)$. The three values are $-jM/(4c^2),-BM/(4c^2),M/(4c)$ using the notation of note 266. This gives the same test with $x$ a unit. Taking all prime powers proves (1).

## 2. What happens on the primitive point

Write $(u,v,w)=(\bar u,\bar v,\bar w)/d$ and let $\ell$ be the sign of $U_D$. Then
$$
 \boxed{\gcd(M,w-\ell(u,v))=M/d.}                                   \tag{2}
$$
The least positive multiple of the divided point in the sign lattice is exactly $d$. In its lattice basis the coordinates are $(x^2,xy,y^2)/d$, with coprime numerators. Its order in the quotient is also the order of $w-\ell(u,v)$ modulo $M$, giving (2).

Moreover
$$
 \gcd(w,M)=1\quad\Longleftrightarrow\quad \gcd(d,M/d)=1.
$$
For $p^e\parallel M$ take $a$ a local unit, interchanging coordinates if needed. If $p\nmid d$, then $2ax+by$ is a unit by (1) and the discriminant identity. Otherwise $y$ is a unit. Use
$$
                  4a\bar w=(2ax+by)^2+My^2 .
$$
For $i=\nu_p(d)$ strictly between zero and $e$, the right side has valuation at least $\min(2i,e)>i$, leaving a nonunit after division. For $i=e$ the valuation is precisely $e$. This proves the equivalence, including repeated powers.

In the unit case the two integers $w-\ell(u,v),w+\ell(u,v)$ have product divisible by $M$ and no common prime there. Thus $\gcd(M,w+\ell(u,v))=d$. The sign changes precisely at the full prime powers in $d$. A proper split of $N$ by this comparison occurs exactly when $\gcd(N,d)$ is proper and nontrivial, with $M=kN$ and $\gcd(k,N)=1$.

## 3. The search cost in this parametrization

For each prime $p\mid M$ the necessary direction is one line in the projective line over the field modulo $p$. Of the $p^2-1$ nonzero pairs, $p-1$ lie on that line. A uniform primitive residue pair therefore hits it with probability $1/(p+1)$. More generally modulo $p^i$ it is $1/(p^{i-1}(p+1))$ by counting primitive multiples of a free generator. A union bound over the primes of $N$ bounds the chance of a split under this particular sampling law. It makes no assertion about directed selection using $M$.

A small complication matters in changing the direction of the argument. A point primitive in its own sign lattice may reduce to a nonprimitive parameter pair in the old coordinates. [Note 268](268-complement-bases.md) keeps the entire basis and covers this case.

## 4. Experiment

[The parameter table](content-law.csv) tested 303,232 primitive parameter pairs on the original 1,648 roots. Exactly 56,957 contents were strictly between one and $M$, and 18,481 furnished a proper gcd with $N$. There were 797 contents with $\gcd(d,M/d)>1$. All matched the nonunit prediction. Equations (1) and (2) held throughout, and 6,588 divided points satisfied $3w^2\le M$. The parameters were in a small box, so these counts do not test the uniform sampling formula.
