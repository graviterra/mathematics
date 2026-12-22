# The five zero-coordinate faces

**Graviterra** · Independent composition

[Main proof](CEILING.md) · [Table and check](checks/ceiling.py)

This second proof of the projected calculation uses plane polygons. It covers the whole cone of the 34 projections through height 30. Use the indices of the main proof and make the unimodular change

$$
 (A,B,C,D,E)=(a,b-u,c-a,u,v),\qquad H=9A+10B+3C+7D+E .
$$

The rows in this system are as follows. The last two are candidates only.

    0– 9  11000 11100 20111 10122 01200 11011 01111 01211 10111 20011
   10–19  12000 02300 01122 10011 10010 10110 10121 11110 11001 01112
   20–29  11101 02101 01212 02201 20012 11012 21001 12001 01123 20112
   30–35  11111 02102 02202 21002 01101 02301

All entries are nonnegative. Every generating row satisfies
$$
 A+B>0,\quad C\le A+2B,\quad 2E\le A+2B+2D .
$$
The all-ones vector has height 30, so every other nonzero integer point through height 30 has a zero coordinate. Such a point uses only rows with the same coordinate zero. All local inequalities below follow by inspecting just the rows in the stated face.

## Face A=0

Here B,C are positive, and T=E-D satisfies $0\le T\le B$. Normalize by B. The three boundary polygons below list vertices cyclically by index and their remaining generating rows. They can be read off by using the two indicated coordinates. In particular every listed vertex has only its own generating ray on that face. These are supporting faces, since $0\le T\le B$ and $D\ge0$.

| Face | Coordinates | Vertices | Other rows |
| --- | --- | --- | --- |
| T=0 | (C,D)/B | 11,4,7,12,6 | none |
| T=B | (C,D)/B | 31,32,22,28 | 19 |
| D=0 | (C,T)/B | 4,11,21,31,32 | 23 |

Now $10B+3C+8D+T\le30$. If D is positive then B=1 and D=1 or 2. Either T=0 or T=B. For D=1 one has C=1 or 2 and for D=2 one has C=1. These are rows 6,7,12,19,22,28. If D=0, B is 1 or 2. At T=0 we have $3B/2\le C\le2B$, yielding 4,11. At T=B we have $B/2\le C\le B$, yielding 31,32 and candidate $p_{34}=p_{32}/2$. In the remaining case $(B,T)=(2,1)$, C is 1,2 or 3, giving 21,23 and the candidate $p_{35}=p_4+p_{32}/2$. The latter is on the edge from 4 to 32 in the third polygon.

## Face B=0

Here A,D are positive, so $(A,D)$ is (1,1), (2,1), or (1,2). At C=0 we have $D\le A$, and at E=0 we have A=D. Thus the respective possibilities for $(C,E)$ are
$$
 \{0,1\}^2, \qquad \{0,1\}\times\{1,2\}, \qquad \{1\}\times\{1,2\}.
$$
For example $A=2,D=1$ allows at most five units of height for $3C+E$, and $E=0$ is impossible there. These give exactly ten displayed rows. All are exposed. Indeed, when C=A the normalized pairs $(D,E)/A$ are the four vertices of a parallelogram (3,8,15,16). When A=2D, a supporting equality since $A\le 2D$ here, the pairs $(C,E)/D$ are the vertices of a rectangle (2,9,24,29). The two remaining rows 13,14 are endpoints on C=0, D=A.

## Both A and B positive

The possibilities for $(A,B)$ are (1,1), (1,2), (2,1). The last two force C=D=0, leaving E=0,1 for (1,2) and E=1,2 for (2,1) because A cannot exceed B on C=D=E=0. For (1,1), D=0 or 1.

* If D=0, then $A+C\le2B$, giving $(C,E)\in\{0,1\}^2$.
* If D=1, the budget and upper bound on E give either C=1 and E=0,1, or C=0 and E=0,1,2. When C=E=0 the only available rows are 0,10,14, so $A\ge D+B/2$, excluding the pair $(C,E)=(0,0)$ for $D=1$.

These are precisely the rows with A,B positive. The following faces verify exposure.

* On C=D=0 the polygon with coordinates $(B,E)/A$ has cyclic vertices 0,10,27,33,26, with 18 on the edge from 27 to 33.
* On D=0, equality $A+C=2B$ selects 1,4,20,26,33. Of these only 1,4 satisfy E=0, exposing 1. Equality E=A supports this smaller face and selects only 4,20,33, giving the alternatives for 20.
* On C=0, equality $B+2D=3A$ supports and selects 5,25, both endpoints.
* On E=0, we have $A\ge D$. At equality, all rows except 17 satisfy $2C\ge3B$. Row 17 violates this, exposing it.

The only unrestricted row is 30. This proves both the list of lattice points and all the required restrictions on contributors. These restrictions involve only the projections. The form $U_{30}$ in this coordinate system is $8A+6B-D-E$.
