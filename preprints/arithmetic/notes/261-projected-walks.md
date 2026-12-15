# The cost of testing only the relations that carry fresh signs

Finite comparison • 15 December 2026

Use the 104 earlier unplanted products of [note 225](225-rational-lift.md), with bit lengths up to 66. All have discriminant convention $-N$. The two schedules visit exactly $b^2$ positions each. The first uses one starting square, the second cycles over eight. They take the same three form values per position, subject to the same unit checks. The schedules are deterministic replays of hashed draws. The earlier products have been used to design experiments, so these are development controls.

At each position the visible class is $Y_j^h$, where $Y_j=X_j^2$. All three points of the same position use the same exponent column, which has the bit $h\bmod2$ in coordinate $j$ and zero elsewhere. During elimination keep the first kernel vectors whose exponent images are independent. Only these vectors are evaluated in [the first test](projected-walks.csv). Their conditional probability in an ideal uniform experiment is calculated in [note 260](260-hidden-twists.md).

| Starting squares | Inputs | Maximum possible projected rank reached | Split by selected representatives | Split using the full kernel |
|---|---:|---:|---:|---:|
| 1 | 104 | 103 | 44 | 103 |
| 8 | 104 | 104 | 103 | 104 |

The one-start test evaluates at most one sign, whereas the eight-start test evaluates up to eight. Across 104 perfectly uniform experiments at the observed ranks the expected **numbers of failures** from these representative tests would be 52.5 and 0.40625 for two-prime inputs. This is a conditional reference calculation. The actual failed counts were 60 and one.

[The full test](263-full-walks.md) gives essential context. In particular it would be incorrect to interpret the jump from 44 to 103 as a comparable gain over conventional testing of the whole kernel. The benefit demonstrated here is the explicit conditional risk when choosing a small subset of tests.

Both schedules together contained 1,223,195 admitted columns and 406,164 dimensions of binary kernel. Only 935 projected dimensions remained. A schedule can have many dependencies and few independent changes under hidden-root substitution. The sum of the projected ranks is not the number of signs evaluated when the full kernel is tested.
