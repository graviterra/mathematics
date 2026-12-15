# A frozen test on three fresh products, followed by one extra evaluation

Finite experiment • 15 December 2026

The point choices of [note 240](240-companions.md) came from nine familiar products. For a fresh check we fixed **three values per form** on three new products, generated deterministically from a separate SHAKE-256 domain. The products have 120, 128 and 136 bits. None appeared in the earlier uncompressed CSV records. Only three cases were used. This is an exploration of failure modes, not an estimate of a population probability.

As in [note 237](237-failed-roots.md), take twelve public auxiliary primes and discard all tables returning a residual order in range. The frozen version records $f,d,f+d-|m|$ at every visited form $(f,m,d)$. The input to the search is $N$. The construction primes check the results afterwards.

| Input bits | Failed tables | Columns at three values | Retained | Kernel dimension | Result |
|---:|---:|---:|---:|---:|---|
| 120 | 10 | 863,970 | 6,259 | 962 | Split |
| 128 | 11 | 1,081,311 | 6 | 2 | No separating sign |
| 136 | 11 | 1,220,703 | 0 | 0 | No relation |

The distinction in the last column is exact for this procedure. At 128 bits both basis vectors gave global signs, so all their combinations do too. At 136 bits the private-prime deletion alone proves the absence of a square product. The [full table](pooled-fresh.csv) retains the original three runs and the following two follow-ups.

## Follow-up after the misses

Add $f+d+|m|$ to each previous point set, using the other diagonal. At 128 bits, 1,441,748 columns left 5,344 survivors, kernel dimension 248, and a split at the fifth basis vector. At 136 bits, 1,627,604 columns still left no survivors. This fourth evaluation was chosen **after** the three-value test. It reproduced the original three results when run as a fallback.

[An allocation change](249-concentrated.md) subsequently resolved the last product. Thus the fixed three-value pooled rule succeeded on one of three, the fourth evaluation brought this to two, and the additional allocation experiment brought it to three. Only the first statistic measures the frozen procedure.

The [fresh witness list](pooled-fresh-terms.csv) records the successful three-value run at 120 bits, the four-value fallback at 128 bits and the concentrated three-value run at 136 bits. These experiments concern the failed-table route in isolation. The availability of a separate successful residual order in some other table would not invalidate a failure of that route.
