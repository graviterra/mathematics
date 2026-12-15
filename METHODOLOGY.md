# How the research was done

## Research direction and credit

M. Reale, Ph.D., directed the programme at Graviterra. **The research throughout this collection was conducted in collaboration with ChatGPT Astra.** The work included posing questions, proposing and challenging conjectures, developing mathematical arguments, designing computational tests, formalizing results in Lean and preparing research notes.

Specific investigations also drew on other AI systems. The project record credits Fable with critiques and suggestions on configuration spaces, alkene circuits and structure exchange. Grok and GPT agents contributed to selected mathematical challenges and comparisons with prior work. Some roles overlap. The collection makes no claim that a particular model originated every step of any proof. OpenAI has no stated editorial or reviewing role in this collection.

For an individual result, use the credits and sources in its paper together with this account. The study guides are editorial summaries. A model-assisted review can identify errors and missing hypotheses. Independent human peer review and historical priority remain separate questions.

## What the evidence means

| Evidence | What to inspect | What stays open |
|---|---|---|
| Written argument | Definitions, reductions, proof and references | Whether every step is valid under the stated assumptions |
| Finite calculation | Input, exact range, software version, program and expected output | Generalization outside that domain |
| Lean theorem | Full declaration, hypotheses, imported definitions, axiom checks and recorded build | Whether that mathematical statement is the desired chemical rule |
| Molecular model | Connectivity, coordinates, idealizations and allowed motions | Experimental stability, reaction pathway and lifetime |
| Literature comparison | Which earlier theorem supplies which step | Priority in other terminology, unpublished work and concurrent research |

**Example.** In [family 002](families/002/) the proof for eight sites starts with a list of permitted steps. That proof can be correct even if the mapping from a chemical drawing to those steps needs revision. The [graph classification](preprints/overlap/) is a different assertion with different evidence.

## How to interpret an arithmetic experiment

[Family 020](families/020/) separates three operations. A reduction reconstructs factors from supplied observations. A reference calculation uses known factors to check the proposed observations. A search starts from an integer and the stated public inputs. The [experiment register](preprints/arithmetic/notes/evidence.csv) records the comparison and scope of each trial. Some rows describe overlapping groups. The [blind trials](preprints/arithmetic/notes/138-blind-trials.md) used disposable examples generated for the study.

## How to read a family

1. Try the smallest example. Decide which quantities can change and which must stay fixed.
2. Find the exact statement in the cited paper. Check all restrictions, particularly whether hidden signs, reflection, relabeling or flexible angles are allowed.
3. Use the [proof register](formalizations/) for a theorem and the [verification guide](verification/) for computational checks. A source link alone carries no assertion of fresh compilation.
4. For the Stereolib studies, follow the [subject index](catalogue/) to the prior-work comparisons, including the [qualifications on the earlier snapshot](https://github.com/graviterra/stereolib/blob/9419aa0a94fb25bc5a0f9aebdbd4688e7a628ec6/docs/research-notes/novelty/brief.md#6-qualifications-for-reading-the-catalogue).

## How to correct a claim

Record the family, file, edition, hypotheses and smallest input that exposes the problem. Distinguish an error in an example, a proof gap and a counterexample to a statement. Check dependent claims, including the overview, and preserve earlier versions. Place a withdrawal notice on the affected guide when an argument fails. Record the correction, its date and its scope in [the history](HISTORY.md).

The [versioned sources](CITATION.md) let a reader identify exactly which edition was checked.
