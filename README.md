# Triangle covers in split graphs via maximum exterior packings

**Yilong Meng and Kailin Liu**  
Central South University of Forestry and Technology (CSUFT), Changsha, Hunan, China

[Read the manuscript](paper/manuscript.pdf) · [Lean 4 project](supplement/Lean/Main.lean) · [Reproduce the checks](supplement/README.md) · [AI disclosure](supplement/AI-disclosure.md)

This repository accompanies the research manuscript dated 17 December 2026. It gives sufficient conditions for Tuza's inequality and quantitative bounds for split graphs. The general conjecture for split graphs remains unresolved here. No claim of peer review or priority is made.

## Results and verification

Fix a split partition with a clique of order $n$. Let $h$ be the maximum number of edge-disjoint triangles meeting the independent set. The residual graph on the clique has $m=\binom n2-h$ edges.

| Result | Scope | Verification |
| --- | --- | --- |
| Theorem A | A graph with $16m^2\ge 3n^4$ can be made bipartite by deleting at most twice its triangle packing number. This condition on the residual graph suffices for Tuza's inequality on the split graph. | [Lean proof](supplement/Lean/RootThree.lean) |
| Theorem B | $64h\le 4n^2+n$ suffices at every clique order. | [Lean proof](supplement/Lean/ResidualQuarter.lean) |
| Theorem 2 | A prescribed packing budget satisfies a two-inequality test starting at clique order five. The starting order is sharp for this test. | [Lean proof](supplement/Lean/MainFive.lean) and [order-four example](supplement/Lean/FourTight.lean) |
| Theorem 1 | A saving of $(h/108)^{5/6}$ in the covering bound. | Written proof in Sections 3–4. The [Lean implication](supplement/Lean/PowerMain.lean) assumes `Power.Deterministic K`. |
| Proposition C | A refinement using samples of two adjacent sizes. | Written proof in Section 9. |

The signed manuscript is provided in [PDF](paper/manuscript.pdf) and [Typst](paper/manuscript.typ) with [references](paper/references.bib). The supplement includes the original [signatures](supplement/Evidence/signatures.log), [axiom inventory](supplement/Evidence/axioms.tsv), and [replay status](supplement/Evidence/status.log). An axiom audit of an implication does not prove its hypotheses.

## Reproduction

Use Python 3.10 or later for the integrity and numerical checks. For the Lean replay use Bash, elan, GNU coreutils and the pinned Mathlib revision. The second block creates a fresh log directory.

~~~sh
python3 -IB supplement/verify_release.py
~~~

~~~sh
cd supplement/Lean
lake exe cache get
bash replay.sh ../repeat
diff -u ../Evidence/axioms.tsv ../repeat/axioms.tsv
~~~

## Provenance and rights

AI systems contributed substantially to mathematical arguments, formalization, testing and writing. See the [detailed disclosure](supplement/AI-disclosure.md) for the scope of review and the [verification guide](supplement/README.md) for upstream sources.

The original code is available under [Apache-2.0](LICENSE). Upstream attributions and licences are retained. The manuscript and its source in `paper/` are excluded from the code licence. Copyright © 2026 Yilong Meng and Kailin Liu. All rights reserved for the manuscript. See [NOTICE](NOTICE).
