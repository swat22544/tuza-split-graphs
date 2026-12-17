# Supplementary material for “Triangle covers in split graphs via maximum exterior packings”

This supplement contains the Lean 4 sources, verification logs, executable checks and numerical comparisons for the manuscript of 17 December 2026. The section and theorem numbers refer to the accompanying manuscript. See the [AI disclosure](AI-disclosure.md) for details of the tools used.

## Main results

Fix a clique of order n in a split partition. Let h count a largest edge-disjoint packing of exterior triangles and let m = n(n−1)/2 − h. **Either** of the following is sufficient for Tuza's inequality. Both implications have graph-level proofs in the accompanying Lean project.

- **Theorem A** gives the density test 16m² ≥ 3n⁴. It also works with S² ≥ 3n²m², where S is the sum of squared residual degrees of any one certified exterior optimum. The underlying cut theorem applies to arbitrary finite simple graphs.
- **Theorem B** gives 64h ≤ 4n² + n, using an exterior optimum chosen to maximize a second count of requested bases. Its proof needs neither the power estimate nor any hypothesis about matching decompositions.

The paper also proves a cover bound with saving (h/108)^(5/6). Its Lean proof has an explicit structural hypothesis, described below. Proposition C improves the first density test on paper. The general split case is still open in this work.

## What has a complete Lean proof?

The finite statements below are independent of the written proof of the power bound. Sizes refer to a specified split partition. A host is an independent-side vertex. In the module names below the root namespace is `TuzaSplit`.

| Result | Location |
|---|---|
| Edge and triangle model, finite host matchings and edge-disjoint triangle families | [SplitResidual](Lean/SplitResidual.lean) |
| Real edges, pruning surplus elements and extrema for edge covers and triangle packings | [AuditCore](Lean/AuditCore.lean) and [Metrics](Lean/Metrics.lean) |
| Exterior maximum identified in both directions with the optimum over packings using spokes | [HostMetric](Lean/HostMetric.lean), `Metrics.exterior_iff`, `Metrics.hostNumber_exterior_spec` |
| Transfer from one host and combined cost of the first cut | [Movable](Lean/Movable.lean), `move`, `discount`, `improved_cover`, and [BalancedCut](Lean/BalancedCut.lean) |
| Pairing isolated vertices, controlling owners and saving spokes | [PairFive](Lean/PairFive.lean), [OwnerFive](Lean/OwnerFive.lean), [SaveFive](Lean/SaveFive.lean) |
| Secondary maximum, thin bases and redundant edges | [TreeOwner](Lean/TreeOwner.lean), [BadFive](Lean/BadFive.lean), [Redundant](Lean/Redundant.lean), [SaveFull](Lean/SaveFull.lean), [Peak](Lean/Peak.lean) |
| Scalar consequences (4) and (7) for one common t, and Corollary 6 | [MainFive](Lean/MainFive.lean), `Metrics.peak_bounds`, `Metrics.peak_test` |
| Theorem 2 at the cover budget, given packing and maximum packing levels | [MainFive](Lean/MainFive.lean), `Metrics.budget_five`, `Metrics.five_for_packing`, `Metrics.five_for_nu` |
| Sharpness for the given packing, including both actual extrema | [FourTight](Lean/FourTight.lean) and [MainFive](Lean/MainFive.lean), `Metrics.four_fails` |
| Residual triangle count, packing extension, degree squares | [ResidualCount](Lean/ResidualCount.lean), [ResidualMetric](Lean/ResidualMetric.lean) |
| Theorem A, including the cut bound, the general graph threshold and both split criteria | [BiasedCut](Lean/BiasedCut.lean), [NeighbourScore](Lean/NeighbourScore.lean), [RootThree](Lean/RootThree.lean), `RootThree.cut_family`, `bipartize`, `split_score`, `split_density` |
| Theorem B and intermediate thresholds | [ResidualDensity](Lean/ResidualDensity.lean), [ResidualExact](Lean/ResidualExact.lean), [ResidualQuarter](Lean/ResidualQuarter.lean), `ResidualCount.density_quarter` |

The two parts are arbitrary finite types. Neighbourhoods are finite subsets of the clique. The resulting statements include empty, repeated and full neighbourhoods. No condition requires the specified clique to be maximum. There is no formal equivalence here with every encoding of an unlabelled graph in another library. The budget specialization for a supplied packing retains that packing. A cover of size at most twice the size of some unspecified packing would be weaker.

### Why the finite proofs differ

For Proposition 5, fix a maximum family M maximizing its request count. Both `Movable.improved_cover` (for every cut) and `Peak.cover_peak` take this same M. The module `ResidualQuarter` uses them together. In contrast, `Metrics.peak_bounds` only retains the existence of a common integer t satisfying both scalar inequalities. The paper deduces Theorem 2 from Proposition 5. Lean proves both results separately. With the notation of Section 6, a failed budget forces $t+1\le x$ for **every** exterior optimum. If $x\le6$, moving all requested bases from any given owner still gives such an optimum, so the owner calculation in Section 5 applies. [SharpBudget](Lean/SharpBudget.lean) therefore obtains the obstruction

$$
0\le b+x^2+1-n-\mathbf{1}_{x\le6}2(x-1).
$$

For $n\le12$ the upper bound on $x$ suffices to use the discount. For larger orders the proof may ignore it. [SharpArithmetic](Lean/SharpArithmetic.lean) handles the integral rounding and the terminal cases. This is why the final row of the table for the stronger Proposition 5 test is not a transcript of the formal case split. Natural subtraction in `peak_test` is truncated. Its maximum with one agrees with the displayed signed expression on the positive branch. The definition of `Peak.penalty` sets the value at zero explicitly.

## Checking the unpacked archive

From the unpacked folder, run `python3 -IB verify_release.py` to check the file and compiler input inventories and recompute the Python outputs and the axiom table from the recorded signatures. This verifies internal consistency. Run the separate commands below for kernel replay.

## Replaying the main project

Use Bash, Python 3.10 or later, GNU coreutils and elan with Lean 4.35.0-rc3. Mathlib is pinned to `c55e6e786f49471c72fbddbec5415808896aec1e`. Use new output directories for replays.

~~~sh
cd Lean
sha256sum --check ../Evidence/inputs.sha256
lake exe cache get
bash replay.sh ../repeat
diff -u ../Evidence/axioms.tsv ../repeat/axioms.tsv
cd ..
~~~

Fetching the dependency cache is optional. The reference run used a clean project build directory and reused the pinned dependency packages. [Status](Evidence/status.log), [module replay](Evidence/checker.log), [fresh replay](Evidence/fresh.log), [signatures](Evidence/signatures.log) and the [axiom inventory](Evidence/axioms.tsv) are included. The inventory covers 158 selected declarations. 157 depend on exactly `propext`, `Classical.choice` and `Quot.sound`. The remaining penalty identity uses only `propext`. The verifier permits subsets of these three names. A fresh replay includes imported declarations using Lean's own kernel. It is not a second implementation of that kernel or an axiom audit of every library declaration.

The replay script checks the inputs twice. There are 48 named modules plus the separate audit file and three compilation configuration files. [Audit.lean](Lean/Audit.lean) records names and prints types as well as dependencies. Check the hypotheses directly in [the signatures](Evidence/signatures.log). A clean axiom report on an implication does not prove its hypotheses.

## Which arguments still rely on paper proofs?

The one input to [Power.from_deterministic](Lean/PowerMain.lean) is the proposition `Power.Deterministic K`. For every graph on a finite subset of K and every maximum matching M of size p, one needs a set A of size at most p and groups of size at least two such that every remaining pair can be missed by some maximum matching, and such that (M) in Section 3 holds for every matching. The written proof uses the **canonical** Gallai–Edmonds decomposition. [HallSurplus](Lean/HallSurplus.lean) proves auxiliary Hall facts. Lean still needs the construction of these witnesses. No declaration postulates this proposition as an axiom.

Given this hypothesis, the Lean development verifies the group imbalance argument in [Imbalance](Lean/Imbalance.lean) and [FairSigns](Lean/FairSigns.lean), the matching estimate, protection of requests and two covers in [Exposure](Lean/Exposure.lean), [Protected](Lean/Protected.lean), [FirstPower](Lean/FirstPower.lean) and [LockPower](Lean/LockPower.lean), and the final calculation in [PowerCalc](Lean/PowerCalc.lean), [PowerBridge](Lean/PowerBridge.lean) and [PowerMain](Lean/PowerMain.lean). Put Y = q + 3h − 2τ. The claim is Y ≥ 0 and 108⁵Y⁶ ≥ 64h⁵. [PowerDensity](Lean/PowerDensity.lean) derives the graph-level implications in Corollary 7 and (10) with that explicit premise. Proposition C and the eight-block family have written proofs only.

## Independent small checks

~~~sh
python3 -IB check.py
python3 -IB comparison.py
~~~

The [Python checks](check.py) examine 33,868 labelled simple graphs of order 0 to 6 for the matching estimate, the quadratic cut bound on its entire parameter interval and the finite sampling estimates using exact rational arithmetic. They also check 7,728 inputs of clique order 0 to 5 with up to three unordered hosts, allowing repetitions and empty neighbourhoods. These use exact cover minimization over triangle-free retained bases. The script reproduces the small-order row in Section 8 and tests 1,000 parameter choices for Section 10. See [results](Evidence/small-checks.txt). The tests are independent of the Lean proofs.

The [comparison script](comparison.py) verifies the last table, checks the overlap with an older packing argument and checks the arithmetic of padding residual graphs of orders 1003 through 1153 with disjoint balanced complete bipartite graphs to reach order 1153. It uses the standard [leave sizes for maximum triangle packings of complete graphs](https://etd.auburn.edu/bitstream/handle/10415/5606/Holmes_Revisiting_Intersection_Problem_Thesis.pdf?isAllowed=y&sequence=2#page=5). The [comparison output](Evidence/comparison.txt) describes bounds on integers. A failure of those bounds says nothing about existence of a counterexample. The external certificate in reference 11 has not been replayed here.

## Using the criteria

[criteria.py](criteria.py) compares the sufficient conditions, including the two earlier tests. It works with integers and does not round a floating-point sixth root. Supply a verified exterior maximum for a specified partition. The optional k must be the size of a known packing with k at least h. The optional S is computed from a residual graph of a maximum exterior packing. The program checks a few necessary conditions but cannot certify these inputs. A false output means that test is inconclusive.

~~~sh
python3 -IB criteria.py 32768 67129344 --k 184539138 --S 26933807194112
~~~

The [recorded output](Evidence/example.json) uses the first instance from Section 10. The written bound is at most 369,053,996, below the budget of 369,078,276. The earlier two-parameter density test misses by 589,824 on its left side. Theorem A also applies. The particular residual cut in the paper succeeds independently. The prefix `formal` denotes tests whose mathematical statements have complete Lean proofs. The calculator itself is ordinary Python.

## Sources and rights

[Traverso Gianini's project](https://github.com/jtraverso/tuza-norin-sun-palomar/tree/ff6cb41ea764a0e308badfa88495d7c4a1aa6f5c/tuza) supplies Konig, SplitResidual, ResidualGraph and HalfCut. Movable adapts part of its construction. The legacy modules Uniform and BoundK preserve the earlier criteria for comparison, including the earlier $n\ge27$ corollary. Source notices and both upstream licence files [LICENSE](Lean/LICENSE) and [LICENSE-HAXELL-ROEDL](Lean/LICENSE-HAXELL-ROEDL) are retained. No authorship of upstream work is claimed. The article makes no priority claim. No release licence for the manuscript is selected here.
