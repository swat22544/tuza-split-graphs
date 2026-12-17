/-
SPDX-License-Identifier: Apache-2.0

Transfer the cyclic packing and degree-square inequalities to the actual
triangle packing and exterior packing numbers of a split graph.
-/
import HostMetric
import ResidualCount

namespace TuzaSplit.ResidualCount

open Finset SplitResidual ResidualGraph Metrics
noncomputable section

variable {K I : Type*} [DecidableEq K] [Fintype K] [DecidableEq I] [Fintype I]
variable {N : I → Finset K} {M : I → Finset (Sym2 K)}

/-- A pure packing combines with the fixed exterior packing. -/
theorem residual_packing (hM : HostPacking N M) (hh : total M = hostNumber N)
    (Q : Finset (Finset (Sym2 K))) (hq : PurePacking (cliqueEdges \ bases M) Q) :
    Q.card ≤ nu N - hostNumber N := by
  obtain ⟨P,hP,hp⟩ := pack_lift hM Q hq.1 hq.2
  have le := (nu_spec N).2 P hP
  omega

/-- Triangle count on the residual graph of any largest exterior packing. -/
theorem residual_triangles (hM : HostPacking N M) (hh : total M = hostNumber N) :
    ((graph (cliqueEdges \ bases M)).cliqueFinset 3).card ≤
      Fintype.card K * (nu N - hostNumber N) :=
  cyclic (residual_packing hM hh)

/-- Degree-square bound in terms of the two packing numbers of the original graph. -/
theorem residual_bound (hM : HostPacking N M) (hh : total M = hostNumber N) :
    score (graph (cliqueEdges \ bases M)) ≤
      3 * Fintype.card K * (nu N - hostNumber N) +
        Fintype.card K * (cliqueEdges \ bases M).card := by
  rw [Nat.add_comm]
  exact score_bound sdiff_subset (residual_packing hM hh)

#print axioms residual_packing
#print axioms residual_triangles
#print axioms residual_bound

end
end TuzaSplit.ResidualCount
