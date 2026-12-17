/-
SPDX-License-Identifier: Apache-2.0
Retain the identity of the supplied full-graph packing in the conclusion.
-/
import Metrics

namespace TuzaSplit.Metrics
open Finset SplitResidual AuditCore
noncomputable section
variable {K I : Type*} [DecidableEq K] [Fintype K] [DecidableEq I] [Fintype I]
variable {N : I → Finset K} {M : I → Finset (Sym2 K)}
variable {P : Finset (Finset (Edge K I))}

theorem criterion_for_packing (hM : HostPacking N M)
    (hm : ∀ X, HostPacking N X → total X ≤ total M)
    (hp : Packing N P) (le : total M ≤ P.card)
    (hn : 2 ≤ Fintype.card K)
    (good : Uniform.enough (Fintype.card K) (cliqueEdges \ bases M).card (P.card - total M)) :
    tau N ≤ 2*P.card ∧ 2*P.card ≤ 2*nu N ∧ tau N ≤ 2*nu N := by
  obtain ⟨C,hC,b⟩ := Uniform.budget_criterion hM hm hn good
  obtain ⟨D,hD,hr,sz⟩ := prune hC
  rw [Nat.add_sub_of_le le] at b
  have cost := ((tau_spec N).2 D ⟨hD,hr⟩).trans (sz.trans b)
  have upper := Nat.mul_le_mul_left 2 ((nu_spec N).2 P hp)
  exact ⟨cost,upper,cost.trans upper⟩

theorem near_half_for_packing (hM : HostPacking N M)
    (hm : ∀ X, HostPacking N X → total X ≤ total M)
    (hp : Packing N P)
    (hn : 27 ≤ Fintype.card K)
    (many : (Fintype.card K)^2 + 12*total M ≤ 12*P.card+4*Fintype.card K)
    (near : (Fintype.card K)^2 ≤ 4*P.card+3*Fintype.card K) :
    tau N ≤ 2*P.card ∧ 2*P.card ≤ 2*nu N ∧ tau N ≤ 2*nu N := by
  have lt : 4*Fintype.card K < (Fintype.card K)^2 := by nlinarith
  have le : total M ≤ P.card := by omega
  obtain ⟨C,hC,b⟩ := Uniform.budget_near_half hM hm (r := P.card-total M) hn
    (by omega) (by omega)
  obtain ⟨D,hD,hr,sz⟩ := prune hC
  rw [Nat.add_sub_of_le le] at b
  have cost := ((tau_spec N).2 D ⟨hD,hr⟩).trans (sz.trans b)
  have upper := Nat.mul_le_mul_left 2 ((nu_spec N).2 P hp)
  exact ⟨cost,upper,cost.trans upper⟩

end
end TuzaSplit.Metrics

#check TuzaSplit.Metrics.criterion_for_packing
#print axioms TuzaSplit.Metrics.criterion_for_packing
#check TuzaSplit.Metrics.near_half_for_packing
#print axioms TuzaSplit.Metrics.near_half_for_packing
