/- SPDX-License-Identifier: Apache-2.0
Short-paper edition. Only the real-edge alignment lemmas are needed here. -/
import Uniform

namespace TuzaSplit.AuditCore
open Finset SplitResidual
noncomputable section
variable {K I : Type*} [DecidableEq K] [Fintype K] [DecidableEq I]

/-- Clique loops and missing spokes are excluded. -/
def realEdge (N : I → Finset K) : Edge K I → Prop
  | .inl e => e ∈ cliqueEdges
  | .inr (i,v) => v ∈ N i

theorem triangle_real {N : I → Finset K} {T : Finset (Edge K I)}
    (ht : IsTriangle N T) {e : Edge K I} (he : e ∈ T) : realEdge N e := by
  rcases ht with ⟨U,hU,rfl⟩ | ⟨i,a,ha,rfl⟩
  · obtain ⟨b,hb,rfl⟩ := mem_map.mp he
    exact hU.1 hb
  · obtain ⟨hbase,hs⟩ := mem_filter.mp ha
    rcases mem_insert.mp he with rfl|him
    · exact hbase
    obtain ⟨v,hv,rfl⟩ := mem_image.mp him
    exact hs hv

theorem prune {N : I → Finset K} {C : Finset (Edge K I)} (hc : Covers N C) :
    ∃ D : Finset (Edge K I), Covers N D ∧ (∀ e ∈ D, realEdge N e) ∧ D.card ≤ C.card := by
  classical
  refine ⟨C.filter (realEdge N), ?_, fun _ h => (mem_filter.mp h).2, card_filter_le _ _⟩
  intro T ht
  obtain ⟨e,htm,hcm⟩ := hc T ht
  exact ⟨e,htm,mem_filter.mpr ⟨hcm,triangle_real ht htm⟩⟩

theorem real_iff (N : I → Finset K) :
    (∃ P C, Packing N P ∧ Covers N C ∧ C.card ≤ 2*P.card) ↔
    (∃ P C, Packing N P ∧ Covers N C ∧ (∀ e ∈ C, realEdge N e) ∧ C.card ≤ 2*P.card) := by
  constructor
  · rintro ⟨P,C,hP,hC,hs⟩
    obtain ⟨D,hD,hr,hd⟩ := prune hC
    exact ⟨P,D,hP,hD,hr,hd.trans hs⟩
  · rintro ⟨P,C,hP,hC,_,hs⟩
    exact ⟨P,C,hP,hC,hs⟩

end
end TuzaSplit.AuditCore
