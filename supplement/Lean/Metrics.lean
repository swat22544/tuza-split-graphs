/-
SPDX-License-Identifier: Apache-2.0
Extremal quantities for the finite neighborhood model of split graphs.
-/
import AuditCore

namespace TuzaSplit.Metrics
open Finset SplitResidual AuditCore
noncomputable section
variable {K I : Type*} [DecidableEq K] [Fintype K] [DecidableEq I] [Fintype I]

/-- A cover may use only edges present in the prescribed split graph. -/
def RealCover (N : I → Finset K) (C : Finset (Edge K I)) : Prop :=
  Covers N C ∧ ∀ e ∈ C, realEdge N e

theorem cover_min_exists (N : I → Finset K) :
    ∃ C, RealCover N C ∧ ∀ D, RealCover N D → C.card ≤ D.card := by
  classical
  obtain ⟨C,hC,_⟩ := full_base_cover N
  obtain ⟨D,hD,hr,_⟩ := prune hC
  obtain ⟨Y,hY,hy⟩ := exists_min_image (univ.filter (RealCover N)) card
    ⟨D,mem_filter.mpr ⟨mem_univ _,hD,hr⟩⟩
  exact ⟨Y,(mem_filter.mp hY).2,fun X hx => hy X (mem_filter.mpr ⟨mem_univ _,hx⟩)⟩

theorem packing_max_exists (N : I → Finset K) :
    ∃ P, Packing N P ∧ ∀ Q, Packing N Q → Q.card ≤ P.card := by
  classical
  have empty : Packing N ∅ := by simp [Packing,Set.PairwiseDisjoint,Set.Pairwise]
  obtain ⟨P,hP,hp⟩ := exists_max_image (univ.filter (Packing N)) card
    ⟨∅,mem_filter.mpr ⟨mem_univ _,empty⟩⟩
  exact ⟨P,(mem_filter.mp hP).2,fun Q hq => hp Q (mem_filter.mpr ⟨mem_univ _,hq⟩)⟩

/-- Minimum number of actual edges meeting every triangle. -/
def tau (N : I → Finset K) : ℕ := (Classical.choose (cover_min_exists N)).card

/-- Maximum size of an edge-disjoint triangle packing. -/
def nu (N : I → Finset K) : ℕ := (Classical.choose (packing_max_exists N)).card

theorem tau_spec (N : I → Finset K) :
    (∃ C, RealCover N C ∧ C.card = tau N) ∧ (∀ D, RealCover N D → tau N ≤ D.card) := by
  have h := Classical.choose_spec (cover_min_exists N)
  exact ⟨⟨_,h.1,rfl⟩,h.2⟩

theorem nu_spec (N : I → Finset K) :
    (∃ P, Packing N P ∧ P.card = nu N) ∧ (∀ Q, Packing N Q → Q.card ≤ nu N) := by
  have h := Classical.choose_spec (packing_max_exists N)
  exact ⟨⟨_,h.1,rfl⟩,h.2⟩

theorem witness_iff (N : I → Finset K) :
    (∃ P C, Packing N P ∧ Covers N C ∧ C.card ≤ 2*P.card) ↔ tau N ≤ 2*nu N := by
  rw [real_iff N]
  constructor
  · rintro ⟨P,C,hP,hC,hr,sz⟩
    exact ((tau_spec N).2 C ⟨hC,hr⟩).trans
      (sz.trans (Nat.mul_le_mul_left 2 ((nu_spec N).2 P hP)))
  · intro h
    obtain ⟨C,⟨hC,hr⟩,hc⟩ := (tau_spec N).1
    obtain ⟨P,hP,hp⟩ := (nu_spec N).1
    exact ⟨P,C,hP,hC,hr,by rwa [hc,hp]⟩

variable {N : I → Finset K} {M : I → Finset (Sym2 K)}

theorem host_le_nu (hM : HostPacking N M) : total M ≤ nu N := by
  obtain ⟨hP,hp⟩ := host_pack hM
  exact hp ▸ (nu_spec N).2 _ hP

theorem global_criterion (hM : HostPacking N M)
    (hm : ∀ X, HostPacking N X → total X ≤ total M)
    (hn : 2 ≤ Fintype.card K)
    (good : Uniform.enough (Fintype.card K) (cliqueEdges \ bases M).card (nu N - total M)) :
    tau N ≤ 2*nu N := by
  obtain ⟨P,hP,hp⟩ := (nu_spec N).1
  apply (witness_iff N).mp
  exact Uniform.global_criterion hM hm hP (by rw [hp]; exact host_le_nu hM) hn (by rwa [hp])

theorem global_near_half (hM : HostPacking N M)
    (hm : ∀ X, HostPacking N X → total X ≤ total M)
    (hn : 27 ≤ Fintype.card K)
    (many : (Fintype.card K)^2 + 12*total M ≤ 12*nu N+4*Fintype.card K)
    (near : (Fintype.card K)^2 ≤ 4*nu N+3*Fintype.card K) :
    tau N ≤ 2*nu N := by
  obtain ⟨P,hP,hp⟩ := (nu_spec N).1
  apply (witness_iff N).mp
  exact Uniform.global_near_half hM hm hP hn (by rwa [hp]) (by rwa [hp])

end
end TuzaSplit.Metrics

namespace TuzaSplit
#print Metrics.RealCover
#print Metrics.tau
#print Metrics.nu
#check Metrics.cover_min_exists
#print axioms Metrics.cover_min_exists
#check Metrics.packing_max_exists
#print axioms Metrics.packing_max_exists
#check Metrics.tau_spec
#print axioms Metrics.tau_spec
#check Metrics.nu_spec
#print axioms Metrics.nu_spec
#check Metrics.witness_iff
#print axioms Metrics.witness_iff
#check Metrics.host_le_nu
#print axioms Metrics.host_le_nu
#check Metrics.global_criterion
#print axioms Metrics.global_criterion
#check Metrics.global_near_half
#print axioms Metrics.global_near_half
end TuzaSplit
