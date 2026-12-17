/-
SPDX-License-Identifier: Apache-2.0
Finite split graphs with specified partition: graph invariants, not auxiliary budgets.
-/
import BoundK
import HostMetric
import FourTight
import SharpBudget
import Peak

namespace TuzaSplit.Metrics
open Finset SplitResidual AuditCore Movable
noncomputable section
variable {K I : Type*} [DecidableEq K] [Fintype K] [DecidableEq I] [Fintype I]
variable {N : I → Finset K} {M : I → Finset (Sym2 K)}
variable {P : Finset (Finset (Edge K I))}

theorem cover_bound {C : Finset (Edge K I)} (hc : Covers N C) : tau N ≤ C.card := by
  obtain ⟨D,hD,hr,sz⟩ := prune hc
  exact ((tau_spec N).2 D ⟨hD,hr⟩).trans sz

theorem host_eq (hM : HostPacking N M)
    (hm : ∀ X, HostPacking N X → total X ≤ total M) : total M = hostNumber N := by
  obtain ⟨X,hX,top,e⟩ := hostNumber_spec N
  exact ((top M hM).antisymm (hm X hX)).trans e

theorem budget_five (N : I → Finset K) {k : ℕ}
    (hn : 5 ≤ Fintype.card K)
    (many : (Fintype.card K)^2 + 12*hostNumber N ≤ 12*k+4*Fintype.card K)
    (near : (Fintype.card K)^2 ≤ 4*k+3*Fintype.card K) : tau N ≤ 2*k := by
  obtain ⟨M,hM,hm,he⟩ := hostNumber_spec N
  rw [← he] at many
  have lt : 4*Fintype.card K < (Fintype.card K)^2 := by nlinarith
  obtain ⟨C,hC,sz⟩ := SharpBudget.near_five hM hm (r:=k-total M) hn (by omega) (by omega)
  exact (cover_bound hC).trans (by omega)

theorem five_for_packing (hp : Packing N P)
    (hn : 5 ≤ Fintype.card K)
    (many : (Fintype.card K)^2 + 12*hostNumber N ≤ 12*P.card+4*Fintype.card K)
    (near : (Fintype.card K)^2 ≤ 4*P.card+3*Fintype.card K) :
    tau N ≤ 2*P.card ∧ 2*P.card ≤ 2*nu N ∧ tau N ≤ 2*nu N := by
  have c := budget_five N hn many near
  have u := Nat.mul_le_mul_left 2 ((nu_spec N).2 P hp)
  exact ⟨c,u,c.trans u⟩

theorem five_for_nu (N : I → Finset K) (hn : 5 ≤ Fintype.card K)
    (many : (Fintype.card K)^2 + 12*hostNumber N ≤ 12*nu N+4*Fintype.card K)
    (near : (Fintype.card K)^2 ≤ 4*nu N+3*Fintype.card K) :
    tau N ≤ 2*nu N := budget_five N hn many near

theorem four_fails :
    ∃ P, Packing FourTight.N P ∧ hostNumber FourTight.N = 1 ∧ P.card = 1 ∧
      4^2 + 12*hostNumber FourTight.N ≤ 12*P.card + 4*4 ∧
      4^2 ≤ 4*P.card+3*4 ∧ 2*P.card < tau FourTight.N ∧
      tau FourTight.N = 3 ∧ nu FourTight.N = 2 := by
  obtain ⟨M,P,hM,hm,hp,e,f,_,_,_,bad,a,b⟩ := FourTight.sharpness
  have u := (host_eq hM hm).symm.trans e
  exact ⟨P,hp,u,f,by rw [u,f]; decide,by rw [f]; decide,bad,a,b⟩

/-- Two simultaneous bounds on the minimum real-edge cover. -/
theorem peak_bounds (N : I → Finset K) (hn : 2 ≤ Fintype.card K) :
    let n := Fintype.card K
    let q := n.choose 2
    let h := hostNumber N
    ∃ t : ℕ, tau N + t ≤ 2*h + (n-1)*(q-h)/(2*n) ∧
      4*tau N + n ≤ 2*q + 4*h + Peak.penalty t + 1 := by
  obtain ⟨M,hM,hm,ht⟩ := TreeOwner.maximal N
  have e := host_eq hM hm
  have eq := card_sdiff_add_card_eq_card (bases_subset hM)
  rw [card_bases hM,ResidualGraph.card_cliqueEdges] at eq
  obtain ⟨c,hc⟩ := HalfCut.balanced_cut (cliqueEdges \ bases M) sdiff_subset hn
  obtain ⟨C,hC,cost⟩ := improved_cover hM hm c
  obtain ⟨D,hD,b⟩ := Peak.cover_peak hM hm ht
  have s : (internal (cliqueEdges \ bases M) c).card ≤
      (Fintype.card K-1)*((Fintype.card K).choose 2-hostNumber N)/(2*Fintype.card K) := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    rw [Nat.mul_comm,show (Fintype.card K).choose 2-hostNumber N =
      (cliqueEdges \ bases M).card by omega]
    exact hc
  have c1 := cover_bound hC
  have c2 := cover_bound hD
  dsimp only
  exact ⟨(available N M).card,by omega,by omega⟩

/-- A test using only the order, the exterior maximum and a target.
The square uses natural subtraction and is at least one after the max. -/
theorem peak_test (N : I → Finset K) {k : ℕ} (hn : 2 ≤ Fintype.card K)
    (le : hostNumber N ≤ k)
    (test : let n := Fintype.card K
            let q := n.choose 2
            let m := q-hostNumber N
            let r := k-hostNumber N
            let x := OwnerFive.slack n m r
            x = 0 ∨ 4*m + max 1 ((x-2)^2) + 1 < 2*q + 8*r + 4 + n) :
    tau N ≤ 2*k := by
  obtain ⟨t,first,second⟩ := peak_bounds N hn
  obtain ⟨M,hM,_,e⟩ := hostNumber_spec N
  have eq := card_sdiff_add_card_eq_card (bases_subset hM)
  rw [card_bases hM,ResidualGraph.card_cliqueEdges,e] at eq
  let x := OwnerFive.slack (Fintype.card K)
    ((Fintype.card K).choose 2-hostNumber N) (k-hostNumber N)
  by_contra fail
  have tx : t+1 ≤ x := by unfold x OwnerFive.slack; omega
  have bound : Peak.penalty t ≤ max 1 ((x-2)^2) := by
    unfold Peak.penalty
    split
    · exact le_max_left _ _
    · exact (Nat.pow_le_pow_left (show t-1 ≤ x-2 by omega) 2).trans (le_max_right _ _)
  dsimp only at test
  unfold x at tx bound
  omega

end
end TuzaSplit.Metrics
