/-
SPDX-License-Identifier: Apache-2.0

Transfer from the real all-scales hypothesis to the integral graph criterion.
The sign of the gap and the small-gap implication use only the peak bounds.
-/
import PowerDensity
import PowerCalc

namespace TuzaSplit.Density
open Finset SplitResidual ResidualGraph Metrics
noncomputable section
variable {K I : Type*} [DecidableEq K] [Fintype K] [DecidableEq I] [Fintype I]

/-- Saving below the exterior plus fair residual cut budget. -/
def gap (N : I → Finset K) : ℝ :=
  ((Fintype.card K).choose 2:ℝ)/2 + 3*(hostNumber N:ℝ)/2 - (tau N:ℝ)

/-- The all-scales estimate and its endpoint conditions imply the integral power estimate. -/
theorem graph_of_scale (N : I → Finset K) (hy : 0 ≤ gap N)
    (hw : gap N < 1 → (hostNumber N : ℝ) ≤ 2*gap N)
    (hs : ∀ L : ℕ, 0 < L → (hostNumber N:ℝ)/2 ≤ 4*gap N + (gap N)^2/(L:ℝ)^2 +
      45*Real.sqrt (L:ℝ)*gap N) : graph_power N := by
  have step : (hostNumber N : ℝ) = 0 ∨ 1 ≤ (hostNumber N : ℝ) := by
    rcases Nat.eq_zero_or_pos (hostNumber N) with eq|pos
    · left; exact_mod_cast eq
    · right; exact_mod_cast (show 1 ≤ hostNumber N by omega)
  have h := PowerCalc.bound (hostNumber N) (gap N) hy (fun lt => ⟨hw lt,step⟩) hs
  have eq : 2*gap N = ((Fintype.card K).choose 2 : ℝ)+3*hostNumber N-2*tau N := by
    unfold gap
    ring
  rw [eq] at h
  constructor
  · have nonneg : (0:ℝ) ≤ ((Fintype.card K).choose 2 : ℝ)+3*hostNumber N-2*tau N := by
      linarith only [eq,hy]
    exact_mod_cast nonneg
  · exact_mod_cast h

private theorem endpoint (N : I → Finset K) :
    2*tau N ≤ (Fintype.card K).choose 2 + 3*hostNumber N ∧
    ((Fintype.card K).choose 2 + 3*hostNumber N < 2*tau N + 2 →
      2*tau N + hostNumber N ≤ (Fintype.card K).choose 2 + 3*hostNumber N) := by
  let n := Fintype.card K
  let h := hostNumber N
  let q := n.choose 2
  have hq : h ≤ q := by
    obtain ⟨M,hM,_,e⟩ := hostNumber_spec N
    have le := card_le_card (bases_subset hM)
    rwa [card_bases hM,card_cliqueEdges,e] at le
  by_cases hn : 2 ≤ n
  · obtain ⟨t,first,second⟩ := peak_bounds N hn
    have le : 2*((n-1)*(q-h)/(2*n)) ≤ q-h := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < n by omega)
      have d := Nat.div_mul_le_self ((n-1)*(q-h)) (2*n)
      have hi := Nat.mul_le_mul_right (q-h) (Nat.sub_le n 1)
      rw [Nat.mul_comm _ (2*n)] at d
      rw [← Nat.mul_assoc,Nat.mul_comm n 2]
      exact d.trans hi
    change tau N + t ≤ 2*h + (n-1)*(q-h)/(2*n) at first
    change 4*tau N + n ≤ 2*q + 4*h + Peak.penalty t + 1 at second
    change 2*tau N ≤ q+3*h ∧ (q+3*h < 2*tau N+2 → 2*tau N+h ≤ q+3*h)
    refine ⟨by omega,?_⟩
    intro lt
    have ht : t = 0 := by omega
    rw [ht, show Peak.penalty 0 = 1 by rfl] at second
    omega
  · obtain ⟨C,hC,hc⟩ := full_base_cover N
    have ht := cover_bound hC
    have zero : (Fintype.card K).choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [card_cliqueEdges,zero] at hc
    omega

theorem gap_nonneg (N : I → Finset K) : 0 ≤ gap N := by
  have h : 2*(tau N:ℝ) ≤ ((Fintype.card K).choose 2 : ℝ)+3*hostNumber N := by
    exact_mod_cast (endpoint N).1
  unfold gap
  linarith

theorem gap_small (N : I → Finset K) (hy : gap N < 1) :
    (hostNumber N : ℝ) ≤ 2*gap N := by
  unfold gap at *
  have lt : ((Fintype.card K).choose 2 : ℝ)+3*hostNumber N < 2*(tau N:ℝ)+2 := by linarith
  have le : 2*(tau N:ℝ)+hostNumber N ≤ ((Fintype.card K).choose 2 : ℝ)+3*hostNumber N := by
    exact_mod_cast (endpoint N).2 (by exact_mod_cast lt)
  linarith

/-- It suffices to prove the all-scales inequality for the graph in question. -/
theorem graph_of_scale_only (N : I → Finset K)
    (hs : ∀ L : ℕ, 0 < L → (hostNumber N:ℝ)/2 ≤ 4*gap N + (gap N)^2/(L:ℝ)^2 +
      45*Real.sqrt (L:ℝ)*gap N) : graph_power N :=
  graph_of_scale N (gap_nonneg N) (gap_small N) hs

#print axioms graph_of_scale
#print axioms gap_nonneg
#print axioms gap_small
#print axioms graph_of_scale_only

end
end TuzaSplit.Density
