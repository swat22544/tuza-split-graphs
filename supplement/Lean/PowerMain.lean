/-
SPDX-License-Identifier: Apache-2.0
The only external mathematical input to the power estimate is a
deterministic assertion concerning matchings of one arbitrary graph.
-/
import FirstPower
import Imbalance
import HallSurplus
import ResidualQuarter

namespace TuzaSplit.Power
open Finset SplitResidual Metrics Blocks MergePairs Movable FairSigns Density
open scoped Sym2
noncomputable section
variable {K I : Type*} [DecidableEq K] [Fintype K] [DecidableEq I] [Fintype I]

/-- Written matching lemma. The deficit estimate is for arbitrary
matchings and does not involve colours, probability or split graphs. -/
def Deterministic (K : Type*) [DecidableEq K] : Prop :=
  ∀ (U : Finset K) (J M : Finset (Sym2 K)), J ⊆ pairs U →
    matching J M → (∀ Q, matching J Q → Q.card ≤ M.card) →
    ∃ (A : Finset K) (W : Finset (Finset K)), A.card ≤ M.card ∧
      (∀ w ∈ W, 2 ≤ w.card) ∧
      (∀ e ∈ pairs (U \ (A ∪ W.biUnion id)),
        ∃ Q, matching J Q ∧ Q.card = M.card ∧ e ∈ pairs (U \ Q.biUnion Sym2.toFinset)) ∧
      (∀ Q, matching J Q →
        (∑ w ∈ W, (w.card/2 - (Q ∩ pairs w).card)) ≤ 3*(M.card-Q.card))

omit [Fintype K] in
theorem grouping_of_structural (h : Deterministic K) : Grouping K := by
  intro U J M s m p
  obtain ⟨A,W,a,b,c,d⟩ := h U J M s m p
  exact ⟨A,W,a,b,c,fun _ Q mq cr => group_excess W mq.2 cr (p _ mq) (d _ mq)⟩

private theorem tradeoff (x l d : ℝ) (hx : 0 ≤ x) (hl : 0 ≤ l) (hd : 0 ≤ d) :
    min (x/2) (l+441*d^2) ≤ l+15*Real.sqrt x*d := by
  have rt := Real.sq_sqrt hx
  have nn := Real.sqrt_nonneg x
  have ord : 21*Real.sqrt 2 / 2 ≤ (15:ℝ) := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  rcases le_total (Real.sqrt x) (21*Real.sqrt 2*d) with a|a
  · apply le_trans (min_le_left _ _)
    have e := mul_le_mul_of_nonneg_right a nn
    have f := mul_le_mul_of_nonneg_right ord (mul_nonneg nn hd)
    nlinarith only [hl,rt,e,f]
  · apply le_trans (min_le_right _ _)
    have e : 441*d ≤ 15*Real.sqrt x := by
      have g : (441:ℝ) ≤ 15*(21*Real.sqrt 2) := by
        nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),Real.sqrt_nonneg (2:ℝ)]
      nlinarith only [mul_le_mul_of_nonneg_right g hd,a]
    nlinarith only [mul_le_mul_of_nonneg_right e hd]

theorem all_scales (hg : Grouping K) (N : I → Finset K) (L : ℕ) (hL : 0 < L) :
    (hostNumber N:ℝ)/2 ≤ 4*gap N + (gap N)^2/(L:ℝ)^2 + 45*Real.sqrt (L:ℝ)*gap N := by
  obtain ⟨M,hM,hm,ht⟩ := TreeOwner.maximal N
  obtain ⟨l,d,lnn,nn,sl,sd,ho⟩ := first_and_local hg hM hm ht
  have t := request_gap hM hm
  have a := div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) t 2)
    (show 0 ≤ (L:ℝ)^2 by positivity)
  have H := second hM hm L hL (fun i => l i + 441*(d i)^2) ho
  rw [host_eq hM hm] at H
  have g := sum_le_sum (s:=univ) fun i _ =>
    tradeoff (L:ℝ) (l i) (d i) (by positivity) (lnn i) (nn i)
  rw [sum_add_distrib,← mul_sum] at g
  have z := mul_le_mul_of_nonneg_left sd (show 0 ≤ 15*Real.sqrt (L:ℝ) by positivity)
  have eq : ((Fintype.card K).choose 2:ℝ)/2 + 3*(hostNumber N:ℝ)/2 - tau N = gap N := rfl
  linarith only [H,a,t,sl,g,z,eq]

theorem from_deterministic (h : Deterministic K) (N : I → Finset K) :
    graph_power N :=
  graph_of_scale_only N (all_scales (grouping_of_structural h) N)

end
end TuzaSplit.Power
