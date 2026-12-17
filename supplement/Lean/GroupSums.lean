/-
SPDX-License-Identifier: Apache-2.0

From a pointwise deficit bound for a collection of vertex groups
to a bound on their total size.  Disjointness is not needed.
-/
module
public import FairSigns

@[expose] public section
namespace TuzaSplit.FairSigns
open Finset
noncomputable section

variable {V : Type*}

private theorem sum_card_le (W : Finset (Finset V)) :
    (∑ w ∈ W, (w.card : ℝ)) ≤ (∑ w ∈ W, Real.sqrt w.card)^2 := by
  classical
  induction W using Finset.induction_on with
  | empty => simp
  | @insert w W h ih =>
    rw [sum_insert h, sum_insert h]
    have hprod := mul_nonneg (Real.sqrt_nonneg (w.card : ℝ))
      (show 0 ≤ ∑ v ∈ W, Real.sqrt v.card from sum_nonneg fun _ _ => Real.sqrt_nonneg _)
    nlinarith only [ih,hprod,Real.sq_sqrt (show 0 ≤ (w.card : ℝ) by positivity)]

variable [DecidableEq V] [Fintype V]

/-- A pointwise bound by six times the deficit controls the sum of
square roots by twenty-one times the average deficit. -/
theorem group_root_bound (W : Finset (Finset V)) (d : (V → Bool) → ℝ)
    (hw : ∀ w ∈ W, 2 ≤ w.card)
    (hs : ∀ c, (∑ w ∈ W, excess w c) ≤ 6 * d c) :
    (∑ w ∈ W, Real.sqrt w.card) ≤
      21 * ((∑ c : V → Bool, d c) / (Fintype.card (V → Bool) : ℝ)) := by
  have low := sum_le_sum (s := W) (fun w h => expected_excess w (hw w h))
  rw [← mul_sum] at low
  simp_rw [div_eq_mul_inv] at low ⊢
  rw [← sum_mul, sum_comm] at low
  have high := sum_le_sum (s := (univ : Finset (V → Bool))) (fun c _ => hs c)
  rw [← mul_sum] at high
  have h := low.trans (mul_le_mul_of_nonneg_right high (by positivity))
  rw [mul_assoc] at h
  linarith only [h]

/-- Squaring the group estimate yields the coefficient 441. -/
theorem group_bound (W : Finset (Finset V)) (d : (V → Bool) → ℝ)
    (hw : ∀ w ∈ W, 2 ≤ w.card)
    (hs : ∀ c, (∑ w ∈ W, excess w c) ≤ 6 * d c) :
    (∑ w ∈ W, (w.card:ℝ)) ≤
      441 * ((∑ c : V → Bool, d c) / (Fintype.card (V → Bool) : ℝ))^2 := by
  have root := group_root_bound W d hw hs
  have nn : 0 ≤ ∑ w ∈ W, Real.sqrt w.card := sum_nonneg fun _ _ => Real.sqrt_nonneg _
  refine (sum_card_le W).trans ?_
  convert pow_le_pow_left₀ nn root 2 using 1
  ring

end
end TuzaSplit.FairSigns

