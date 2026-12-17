/-
SPDX-License-Identifier: Apache-2.0

Optimisation of a conditional real inequality. The all-scales inequality
is an explicit hypothesis, separate from the combinatorial argument.
-/
import MainFive
import Mathlib.Analysis.Real.Sqrt

namespace TuzaSplit.PowerCalc

/-- Choose L by integer search, avoiding any convention for real powers. -/
private theorem choose_scale (y : ℝ) (hy : 1 ≤ y) :
    ∃ L : ℕ, 0 < L ∧ (L:ℝ)^5 ≤ y^2 ∧ y^2 ≤ (2*(L:ℝ))^5 := by
  classical
  have hy2 : 1 ≤ y^2 := one_le_pow₀ hy
  have ex : ∃ k : ℕ, y^2 < (k:ℝ)^5 := by
    obtain ⟨k,hk⟩ := exists_nat_gt (y^2)
    exact ⟨k,hk.trans_le (le_self_pow₀ (hy2.trans hk.le) (by decide))⟩
  let k := Nat.find ex
  have hk : y^2 < (k:ℝ)^5 := Nat.find_spec ex
  have two : 2 ≤ k := by
    by_contra! h
    have one : (k:ℝ) ≤ 1 := by exact_mod_cast (show k ≤ 1 by omega)
    have le := pow_le_pow_left₀ (Nat.cast_nonneg k) one 5
    norm_num at le
    exact (hy2.trans_lt hk).not_ge le
  let L := k-1
  have low : (L:ℝ)^5 ≤ y^2 :=
    le_of_not_gt (Nat.find_min ex (show L < k by unfold L; omega))
  have up : (k:ℝ) ≤ 2*(L:ℝ) := by exact_mod_cast (show k ≤ 2*L by unfold L; omega)
  exact ⟨L, by unfold L; omega, low, hk.le.trans (pow_le_pow_left₀ (Nat.cast_nonneg k) up 5)⟩

private theorem majorant (y t : ℝ) (hy : 1 ≤ y) (ht : 0 < t)
    (low : t^5 ≤ y^2) (up : y^2 ≤ (2*t)^5) :
    ∃ b : ℝ, y ≤ b ∧ y^2/t^2 ≤ 4*b ∧ Real.sqrt t*y ≤ b ∧ b^5 ≤ y^6 := by
  let a := y^2/t^2/4
  let c := Real.sqrt t*y
  let b := max y (max a c)
  have ha : a^5 ≤ y^6 := by
    unfold a
    rw [div_pow,div_pow]
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 4^5)).mpr
    apply (div_le_iff₀ (by positivity : 0 < (t^2)^5)).mpr
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg y) up 2)
      (show 0 ≤ y^6 by positivity)
    linarith only [h]
  have hc : c^5 ≤ y^6 := by
    apply le_of_sq_le_sq _ (by positivity)
    calc
      (c^5)^2 = (Real.sqrt t ^ 2)^5 * (y^2)^5 := by unfold c; ring
      _ = t^5 * (y^2)^5 := by rw [Real.sq_sqrt ht.le]
      _ ≤ y^2 * (y^2)^5 := mul_le_mul_of_nonneg_right low (by positivity)
      _ = (y^6)^2 := by ring
  have ya : a ≤ b := (le_max_left _ _).trans (le_max_right _ _)
  have yc : c ≤ b := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨b,le_max_left _ _,?_,yc,?_⟩
  · unfold a at ya
    linarith only [ya]
  · unfold b
    rcases le_total y (max a c) with h|h
    · rw [max_eq_right h]
      rcases le_total a c with h'|h'
      · rwa [max_eq_right h']
      · rwa [max_eq_left h']
    · rw [max_eq_left h]
      exact pow_le_pow_right₀ hy (by decide)

/-- Optimise the integer scale in the conditional saving estimate. -/
theorem bound (h y : ℝ) (hy : 0 ≤ y)
    (hw : y < 1 → h ≤ 2*y ∧ (h = 0 ∨ 1 ≤ h))
    (all : ∀ L : ℕ, 0 < L → h/2 ≤ 4*y + y^2/(L:ℝ)^2 + 45*Real.sqrt (L:ℝ)*y) :
    64*h^5 ≤ 108^5*(2*y)^6 := by
  by_cases neg : h ≤ 0
  · have hh : h^5 ≤ 0 := by
      have := pow_nonneg (neg_nonneg.mpr neg) 5
      linarith only [this]
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hh) (by positivity)
  have hpos : 0 < h := lt_of_not_ge neg
  by_cases small : y < 1
  · obtain ⟨s,e|e⟩ := hw small
    · exact (neg e.le).elim
    have hh : h^5 ≤ (2*y)^6 := (pow_le_pow_right₀ e (by decide : 5 ≤ 6)).trans
      (pow_le_pow_left₀ hpos.le s 6)
    exact mul_le_mul (by norm_num) hh (by positivity) (by norm_num)
  have big := le_of_not_gt small
  obtain ⟨L,hL,low,up⟩ := choose_scale y big
  obtain ⟨b,hb,hq,hs,hp⟩ := majorant y L big (by exact_mod_cast hL) low up
  have hh : h ≤ 108*b := by linarith only [all L hL,hb,hq,hs,hy]
  have h5 := pow_le_pow_left₀ hpos.le hh 5
  rw [mul_pow] at h5
  linarith only [h5,hp]

#print axioms bound
end TuzaSplit.PowerCalc
