/- SPDX-License-Identifier: Apache-2.0 -/
module
public import Std
@[expose] public section

/- Standalone integer implications. Uses b = 4m - 2q - 8r - 4,
   m = q - k + r and 2q = n(n - 1).
   The division and the positive branch of x give the final hypothesis of Window.
   This file makes no graph-theoretic assumptions beyond the supplied inequalities. -/

namespace TuzaSplit.SharpArithmetic

structure Window (n k r x : Int) : Prop where
  pos : 5 ≤ n
  near : n * n - 3 * n ≤ 4 * k
  many : n * n - 4 * n ≤ 12 * r
  xp : 1 ≤ x
  floorBound : 4*n*(x+2*r) ≤ (n-1)*(n*(n-1)-2*k+2*r)

def b (n k r : Int) := n*(n-1)-4*k-4*r-4

theorem controls {n k r x : Int} (h : Window n k r x) :
    24*x ≤ 11*n+1 ∧ 3*b n k r ≤ -n*n + 10*n - 12 := by
  obtain ⟨hn,hk,hr,hx,hf⟩ := h
  have h1 := Int.mul_le_mul_of_nonneg_left hk (show 0 ≤ 6*(n-1) by omega)
  have h2 := Int.mul_le_mul_of_nonneg_left hr (show 0 ≤ 2*(3*n+1) by omega)
  have he : (2*n)*(24*x) ≤ (2*n)*(11*n+1) := by grind
  constructor
  · exact Int.le_of_mul_le_mul_left he (by omega)
  · unfold b
    grind


/-- Integer upper bound on t from the positive branch when n ≤ 12. -/
theorem fewPairs {n k r x : Int} (h : Window n k r x) (hn : n ≤ 12) : x-1 ≤ 4 := by
  have := (controls h).1
  omega

/-- The sharpened scalar contradiction. The graph estimates that justify
    subtracting the term below are proved separately in SharpBudget. -/
theorem adjusted5 {n k r x : Int} (h : Window n k r x) :
    b n k r + x*x - n + 1 - (if n ≤ 12 then 2*(x-1) else 0) < 0 := by
  obtain ⟨hX,hB⟩ := controls h
  obtain ⟨hn,hk,hr,hx,hf⟩ := h
  by_cases hl : 18 ≤ n
  · rw [ite_eq_right (by omega)]
    have hq := Int.mul_self_le_mul_self (show 0 ≤ 24*x by omega) hX
    have hg := Int.mul_nonneg (show 0 ≤ n-18 by omega) (show 0 ≤ 71*n-88 by omega)
    grind
  · unfold b
    have cases : n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 ∨ n=10 ∨ n=11 ∨ n=12 ∨ n=13 ∨ n=14 ∨ n=15 ∨ n=16 ∨ n=17 := by omega
    rcases cases with h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst n
    · have hq := Int.mul_nonneg (show 0 ≤ 1-x by omega) (show 0 ≤ 1+x-2 by omega)
      rw [ite_eq_left (by decide)]
      grind
    · have hq := Int.mul_nonneg (show 0 ≤ 2-x by omega) (show 0 ≤ 2+x-2 by omega)
      rw [ite_eq_left (by decide)]
      grind
    · have hq := Int.mul_nonneg (show 0 ≤ 2-x by omega) (show 0 ≤ 2+x-2 by omega)
      rw [ite_eq_left (by decide)]
      grind
    · have hq := Int.mul_nonneg (show 0 ≤ 3-x by omega) (show 0 ≤ 3+x-2 by omega)
      rw [ite_eq_left (by decide)]
      grind
    · have hq := Int.mul_nonneg (show 0 ≤ 3-x by omega) (show 0 ≤ 3+x-2 by omega)
      rw [ite_eq_left (by decide)]
      grind
    · have hq := Int.mul_nonneg (show 0 ≤ 4-x by omega) (show 0 ≤ 4+x-2 by omega)
      rw [ite_eq_left (by decide)]
      grind
    · have hq := Int.mul_nonneg (show 0 ≤ 4-x by omega) (show 0 ≤ 4+x-2 by omega)
      rw [ite_eq_left (by decide)]
      grind
    · have hq := Int.mul_nonneg (show 0 ≤ 5-x by omega) (show 0 ≤ 5+x-2 by omega)
      rw [ite_eq_left (by decide)]
      grind
    · have hq := Int.mul_nonneg (show 0 ≤ 5-x by omega) (show 0 ≤ 5+x by omega)
      rw [ite_eq_right (by decide)]
      grind
    · have hq := Int.mul_nonneg (show 0 ≤ 5-x by omega) (show 0 ≤ 5+x by omega)
      rw [ite_eq_right (by decide)]
      grind
    · have hq := Int.mul_nonneg (show 0 ≤ 6-x by omega) (show 0 ≤ 6+x by omega)
      rw [ite_eq_right (by decide)]
      grind
    · have hq := Int.mul_nonneg (show 0 ≤ 7-x by omega) (show 0 ≤ 7+x by omega)
      rw [ite_eq_right (by decide)]
      grind
    · have hq := Int.mul_nonneg (show 0 ≤ 6-x by omega) (show 0 ≤ 6+x by omega)
      rw [ite_eq_right (by decide)]
      grind



end TuzaSplit.SharpArithmetic
