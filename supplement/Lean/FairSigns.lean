/-
SPDX-License-Identifier: Apache-2.0

The absolute displacement of a fair walk.  We use a two-step recurrence,
obtained by flipping one sign and then summing over the possible erased
coordinates.  The sample space is always the set of all signs on V.
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace TuzaSplit.FairSigns
open Finset
noncomputable section

variable {V : Type*}

def signedSum (w : Finset V) (c : V → Bool) : ℝ :=
  ∑ v ∈ w, if c v then (1 : ℝ) else -1

def excess (w : Finset V) (c : V → Bool) : ℝ :=
  |signedSum w c| - (w.card % 2 : ℕ)

private theorem counts (w : Finset V) (c : V → Bool) :
    signedSum w c = 2 * ((w.filter fun v => c v).card : ℝ) - w.card := by
  classical
  calc
    _ = ∑ v ∈ w, (2 * (if c v then (1 : ℝ) else 0) - 1) := by
      refine sum_congr rfl fun v _ => ?_
      cases c v <;> norm_num
    _ = _ := by
      rw [sum_sub_distrib, ← mul_sum, ← sum_filter]
      simp

private theorem step_size (w : Finset V) (c : V → Bool) :
    signedSum w c = 0 ∨ 1 ≤ signedSum w c ∨ signedSum w c ≤ -1 := by
  rw [counts]
  generalize (w.filter fun v => c v).card = a
  generalize w.card = n
  rcases lt_trichotomy (2*a) n with h | h | h
  · have hh : (2:ℝ)*a+1 ≤ n := by exact_mod_cast (show 2*a+1 ≤ n by omega)
    right; right; linarith
  · have hh : (2:ℝ)*a = n := by exact_mod_cast h
    left; linarith
  · have hh : (n:ℝ)+1 ≤ 2*a := by exact_mod_cast (show n+1 ≤ 2*a by omega)
    right; left; linarith

private theorem odd_ne (w : Finset V) (ho : w.card % 2 = 1) (c : V → Bool) :
    signedSum w c ≠ 0 := by
  rw [counts, sub_ne_zero]
  exact_mod_cast (show 2*(w.filter fun v => c v).card ≠ w.card by omega)

variable [DecidableEq V]

private def flipAt (x : V) : (V → Bool) ≃ (V → Bool) := by
  let f (c : V → Bool) := Function.update c x (!c x)
  have h : Function.Involutive f := by
    intro c
    funext v
    by_cases hv : v = x
    · subst v
      simp [f]
    · simp [f,Function.update_of_ne hv]
  exact ⟨f, f, h, h⟩

private theorem pair_step (w : Finset V) (x : V) (hx : x ∉ w) (c : V → Bool) :
    |signedSum (insert x w) c| + |signedSum (insert x w) (flipAt x c)| =
      2 * (|signedSum w c| + if signedSum w c = 0 then 1 else 0) := by
  have e : signedSum w (flipAt x c) = signedSum w c := by
    refine sum_congr rfl fun v hv => ?_
    have h : v ≠ x := by rintro rfl; contradiction
    have p : flipAt x c v = c v := Function.update_of_ne h _ _
    rw [p]
  have fx : flipAt x c x = !c x := Function.update_self _ _ _
  have ins (d : V → Bool) : signedSum (insert x w) d =
      (if d x then (1:ℝ) else -1) + signedSum w d := sum_insert hx
  rw [ins,ins,fx,e]
  have a : |1 + signedSum w c| + |-1 + signedSum w c| =
      2 * (|signedSum w c| + if signedSum w c = 0 then 1 else 0) := by
    rcases step_size w c with h | h | h
    · norm_num [h]
    · rw [ite_eq_right (by linarith : signedSum w c ≠ 0), abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      ring
    · rw [ite_eq_right (by linarith : signedSum w c ≠ 0), abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      ring
  cases c x
  · simpa only [Bool.not_false, Bool.false_eq_true, ite_false, ite_true, add_comm] using a
  · simpa only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true] using a

variable [Fintype V]

private def mass (w : Finset V) : ℝ := ∑ c : V → Bool, |signedSum w c|

private def ties (w : Finset V) : ℝ :=
  ∑ c : V → Bool, if signedSum w c = 0 then 1 else 0

private theorem mass_insert (w : Finset V) (x : V) (hx : x ∉ w) :
    mass (insert x w) = mass w + ties w := by
  have eq := sum_congr (s₁ := (univ : Finset (V → Bool))) rfl
    (fun c _ => pair_step w x hx c)
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib,
      Equiv.sum_comp (flipAt x) (fun c => |signedSum (insert x w) c|)] at eq
  unfold mass ties
  linarith

private theorem mass_odd (w : Finset V) (ho : w.card % 2 = 1) (x : V) (hx : x ∉ w) :
    mass (insert x w) = mass w := by
  rw [mass_insert w x hx]
  simp [ties, odd_ne w ho]

omit [Fintype V] in
/-- Summing the change in absolute value under erasure over all coordinates,
the result is the displacement, except on a tie where it is minus the size. -/
private theorem deletion (w : Finset V) (c : V → Bool) :
    (∑ v ∈ w, (|signedSum w c| - |signedSum (w.erase v) c|)) =
      |signedSum w c| - w.card * (if signedSum w c = 0 then 1 else 0) := by
  have erase (v : V) (hv : v ∈ w) :
      signedSum (w.erase v) c = signedSum w c - (if c v then 1 else -1) := by
    have e : (if c v then (1:ℝ) else -1) + signedSum (w.erase v) c = signedSum w c :=
      add_sum_erase _ (fun v => if c v then (1:ℝ) else -1) hv
    linarith
  rcases step_size w c with h | h | h
  · have ae (v : V) (hv : v ∈ w) : |signedSum (w.erase v) c| = 1 := by
      rw [erase v hv,h]
      cases c v <;> norm_num
    rw [sum_sub_distrib, sum_congr rfl ae]
    simp [h]
  · have e (v : V) (hv : v ∈ w) :
        |signedSum w c| - |signedSum (w.erase v) c| = (if c v then 1 else -1) := by
      rw [erase v hv,abs_of_nonneg (by linarith)]
      cases c v <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
        rw [abs_of_nonneg (by linarith)] <;> ring
    rw [sum_congr rfl e, ite_eq_right (by linarith : signedSum w c ≠ 0),
      abs_of_nonneg (by linarith), mul_zero, sub_zero]
    rfl
  · have e (v : V) (hv : v ∈ w) :
        |signedSum w c| - |signedSum (w.erase v) c| = -(if c v then 1 else -1) := by
      rw [erase v hv,abs_of_nonpos (by linarith)]
      cases c v <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
        rw [abs_of_nonpos (by linarith)] <;> ring
    rw [sum_congr rfl e, sum_neg_distrib, ite_eq_right (by linarith : signedSum w c ≠ 0),
      abs_of_nonpos (by linarith), mul_zero, sub_zero]
    rfl

private theorem mass_even (w : Finset V) (he : w.card % 2 = 0) :
    mass w = w.card * ties w := by
  have eq := sum_congr (s₁ := (univ : Finset (V → Bool))) rfl
    (fun c _ => deletion w c)
  have each (v : V) (hv : v ∈ w) :
      (∑ c : V → Bool, (|signedSum w c| - |signedSum (w.erase v) c|)) = 0 := by
    rw [sum_sub_distrib,sub_eq_zero]
    change mass w = mass (w.erase v)
    have ho : (w.erase v).card % 2 = 1 := by
      rw [card_erase_of_mem hv]
      have := card_pos.mpr ⟨v,hv⟩
      omega
    simpa only [insert_erase hv] using mass_odd (w.erase v) ho v (notMem_erase v w)
  rw [sum_comm, sum_eq_zero each, sum_sub_distrib, ← mul_sum] at eq
  exact sub_eq_zero.mp eq.symm

private def meanAbs (w : Finset V) := mass w / (Fintype.card (V → Bool) : ℝ)

private theorem meanAbs_nonneg (w : Finset V) : 0 ≤ meanAbs w :=
  div_nonneg (sum_nonneg (fun _ _ => abs_nonneg _)) (by positivity)

private theorem step_even (w : Finset V) (he : w.card % 2 = 0)
    (x : V) (hx : x ∉ w) :
    w.card * meanAbs (insert x w) = ((w.card:ℝ)+1) * meanAbs w := by
  unfold meanAbs
  rw [← mul_div_assoc, ← mul_div_assoc, mass_insert w x hx]
  congr 1
  linarith only [mass_even w he]

private theorem step_odd (w : Finset V) (ho : w.card % 2 = 1)
    (x : V) (hx : x ∉ w) :
    meanAbs (insert x w) = meanAbs w := by
  unfold meanAbs
  rw [mass_odd w ho x hx]

private theorem growth {n x y : ℝ} (hn : 0 < n) (hx : n ≤ 2*x^2)
    (hxy : n*y = (n+1)*x) : n+2 ≤ 2*y^2 ∧ (n = 2 → 9 ≤ 4*y^2) := by
  have h : (n+1)^2 ≤ 2*n*y^2 := by
    apply le_of_mul_le_mul_left _ hn
    calc
      n * (n+1)^2 ≤ 2*x^2 * (n+1)^2 :=
        mul_le_mul_of_nonneg_right hx (sq_nonneg _)
      _ = 2 * ((n+1)*x)^2 := by ring
      _ = n * (2*n*y^2) := by rw [← hxy]; ring
  constructor
  · apply le_of_mul_le_mul_left _ hn
    linarith
  · intro he
    rw [he] at h
    linarith

private theorem lower (w : Finset V) :
    (w.card:ℝ) + (w.card % 2 : ℕ) ≤ 2 * meanAbs w ^ 2 ∧
    (w.card = 3 → 9 ≤ 4 * meanAbs w ^ 2) := by
  induction w using Finset.induction_on with
  | empty =>
    simp [meanAbs,mass,signedSum]
  | @insert a w ha ih =>
    rw [card_insert_of_notMem ha]
    by_cases hzero : w.card = 0
    · replace hzero := card_eq_zero.mp hzero
      subst w
      have h1 : meanAbs ({a} : Finset V) = 1 := by
        have pt (c : V → Bool) (_ : c ∈ univ) : |signedSum {a} c| = 1 := by
          cases e : c a <;> simp [signedSum,e]
        unfold meanAbs mass
        rw [sum_congr rfl pt]
        simp
      norm_num [h1]
    rcases Nat.mod_two_eq_zero_or_one w.card with he | ho
    · have hm : ((w.card+1) % 2) = 1 := by omega
      have hbase := ih.1
      rw [he, Nat.cast_zero,add_zero] at hbase
      have hp : 0 < (w.card:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hzero)
      obtain ⟨g,g3⟩ := growth hp hbase (step_even w he a ha)
      rw [hm,Nat.cast_one,Nat.cast_add,Nat.cast_one]
      exact ⟨by linarith,fun h => g3 (by exact_mod_cast (show w.card = 2 by omega))⟩
    · have hm : ((w.card+1) % 2) = 0 := by omega
      have hbase := ih.1
      rw [ho,Nat.cast_one] at hbase
      rw [hm,Nat.cast_zero,add_zero,Nat.cast_add,Nat.cast_one,step_odd w ho a ha]
      exact ⟨hbase, by omega⟩

private theorem root_estimate (n : ℕ) (hn : 2 ≤ n) (m : ℝ)
    (hm : 0 ≤ m) (base : (n:ℝ) + (n % 2 : ℕ) ≤ 2*m^2)
    (at_three : n = 3 → 9 ≤ 4*m^2) :
    (2:ℝ) / 7 * Real.sqrt n ≤ m - (n % 2 : ℕ) := by
  have r0 := Real.sqrt_nonneg (n : ℝ)
  have r2 := Real.sq_sqrt (show 0 ≤ (n : ℝ) by positivity)
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · rw [he,Nat.cast_zero] at base ⊢
    nlinarith [sq_nonneg (Real.sqrt (n:ℝ) + m)]
  · rw [ho,Nat.cast_one] at base ⊢
    by_cases h3 : n = 3
    · have ha := at_three h3
      have hn3 : (n:ℝ) = 3 := by exact_mod_cast h3
      have rr : Real.sqrt (n:ℝ) ≤ 7/4 := by nlinarith
      have mm : 3/2 ≤ m := by nlinarith
      linarith
    have hn5 : (5:ℝ) ≤ n := by exact_mod_cast (show 5 ≤ n by omega)
    have rr : 11/5 ≤ Real.sqrt (n:ℝ) := by nlinarith
    have sq : (1 + 2 / 7 * Real.sqrt (n:ℝ)) ^ 2 ≤ m ^ 2 := by
      nlinarith [sq_nonneg (Real.sqrt (n:ℝ) - 11/5)]
    nlinarith

/-- Independent fair signs on the entire ambient type.  For every set
of at least two elements the absolute displacement exceeds the parity
correction by at least two sevenths of the square root, on average. -/
theorem expected_excess (w : Finset V) (hw : 2 ≤ w.card) :
    (2:ℝ) / 7 * Real.sqrt w.card ≤
      (∑ c : V → Bool, excess w c) / (Fintype.card (V → Bool) : ℝ) := by
  have low := lower w
  have goal := root_estimate _ hw _ (meanAbs_nonneg w) low.1 low.2
  unfold excess
  rw [sum_sub_distrib,sub_div,sum_const,card_univ,nsmul_eq_mul,
    mul_div_cancel_left₀ _ (by exact_mod_cast Fintype.card_ne_zero (α := V → Bool))]
  exact goal

end
end TuzaSplit.FairSigns

