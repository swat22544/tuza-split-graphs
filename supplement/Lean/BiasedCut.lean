/-
SPDX-License-Identifier: Apache-2.0

A cut from vertex biases. Each edge has distinct endpoints, hence the
quadratic sum is affine in each separate coordinate. Round to one of the
two endpoints of the interval [-1,1], without increasing it.
-/
module
public import SplitResidual
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
namespace TuzaSplit.BiasedCut
open Finset SplitResidual
open scoped Sym2
noncomputable section

variable {K : Type*}

/-- The product of the two endpoint weights. -/
def prod (f : K → ℝ) : Sym2 K → ℝ :=
  Sym2.lift ⟨fun a b => f a * f b, fun _ _ => mul_comm _ _⟩

@[simp] theorem prod_mk (f : K → ℝ) (u v : K) : prod f s(u,v) = f u * f v := rfl

variable [DecidableEq K] [Fintype K]
variable (E : Finset (Sym2 K)) (sub : E ⊆ cliqueEdges)

include sub in
private theorem round_one (f : K → ℝ) (x : K) (hx : |f x| ≤ 1) :
    ∃ z : ℝ, (z = 1 ∨ z = -1) ∧
      (∑ e ∈ E, prod (Function.update f x z) e) ≤ ∑ e ∈ E, prod f e := by
  have each (e : Sym2 K) (he : e ∈ E) :
      (1 + f x) * prod (Function.update f x 1) e +
      (1 - f x) * prod (Function.update f x (-1)) e = 2 * prod f e := by
    induction e using Sym2.inductionOn with
    | _ u v =>
      have ne : u ≠ v := Sym2.mk_isDiag_iff.not.mp (mem_filter.mp (sub he)).2
      by_cases hu : u = x
      · subst u
        simp only [prod_mk,Function.update_self,Function.update_of_ne ne.symm]
        ring
      by_cases hv : v = x
      · subst v
        simp only [prod_mk,Function.update_self,Function.update_of_ne hu]
        ring
      simp only [prod_mk,Function.update_of_ne hu,Function.update_of_ne hv]
      ring
  have sumEq := sum_congr rfl each
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at sumEq
  by_cases h1 : (∑ e ∈ E, prod (Function.update f x 1) e) ≤ ∑ e ∈ E, prod f e
  · exact ⟨1,Or.inl rfl,h1⟩
  refine ⟨-1,Or.inr rfl,?_⟩
  by_contra! h2
  obtain ⟨lo,hi⟩ := abs_le.mp hx
  have p := mul_le_mul_of_nonneg_left (le_of_not_ge h1) (show 0 ≤ 1 + f x by linarith)
  have q := mul_le_mul_of_nonneg_left (le_of_lt h2) (show 0 ≤ 1 - f x by linarith)
  rcases lt_or_eq_of_le hi with h | h
  · have t := mul_lt_mul_of_pos_left h2 (by linarith : 0 < 1 - f x)
    linarith only [p,t,sumEq]
  · have t := mul_lt_mul_of_pos_left (lt_of_not_ge h1) (by linarith : 0 < 1 + f x)
    linarith only [q,t,sumEq]

include sub in
private theorem round_all (U : Finset K) (f : K → ℝ) (hf : ∀ u, |f u| ≤ 1)
    (fixed : ∀ u ∉ U, f u = 1 ∨ f u = -1) :
    ∃ c : K → Bool, (∑ e ∈ E, prod (fun u => if c u then 1 else -1) e) ≤
      ∑ e ∈ E, prod f e := by
  induction U using Finset.induction_on generalizing f with
  | empty =>
    let c : K → Bool := fun u => decide (f u = 1)
    have eq : (fun u => if c u then (1:ℝ) else -1) = f := by
      funext u
      rcases fixed u (notMem_empty u) with h|h <;> norm_num [c,h]
    exact ⟨c,by rw [eq]⟩
  | @insert x U hx ih =>
    obtain ⟨z,hz,le⟩ := round_one E sub f x (hf x)
    let g := Function.update f x z
    have hg (u : K) : |g u| ≤ 1 := by
      by_cases h : u = x
      · subst u
        rcases hz with rfl|rfl <;> norm_num [g]
      simpa only [g,Function.update_of_ne h] using hf u
    have fixed' (u : K) (hu : u ∉ U) : g u = 1 ∨ g u = -1 := by
      by_cases h : u = x
      · subst u
        simpa only [g,Function.update_self] using hz
      simpa only [g,Function.update_of_ne h] using
        fixed u (by simp [h,hu])
    obtain ⟨c,hc⟩ := ih g hg fixed'
    exact ⟨c,hc.trans le⟩

theorem cut_identity (c : K → Bool) :
    2 * ((internal E c).card : ℝ) = E.card +
      ∑ e ∈ E, prod (fun u => if c u then 1 else -1) e := by
  have each (e : Sym2 K) (he : e ∈ E) :
      2 * (if e ∈ internal E c then (1:ℝ) else 0) =
        1 + prod (fun u => if c u then 1 else -1) e := by
    induction e using Sym2.inductionOn with
    | _ u v =>
      cases hu : c u <;> cases hv : c v <;>
        norm_num [mem_internal_pair,he,hu,hv]
  have sumEq := sum_congr rfl each
  have eq : E.filter (fun e => e ∈ internal E c) = internal E c := by
    ext e
    exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨(mem_filter.mp h).1,h⟩⟩
  rw [← mul_sum, ← sum_filter,eq,sum_add_distrib] at sumEq
  simpa using sumEq

include sub in
/-- A deterministic cut costs no more than independent signs with
prescribed means in the interval [-1,1]. -/
theorem biased_cut (f : K → ℝ) (hf : ∀ u, |f u| ≤ 1) :
    ∃ c : K → Bool, 2 * ((internal E c).card : ℝ) ≤
      E.card + ∑ e ∈ E, prod f e := by
  obtain ⟨c,hc⟩ := round_all E sub univ f hf (by simp)
  exact ⟨c,by rw [cut_identity]; exact add_le_add le_rfl hc⟩

end
end TuzaSplit.BiasedCut

