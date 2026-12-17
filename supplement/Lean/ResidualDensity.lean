/-
SPDX-License-Identifier: Apache-2.0

A density criterion from the degree-square bound and the peak estimate.
-/
import MainFive
import ResidualMetric
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.Order.Chebyshev

namespace TuzaSplit.ResidualCount

open Finset SimpleGraph SplitResidual ResidualGraph Metrics
noncomputable section

variable {V : Type*} [DecidableEq V] [Fintype V]

omit [DecidableEq V] in
/-- Handshaking and Cauchy-Schwarz give the complementary lower bound. -/
theorem cauchy (G : SimpleGraph V) [DecidableRel G.Adj] :
    4 * G.edgeFinset.card ^ 2 ≤ Fintype.card V * score G := by
  have h := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun v => G.degree v)
  rw [card_univ, Nat.cast_id, G.sum_degrees_eq_twice_card_edges, mul_pow] at h
  exact h

theorem cauchy_edges {E : Finset (Sym2 V)} (he : E ⊆ cliqueEdges) :
    4 * E.card ^ 2 ≤ Fintype.card V * score (graph E) := by
  have h := cauchy (graph E)
  rwa [edgeFinset_eq he] at h

/-- The quadratic cost in the peak estimate fits the remaining budget. -/
private theorem peak_cost (n h d x z : ℕ) (hn : 10 ≤ n)
    (hc : 16*h + 8*n = n^2 + d) (hd : 6*d ≤ 47*n)
    (hz : 48*z ≤ 7*d) (hx : 576*x ≤ 203*n) :
    2*z + max 1 ((x-2)^2) < 2*h + n + 3 := by
  have hM : 576 * max 1 (x-2) + 1152 ≤ 203*n := by omega
  have hp : max 1 ((x-2)^2) ≤ (max 1 (x-2))^2 := by
    refine max_le ?_ (Nat.pow_le_pow_left (le_max_right _ _) _)
    exact Nat.one_le_pow _ _ (by omega)
  have hr : 576 * max 1 (x-2) ≤ 203*n-1152 := by omega
  have hq : 576^2 * max 1 ((x-2)^2) ≤ (203*n-1152)^2 := by
    apply (Nat.mul_le_mul_left _ hp).trans
    rw [← mul_pow]
    exact Nat.pow_le_pow_left hr 2
  have hs : (203*n-1152)^2 + 467712*n = 41209*n^2 + 1327104 := by
    have hx' : 203*n-1152+1152 = 203*n := by omega
    nlinarith only [hx',congrArg (fun t : ℕ => t^2) hx']
  omega

/-- If the balanced-cut test is positive, put z=m−4r and d=7n²−16m.
The degree-square estimate then controls z and the sharper cut deficit x. -/
private theorem peak_core (n h m r x : ℕ) (hn : 2 ≤ n)
    (he : 2*(m+h)+n = n^2) (hh : 96*h+n ≤ 6*n^2)
    (hs : 4*m^2 ≤ n^2*m+3*n^2*r)
    (hpos : 0 < x) (hx : 2*n*(x+2*r)+m ≤ n*m) :
    4*m + max 1 ((x-2)^2) + 1 < 2*(m+h) + 8*r + 4 + n := by
  have hn' : 0 < n := by omega
  have hnm : 4*r < m := by
    by_contra! h
    nlinarith only [hx, Nat.mul_le_mul_left n h, Nat.mul_pos hn' hpos]
  let z := m - 4*r
  have ez : m = z + 4*r := by unfold z; omega
  have hz : 0 < z := by omega
  have h1 : 3*n^2*z + 16*m*m ≤ 7*n^2*m := by
    nlinarith only [hs, congrArg (fun v : ℕ => n^2*v) ez]
  have hd' : 16*m < 7*n^2 := by
    by_contra! h
    nlinarith only [h1, Nat.mul_le_mul_right m h, Nat.mul_pos (Nat.pow_pos hn' (n := 2)) hz]
  let d := 7*n^2 - 16*m
  have ed : 7*n^2 = d + 16*m := by unfold d; omega
  have hc : 16*h + 8*n = n^2 + d := by omega
  have hd : 6*d ≤ 47*n := by omega
  have h2 : 3*n^2*z ≤ d*m := by
    nlinarith only [h1, congrArg (fun v : ℕ => v*m) ed]
  have hz' : 48*z ≤ 7*d := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hn' (n := 2))
    nlinarith only [h2,Nat.mul_le_mul_left d hd'.le]
  have h3 : 2*n*x + m ≤ n*z := by
    nlinarith only [hx,congrArg (fun v : ℕ => n*v) ez]
  have h4 : 6*n^2*x+3*n*m ≤ d*m := by
    nlinarith only [Nat.mul_le_mul_left (3*n) h3,h2]
  have hx' : 576*x ≤ 203*n := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hn' (n := 2))
    nlinarith only [h4,Nat.mul_le_mul_right m hd,Nat.mul_le_mul_left n hd'.le]
  by_cases big : 10 ≤ n
  · have := peak_cost n h d x z big hc hd hz' hx'
    omega
  have hp : (x-2)^2 ≤ 1 := Nat.pow_le_pow_left (show x-2 ≤ 1 by omega) 2
  interval_cases n <;> omega

/-- Numerical density criterion retaining the gain from the balanced cut. -/
theorem density_test (n h m r : ℕ) (hn : 2 ≤ n)
    (he : m + h = n.choose 2) (hh : 96*h+n ≤ 6*n^2)
    (hs : 4*m^2 ≤ n^2*m+3*n^2*r) :
    let x := OwnerFive.slack n m r
    x = 0 ∨ 4*m + max 1 ((x-2)^2) + 1 < 2*n.choose 2 + 8*r + 4 + n := by
  let x := OwnerFive.slack n m r
  by_cases hx : x = 0
  · exact Or.inl hx
  have ha : 2*(m+h)+n = n^2 := by rw [he,Uniform.pairs,sq]
  have hb : x+2*r = ((n-1)*m)/(2*n) := by unfold x OwnerFive.slack at *; omega
  have hc : 2*n*(x+2*r) + m ≤ n*m := by
    rw [hb,Nat.mul_comm]
    have div := Nat.div_mul_le_self ((n-1)*m) (2*n)
    have eq : (n-1)*m + m = n*m := by
      rw [← Nat.succ_mul, show (n-1).succ = n by omega]
    omega
  have ht := peak_core n h m r x hn ha hh hs (by omega) hc
  rw [he] at ht
  exact Or.inr ht

variable {K I : Type*} [DecidableEq K] [Fintype K] [DecidableEq I] [Fintype I]

/-- With n clique vertices and exterior packing number h, the inequality
96h + n ≤ 6n² guarantees Tuza's conjecture for the split graph. -/
theorem density (N : I → Finset K)
    (hh : 96*hostNumber N+Fintype.card K ≤ 6*(Fintype.card K)^2) :
    tau N ≤ 2*nu N := by
  classical
  let n := Fintype.card K
  by_cases hn : 2 ≤ n
  · obtain ⟨M,hM,_,e⟩ := hostNumber_spec N
    have eq := card_sdiff_add_card_eq_card (bases_subset hM)
    rw [card_bases hM,card_cliqueEdges,e] at eq
    have lo := cauchy_edges (E := cliqueEdges \ bases M) sdiff_subset
    have hi := residual_bound hM e
    have h := lo.trans (Nat.mul_le_mul_left (Fintype.card K) hi)
    have hs : 4*(cliqueEdges \ bases M).card ^ 2 ≤
        (Fintype.card K)^2*(cliqueEdges \ bases M).card +
        3*(Fintype.card K)^2*(nu N-hostNumber N) := by
      nlinarith only [h]
    apply peak_test N hn (e ▸ host_le_nu hM)
    have ht := density_test _ _ _ _ hn eq hh hs
    dsimp only
    rw [show (Fintype.card K).choose 2 - hostNumber N = (cliqueEdges \ bases M).card by omega]
    exact ht
  · obtain ⟨C,hC,hc⟩ := full_base_cover N
    rw [card_cliqueEdges,Nat.choose_eq_zero_of_lt (show Fintype.card K < 2 by omega)] at hc
    exact (cover_bound hC).trans (by omega)

#print axioms cauchy
#print axioms density_test
#print axioms density

end
end TuzaSplit.ResidualCount
