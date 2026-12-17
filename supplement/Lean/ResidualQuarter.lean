/-
SPDX-License-Identifier: Apache-2.0

A linear improvement over 16h ≤ n². In the new range the parameter
d = 7n² − 16m lies between 8n and 33n/4. Retaining its quadratic
correction in the packing estimate recovers a uniform cut budget.
-/
import ResidualExact

namespace TuzaSplit.ResidualCount
open Finset SimpleGraph SplitResidual ResidualGraph Metrics Movable
noncomputable section

/-- The first possible extra integer case has order at least 28. -/
private theorem order_bound {n h : ℕ} (lo : n^2 < 16*h) (hi : 64*h ≤ 4*n^2+n) :
    28 ≤ n := by
  by_contra! hn
  interval_cases n <;> omega

/-- A vertex of degree at most n/2 contributes at least n⁴/16
to the squared deviation (2m − na)². -/
private theorem degree_gain {n m r d z a S : ℕ}
    (hn : 28 ≤ n) (hd : 4*d ≤ 33*n)
    (ed : 7*n^2 = d+16*m) (ez : m = z+4*r)
    (hS : S ≤ 3*n*r+n*m) (ha : 2*a ≤ n)
    (hv : 4*m^2*n + 4*m^2 + n^2*a^2 ≤ n^2*S + 4*m*n*a) :
    192*z ≤ 215*n := by
  have hm : 16*m ≤ 7*n^2 := by omega
  have hG : n^2 + 4*n*a ≤ 8*m := by
    nlinarith only [Nat.mul_le_mul_left n ha,hd,ed,Nat.mul_le_mul_left n hn]
  have hW : n^4+64*m*n*a ≤ 64*m^2+16*n^2*a^2 := by
    have l : n^2 ≤ 8*m-4*n*a := by omega
    have eq : 8*m-4*n*a + 4*n*a = 8*m := by omega
    nlinarith only [Nat.pow_le_pow_left l 2,congrArg (fun t : ℕ => t^2) eq,
      congrArg (fun t : ℕ => t*n*a) eq]
  have var : 12*n^3*z + n^4 ≤ 4*n*d*m := by
    nlinarith only [hW,hv,Nat.mul_le_mul_left (n^2) hS,
      congrArg (fun t : ℕ => n^3*t) ez,congrArg (fun t : ℕ => n*m*t) ed]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by omega : 0 < n) (n := 3))
  nlinarith only [var,Nat.mul_le_mul_left (n*m) hd,Nat.mul_le_mul_left (n^2) hm]

/-- The peak estimate with the quantitative cap on the cut deficit. -/
private theorem quarter_peak {n h d x z : ℕ} (hn : 28 ≤ n)
    (hc : 16*h+8*n = n^2+d) (hd : 4*d ≤ 33*n)
    (hz : 48*z+64 ≤ 7*d) (hx : 128*x ≤ 45*n) :
    2*z + max 1 ((x-2)^2) < 2*h + n + 3 := by
  have hr : 128 * max 1 (x-2) ≤ 45*n-256 := by omega
  have hp : max 1 ((x-2)^2) ≤ (max 1 (x-2))^2 :=
    max_le (Nat.one_le_pow _ _ (by omega)) (Nat.pow_le_pow_left (le_max_right _ _) _)
  have hq : 128^2 * max 1 ((x-2)^2) ≤ (45*n-256)^2 := by
    apply (Nat.mul_le_mul_left _ hp).trans
    rw [← mul_pow]
    exact Nat.pow_le_pow_left hr 2
  have hs : (45*n-256)^2 + 23040*n = 2025*n^2 + 65536 := by
    have hx' : 45*n-256+256 = 45*n := by omega
    nlinarith only [hx',congrArg (fun t : ℕ => t^2) hx']
  omega

private theorem quarter_cost (n h m r S t : ℕ)
    (he : 2*(m+h)+n = n^2) (lo : n^2 < 16*h) (hi : 64*h ≤ 4*n^2+n)
    (hS : S ≤ 3*n*r+n*m) (hC : 4*m^2 ≤ n*S)
    (hbal : 2*n*(2*r+t+1)+m ≤ n*m)
    (alt : 4*(2*r+t+1)+n ≤ 2*m+1 ∨
      ∃ a, 2*a ≤ n ∧ 4*m^2*n + 4*m^2 + n^2*a^2 ≤ n^2*S + 4*m*n*a) :
    4*m + Peak.penalty t + 1 < 2*(m+h) + 8*r + 4 + n := by
  have hn := order_bound lo hi
  let x := t+1
  have hpos : 0 < x := by omega
  have hx : 2*n*(x+2*r)+m ≤ n*m := by rwa [show x+2*r = 2*r+t+1 by omega]
  have hs : 4*m^2 ≤ n^2*m+3*n^2*r := by nlinarith only [hC,Nat.mul_le_mul_left n hS]
  have hn' : 0 < n := by omega
  have hnm : 4*r < m := by
    by_contra! h
    nlinarith only [hx, Nat.mul_le_mul_left n h, Nat.mul_pos hn' hpos]
  let z := m - 4*r
  have ez : m = z + 4*r := by unfold z; omega
  let d := 7*n^2 - 16*m
  have ed : 7*n^2 = d + 16*m := by unfold d; omega
  have hc : 16*h + 8*n = n^2 + d := by omega
  have hd : 4*d ≤ 33*n := by omega
  have dl : 8*n ≤ d := by omega
  have hz : 48*z+64 ≤ 7*d := by
    have h2 : 3*n^2*z ≤ d*m := by
      nlinarith only [hs,congrArg (fun v : ℕ => n^2*v) ez,congrArg (fun v : ℕ => v*m) ed]
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hn' (n := 2))
    nlinarith only [h2,congrArg (fun v : ℕ => d*v) ed,Nat.pow_le_pow_left dl 2]
  have hx' : 128*x ≤ 45*n := by
    rcases alt with hcut|⟨a,ha,hv⟩
    · omega
    have h3 : 2*n*x + m ≤ n*z := by
      nlinarith only [hx,congrArg (fun v : ℕ => n*v) ez]
    have h4 := degree_gain hn hd ed ez hS ha hv
    apply Nat.le_of_mul_le_mul_left _ hn'
    nlinarith only [h3,Nat.mul_le_mul_left n h4,ed,hd,Nat.mul_le_mul_left n hn]
  have hfin := quarter_peak hn hc hd hz hx'
  have hp : Peak.penalty t ≤ max 1 ((x-2)^2) := by
    unfold Peak.penalty
    split
    · exact le_max_left _ _
    · rw [show t-1 = x-2 by omega]
      exact le_max_right _ _
  omega

variable {K I : Type*} [DecidableEq K] [Fintype K] [DecidableEq I] [Fintype I]

/-- For every specified split partition, 64h ≤ 4n²+n suffices for Tuza's
inequality. Here h is the exterior packing number and n the clique order. -/
theorem density_quarter (N : I → Finset K)
    (hh : 64*hostNumber N ≤ 4*(Fintype.card K)^2+Fintype.card K) :
    tau N ≤ 2*nu N := by
  classical
  let n := Fintype.card K
  by_cases known : 16*hostNumber N ≤ n^2
  · exact density_exact N known
  have lo := lt_of_not_ge known
  have hn : 2 ≤ n := le_trans (by decide : 2 ≤ 28) (order_bound lo hh)
  obtain ⟨M,hM,hm,ht⟩ := TreeOwner.maximal N
  have eq := host_eq hM hm
  let h := hostNumber N
  let E := (cliqueEdges : Finset (Sym2 K)) \ bases M
  let m := E.card
  let r := nu N - h
  let t := (available N M).card
  have he : E ⊆ cliqueEdges := sdiff_subset
  have eh : m + h = n.choose 2 := by
    have h0 := card_sdiff_add_card_eq_card (bases_subset hM)
    rwa [card_bases hM,card_cliqueEdges,eq] at h0
  have eh' : 2*(m+h)+n = n^2 := by rw [eh,Uniform.pairs,sq]
  have hnu : h+r = nu N := by exact Nat.add_sub_of_le (eq.symm.le.trans (host_le_nu hM))
  by_contra fail
  have lower (c : K → Bool) : 2*r + t + 1 ≤ (internal E c).card := by
    obtain ⟨C,hC,hcost⟩ := improved_cover hM hm c
    have hl := cover_bound hC
    change C.card + t ≤ 2*total M + (internal E c).card at hcost
    change total M = h at eq
    omega
  have hbal : 2*n*(2*r+t+1)+m ≤ n*m := by
    obtain ⟨c,hc⟩ := HalfCut.balanced_cut E he hn
    have h0 := (Nat.mul_le_mul_left (2*n) (lower c)).trans hc
    change 2*n*(2*r+t+1) ≤ (n-1)*m at h0
    have eq' : (n-1)*m + m = n*m := by
      rw [← Nat.succ_mul, show (n-1).succ = n by omega]
    omega
  have alt : 4*(2*r+t+1)+n ≤ 2*m+1 ∨
      ∃ a, 2*a ≤ n ∧ 4*m^2*n + 4*m^2 + n^2*a^2 ≤
        n^2*score (graph E) + 4*m*n*a := by
    by_cases hd : ∀ v, n < 2 * (graph E).degree v
    · obtain ⟨c,hc⟩ := dense_cut he hd
      have hl := lower c
      change 4*(internal E c).card+n ≤ 2*m+1 at hc
      exact Or.inl (by omega)
    push Not at hd
    obtain ⟨v,hv⟩ := hd
    have hv' := variance (graph E) v
    dsimp only at hv'
    rw [edgeFinset_eq he] at hv'
    exact Or.inr ⟨_,hv,hv'⟩
  have cost := quarter_cost n h m r _ t eh' lo hh (residual_bound hM eq)
    (cauchy_edges he) hbal alt
  obtain ⟨C,hC,hc⟩ := Peak.cover_peak hM hm ht
  have hl := cover_bound hC
  change 4*C.card+n ≤ 2*n.choose 2+4*total M+Peak.penalty t+1 at hc
  change total M = h at eq
  omega

#print axioms density_quarter

end
end TuzaSplit.ResidualCount
