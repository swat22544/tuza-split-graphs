/- SPDX-License-Identifier: Apache-2.0
Integral deductions and graph-level transfer with coefficient 108. The input named 'saving' is a
hypothesis, not an axiom or a proof of the matching argument of Section 4.
The variable k is the full packing number and c the cover number.
-/
import ResidualDensity

namespace TuzaSplit.Density

def power (h y : Int) : Prop := 0 ≤ y ∧ 64*h^5 ≤ 108^5*y^6

private theorem strict_pow {a b : Int} (ha : 0 ≤ a) (lt : a < b) (n : Nat) :
    a^(n+1) < b^(n+1) := by
  induction n with
  | zero => rw [Int.pow_succ,Int.pow_succ,Int.pow_zero,Int.pow_zero,Int.one_mul,Int.one_mul]; exact lt
  | succ n ih =>
    rw [Int.pow_succ a, Int.pow_succ b]
    exact Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_right (Int.le_of_lt ih) ha)
      (Int.mul_lt_mul_of_pos_left lt (Int.pow_pos (by omega)))

/-- Compare a proposed lower bound z/w on the saving to y/2 without radicals. -/
theorem scale {h y z w : Int} (saving : power h y) (hw : 0 < w)
    (certificate : z ≤ 0 ∨ 108^5*z^6 ≤ w^6*h^5) : 2*z ≤ w*y := by
  obtain ⟨hy,hp⟩ := saving
  have w0 := Int.mul_nonneg (Int.le_of_lt hw) hy
  rcases certificate with hz|hz
  · omega
  apply Classical.byContradiction; intro f
  have a := strict_pow w0 (show w*y < 2*z by omega) 5
  have b := Int.mul_lt_mul_of_pos_left a (show (0:Int) < 108^5 by decide)
  have c := Int.mul_le_mul_of_nonneg_left hp (Int.pow_nonneg (Int.le_of_lt hw) (m:=6))
  grind

/-- Integral version of Corollary 7 with strict comparison. -/
theorem degree {n q h m S k c : Int} (hn : 0 < n) (eq : m+h=q)
    (packing : S-n*m ≤ 3*n*(k-h)) (saving : power h (q+3*h-2*c))
    (test : 7*n*m-4*S-6*n < 0 ∨
      108^5*(7*n*m-4*S-6*n)^6 < (6*n)^6*h^5) : c ≤ 2*k := by
  let y := q+3*h-2*c
  let z := 7*n*m-4*S-6*n
  have hy : 0 ≤ y := saving.1
  have large : 2*z < 6*n*y := by
    rcases test with neg|pos
    · have := Int.mul_nonneg (show 0 ≤ 6*n by omega) hy
      unfold z
      omega
    have le := scale saving (w:=6*n) (z:=z) (by omega) (.inr (Int.le_of_lt pos))
    change 2*z ≤ 6*n*y at le
    have b := Int.mul_le_mul_of_nonneg_left saving.2
      (Int.pow_nonneg (show 0 ≤ 6*n by omega) (m:=6))
    change 108^5*z^6 < _ at pos
    unfold y at *
    apply Classical.byContradiction; intro f
    have e : 2*z = 6*n*(q+3*h-2*c) := by omega
    have ee := congrArg (fun v : Int => v^6) e
    grind
  apply Classical.byContradiction; intro bad
  have b := Int.mul_nonneg (Int.le_of_lt hn) (show 0 ≤ c-2*k-1 by omega)
  have eqn := congrArg (fun v : Int => v*n) eq
  unfold y z at large
  grind

/-- The radical-free two-parameter consequence (10). -/
theorem density {n q h m S k c : Int}
    (hn : 0 < n) (hm : 0 ≤ m) (eq : m+h=q) (qq : 2*q=n*(n-1))
    (cauchy : 4*m*m ≤ n*S) (packing : S-n*m ≤ 3*n*(k-h))
    (saving : power h (q+3*h-2*c))
    (test : 7*(16*h+8*n-n*n)-96 ≤ 0 ∨
      108^5*(7*(16*h+8*n-n*n)-96)^6 ≤ 96^6*h^5) : c ≤ 2*k := by
  have p := scale saving (w:=96) (by decide) test
  have hy := saving.1
  apply Classical.byContradiction; intro bad
  have ns := Int.mul_pos hn hn
  have pn := Int.mul_le_mul_of_nonneg_left packing (Int.le_of_lt hn)
  have cn := Int.mul_nonneg (Int.le_of_lt ns) (show 0 ≤ c-2*k-1 by omega)
  have eqn := congrArg (fun v : Int => v*(n*n)) eq
  have qqn := congrArg (fun v : Int => v*(n*n)) qq
  have d : 3*(n*n)*(q+3*h-2*c+2) ≤ m*(7*n*n-16*m) := by grind
  have dp : 0 < 7*n*n-16*m := by
    have e := Int.mul_pos ns (show 0 < q+3*h-2*c+2 by omega)
    apply Classical.byContradiction; intro neg
    have := Int.mul_nonneg hm (show 0 ≤ -(7*n*n-16*m) by omega)
    grind
  have sq := Int.mul_pos dp dp
  have e := Int.mul_le_mul_of_nonneg_left p (Int.le_of_lt ns)
  grind

end TuzaSplit.Density
#print axioms TuzaSplit.Density.scale
#print axioms TuzaSplit.Density.degree
#print axioms TuzaSplit.Density.density


namespace TuzaSplit.Density
open Finset SplitResidual ResidualGraph Metrics
noncomputable section
variable {K I : Type*} [DecidableEq K] [Fintype K] [DecidableEq I] [Fintype I]
variable {N : I → Finset K} {M : I → Finset (Sym2 K)}

/-- Hypothesis on the actual exterior packing and minimum cover numbers.
The second argument of power is twice the saving. -/
def graph_power (N : I → Finset K) : Prop :=
  power (hostNumber N) (((Fintype.card K).choose 2 : ℤ) + 3*hostNumber N - 2*tau N)

private theorem graph_packing (hM : HostPacking N M) (hh : total M = hostNumber N) :
    let n : ℤ := Fintype.card K
    let m : ℤ := (cliqueEdges \ bases M).card
    let S : ℤ := ResidualCount.score (graph (cliqueEdges \ bases M))
    S-n*m ≤ 3*n*((nu N : ℤ)-hostNumber N) := by
  have hle : hostNumber N ≤ nu N := hh.symm.le.trans (host_le_nu hM)
  have hi := ResidualCount.residual_bound hM hh
  dsimp only
  apply sub_le_iff_le_add.mpr
  rw [← Nat.cast_sub hle]
  exact_mod_cast hi

private theorem edges (hM : HostPacking N M) (hh : total M = hostNumber N) :
    ((cliqueEdges \ bases M).card : ℤ) + hostNumber N = (Fintype.card K).choose 2 := by
  have h := card_sdiff_add_card_eq_card (bases_subset hM)
  rw [card_bases hM,card_cliqueEdges,hh] at h
  exact_mod_cast h

private theorem zero_order (N : I → Finset K) (hn : ¬ 0 < (Fintype.card K : ℤ)) :
    tau N ≤ 2*nu N := by
  obtain ⟨C,hC,hc⟩ := full_base_cover N
  rw [card_cliqueEdges,Nat.choose_eq_zero_of_lt (show Fintype.card K < 2 by omega)] at hc
  exact (cover_bound hC).trans (by omega)

/-- Degree-sensitive graph criterion conditional on the power estimate. -/
theorem degree_graph (hM : HostPacking N M) (hh : total M = hostNumber N)
    (saving : graph_power N)
    (test : let n : ℤ := Fintype.card K
            let h : ℤ := hostNumber N
            let m : ℤ := (cliqueEdges \ bases M).card
            let S : ℤ := ResidualCount.score (graph (cliqueEdges \ bases M))
            7*n*m-4*S-6*n < 0 ∨
              108^5*(7*n*m-4*S-6*n)^6 < (6*n)^6*h^5) :
    tau N ≤ 2*nu N := by
  by_cases hn : 0 < (Fintype.card K : ℤ)
  · have le := degree hn (edges hM hh) (graph_packing hM hh) saving test
    exact_mod_cast le
  exact zero_order N hn

/-- Two-parameter graph criterion conditional on the power estimate. -/
theorem density_graph (N : I → Finset K) (saving : graph_power N)
    (test : let n : ℤ := Fintype.card K
            let h : ℤ := hostNumber N
            7*(16*h+8*n-n*n)-96 ≤ 0 ∨
              108^5*(7*(16*h+8*n-n*n)-96)^6 ≤ 96^6*h^5) :
    tau N ≤ 2*nu N := by
  by_cases hn : 0 < (Fintype.card K : ℤ)
  · obtain ⟨M,hM,_,hh⟩ := hostNumber_spec N
    let E := (cliqueEdges : Finset (Sym2 K)) \ bases M
    have hq : 2*((Fintype.card K).choose 2 : ℤ) =
        (Fintype.card K : ℤ)*(Fintype.card K-1 : ℤ) := by
      have pairs : 2*((Fintype.card K).choose 2 : ℤ) + Fintype.card K =
          (Fintype.card K : ℤ)*Fintype.card K := by exact_mod_cast Uniform.pairs (Fintype.card K)
      linarith
    have hc : 4*(E.card : ℤ)*E.card ≤
        (Fintype.card K : ℤ)*ResidualCount.score (graph E) := by
      have eq := ResidualCount.cauchy_edges (E := E) sdiff_subset
      rw [sq,← Nat.mul_assoc] at eq
      exact_mod_cast eq
    have le := density hn (Int.natCast_nonneg E.card) (edges hM hh) hq hc
      (graph_packing hM hh) saving test
    exact_mod_cast le
  exact zero_order N hn

#print axioms degree_graph
#print axioms density_graph

end
end TuzaSplit.Density
