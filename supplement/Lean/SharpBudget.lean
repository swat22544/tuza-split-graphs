/-
SPDX-License-Identifier: Apache-2.0
Coupling the uniform request estimate to the paired coloring.
No reachability assumption on the integer budget r is used here.
-/
module
public import SharpArithmetic
public import OwnerFive
public import PairFive
public import SaveFive

@[expose] public section
namespace TuzaSplit.SharpBudget
open Finset SplitResidual Movable OwnerFive SharpArithmetic
open scoped Sym2
noncomputable section

/-- A positive failure slack x must pay this penalty. -/
def bonus (x : ℕ) := if x ≤ 6 then 2*(x-1) else 0

/-- A test which is valid for all n ≥ 2, even before one has a packing. -/
def sufficient (n m r : ℕ) : Prop :=
  let x := slack n m r
  x = 0 ∨ 4*m + x*x + 1 < 2*n.choose 2 + 8*r+4 + n + bonus x

variable {K I : Type*} [DecidableEq K] [Fintype K] [DecidableEq I] [Fintype I]
variable {N : I → Finset K} {M : I → Finset (Sym2 K)}

/-- Necessary inequalities for a failed budget, with the exact ceiling
on the number of available edges shared by *all* maximum exterior packings. -/
theorem obstruction (hM : HostPacking N M)
    (hm : ∀ X, HostPacking N X → total X ≤ total M)
    {r : ℕ} (fails : ¬ ∃ C, Covers N C ∧ C.card ≤ 2*(total M+r))
    (hn : 2 ≤ Fintype.card K) :
    let n := Fintype.card K
    let m := (cliqueEdges \ bases M).card
    let x := slack n m r
    1 ≤ x ∧ 2*n.choose 2 + 8*r+4 + n + bonus x ≤ 4*m+x*x+1 := by
  classical
  let n := Fintype.card K
  let m := (cliqueEdges \ bases M).card
  let x := slack n m r
  let t := (available N M).card
  have ht : t + 1 ≤ x := requests_le hM hm fails hn
  have hD : available N M ⊆ cliqueEdges := fun _ he => bases_subset hM (mem_filter.mp he).1
  obtain ⟨f,b,P,S,hp,hs,hS,hP,hL,sz⟩ := PairFive.pair_five _ hD
  have eq := card_sdiff_add_card_eq_card (bases_subset hM)
  rw [card_bases hM,ResidualGraph.card_cliqueEdges] at eq
  change m+total M = n.choose 2 at eq
  change 2*P.card+n ≤ (t+1)^2 + 1 + 2*S.card at sz
  change 1 ≤ x ∧ 2*n.choose 2 + 8*r+4+n+bonus x ≤ 4*m+x*x+1
  refine ⟨by omega,?_⟩
  by_cases low : x ≤ 6
  · obtain ⟨C,hC,hc⟩ := SaveFive.saved_cover hM hm f b P S hp hs hS hP hL
      (small_owner hM hm fails hn low)
    have bad : ¬ C.card ≤ 2*(total M+r) := fun h => fails ⟨C,hC,h⟩
    rw [ResidualGraph.card_cliqueEdges] at hc
    change 2*C.card+S.card+t ≤ n.choose 2+P.card+2*total M at hc
    rw [bonus, ite_eq_left low]
    have hq := Nat.mul_le_mul (show t ≤ x-1 by omega) (show t ≤ x-1 by omega)
    have he : (x-1)*(x-1)+2*x = x*x+1 := by
      have e : x-1+1=x := by omega
      nlinarith [congrArg (fun z : ℕ => z*z) e]
    rw [sq, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at sz
    omega
  · obtain ⟨C,hC,hc⟩ := Blocks.locked_cover hM hm f b P S hp hs hS hP hL
    have bad : ¬ C.card ≤ 2*(total M+r) := fun h => fails ⟨C,hC,h⟩
    rw [ResidualGraph.card_cliqueEdges] at hc
    change 2*C.card+S.card ≤ n.choose 2+P.card+2*total M at hc
    rw [bonus, ite_eq_right low]
    have hq := Nat.mul_le_mul ht ht
    rw [sq] at sz
    omega

theorem budget (hM : HostPacking N M)
    (hm : ∀ X, HostPacking N X → total X ≤ total M)
    {r : ℕ} (hn : 2 ≤ Fintype.card K)
    (ok : sufficient (Fintype.card K) (cliqueEdges \ bases M).card r) :
    ∃ C, Covers N C ∧ C.card ≤ 2*(total M+r) := by
  by_contra fails
  obtain ⟨hx,hineq⟩ := obstruction hM hm fails hn
  unfold sufficient at ok
  dsimp only at ok
  omega

theorem near_implies_sufficient {n m h r : ℕ} (hn : 5 ≤ n)
    (eq : m+h=n.choose 2)
    (many : n^2 ≤ 12*r+4*n) (near : n^2 ≤ 4*(h+r)+3*n) :
    sufficient n m r := by
  let x := slack n m r
  change x = 0 ∨ 4*m+x*x+1 < 2*n.choose 2 + 8*r+4+n+bonus x
  by_cases zero : x = 0
  · exact .inl zero
  right
  have hx : x+2*r ≤ (n-1)*m/(2*n) := by unfold x slack at zero ⊢; omega
  have hf := (Nat.le_div_iff_mul_le (by omega : 0 < 2*n)).mp hx
  have bounds : 4*n*(x+2*r) ≤ (n-1)*(2*m) := by nlinarith only [hf]
  have pairs := Uniform.pairs n
  have win : Window n (↑h+↑r) r x := by
    refine ⟨by omega,?_,?_,by omega,?_⟩
    · zify at near
      nlinarith
    · zify at many
      nlinarith
    · have d : 2*(m:ℤ) = (n:ℤ)*(n-1)-2*(h+r)+2*r := by
        zify at pairs eq
        nlinarith
      rw [← d]
      zify [show 1 ≤ n by omega] at bounds
      exact bounds
  have ha := adjusted5 win
  have hl : (if (n:ℤ) ≤ 12 then 2*((x:ℤ)-1) else 0) ≤ (bonus x : ℤ) := by
    by_cases hh : (n:ℤ) ≤ 12
    · have := fewPairs win hh
      rw [ite_eq_left hh,bonus,ite_eq_left (show x ≤ 6 by omega)]
      omega
    rw [ite_eq_right hh]
    exact Int.natCast_nonneg _
  have coeff : b n (↑h+↑r) r = 4*(m:ℤ) - 2*(n.choose 2:ℤ) - 8*r - 4 := by
    unfold b
    zify at pairs eq
    nlinarith
  rw [coeff] at ha
  zify
  nlinarith only [ha,hl]

theorem near_five (hM : HostPacking N M)
    (hm : ∀ X, HostPacking N X → total X ≤ total M)
    {r : ℕ} (hn : 5 ≤ Fintype.card K)
    (many : (Fintype.card K)^2 ≤ 12*r+4*Fintype.card K)
    (near : (Fintype.card K)^2 ≤ 4*(total M+r)+3*Fintype.card K) :
    ∃ C, Covers N C ∧ C.card ≤ 2*(total M+r) := by
  have eq := card_sdiff_add_card_eq_card (bases_subset hM)
  rw [card_bases hM,ResidualGraph.card_cliqueEdges] at eq
  exact budget hM hm (by omega) (near_implies_sufficient hn eq many near)

end
end TuzaSplit.SharpBudget
