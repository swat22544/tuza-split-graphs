/-
SPDX-License-Identifier: Apache-2.0
A uniform improvement from a secondary extremum over maximum exterior packings.
-/
module
public import TreeOwner
public import Redundant
public import SaveFull
public import SaveFive

@[expose] public section
namespace TuzaSplit.Peak
open Finset SplitResidual Movable OwnerFive Redundant
open scoped Sym2
noncomputable section
variable {K I : Type*} [DecidableEq K] [Fintype K] [DecidableEq I] [Fintype I]
variable {N : I → Finset K} {M : I → Finset (Sym2 K)}

/-- The ordinary square (t-1)^2, with its value at zero made explicit. -/
def penalty (t : ℕ) := if t = 0 then 1 else (t-1)^2

theorem penalty_eq (t : ℕ) : penalty t + 4*t = (t+1)^2 := by
  cases t with
  | zero => decide
  | succ u =>
    simp only [penalty,Nat.succ_ne_zero,ite_false,Nat.succ_sub_one]
    ring

/-- A cap on t that holds only for packings using the same bases is enough
for the half-unit saving at each owner. -/
theorem sparse_owners (hM : HostPacking N M)
    (hm : ∀ X, HostPacking N X → total X ≤ total M)
    (ht : ∀ X, HostPacking N X → total X = total M →
      (available N X).card ≤ (available N M).card)
    (few : (available N M).card ≤ 5)
    (i : I) (hi : (M i ∩ available N M).Nonempty) :
    (N i).card ≤ 2*(M i).card+1 ∧ (M i ∩ available N M).card ≤ 1 := by
  apply small_bound hM hm (L := 6) _ (by decide) i hi
  intro X hX same
  have eq : total X = total M := by rw [← card_bases hX,same,card_bases hM]
  exact Nat.lt_succ_of_le ((ht X hX eq).trans few)

/-- The inequalities hold for any fixed maximum exterior packing which
also maximizes the number of available bases. No packing budget is needed. -/
theorem cover_peak (hM : HostPacking N M)
    (hm : ∀ X, HostPacking N X → total X ≤ total M)
    (ht : ∀ X, HostPacking N X → total X = total M →
      (available N X).card ≤ (available N M).card) :
    ∃ C, Covers N C ∧ 4*C.card + Fintype.card K ≤
        2*(Fintype.card K).choose 2 + 4*total M + penalty (available N M).card + 1 := by
  classical
  let D := available N M
  have sub : D ⊆ cliqueEdges := fun _ he => bases_subset hM (mem_filter.mp he).1
  have pe := penalty_eq D.card
  have eq := card_sdiff_add_card_eq_card (bad_subset D)
  have own := TreeOwner.owner_bad hM hm ht
  change ∃ C, Covers N C ∧ 4*C.card + Fintype.card K ≤
        2*(Fintype.card K).choose 2 + 4*total M + penalty D.card + 1
  by_cases h0 : (bad D).card = 0
  · obtain ⟨f,b,P,S,hp,hs,hS,hP,hL,sz⟩ := PairFive.pair_five D sub
    obtain ⟨C,hC,hc⟩ := SaveFull.saved_cover hM hm f b P S hp hs hS hP hL
      (D \ bad D) sdiff_subset own
    rw [ResidualGraph.card_cliqueEdges] at hc
    exact ⟨C,hC,by omega⟩
  by_cases h4 : 4 ≤ (bad D).card
  · obtain ⟨f,b,P,S,hp,hs,hS,hP,hL,sz⟩ := pair_two D sub h4
    obtain ⟨C,hC,hc⟩ := Blocks.locked_cover hM hm f b P S hp hs hS hP hL
    rw [ResidualGraph.card_cliqueEdges] at hc
    rw [penalty,ite_eq_right (show D.card ≠ 0 by omega)]
    exact ⟨C,hC,by omega⟩
  obtain ⟨f,b,P,S,hp,hs,hS,hP,hL,sz⟩ := pair_one D sub (by omega)
  have sq : (D.card+1)^2 = D.card^2 + 2*D.card + 1 := by ring
  by_cases few : D.card ≤ 5
  · obtain ⟨C,hC,hc⟩ := SaveFive.saved_cover hM hm f b P S hp hs hS hP hL
      (sparse_owners hM hm ht few)
    rw [ResidualGraph.card_cliqueEdges] at hc
    change 2*C.card + S.card + D.card ≤ _ at hc
    exact ⟨C,hC,by omega⟩
  obtain ⟨C,hC,hc⟩ := SaveFull.saved_cover hM hm f b P S hp hs hS hP hL
    (D \ bad D) sdiff_subset own
  rw [ResidualGraph.card_cliqueEdges] at hc
  exact ⟨C,hC,by omega⟩

end
end TuzaSplit.Peak
