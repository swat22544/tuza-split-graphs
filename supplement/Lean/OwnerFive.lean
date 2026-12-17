/-
SPDX-License-Identifier: Apache-2.0
Moving a single source bounds all its newly unmatched vertices.
-/
module
public import Uniform

@[expose] public section
namespace TuzaSplit.OwnerFive
open Finset SplitResidual Movable MergePairs
open scoped Sym2
noncomputable section
variable {K I : Type*} [DecidableEq K] [Fintype K] [DecidableEq I] [Fintype I]
variable {N : I → Finset K} {M : I → Finset (Sym2 K)}

def slack (n m r : ℕ) : ℕ := ((n-1)*m)/(2*n) - 2*r

/-- The first budget applies to any maximum exterior family, even after transfer. -/
theorem requests_le (hM : HostPacking N M)
    (hm : ∀ X, HostPacking N X → total X ≤ total M)
    {r : ℕ} (fails : ¬ ∃ C, Covers N C ∧ C.card ≤ 2*(total M+r))
    (hn : 2 ≤ Fintype.card K) :
    (available N M).card + 1 ≤ slack (Fintype.card K) (cliqueEdges \ bases M).card r := by
  obtain ⟨hc,_⟩ := Uniform.two_budgets hM hm fails hn
  let n := Fintype.card K
  let m := (cliqueEdges \ bases M).card
  let t := (available N M).card
  have a : 2*r+t+1 ≤ (n-1)*m/(2*n) := by
    apply (Nat.le_div_iff_mul_le (by unfold n; omega : 0 < 2*n)).mpr
    rw [Nat.mul_comm, Nat.sub_mul, Nat.one_mul]
    change 2*n*(2*r+t+1)+m ≤ n*m at hc
    omega
  change t + 1 ≤ (n-1)*m/(2*n) - 2*r
  omega

omit [DecidableEq I] [Fintype I] in
theorem endpoints (hM : HostPacking N M) (i : I) :
    ((M i).biUnion Sym2.toFinset).card = 2*(M i).card ∧
      (M i).biUnion Sym2.toFinset ⊆ N i := by
  have cnt (e) (he : e ∈ M i) : e.toFinset.card = 2 :=
    Sym2.card_toFinset_of_not_isDiag e (mem_filter.mp (mem_filter.mp (hM.1 i he)).1).2
  constructor
  · rw [card_biUnion (hM.2.1 i),sum_congr rfl cnt,sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm]
  · intro v hv
    obtain ⟨e,he,hv'⟩ := mem_biUnion.mp hv
    exact (mem_filter.mp (hM.1 i he)).2 hv'

/-- Every pair of unmatched vertices at one host is available. -/
theorem free_pairs (hM : HostPacking N M)
    (hm : ∀ X, HostPacking N X → total X ≤ total M) (i : I) :
    pairs (N i \ (M i).biUnion Sym2.toFinset) ⊆ available N M := by
  intro e
  induction e using Sym2.inductionOn with
  | _ x y =>
    intro he
    obtain ⟨hx,hy,ne⟩ := mem_pairs.mp he
    obtain ⟨nx,fx⟩ := mem_sdiff.mp hx
    obtain ⟨ny,fy⟩ := mem_sdiff.mp hy
    apply available_of_free hM hm (i := i)
    constructor
    · refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,Sym2.mk_isDiag_iff.not.mpr ne⟩,?_⟩
      intro v hv
      simp only [Sym2.toFinset_mk_eq,mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl
      · exact nx
      · exact ny
    · intro a ha
      apply disjoint_left.mpr
      intro v hv hva
      have h : v ∈ (M i).biUnion Sym2.toFinset := mem_biUnion.mpr ⟨a,ha,hva⟩
      simp only [Sym2.toFinset_mk_eq,mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl
      · exact fx h
      · exact fy h

/-- Quantitative transfer. No restriction on x is needed for this inequality. -/
theorem owner_square (hM : HostPacking N M)
    (hm : ∀ X, HostPacking N X → total X ≤ total M)
    {L : ℕ} (capD : ∀ X, HostPacking N X → bases X = bases M →
       (available N X).card < L) (i : I) :
    let z := (N i).card - 2*(M i).card + 2*(M i ∩ available N M).card
    z * (z-1) + 2 ≤ 2 * L := by
  obtain ⟨X,hX,base,xi⟩ := move hM i
  have tot : total X = total M := by rw [← card_bases hX,base,card_bases hM]
  have hm' : ∀ Y, HostPacking N Y → total Y ≤ total X := by rwa [tot]
  have ht := capD X hX base
  have sub := card_le_card (free_pairs hX hm' i)
  have size := pairs_count (N i \ (X i).biUnion Sym2.toFinset)
  have u := card_sdiff_add_card_eq_card (endpoints hX i).2
  have xc : (X i).card = (M i \ available N M).card := congrArg Finset.card xi
  rw [(endpoints hX i).1,xc] at u
  have eq := card_sdiff_add_card_inter (M i) (available N M)
  have cap := card_le_card (endpoints hM i).2
  rw [(endpoints hM i).1] at cap
  have hz : (N i).card - 2*(M i).card + 2*(M i ∩ available N M).card =
      (N i \ (X i).biUnion Sym2.toFinset).card := by omega
  dsimp only
  rw [hz,← size]
  omega

theorem small_bound (hM : HostPacking N M)
    (hm : ∀ X, HostPacking N X → total X ≤ total M)
    {L : ℕ} (capD : ∀ X, HostPacking N X → bases X = bases M →
       (available N X).card < L) (low : L ≤ 6)
    (i : I) (hi : (M i ∩ available N M).Nonempty) :
    (N i).card ≤ 2*(M i).card+1 ∧ (M i ∩ available N M).card ≤ 1 := by
  have hu := owner_square hM hm capD i
  let z := (N i).card - 2*(M i).card + 2*(M i ∩ available N M).card
  have hz : z ≤ 3 := by
    by_contra h
    have gt := Nat.mul_le_mul (show 4 ≤ z by omega) (show 3 ≤ z-1 by omega)
    change z*(z-1)+2 ≤ _ at hu
    omega
  have pos := card_pos.mpr hi
  unfold z at hz
  omega

theorem small_owner (hM : HostPacking N M)
    (hm : ∀ X, HostPacking N X → total X ≤ total M)
    {r : ℕ} (fails : ¬ ∃ C, Covers N C ∧ C.card ≤ 2*(total M+r))
    (hn : 2 ≤ Fintype.card K)
    (low : slack (Fintype.card K) (cliqueEdges \ bases M).card r ≤ 6)
    (i : I) (hi : (M i ∩ available N M).Nonempty) :
    (N i).card ≤ 2*(M i).card+1 ∧ (M i ∩ available N M).card ≤ 1 := by
  apply small_bound hM hm _ low i hi
  intro X hX base
  have eq : total X = total M := by rw [← card_bases hX,base,card_bases hM]
  have hh : ∀ Y, HostPacking N Y → total Y ≤ total X := by rwa [eq]
  have ht := requests_le hX hh (r := r) (by rwa [eq]) hn
  rw [base] at ht
  exact ht

end
end TuzaSplit.OwnerFive
