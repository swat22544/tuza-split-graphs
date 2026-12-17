/-
SPDX-License-Identifier: Apache-2.0
Universal inequalities for a split graph. There is no input from a
table of small graphs or from any of the computer-assisted inductions.
-/
module
public import Blocks
public import BalancedCut
public import MergePairs
@[expose] public section
namespace TuzaSplit.Uniform
open Finset SplitResidual
open scoped Sym2
noncomputable section
variable {K I : Type*} [DecidableEq K] [Fintype K] [DecidableEq I] [Fintype I]

theorem arithmetic {n m q r t : ℕ} (hn : 27 ≤ n)
    (pairs : 2*q + n = n*n)
    (bal : 2*n*(2*r+t+1)+m ≤ n*m)
    (cost : 2*q+8*r+4 ≤ 4*m+t*(t+1))
    (dense : n*n ≤ 12*r+4*n) (upper : 4*m ≤ n*(n+1)+4*r) : False := by
  have e := Nat.mul_le_mul_left (n-1) upper
  have en : n-1+1 = n := by omega
  have low := Nat.mul_le_mul_left n dense
  have bound : n*(8*t+9) ≤ n*(4*n) := by
    have h1 : (n-1)*(4*m)+4*m = n*(4*m) := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, en]
    have h2 : (n-1)*(n*(n+1)+4*r)+(n*(n+1)+4*r) = n*(n*(n+1)+4*r) := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, en]
    nlinarith only [e,h1,h2,low,bal,Nat.zero_le r]
  have lim : 2*t+3 ≤ n := by
    have h := Nat.le_of_mul_le_mul_left bound (by omega : 0 < n)
    omega
  have h : n*n+12 ≤ 10*n+3*t*(t+1) := by
    nlinarith only [cost, pairs, dense, upper]
  have aux : 4*t*(t+1)+4*n ≤ n*n+3 := by
    have pos : 0 ≤ (n:ℤ)-(2*t+3) := by omega
    have mul := mul_nonneg pos (show 0 ≤ (n:ℤ)+2*t-1 by omega)
    zify
    nlinarith
  have large : 28*n < n*n+39 := by
    have a : 27 ≤ (n:ℤ) := by omega
    zify
    nlinarith [mul_nonneg (sub_nonneg.mpr a) (show 0 ≤ (n:ℤ)-1 by omega)]
  nlinarith only [h,aux,large]

theorem two_budgets {N : I → Finset K} {M} (hM : HostPacking N M)
    (hm : ∀ X, HostPacking N X → total X ≤ total M)
    {r : ℕ}
    (fails : ¬ ∃ C, Covers N C ∧ C.card ≤ 2*(total M+r))
    (hn : 2 ≤ Fintype.card K) :
    let t := (Movable.available N M).card
    let m := (cliqueEdges \ bases M).card
    let n := Fintype.card K
    2*n*(2*r+t+1)+m ≤ n*m ∧
    2*n.choose 2 + 8*r+4 ≤ 4*m+t*(t+1) := by
  classical
  dsimp only
  constructor
  · obtain ⟨c,hc⟩ := HalfCut.balanced_cut (cliqueEdges \ bases M) sdiff_subset hn
    have non : ¬ (internal (cliqueEdges \ bases M) c).card ≤
        2*r+(Movable.available N M).card :=
      by
        intro a
        obtain ⟨C,hC,cl⟩ := Movable.improved_cover hM hm c
        exact fails ⟨C,hC,by omega⟩
    have h := Nat.mul_le_mul_left (2*Fintype.card K) (Nat.lt_of_not_ge non)
    rw [show Fintype.card K*(cliqueEdges \ bases M).card =
      (Fintype.card K-1)*(cliqueEdges \ bases M).card + (cliqueEdges \ bases M).card
      from (by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ Fintype.card K)])]
    exact Nat.add_le_add_right (le_trans h hc) _
  · have hD : Movable.available N M ⊆ cliqueEdges :=
      fun _ he => bases_subset hM (mem_filter.mp he).1
    obtain ⟨f,P,hp,hf,hP,hsize⟩ := MergePairs.merge_pairs _ hD
    obtain ⟨C,hC,hc⟩ := Blocks.locked_cover hM hm f (fun _ => false) P ∅ hp
      (empty_subset _) (by simp) (fun u v e z _ => hP _ _ e z)
      (fun u v e => ⟨hf u v e, fun _ _ => rfl⟩)
    have high : ¬ C.card ≤ 2*(total M+r) := fun h => fails ⟨C,hC,h⟩
    have eq := card_sdiff_add_card_eq_card (bases_subset hM)
    rw [card_bases hM,ResidualGraph.card_cliqueEdges] at eq
    rw [ResidualGraph.card_cliqueEdges] at hc
    omega

theorem two_covers {N : I → Finset K} {M} (hM : HostPacking N M)
    (hm : ∀ X, HostPacking N X → total X ≤ total M)
    {Q : Finset (Finset (Sym2 K))} (_hq : PurePacking (cliqueEdges \ bases M) Q)
    (fails : ¬ ∃ C, Covers N C ∧ C.card ≤ 2*(total M+Q.card))
    (hn : 2 ≤ Fintype.card K) :
    let t := (Movable.available N M).card
    let m := (cliqueEdges \ bases M).card
    let n := Fintype.card K
    2*n*(2*Q.card+t+1)+m ≤ n*m ∧
    2*n.choose 2 + 8*Q.card+4 ≤ 4*m+t*(t+1) := by
  exact two_budgets hM hm fails hn

theorem pairs (n : ℕ) : 2*n.choose 2+n = n*n := by
  rw [Nat.choose_two_right]
  have t := Nat.even_mul_pred_self n
  obtain ⟨k,h⟩ := t
  rw [h]
  have eq : n*(n-1)+n=n*n := by
    cases n with
    | zero => rfl
    | succ m => simp [Nat.mul_add]
  omega


variable {N : I → Finset K} {M : I → Finset (Sym2 K)}
  {Q : Finset (Finset (Sym2 K))}

/-- A test involving only the order, remaining clique edges and the
size of an additional packing budget. All subtractions and divisions are in Nat. -/
def enough (n m r : ℕ) : Prop :=
  let B := ((n-1)*m)/(2*n) - 2*r
  B = 0 ∨ 4*m+B*(B-1) < 2*n.choose 2+8*r+4

theorem budget_criterion (hM : HostPacking N M)
    (hm : ∀ X, HostPacking N X → total X ≤ total M)
    {r : ℕ}
    (hn : 2 ≤ Fintype.card K)
    (good : enough (Fintype.card K) (cliqueEdges \ bases M).card r) :
    ∃ C, Covers N C ∧ C.card ≤ 2*(total M+r) := by
  by_contra fails
  obtain ⟨hc,hq'⟩ := two_budgets hM hm fails hn
  let n := Fintype.card K
  let m := (cliqueEdges \ bases M).card
  let t := (Movable.available N M).card
  have hm' : (n-1)*m + m = n*m := by
    rw [← Nat.succ_mul, show (n-1).succ = n by dsimp [n]; omega]
  have h : 2*r+t+1 ≤ (n-1)*m/(2*n) := by
    apply (Nat.le_div_iff_mul_le (by dsimp [n]; omega : 0 < 2*n)).mpr
    rw [Nat.mul_comm]
    exact Nat.le_of_add_le_add_right (hc.trans_eq hm'.symm)
  let B := (n-1)*m/(2*n) - 2*r
  have small : t+1 ≤ B := by unfold B; omega
  have prod := Nat.mul_le_mul small (by omega : t ≤ B-1)
  rw [Nat.mul_comm (t+1)] at prod
  change B = 0 ∨ 4*m+B*(B-1) < 2*n.choose 2+8*r+4 at good
  change 2*n.choose 2+8*r+4 ≤ 4*m+t*(t+1) at hq'
  omega

theorem cover_criterion (hM : HostPacking N M)
    (hm : ∀ X, HostPacking N X → total X ≤ total M)
    (_hq : PurePacking (cliqueEdges \ bases M) Q)
    (hn : 2 ≤ Fintype.card K)
    (good : enough (Fintype.card K) (cliqueEdges \ bases M).card Q.card) :
    ∃ C, Covers N C ∧ C.card ≤ 2*(total M+Q.card) := by
  exact budget_criterion hM hm hn good

/-- An arithmetic sufficient condition near the half-clique packing target. -/
theorem budget_near_half (hM : HostPacking N M)
    (hm : ∀ X, HostPacking N X → total X ≤ total M)
    {r : ℕ}
    (hn : 27 ≤ Fintype.card K)
    (many : (Fintype.card K)^2 ≤ 12*r+4*Fintype.card K)
    (near : (Fintype.card K)^2 ≤ 4*(total M+r)+3*Fintype.card K) :
    ∃ C, Covers N C ∧ C.card ≤ 2*(total M+r) := by
  by_contra fails
  have eq := card_sdiff_add_card_eq_card (bases_subset hM)
  rw [card_bases hM, ResidualGraph.card_cliqueEdges] at eq
  obtain ⟨hc,cost⟩ := two_budgets hM hm fails (by omega)
  rw [pow_two] at near many
  refine arithmetic hn (pairs _) hc cost many ?_
  nlinarith only [near,eq,pairs (Fintype.card K)]

theorem cover_near_half (hM : HostPacking N M)
    (hm : ∀ X, HostPacking N X → total X ≤ total M)
    (_hq : PurePacking (cliqueEdges \ bases M) Q)
    (hn : 27 ≤ Fintype.card K)
    (many : (Fintype.card K)^2 ≤ 12*Q.card+4*Fintype.card K)
    (near : (Fintype.card K)^2 ≤ 4*(total M+Q.card)+3*Fintype.card K) :
    ∃ C, Covers N C ∧ C.card ≤ 2*(total M+Q.card) := by
  exact budget_near_half hM hm hn many near

theorem criterion (hM : HostPacking N M)
    (hm : ∀ X, HostPacking N X → total X ≤ total M)
    (hq : PurePacking (cliqueEdges \ bases M) Q)
    (hn : 2 ≤ Fintype.card K)
    (good : enough (Fintype.card K) (cliqueEdges \ bases M).card Q.card) :
    ∃ P C, Packing N P ∧ Covers N C ∧ C.card ≤ 2*P.card := by
  obtain ⟨C,hC,b⟩ := cover_criterion hM hm hq hn good
  obtain ⟨P,hP,hp⟩ := pack_lift hM Q hq.1 hq.2
  exact ⟨P,C,hP,hC,by omega⟩

theorem near_half (hM : HostPacking N M)
    (hm : ∀ X, HostPacking N X → total X ≤ total M)
    (hq : PurePacking (cliqueEdges \ bases M) Q)
    (hn : 27 ≤ Fintype.card K)
    (many : (Fintype.card K)^2 ≤ 12*Q.card+4*Fintype.card K)
    (near : (Fintype.card K)^2 ≤ 4*(total M+Q.card)+3*Fintype.card K) :
    ∃ P C, Packing N P ∧ Covers N C ∧ C.card ≤ 2*P.card := by
  obtain ⟨C,hC,b⟩ := cover_near_half hM hm hq hn many near
  obtain ⟨P,hP,hp⟩ := pack_lift hM Q hq.1 hq.2
  exact ⟨P,C,hP,hC,by omega⟩


/-- The global packing need not include M. -/
theorem global_criterion (hM : HostPacking N M)
    (hm : ∀ X, HostPacking N X → total X ≤ total M)
    {P : Finset (Finset (Edge K I))} (hp : Packing N P)
    (le : total M ≤ P.card)
    (hn : 2 ≤ Fintype.card K)
    (good : enough (Fintype.card K) (cliqueEdges \ bases M).card (P.card-total M)) :
    ∃ P C, Packing N P ∧ Covers N C ∧ C.card ≤ 2*P.card := by
  obtain ⟨C,hC,sz⟩ := budget_criterion hM hm hn good
  exact ⟨P,C,hp,hC,by omega⟩

theorem global_near_half (hM : HostPacking N M)
    (hm : ∀ X, HostPacking N X → total X ≤ total M)
    {P : Finset (Finset (Edge K I))} (hp : Packing N P)
    (hn : 27 ≤ Fintype.card K)
    (many : (Fintype.card K)^2 + 12*total M ≤ 12*P.card+4*Fintype.card K)
    (near : (Fintype.card K)^2 ≤ 4*P.card+3*Fintype.card K) :
    ∃ P C, Packing N P ∧ Covers N C ∧ C.card ≤ 2*P.card := by
  have lt : 4*Fintype.card K < (Fintype.card K)^2 := by nlinarith
  have le : total M ≤ P.card := by omega
  obtain ⟨C,hC,sz⟩ := budget_near_half hM hm (r := P.card-total M) hn
    (by omega) (by omega)
  exact ⟨P,C,hp,hC,by omega⟩

#print axioms global_criterion
#print axioms global_near_half
#print axioms budget_criterion
#print axioms budget_near_half
#print axioms cover_criterion
#print axioms cover_near_half
#print axioms criterion
#print axioms near_half

#print axioms two_covers
end
end TuzaSplit.Uniform
