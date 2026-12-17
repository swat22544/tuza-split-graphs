/-
SPDX-License-Identifier: Apache-2.0
The endpoints of internal crossing edges cancel in the signed sum.
-/
module
public import GroupSums
public import MergePairs

@[expose] public section
namespace TuzaSplit.FairSigns
open Finset MergePairs
open scoped Sym2
noncomputable section

variable {K : Type*} [DecidableEq K]
variable {Q : Finset (Sym2 K)} {c : K → Bool}

omit [DecidableEq K] in
private theorem abs_bound (w : Finset K) (c : K → Bool) :
    |signedSum w c| ≤ (w.card:ℝ) := by
  calc
    _ ≤ ∑ v ∈ w, |if c v then (1:ℝ) else -1| :=
      abs_sum_le_sum_abs _ _
    _ = ∑ _v ∈ w, (1:ℝ) := by
      apply sum_congr rfl
      intro v _
      cases c v <;> norm_num
    _ = _ := by simp

/-- Each matched edge internal to a group cancels two signs. Subtracting
the parity term leaves exactly the allowed excess from unmatched vertices. -/
theorem excess_bound (w : Finset K)
    (hd : (Q : Set (Sym2 K)).PairwiseDisjoint Sym2.toFinset)
    (hc : ∀ u v, s(u,v) ∈ Q → c u ≠ c v) :
    excess w c ≤ (w.card:ℝ) - ((w.card % 2 : ℕ):ℝ) - 2*(Q ∩ pairs w).card := by
  let R := Q ∩ pairs w
  let U := R.biUnion Sym2.toFinset
  have disj : (R : Set (Sym2 K)).PairwiseDisjoint Sym2.toFinset :=
    fun _ he _ hf ne => hd (mem_inter.mp he).1 (mem_inter.mp hf).1 ne
  have edge (e : Sym2 K) (he : e ∈ R) :
      e.toFinset ⊆ w ∧ e.toFinset.card = 2 ∧ signedSum e.toFinset c = 0 := by
    induction e using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨hQ,hw⟩ := mem_inter.mp he
      obtain ⟨hu,hv,ne⟩ := mem_pairs.mp hw
      have diff := hc u v hQ
      rw [Sym2.toFinset_mk_eq]
      refine ⟨insert_subset hu (singleton_subset_iff.mpr hv),by simp [ne],?_⟩
      unfold signedSum
      rw [sum_insert (by simp [ne]),sum_singleton]
      cases h : c u <;> cases k : c v <;> simp [h,k] at diff ⊢
  have sub : U ⊆ w := by
    intro v hv
    obtain ⟨e,he,hve⟩ := mem_biUnion.mp hv
    exact (edge e he).1 hve
  have cardU : U.card = 2*R.card := by
    unfold U
    rw [card_biUnion disj,sum_congr rfl (fun e he => (edge e he).2.1),
      sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm]
  have cancel : signedSum U c = 0 := by
    unfold signedSum U
    rw [sum_biUnion disj]
    exact sum_eq_zero (fun e he => (edge e he).2.2)
  have erase : signedSum (w \ U) c + signedSum U c = signedSum w c :=
    sum_sdiff sub
  rw [cancel,add_zero] at erase
  have sz : ((w \ U).card : ℝ) + 2*R.card = w.card := by
    have h := card_sdiff_add_card_eq_card sub
    rw [cardU] at h
    exact_mod_cast h
  have le := abs_bound (w \ U) c
  rw [erase] at le
  change excess w c ≤ (w.card:ℝ) - ((w.card % 2 : ℕ):ℝ) - 2*R.card
  unfold excess
  linarith only [sz,le]

/-- The deterministic counting hypothesis involves no colouring. -/
theorem group_excess (W : Finset (Finset K))
    (hd : (Q : Set (Sym2 K)).PairwiseDisjoint Sym2.toFinset)
    (hc : ∀ u v, s(u,v) ∈ Q → c u ≠ c v)
    {p : ℕ} (hp : Q.card ≤ p)
    (bound : (∑ w ∈ W, (w.card/2 - (Q ∩ pairs w).card)) ≤ 3*(p-Q.card)) :
    (∑ w ∈ W, excess w c) ≤ 6*((p:ℝ)-Q.card) := by
  have each (w : Finset K) :
      excess w c ≤ 2*((w.card/2 - (Q ∩ pairs w).card : ℕ):ℝ) := by
    have nat : w.card ≤ w.card % 2 + 2*(Q ∩ pairs w).card +
        2*(w.card/2 - (Q ∩ pairs w).card) := by omega
    have real : (w.card:ℝ) ≤ ((w.card % 2 : ℕ):ℝ) + 2*(Q ∩ pairs w).card +
        2*((w.card/2 - (Q ∩ pairs w).card : ℕ):ℝ) := by exact_mod_cast nat
    exact (excess_bound w hd hc).trans (by linarith only [real])
  refine (sum_le_sum (s:=W) (fun w _ => each w)).trans ?_
  rw [← mul_sum,← Nat.cast_sum]
  have le : ((∑ w ∈ W, (w.card/2 - (Q ∩ pairs w).card):ℕ):ℝ) ≤
      3*((p-Q.card : ℕ):ℝ) := by exact_mod_cast bound
  rw [Nat.cast_sub hp] at le
  linarith only [le]

end
end TuzaSplit.FairSigns

#print axioms TuzaSplit.FairSigns.excess_bound
#print axioms TuzaSplit.FairSigns.group_excess
