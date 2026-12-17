/-
SPDX-License-Identifier: Apache-2.0
Preserve a witness for every request before changing one local matching.
The replacement argument extends SplitResidual.local_bound.
-/
module
public import TreeOwner

@[expose] public section
namespace TuzaSplit.Protected
open Finset SplitResidual Movable MergePairs
open scoped Sym2
noncomputable section

variable {K I : Type*} [DecidableEq K] [Fintype K] [DecidableEq I] [Fintype I]
variable {N : I → Finset K} {M : I → Finset (Sym2 K)} {L : I → Finset K}

/-- The residual graph at a host, with its own edges restored and the
protected vertices deleted. -/
def graph (N : I → Finset K) (M : I → Finset (Sym2 K)) (L : I → Finset K)
    (i : I) : Finset (Sym2 K) :=
  link (fun j => N j \ L j) ((cliqueEdges \ bases M) ∪ M i) i

omit [DecidableEq I] in
/-- Choose one requesting host for every requested edge, then protect
both endpoints there. No inhabitedness assumption on the host set is needed. -/
theorem assignment (N : I → Finset K) (M : I → Finset (Sym2 K)) :
    ∃ L : I → Finset K,
      (∀ i, L i ⊆ N i \ (M i).biUnion Sym2.toFinset) ∧
      (∑ i, (L i).card) ≤ 2*(available N M).card ∧
      ∀ e ∈ available N M, ∃ i, e.toFinset ⊆ L i := by
  classical
  let D := available N M
  have witness (e : ↥D) : ∃ i, freeAt N M i e.val :=
    (mem_filter.mp e.property).2
  choose f hf using witness
  let A (i : I) := D.filter (fun e => ∃ h : e ∈ D, f ⟨e,h⟩ = i)
  let L (i : I) := (A i).biUnion Sym2.toFinset
  have assigned {i : I} {e : Sym2 K} (he : e ∈ A i) : freeAt N M i e := by
    obtain ⟨h,rfl⟩ := (mem_filter.mp he).2
    exact hf ⟨e,h⟩
  have dist : (↑(univ : Finset I) : Set I).PairwiseDisjoint A := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro e hi hj
    obtain ⟨_,fi⟩ := (mem_filter.mp hi).2
    obtain ⟨_,fj⟩ := (mem_filter.mp hj).2
    exact ne (fi.symm.trans fj)
  have counts : (∑ i, (A i).card) ≤ D.card := by
    rw [← card_biUnion dist]
    apply card_le_card
    intro e he
    obtain ⟨_,_,hi⟩ := mem_biUnion.mp he
    exact (mem_filter.mp hi).1
  refine ⟨L,?_,?_,?_⟩
  · intro i v hv
    obtain ⟨e,he,hve⟩ := mem_biUnion.mp hv
    have req := assigned he
    refine mem_sdiff.mpr ⟨(mem_filter.mp req.1).2 hve,?_⟩
    intro h
    obtain ⟨a,ha,hva⟩ := mem_biUnion.mp h
    exact disjoint_left.mp (req.2 a ha) hve hva
  · have bound (i : I) : (L i).card ≤ 2*(A i).card := by
      have cnt (e) (he : e ∈ A i) : e.toFinset.card = 2 :=
        Sym2.card_toFinset_of_not_isDiag e
          (mem_filter.mp (mem_filter.mp (assigned he).1).1).2
      calc
        (L i).card ≤ ∑ e ∈ A i, e.toFinset.card := card_biUnion_le
        _ = 2*(A i).card := by
          rw [sum_congr rfl cnt,sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm]
    refine (sum_le_sum fun i _ => bound i).trans ?_
    rw [← mul_sum]
    exact Nat.mul_le_mul_left _ counts
  · intro e he
    refine ⟨f ⟨e,he⟩,?_⟩
    intro v hv
    exact mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨he,he,rfl⟩,hv⟩

/-- Replacing a local matching can use both residual edges and edges
already held by this host, provided the new matching avoids the locks. -/
theorem replace_host (hM : HostPacking N M) {i : I} {Q : Finset (Sym2 K)}
    (hQ : Q ⊆ graph N M L i)
    (hd : (Q : Set (Sym2 K)).PairwiseDisjoint Sym2.toFinset) :
    HostPacking N (Function.update M i Q) ∧
      total (Function.update M i Q) + (M i).card = total M + Q.card := by
  classical
  let X := Function.update M i Q
  have hi : X i = Q := Function.update_self _ _ _
  have ho (j : I) (hj : j ≠ i) : X j = M j := Function.update_of_ne hj _ _
  have avoid (j : I) (hj : j ≠ i) : Disjoint Q (M j) := by
    apply disjoint_left.mpr
    intro e he hj'
    rcases mem_union.mp (mem_filter.mp (hQ he)).1 with hr | hold
    · exact (mem_sdiff.mp hr).2 (mem_biUnion.mpr ⟨j,mem_univ _,hj'⟩)
    · exact disjoint_left.mp (hM.2.2 (by trivial) (by trivial) hj) hj' hold
  change HostPacking N X ∧ total X + (M i).card = total M + Q.card
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro j
    by_cases hj : j = i
    · subst j
      rw [hi]
      intro e he
      obtain ⟨edge,vertices⟩ := mem_filter.mp (hQ he)
      refine mem_filter.mpr ⟨?_,vertices.trans sdiff_subset⟩
      rcases mem_union.mp edge with hr | hold
      · exact (mem_sdiff.mp hr).1
      · exact (mem_filter.mp (hM.1 i hold)).1
    rw [ho j hj]
    exact hM.1 j
  · intro j
    by_cases hj : j = i
    · subst j
      rw [hi]
      exact hd
    rw [ho j hj]
    exact hM.2.1 j
  · intro j hju k hku ne
    change Disjoint (X j) (X k)
    by_cases hj : j = i
    · subst j
      rw [hi,ho k ne.symm]
      exact avoid k ne.symm
    by_cases hk : k = i
    · subst k
      rw [ho j hj,hi]
      exact (avoid j hj).symm
    rw [ho j hj,ho k hk]
    exact hM.2.2 hju hku ne
  · have hs : ∑ j ∈ univ.erase i, (X j).card =
        ∑ j ∈ univ.erase i, (M j).card := by
      apply sum_congr rfl
      intro j hj
      rw [ho j (mem_erase.mp hj).1]
    unfold total
    rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ _ (mem_univ i),hi,hs]
    omega

omit [DecidableEq I] in
/-- No originally matched endpoint was protected. -/
theorem graph_contains (hM : HostPacking N M)
    (hL : ∀ j, L j ⊆ N j \ (M j).biUnion Sym2.toFinset) (i : I) :
    M i ⊆ graph N M L i := by
  intro e he
  refine mem_filter.mpr ⟨mem_union_right _ he,?_⟩
  intro v hv
  refine mem_sdiff.mpr ⟨(mem_filter.mp (hM.1 i he)).2 hv,?_⟩
  intro hvL
  exact (mem_sdiff.mp (hL i hvL)).2 (mem_biUnion.mpr ⟨e,he,hv⟩)

omit [DecidableEq I] in
/-- A maximum packing avoiding the protected sets still realizes all
the original requests, even if its union of bases has changed. -/
theorem preserve {X : I → Finset (Sym2 K)} (hX : HostPacking N X)
    (hx : ∀ Y, HostPacking N Y → total Y ≤ total X)
    (hL : ∀ j, L j ⊆ N j \ (X j).biUnion Sym2.toFinset)
    (witness : ∀ e ∈ available N M, ∃ j, e.toFinset ⊆ L j) :
    available N M ⊆ available N X := by
  classical
  intro e he
  obtain ⟨i,hi⟩ := witness e he
  obtain ⟨j,hj⟩ := (mem_filter.mp he).2
  apply available_of_free hX hx (i := i)
  refine ⟨mem_filter.mpr ⟨(mem_filter.mp hj.1).1,fun _ hv =>
    (mem_sdiff.mp (hL i (hi hv))).1⟩,?_⟩
  intro a ha
  apply disjoint_left.mpr
  intro v hv hva
  exact (mem_sdiff.mp (hL i (hi hv))).2 (mem_biUnion.mpr ⟨a,ha,hva⟩)

/-- Protection localizes the second extremum. Every maximum matching of
the reduced graph leaves only pairs from the original request set exposed. -/
theorem protect (hM : HostPacking N M)
    (hm : ∀ X, HostPacking N X → total X ≤ total M)
    (ht : ∀ X, HostPacking N X → total X = total M →
      (available N X).card ≤ (available N M).card) :
    ∃ L : I → Finset K,
      (∀ i, L i ⊆ N i \ (M i).biUnion Sym2.toFinset) ∧
      (∑ i, (L i).card) ≤ 2*(available N M).card ∧
      ∀ i, M i ⊆ graph N M L i ∧
        (M i : Set (Sym2 K)).PairwiseDisjoint Sym2.toFinset ∧
        ∀ Q : Finset (Sym2 K), Q ⊆ graph N M L i →
          (Q : Set (Sym2 K)).PairwiseDisjoint Sym2.toFinset →
          Q.card ≤ (M i).card ∧
            (Q.card = (M i).card →
              pairs ((N i \ L i) \ Q.biUnion Sym2.toFinset) ⊆ available N M) := by
  classical
  obtain ⟨L,hL,bound,witness⟩ := assignment N M
  refine ⟨L,hL,bound,fun i => ⟨graph_contains hM hL i,hM.2.1 i,?_⟩⟩
  intro Q hQ hd
  let X := Function.update M i Q
  obtain ⟨hX,size⟩ := replace_host hM hQ hd
  have top := hm X hX
  change total X + (M i).card = total M + Q.card at size
  refine ⟨by omega,?_⟩
  intro eq
  have same : total X = total M := by omega
  have hx : ∀ Y, HostPacking N Y → total Y ≤ total X := by rwa [same]
  have hi : X i = Q := Function.update_self _ _ _
  have locks (j : I) : L j ⊆ N j \ (X j).biUnion Sym2.toFinset := by
    by_cases hj : j = i
    · subst j
      rw [hi]
      intro v hv
      refine mem_sdiff.mpr ⟨(mem_sdiff.mp (hL i hv)).1,?_⟩
      intro h
      obtain ⟨e,he,hve⟩ := mem_biUnion.mp h
      exact (mem_sdiff.mp ((mem_filter.mp (hQ he)).2 hve)).2 hv
    rw [show X j = M j from Function.update_of_ne hj _ _]
    exact hL j
  have keep : available N M = available N X :=
    eq_of_subset_of_card_le (preserve hX hx locks witness) (ht X hX same)
  rw [keep]
  have allPairs := OwnerFive.free_pairs hX hx i
  change pairs (N i \ (X i).biUnion Sym2.toFinset) ⊆ available N X at allPairs
  rw [hi] at allPairs
  apply Subset.trans _ allPairs
  have sub : (N i \ L i) \ Q.biUnion Sym2.toFinset ⊆
      N i \ Q.biUnion Sym2.toFinset := by
    intro v hv
    obtain ⟨h,notMatched⟩ := mem_sdiff.mp hv
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,notMatched⟩
  intro e
  induction e using Sym2.inductionOn with
  | _ a b =>
    intro he
    obtain ⟨ha,hb,ne⟩ := mem_pairs.mp he
    exact mem_pairs.mpr ⟨sub ha,sub hb,ne⟩

end
end TuzaSplit.Protected

#print axioms TuzaSplit.Protected.protect
