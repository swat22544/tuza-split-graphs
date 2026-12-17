/-
SPDX-License-Identifier: Apache-2.0
From deterministic matching groups to the split-graph power bound.
-/
import Exposure
import LockPower
namespace TuzaSplit.Power
open Finset SplitResidual Metrics Blocks MergePairs Movable Density
open scoped Sym2
noncomputable section
variable {K I : Type*} [DecidableEq K] [Fintype K] [DecidableEq I] [Fintype I]
variable {N : I → Finset K} {M : I → Finset (Sym2 K)}

theorem request_gap (hM : HostPacking N M)
    (hm : ∀ X, HostPacking N X → total X ≤ total M) :
    ((available N M).card:ℝ) ≤ gap N := by
  obtain ⟨c,hc⟩ := HalfCut.half_cut (cliqueEdges \ bases M) sdiff_subset
  obtain ⟨C,hC,sz⟩ := improved_cover hM hm c
  have eq := card_sdiff_add_card_eq_card (bases_subset hM)
  rw [ResidualGraph.card_cliqueEdges,card_bases hM,host_eq hM hm] at eq
  rw [host_eq hM hm] at sz
  have b := cover_bound hC
  have t : 2*(available N M).card + 2*tau N ≤ (Fintype.card K).choose 2 + 3*hostNumber N := by omega
  have tt : 2*((available N M).card:ℝ)+2*tau N ≤ ((Fintype.card K).choose 2:ℝ)+3*hostNumber N :=
    by exact_mod_cast t
  unfold gap
  linarith

theorem first_and_local (hg : Grouping K) (hM : HostPacking N M)
    (hm : ∀ X, HostPacking N X → total X ≤ total M)
    (ht : ∀ X, HostPacking N X → total X = total M →
      (available N X).card ≤ (available N M).card) :
    ∃ l d : I → ℝ, (∀ i, 0 ≤ l i) ∧ (∀ i, 0 ≤ d i) ∧ (∑ i, l i) ≤ 2*gap N ∧ (∑ i, d i) ≤ 3*gap N ∧
    ∀ i, ∃ T : Finset K, (T.card:ℝ) ≤ (M i).card + (l i+441*(d i)^2) ∧
      ∀ u ∈ N i, ∀ v ∈ N i, u ≠ v → s(u,v) ∉ available N M → u ∈ T ∨ v ∈ T := by
  classical
  obtain ⟨L,_,bound,peak⟩ := Protected.protect hM hm ht
  have sub (i : I) : Protected.graph N M L i ⊆ pairs (N i \ L i) := by
    intro e
    induction e using Sym2.inductionOn with
    | _ u v =>
      intro he
      obtain ⟨h,hu⟩ := mem_filter.mp he
      have base : s(u,v) ∈ (cliqueEdges : Finset (Sym2 K)) :=
        (mem_union.mp h).elim (fun b => (mem_sdiff.mp b).1) (fun b => (mem_filter.mp (hM.1 i b)).1)
      exact mem_pairs.mpr ⟨hu (by simp [Sym2.toFinset_mk_eq]),hu (by simp [Sym2.toFinset_mk_eq]),
        Sym2.mk_isDiag_iff.not.mp (mem_filter.mp base).2⟩
  choose d V T nd cost hitsV costT hitsT using fun i =>
    local_bound_from_groups hg (N i \ L i) _ (M i) (available N M) (sub i)
      ⟨(peak i).1,(peak i).2.1⟩ (fun Q h => (peak i).2.2 Q h.1 h.2)
  have ll : (∑ i, ((L i).card:ℝ)) ≤ 2*gap N := by
    have temp : (∑ i, ((L i).card:ℝ)) ≤ 2*((available N M).card:ℝ) := by exact_mod_cast bound
    linarith [request_gap hM hm]
  refine ⟨fun i => (L i).card,d,(fun i => Nat.cast_nonneg _),nd,ll,?_,?_⟩
  · let S (i : I) (c : K → Bool) := V i c ∪ L i
    have hh (i : I) (c : K → Bool) : hits N (bases M) i c (S i c) := by
      intro u hu v hv ne hf hc
      by_cases a : u ∈ L i
      · exact .inl (mem_union_right _ a)
      by_cases b : v ∈ L i
      · exact .inr (mem_union_right _ b)
      have he : s(u,v) ∈ Protected.graph N M L i := by
        apply mem_filter.mpr
        refine ⟨mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr
          ⟨mem_univ _,Sym2.mk_isDiag_iff.not.mpr ne⟩,hf⟩),?_⟩
        intro x hx
        simp only [Sym2.toFinset_mk_eq,mem_insert,mem_singleton] at hx
        rcases hx with rfl|rfl
        · exact mem_sdiff.mpr ⟨hu,a⟩
        · exact mem_sdiff.mpr ⟨hv,b⟩
      exact (hitsV i c u v he hc).imp (mem_union_left _) (mem_union_left _)
    have charge (i) : avg (fun c => ((S i c).card:ℝ)) + d i ≤ ((M i).card:ℝ) + (L i).card := by
      have h : avg (fun c => ((S i c).card:ℝ)) ≤
          avg (fun c => ((V i c).card:ℝ)) + (L i).card := by
        have a := sum_le_sum (s:=univ) fun c _ =>
          (show ((S i c).card:ℝ) ≤ (V i c).card + ((L i).card:ℝ) by exact_mod_cast card_union_le _ _)
        rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ] at a
        unfold avg
        have nn : (0:ℝ) < Fintype.card (K → Bool) := by positivity
        field_simp
        linarith only [a]
      linarith only [h,cost i]
    have upper := sum_le_sum (s:=univ) fun i _ => charge i
    rw [sum_add_distrib,sum_add_distrib] at upper
    have c := avg_cover N (bases M) (fun c => c) S hh
    have mon := plain_avg (cliqueEdges \ bases M) sdiff_subset
    have eq := card_sdiff_add_card_eq_card (bases_subset hM)
    rw [ResidualGraph.card_cliqueEdges] at eq
    have eq' : ((cliqueEdges \ bases M).card:ℝ) + (bases M).card =
        ((Fintype.card K).choose 2:ℝ) := by exact_mod_cast eq
    have total' : (∑ i, ((M i).card:ℝ)) = hostNumber N := by exact_mod_cast host_eq hM hm
    have he : ((bases M).card:ℝ) = hostNumber N := by rw [card_bases hM,host_eq hM hm]
    unfold gap at ll ⊢
    linarith only [ll,upper,c,mon,eq',he,total']
  · intro i
    refine ⟨T i ∪ L i,?_,?_⟩
    · have j : ((T i ∪ L i).card:ℝ) ≤ (T i).card + ((L i).card:ℝ) := by exact_mod_cast card_union_le _ _
      linarith only [j,costT i]
    intro u hu v hv ne hd
    by_contra! a
    simp only [mem_union,not_or] at a
    exact hd (hitsT i (mem_pairs.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hu,a.1.2⟩,a.1.1⟩,
      mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hv,a.2.2⟩,a.2.1⟩,ne⟩))

end
end TuzaSplit.Power
