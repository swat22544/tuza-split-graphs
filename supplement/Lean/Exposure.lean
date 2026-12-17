/-
SPDX-License-Identifier: Apache-2.0
Deterministic local statement isolated from the probabilistic argument.
The bipartite extraction adapts Traverso Gianini, SplitResidual.spoke_cover.
-/
import PowerAverage
import Protected
import GroupSums
import PowerBridge

namespace TuzaSplit.Power
open Finset SplitResidual Metrics Blocks MergePairs Movable FairSigns Density
open scoped Sym2
noncomputable section
variable {K I : Type*} [DecidableEq K] [Fintype K] [DecidableEq I] [Fintype I]

def matching (J Q : Finset (Sym2 K)) :=
  Q ⊆ J ∧ (Q : Set (Sym2 K)).PairwiseDisjoint Sym2.toFinset

/-- This universal, deterministic assertion is a hypothesis. It has a
written Gallai–Edmonds proof in the manuscript. -/
def Grouping (K : Type*) [DecidableEq K] : Prop :=
  ∀ (U : Finset K) (J M : Finset (Sym2 K)), J ⊆ pairs U →
    matching J M → (∀ Q, matching J Q → Q.card ≤ M.card) →
    ∃ (A : Finset K) (W : Finset (Finset K)), A.card ≤ M.card ∧
      (∀ w ∈ W, 2 ≤ w.card) ∧
      (∀ e ∈ pairs (U \ (A ∪ W.biUnion id)),
        ∃ Q, matching J Q ∧ Q.card = M.card ∧ e ∈ pairs (U \ Q.biUnion Sym2.toFinset)) ∧
      (∀ (c : K → Bool) Q, matching J Q →
        (∀ u v, s(u,v) ∈ Q → c u ≠ c v) →
        (∑ w ∈ W, excess w c) ≤ 6*((M.card:ℝ)-Q.card))

theorem cross_pair (J : Finset (Sym2 K)) (cut : K → Bool) :
    ∃ (R : Finset (Sym2 K)) (V : Finset K),
      matching J R ∧ (∀ u v, s(u,v) ∈ R → cut u ≠ cut v) ∧
      V.card ≤ R.card ∧ (∀ u v, s(u,v) ∈ J → cut u ≠ cut v → u ∈ V ∨ v ∈ V) := by
  classical
  let H := (univ : Finset (K × K)).filter fun p =>
    cut p.1 = false ∧ cut p.2 = true ∧ s(p.1,p.2) ∈ J
  obtain ⟨Q,A,B,hQ,hfst,hsnd,_,_,hcover,hsize⟩ := ThreeCellShell.konig_bipartite H
  let base (p : K × K) := s(p.1,p.2)
  have hadj {p} (hp : p ∈ Q) :
      cut p.1 = false ∧ cut p.2 = true ∧ base p ∈ J :=
    (mem_filter.mp (hQ hp)).2
  have hinj : Set.InjOn base (Q : Set (K × K)) := by
    intro p hp q hq h
    rcases Sym2.mk_eq_mk_iff.mp h with h' | h'
    · exact h'
    · have hx := congrArg (cut ∘ Prod.fst) h'
      change cut p.1 = cut q.2 at hx
      rw [(hadj hp).1, (hadj hq).2.1] at hx
      contradiction
  have hmatch : (Q.image base : Set (Sym2 K)).PairwiseDisjoint Sym2.toFinset := by
    intro e he f hf hne
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hf
    have hp' := hadj hp
    have hq' := hadj hq
    apply disjoint_left.mpr
    intro v hv hv'
    simp only [base, Sym2.toFinset_mk_eq, mem_insert, mem_singleton] at hv hv'
    rcases hv with hv | hv <;> rcases hv' with hv' | hv'
    · exact hne (congrArg base (hfst hp hq (hv.symm.trans hv')))
    · have hx := congrArg cut (hv.symm.trans hv')
      rw [hp'.1, hq'.2.1] at hx
      contradiction
    · have hx := congrArg cut (hv.symm.trans hv')
      rw [hp'.2.1, hq'.1] at hx
      contradiction
    · exact hne (congrArg base (hsnd hp hq (hv.symm.trans hv')))
  refine ⟨Q.image base,A ∪ B,⟨?_,hmatch⟩,?_,?_,?_⟩
  · intro e he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    exact (hadj hp).2.2
  · intro u v h
    obtain ⟨⟨a,b⟩,hp,e⟩ := mem_image.mp h
    have hc : cut a ≠ cut b := by rw [(hadj hp).1,(hadj hp).2.1]; decide
    have e' : (a,b) = (u,v) ∨ (a,b) = (v,u) := Sym2.mk_eq_mk_iff.mp e
    rcases e' with e|e
    · cases e; exact hc
    · change (a,b) = (v,u) at e
      cases e; exact hc.symm
  · rw [card_image_of_injOn hinj]
    exact (card_union_le _ _).trans hsize
  intro u v hu ne
  cases ha : cut u <;> cases hb : cut v
  · exact (ne (ha.trans hb.symm)).elim
  · have hin : (u,v) ∈ H := mem_filter.mpr ⟨mem_univ _,ha,hb,hu⟩
    exact (hcover _ hin).imp (mem_union_left _) (mem_union_right _)
  · have hin : (v,u) ∈ H := mem_filter.mpr ⟨mem_univ _,hb,ha,by rwa [Sym2.eq_swap]⟩
    exact (hcover _ hin).symm.imp (mem_union_right _) (mem_union_left _)
  · exact (ne (ha.trans hb.symm)).elim

theorem local_bound_from_groups (hg : Grouping K) (U : Finset K) (J M D : Finset (Sym2 K))
    (sub : J ⊆ pairs U) (ok : matching J M)
    (peak : ∀ Q, matching J Q → Q.card ≤ M.card ∧
      (Q.card = M.card → pairs (U \ Q.biUnion Sym2.toFinset) ⊆ D)) :
    ∃ (d : ℝ) (V : (K → Bool) → Finset K) (T : Finset K),
      0 ≤ d ∧ avg (fun c => ((V c).card:ℝ)) + d ≤ M.card ∧
      (∀ c u v, s(u,v) ∈ J → c u ≠ c v → u ∈ V c ∨ v ∈ V c) ∧
      (T.card:ℝ) ≤ M.card + 441*d^2 ∧ pairs (U \ T) ⊆ D := by
  classical
  obtain ⟨A,W,sz,hW,exp,ine⟩ := hg U J M sub ok (fun Q h => (peak Q h).1)
  choose R V mr cr cv hv using cross_pair J
  let z (c : K → Bool) := (M.card:ℝ) - (R c).card
  have nn (c) : 0 ≤ z c := sub_nonneg.mpr (Nat.cast_le.mpr (peak _ (mr c)).1)
  have gw := group_bound W z hW (fun c => ine c _ (mr c) (cr c))
  refine ⟨avg z,V,A ∪ W.biUnion id,?_,?_,hv,?_,?_⟩
  · exact div_nonneg (sum_nonneg (fun c _ => nn c)) (Nat.cast_nonneg _)
  · have h := sum_le_sum (s:=univ) fun c _ =>
      (show ((V c).card:ℝ) + z c ≤ M.card from by
        unfold z
        linarith [show ((V c).card:ℝ) ≤ (R c).card by exact_mod_cast cv c])
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ] at h
    unfold avg
    rw [← add_div,div_le_iff₀ (by positivity),mul_comm]
    exact h
  · have nat : (A ∪ W.biUnion id).card ≤ M.card + ∑ w ∈ W, w.card :=
      (card_union_le _ _).trans (Nat.add_le_add sz (card_biUnion_le (t:=id)))
    exact le_trans (show ((A ∪ W.biUnion id).card:ℝ) ≤ M.card + ∑ w ∈ W, (w.card:ℝ)
      by exact_mod_cast nat) (add_le_add le_rfl gw)
  · intro e he
    obtain ⟨Q,mq,eq,member⟩ := exp e he
    exact (peak Q mq).2 eq member

end
end TuzaSplit.Power
