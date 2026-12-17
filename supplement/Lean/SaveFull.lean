/-
SPDX-License-Identifier: Apache-2.0
Full-unit savings at selected saturated owners.
-/
module
public import Blocks

@[expose] public section
namespace TuzaSplit.SaveFull
open Finset SplitResidual Blocks
open scoped Sym2
noncomputable section

variable {K I B : Type*} [DecidableEq K] [Fintype K] [DecidableEq I] [Fintype I]
  [DecidableEq B] [Fintype B]

/-- The two endpoints of a selected edge are in the anchor block.
For its owner at most twice the reduced budget many neighbours remain
outside that block, so the ordinary block cover applies directly. -/
theorem saved_cover {N : I → Finset K} {M} (hM : HostPacking N M)
    (hm : ∀ X, HostPacking N X → total X ≤ total M)
    (block : K → B) (start : K → Bool) (P S : Finset (Sym2 K))
    (hp : P ⊆ cliqueEdges) (hs : S ⊆ cliqueEdges)
    (hS : ∀ u v, s(u,v) ∈ S → block u = block v ∧ start u ≠ start v)
    (hP : ∀ u v, s(u,v) ∈ (cliqueEdges : Finset (Sym2 K)) →
       block u = block v → start u = start v → s(u,v) ∈ P)
    (lock : ∀ u v, s(u,v) ∈ Movable.available N M → block u = block v ∧
       ∀ x, block x = block u → start x = false)
    (D₀ : Finset (Sym2 K)) (sub : D₀ ⊆ Movable.available N M)
    (small : ∀ i, (M i ∩ D₀).Nonempty →
      (N i).card ≤ 2*(M i).card ∧ (M i ∩ D₀).card ≤ 1) :
    ∃ C, Covers N C ∧ 2*C.card+S.card+2*D₀.card ≤
      (cliqueEdges : Finset (Sym2 K)).card + P.card + 2*total M := by
  classical
  let Y (i : I) := M i \ D₀
  have hb (i : I) : Budget (N i) block start (Y i).card := by
    have split : (Y i).card + (M i ∩ D₀).card = (M i).card :=
      card_sdiff_add_card_inter _ _
    by_cases h : (M i ∩ D₀).Nonempty
    · obtain ⟨sz,one⟩ := small i h
      obtain ⟨e,he⟩ := h
      induction e using Sym2.inductionOn with
      | _ u v =>
        obtain ⟨mem,sel⟩ := mem_inter.mp he
        obtain ⟨base,inside⟩ := mem_filter.mp (hM.1 i mem)
        obtain ⟨same,ha⟩ := lock u v (sub sel)
        refine Or.inr ⟨block u,fun x _ => ha x,?_⟩
        have ec := Sym2.card_toFinset_of_not_isDiag _ (mem_filter.mp base).2
        have eq := card_sdiff_add_card_eq_card inside
        apply le_trans _ (show (N i \ s(u,v).toFinset).card ≤ 2*(Y i).card by omega)
        apply card_le_card
        intro w hw
        obtain ⟨inN,other⟩ := mem_filter.mp hw
        refine mem_sdiff.mpr ⟨inN,?_⟩
        intro hv
        simp only [Sym2.toFinset_mk_eq,mem_insert,mem_singleton] at hv
        rcases hv with rfl|rfl
        · exact other rfl
        · exact other same.symm
    · rw [not_nonempty_iff_eq_empty.mp h,card_empty,add_zero] at split
      rw [split]
      exact budget_of_locked hM hm block start lock i
  have subset : D₀ ⊆ bases M := sub.trans (filter_subset _ _)
  have count : total Y + D₀.card = total M := by
    have hY : HostPacking N Y :=
      ⟨fun i => sdiff_subset.trans (hM.1 i),
        fun i _ ha _ hb ne => hM.2.1 i (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).1 ne,
        fun _ hi _ hj ne => Disjoint.mono sdiff_subset sdiff_subset (hM.2.2 hi hj ne)⟩
    have eq : bases Y = bases M \ D₀ := by
      ext e
      simp only [Y,bases,mem_biUnion,mem_univ,true_and,mem_sdiff,exists_and_right]
    rw [← card_bases hM,← card_bases hY,eq]
    exact card_sdiff_add_card_eq_card subset
  obtain ⟨C,hC,cost⟩ := Blocks.cover N Y block start P S hp hs hS hP hb
  exact ⟨C,hC,by omega⟩

end
end TuzaSplit.SaveFull
