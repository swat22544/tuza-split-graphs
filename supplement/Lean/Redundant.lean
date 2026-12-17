/-
SPDX-License-Identifier: Apache-2.0

One removable edge in a triangle, two in distinct triangles.
The remaining prescribed edges force the original set of locks.
-/
module
public import PairFive
public import BadFive

@[expose] public section
namespace TuzaSplit.Redundant
open Finset SplitResidual MergePairs
open scoped Sym2
noncomputable section
variable {K : Type*} [DecidableEq K]

/-- Removing one edge in a triangle leaves a length-two path.
Its endpoints therefore keep both their common block and the zero bit
required on the whole block. -/
private theorem restore {D : Finset (Sym2 K)} {e : Sym2 K} (he : e ∈ bad D)
    {block : K → K} {start : K → Bool}
    (locks : ∀ u v, s(u,v) ∈ D.erase e → block u = block v ∧
        ∀ x, block x = block u → start x = false) :
    ∀ u v, s(u,v) ∈ D → block u = block v ∧ ∀ x, block x = block u → start x = false := by
  intro u v huv
  by_cases eq : s(u,v) = e
  · subst e
    obtain ⟨_,W,hw,uv,allW⟩ := mem_bad.mp he
    obtain ⟨hu,hv,_⟩ := mem_pairs.mp uv
    have lt : ({u,v} : Finset K).card < W.card := by
      have le := card_insert_le u ({v} : Finset K)
      rw [card_singleton] at le
      omega
    obtain ⟨w,hwW,out⟩ := exists_mem_notMem_of_card_lt_card lt
    simp only [mem_insert,mem_singleton,not_or] at out
    have uw : s(u,w) ∈ D.erase s(u,v) := by
      refine mem_erase.mpr ⟨?_,allW (mem_pairs.mpr ⟨hu,hwW,Ne.symm out.1⟩)⟩
      intro q
      rcases Sym2.eq_iff.mp q with ⟨_,a⟩ | ⟨_,a⟩
      · exact out.2 a
      · exact out.1 a
    have vw : s(v,w) ∈ D.erase s(u,v) := by
      refine mem_erase.mpr ⟨?_,allW (mem_pairs.mpr ⟨hv,hwW,Ne.symm out.2⟩)⟩
      intro q
      rcases Sym2.eq_iff.mp q with ⟨_,a⟩ | ⟨_,a⟩
      · exact out.2 a
      · exact out.1 a
    have a := locks u w uw
    have b := locks v w vw
    exact ⟨a.1.trans b.1.symm,a.2⟩
  · exact locks u v (mem_erase.mpr ⟨eq,huv⟩)

private theorem triangle_size {W : Finset K} (hW : W.card = 3) :
    (pairs W).card = 3 := by
  have h := pairs_count W
  rw [hW] at h
  omega

/-- When four or more edges are in triangles, one triangle can
be preserved in full while removing an edge of another. -/
private theorem two_edges (D : Finset (Sym2 K)) (hb : 4 ≤ (bad D).card) :
    ∃ e ∈ bad D, (bad (D.erase e)).Nonempty := by
  obtain ⟨b,hbD⟩ := card_pos.mp (by omega : 0 < (bad D).card)
  obtain ⟨_,W,hw,_,pw⟩ := mem_bad.mp hbD
  obtain ⟨f,hfD,hfW⟩ := exists_mem_notMem_of_card_lt_card
    (by have := triangle_size hw; omega : (pairs W).card < (bad D).card)
  obtain ⟨_,Z,hz,hfZ,pz⟩ := mem_bad.mp hfD
  have ns : ¬pairs W ⊆ pairs Z := by
    intro sub
    have same := eq_of_subset_of_card_le sub (by rw [triangle_size hw,triangle_size hz])
    exact hfW (same.symm ▸ hfZ)
  obtain ⟨e,heW,heZ⟩ := not_subset.mp ns
  have sub : pairs Z ⊆ D.erase e := subset_erase.mpr ⟨pz,heZ⟩
  exact ⟨e,mem_bad.mpr ⟨pw heW,W,hw,heW,pw⟩,f,mem_bad.mpr ⟨sub hfZ,Z,hz,hfZ,sub⟩⟩

variable [Fintype K]

/-- One removable lock, improving the quadratic term to the square of the number of locks. -/
theorem pair_one (D : Finset (Sym2 K)) (hD : D ⊆ cliqueEdges)
    (hb : 1 ≤ (bad D).card) :
    ∃ (block : K → K) (start : K → Bool) (P S : Finset (Sym2 K)),
      P ⊆ cliqueEdges ∧ S ⊆ cliqueEdges ∧
      (∀ u v, s(u,v) ∈ S → block u = block v ∧ start u ≠ start v) ∧
      (∀ u v, s(u,v) ∈ (cliqueEdges : Finset (Sym2 K)) →
        block u = block v → start u = start v → s(u,v) ∈ P) ∧
      (∀ u v, s(u,v) ∈ D → block u = block v ∧ ∀ x, block x = block u → start x = false) ∧
      2*P.card + Fintype.card K ≤ D.card^2 + 1 + 2*S.card := by
  obtain ⟨e,he⟩ := card_pos.mp hb
  have heD := bad_subset D he
  obtain ⟨block,start,P,S,hp,hs,hS,hP,locks,bound⟩ :=
    PairFive.pair_five (D.erase e) ((erase_subset _ _).trans hD)
  rw [card_erase_add_one heD] at bound
  exact ⟨block,start,P,S,hp,hs,hS,hP,restore he locks,bound⟩

/-- Two removable locks when at least four edges belong to triangles. -/
theorem pair_two (D : Finset (Sym2 K)) (hD : D ⊆ cliqueEdges)
    (hb : 4 ≤ (bad D).card) :
    ∃ (block : K → K) (start : K → Bool) (P S : Finset (Sym2 K)),
      P ⊆ cliqueEdges ∧ S ⊆ cliqueEdges ∧
      (∀ u v, s(u,v) ∈ S → block u = block v ∧ start u ≠ start v) ∧
      (∀ u v, s(u,v) ∈ (cliqueEdges : Finset (Sym2 K)) →
        block u = block v → start u = start v → s(u,v) ∈ P) ∧
      (∀ u v, s(u,v) ∈ D → block u = block v ∧ ∀ x, block x = block u → start x = false) ∧
      2*P.card + Fintype.card K ≤ (D.card-1)^2 + 1 + 2*S.card := by
  obtain ⟨e,he,second⟩ := two_edges D hb
  have heD := bad_subset D he
  obtain ⟨block,start,P,S,hp,hs,hS,hP,locks,bound⟩ :=
    pair_one (D.erase e) ((erase_subset _ _).trans hD) (card_pos.mpr second)
  rw [card_erase_of_mem heD] at bound
  exact ⟨block,start,P,S,hp,hs,hS,hP,restore he locks,bound⟩

#print axioms pair_one
#print axioms pair_two
end
end TuzaSplit.Redundant
