/-
SPDX-License-Identifier: Apache-2.0

Close each connected component of the prescribed edges to a clique.
Adding one edge loses at most one block label. Summing the sizes minus
one over the nonempty classes therefore costs at most the edge count.
-/
module
public import Blocks
public import Mathlib.Data.Sym.Card

@[expose] public section
namespace TuzaSplit.MergePairs
open Finset SplitResidual
open scoped Sym2

variable {K : Type*} [DecidableEq K] [Fintype K]

/-- Each new edge identifies two old labels. This includes the cases
of a redundant edge and an empty vertex set. -/
theorem collapse (D : Finset (Sym2 K)) :
    ∃ block : K → K, (∀ u v, s(u,v) ∈ D → block u = block v) ∧
      (univ : Finset K).card ≤ (univ.image block).card+D.card := by
  induction D using Finset.induction_on with
  | empty => exact ⟨id,by simp,by simp⟩
  | @insert e D fresh ih =>
    obtain ⟨f,locked,size⟩ := ih
    induction e using Sym2.inductionOn with
    | _ x y =>
      let g (a : K) := if a = f x then f y else a
      have merge : g (f x) = g (f y) := by simp [g]
      refine ⟨g ∘ f,?_,?_⟩
      · intro u v huv
        rcases mem_insert.mp huv with eq|old
        · rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
          · exact merge
          · exact merge.symm
        · exact congrArg g (locked u v old)
      · have sub : univ.image f ⊆ insert (f x) (univ.image (g ∘ f)) := by
          intro a ha
          obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
          by_cases same : f u = f x
          · exact mem_insert.mpr (.inl same)
          · exact mem_insert_of_mem (mem_image.mpr ⟨u,hu,by simp [g,same]⟩)
        have le := (card_le_card sub).trans (card_insert_le _ _)
        rw [card_insert_of_notMem fresh]
        omega

/-- Ordered pairs of different elements in a class project two-to-one
onto its unordered edges. -/
def pairs (X : Finset K) : Finset (Sym2 K) :=
  X.offDiag.image Sym2.mk.uncurry

omit [Fintype K] in
theorem pairs_count (X : Finset K) : 2*(pairs X).card = X.card*(X.card-1) := by
  rw [pairs,Sym2.two_mul_card_image_offDiag,offDiag_card,Nat.mul_sub,Nat.mul_one]

omit [Fintype K] in
theorem mem_pairs {X : Finset K} {u v : K} :
    s(u,v) ∈ pairs X ↔ u ∈ X ∧ v ∈ X ∧ u ≠ v := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hab,eq⟩ := mem_image.mp h
    change s(a,b) = s(u,v) at eq
    obtain ⟨ha,hb,ne⟩ := mem_offDiag.mp hab
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨ha,hb,ne⟩
    · exact ⟨hb,ha,Ne.symm ne⟩
  · intro h
    exact mem_image.mpr ⟨(u,v),mem_offDiag.mpr h,rfl⟩

def fibre (f : K → K) (a : K) := univ.filter (fun x => f x = a)

def within (f : K → K) : Finset (Sym2 K) :=
  (univ.image f).biUnion (fun a => pairs (fibre f a))

theorem mem_within {f : K → K} {u v : K} :
    s(u,v) ∈ within f ↔ u ≠ v ∧ f u = f v := by
  constructor
  · intro h
    obtain ⟨a,_,e⟩ := mem_biUnion.mp h
    obtain ⟨hu,hv,ne⟩ := mem_pairs.mp e
    exact ⟨ne,(mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm⟩
  · rintro ⟨ne,h⟩
    exact mem_biUnion.mpr ⟨f u,mem_image_of_mem _ (mem_univ _),mem_pairs.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,rfl⟩,mem_filter.mpr ⟨mem_univ _,h.symm⟩,ne⟩⟩

/-- The number of lost labels is exactly the sum of the ranks of
the nonempty classes. -/
theorem sum_ranks (f : K → K) :
    (∑ a ∈ univ.image f, ((fibre f a).card-1)) + (univ.image f).card =
      (univ : Finset K).card := by
  calc
    _ = ∑ a ∈ univ.image f, ((fibre f a).card-1+1) := by simp [sum_add_distrib]
    _ = ∑ a ∈ univ.image f, (fibre f a).card := by
      apply sum_congr rfl
      intro a ha
      obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
      have pos : 0 < (fibre f (f u)).card :=
        card_pos.mpr ⟨u,mem_filter.mpr ⟨hu,rfl⟩⟩
      omega
    _ = _ := (card_eq_sum_card_image f univ).symm

theorem within_bound {f : K → K} {m : ℕ}
    (h : (univ : Finset K).card ≤ (univ.image f).card+m) :
    2*(within f).card ≤ m*(m+1) := by
  let R := univ.image f
  let rank (a : K) := (fibre f a).card-1
  have total : (∑ a ∈ R, rank a) ≤ m := by
    have hs := sum_ranks f
    dsimp only [R,rank]
    omega
  have one (a : K) (ha : a ∈ R) : 2*(pairs (fibre f a)).card ≤ rank a * (m+1) := by
    have smaller : rank a ≤ m := (single_le_sum (f:=rank) (fun _ _ => Nat.zero_le _) ha).trans total
    have bound : (fibre f a).card ≤ m+1 := by unfold rank at smaller; omega
    rw [pairs_count,Nat.mul_comm]
    exact Nat.mul_le_mul_left (rank a) bound
  calc
    _ ≤ 2*∑ a ∈ R, (pairs (fibre f a)).card := Nat.mul_le_mul_left 2 card_biUnion_le
    _ = ∑ a ∈ R, 2*(pairs (fibre f a)).card := mul_sum _ _ _
    _ ≤ ∑ a ∈ R, rank a * (m+1) := sum_le_sum one
    _ = (∑ a ∈ R, rank a) * (m+1) := (sum_mul _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ total

/-- All locked edges are internal to a block. The charged set is
exactly the set of same-block unordered pairs of distinct vertices. -/
theorem merge_pairs (D : Finset (Sym2 K)) (hD : D ⊆ cliqueEdges) :
    ∃ (block : K → K) (P : Finset (Sym2 K)), P ⊆ cliqueEdges ∧
      (∀ u v, s(u,v) ∈ D → block u = block v) ∧
      (∀ u v, s(u,v) ∈ (cliqueEdges : Finset (Sym2 K)) →
        block u = block v → s(u,v) ∈ P) ∧
      2*P.card ≤ D.card*(D.card+1) := by
  obtain ⟨f,lock,size⟩ := collapse D
  have closed : D ⊆ within f := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ u v =>
      exact mem_within.mpr ⟨Sym2.mk_isDiag_iff.not.mp (mem_filter.mp (hD he)).2,lock u v he⟩
  refine ⟨f,within f,?_,fun _ _ he => (mem_within.mp (closed he)).2,?_,within_bound size⟩
  · intro e he
    induction e using Sym2.inductionOn with
    | _ u v =>
      exact mem_filter.mpr ⟨mem_univ _,Sym2.mk_isDiag_iff.not.mpr (mem_within.mp he).1⟩
  · intro u v he same
    exact mem_within.mpr ⟨Sym2.mk_isDiag_iff.not.mp (mem_filter.mp he).2,same⟩

#print axioms merge_pairs

end TuzaSplit.MergePairs
