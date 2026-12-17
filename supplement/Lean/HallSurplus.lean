/-
SPDX-License-Identifier: Apache-2.0

Finite systems of representatives with strictly positive Hall surplus.
We isolate the maximal sets of surplus one and show that two right
vertices outside their neighbourhoods can be omitted at once.
-/
module
public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max

@[expose] public section
namespace TuzaSplit.HallSurplus
open Finset
noncomputable section

variable {A B : Type*} [DecidableEq B] (r : A → Finset B)

/-- Every nonempty set has at least one spare neighbour. -/
def positive : Prop :=
  ∀ Z : Finset A, Z.Nonempty → Z.card + 1 ≤ (Z.biUnion r).card

/-- A nonempty set with just one spare neighbour. -/
def tight (Z : Finset A) : Prop :=
  Z.Nonempty ∧ (Z.biUnion r).card = Z.card + 1

variable [Fintype A]

/-- The inclusion-maximal sets of surplus one. -/
def blocks : Finset (Finset A) := by
  classical
  exact (univ : Finset A).powerset.filter fun Z =>
    tight r Z ∧ ∀ Y, tight r Y → Z ⊆ Y → Y ⊆ Z

theorem mem_blocks {Z : Finset A} :
    Z ∈ blocks r ↔ tight r Z ∧ ∀ Y, tight r Y → Z ⊆ Y → Y ⊆ Z := by
  classical
  simp [blocks]

theorem exists_block {Z : Finset A} (hz : tight r Z) :
    ∃ Y ∈ blocks r, Z ⊆ Y := by
  classical
  let S := (univ : Finset A).powerset.filter fun Y => tight r Y ∧ Z ⊆ Y
  have ms (Y : Finset A) : Y ∈ S ↔ tight r Y ∧ Z ⊆ Y := by
    simp [S]
  obtain ⟨Y,hY,hmax⟩ := exists_max_image S Finset.card
    ⟨Z,(ms Z).mpr ⟨hz,Subset.rfl⟩⟩
  obtain ⟨hy,zy⟩ := (ms Y).mp hY
  refine ⟨Y,(mem_blocks r).mpr ⟨hy,?_⟩,zy⟩
  intro X hx yx
  have le := hmax X ((ms X).mpr ⟨hx,zy.trans yx⟩)
  exact (eq_of_subset_of_card_le yx le).symm.subset

section
variable [DecidableEq A]

/-- Distinct maximal sets and their neighbourhoods are pairwise disjoint. -/
theorem separated (h : positive r) {Z Y : Finset A}
    (hZ : Z ∈ blocks r) (hY : Y ∈ blocks r) (hne : Z ≠ Y) :
    Disjoint Z Y ∧ Disjoint (Z.biUnion r) (Y.biUnion r) := by
  obtain ⟨⟨nz,cz⟩,mz⟩ := (mem_blocks r).mp hZ
  obtain ⟨⟨ny,cy⟩,my⟩ := (mem_blocks r).mp hY
  have implies : (Z ∩ Y).card + 1 ≤ ((Z.biUnion r) ∩ (Y.biUnion r)).card → False := by
    intro le
    have n : (Z ∪ Y).Nonempty := nz.mono subset_union_left
    have lo := h (Z ∪ Y) n
    have uc := card_union_add_card_inter Z Y
    have nc := card_union_add_card_inter (Z.biUnion r) (Y.biUnion r)
    rw [union_biUnion] at lo
    have t : tight r (Z ∪ Y) := ⟨n,by rw [union_biUnion]; omega⟩
    apply hne
    exact Subset.antisymm
      (subset_union_left.trans (my _ t subset_union_right))
      (subset_union_right.trans (mz _ t subset_union_left))
  have disj : Disjoint Z Y := by
    rw [disjoint_left]
    intro a za ya
    have l := h (Z ∩ Y) ⟨a,mem_inter.mpr ⟨za,ya⟩⟩
    apply implies
    refine l.trans (card_le_card ?_)
    intro b hb
    obtain ⟨x,hx,xb⟩ := mem_biUnion.mp hb
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨x,(mem_inter.mp hx).1,xb⟩,
      mem_biUnion.mpr ⟨x,(mem_inter.mp hx).2,xb⟩⟩
  refine ⟨disj,disjoint_left.mpr ?_⟩
  intro b zb yb
  apply implies
  rw [disjoint_iff_inter_eq_empty.mp disj,card_empty]
  exact card_pos.mpr ⟨b,mem_inter.mpr ⟨zb,yb⟩⟩

end

/-- A simultaneous system of distinct representatives avoiding at most
two right vertices outside the neighbourhoods of all maximal tight sets. -/
theorem avoid (h : positive r) (D : Finset B) (hD : D.card ≤ 2)
    (hfree : ∀ Z ∈ blocks r, Disjoint D (Z.biUnion r)) :
    ∃ f : A → B, Function.Injective f ∧ ∀ a, f a ∈ r a ∧ f a ∉ D := by
  let s := fun a => r a \ D
  have hall : ∀ Z : Finset A, Z.card ≤ (Z.biUnion s).card := by
    intro Z
    rcases Z.eq_empty_or_nonempty with rfl | nz
    · simp
    have le := h Z nz
    by_cases e : (Z.biUnion r).card = Z.card + 1
    · obtain ⟨Y,hY,zy⟩ := exists_block r (Z := Z) ⟨nz,e⟩
      refine (Nat.le_trans (by omega : Z.card ≤ (Z.biUnion r).card) (card_le_card ?_))
      intro b hb
      obtain ⟨a,ha,ba⟩ := mem_biUnion.mp hb
      have nb : b ∉ D := fun bd =>
        disjoint_left.mp (hfree Y hY) bd (mem_biUnion.mpr ⟨a,zy ha,ba⟩)
      exact mem_biUnion.mpr ⟨a,ha,mem_sdiff.mpr ⟨ba,nb⟩⟩
    · have sub : Z.biUnion r ⊆ (Z.biUnion s) ∪ D := by
        intro b hb
        obtain ⟨a,ha,ba⟩ := mem_biUnion.mp hb
        by_cases bd : b ∈ D
        · exact mem_union.mpr (Or.inr bd)
        · exact mem_union.mpr (Or.inl (mem_biUnion.mpr ⟨a,ha,mem_sdiff.mpr ⟨ba,bd⟩⟩))
      have l := (card_le_card sub).trans (card_union_le _ _)
      omega
  obtain ⟨f,inj,m⟩ := (all_card_le_biUnion_card_iff_exists_injective s).mp hall
  exact ⟨f,inj,fun a => mem_sdiff.mp (m a)⟩

theorem avoid_pair (h : positive r) (x y : B)
    (hx : ∀ Z ∈ blocks r, x ∉ Z.biUnion r)
    (hy : ∀ Z ∈ blocks r, y ∉ Z.biUnion r) :
    ∃ f : A → B, Function.Injective f ∧ ∀ a, f a ∈ r a ∧ f a ≠ x ∧ f a ≠ y := by
  have hD : ({x,y} : Finset B).card ≤ 2 := by
    simpa using card_insert_le x ({y} : Finset B)
  have hf (Z : Finset A) (hz : Z ∈ blocks r) :
      Disjoint ({x,y} : Finset B) (Z.biUnion r) := by
    rw [disjoint_left]
    intro b hb
    simp only [mem_insert,mem_singleton] at hb
    rcases hb with rfl | rfl
    · exact hx Z hz
    · exact hy Z hz
  simpa using avoid r h {x,y} hD hf

end
end TuzaSplit.HallSurplus

