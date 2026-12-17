/-
SPDX-License-Identifier: Apache-2.0

A cyclic edge colouring and the block-flip lemma yield a quantitative cut.
-/
module

public import HalfCut
import Mathlib.Algebra.Group.Fin.Basic

@[expose] public section

namespace TuzaSplit.HalfCut

open Finset TuzaSplit.SplitResidual
open scoped Sym2

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Label the vertices modulo n. Edges whose endpoints sum to the same
residue form a matching. Force a largest such class across the cut, then
average the orientations of the blocks independently. -/
theorem balanced_cut (E : Finset (Sym2 V)) (hE : E ⊆ cliqueEdges)
    (hn : 2 ≤ Fintype.card V) :
    ∃ c : V → Bool, 2 * Fintype.card V * (internal E c).card ≤
      (Fintype.card V - 1) * E.card := by
  classical
  let n := Fintype.card V
  change 2 ≤ n at hn
  let : NeZero n := ⟨by omega⟩
  let idx : V ≃ Fin n := Fintype.equivFin V
  let tag : Sym2 V → Fin n :=
    Sym2.lift ⟨fun a b => idx a + idx b, fun a b => add_comm _ _⟩
  let group (z : Fin n) := E.filter (fun e => tag e = z)
  obtain ⟨z, _, hz⟩ := exists_max_image (univ : Finset (Fin n))
    (fun z => (group z).card) ⟨0, mem_univ _⟩
  have large : E.card ≤ n * (group z).card := by
    calc
      E.card = ∑ t : Fin n, (group t).card :=
        card_eq_sum_card_fiberwise (f := tag) (fun _ _ => mem_univ _)
      _ ≤ ∑ _ : Fin n, (group z).card := sum_le_sum hz
      _ = _ := by simp
  let block (a : V) := s(idx a, z - idx a)
  let colour (a : V) : Bool := decide (idx a < z - idx a)
  have distinct (a b : V) (he : s(a,b) ∈ E) : idx a ≠ idx b :=
    idx.injective.ne (Sym2.mk_isDiag_iff.not.mp (mem_filter.mp (hE he)).2)
  have forced (a b : V) (he : s(a,b) ∈ group z) :
      block a = block b ∧ colour a ≠ colour b := by
    obtain ⟨he, ht⟩ := mem_filter.mp he
    change idx a + idx b = z at ht
    have ha : z - idx a = idx b := by rw [← ht, add_sub_cancel_left]
    have hb : z - idx b = idx a := by rw [← ht, add_sub_cancel_right]
    constructor
    · simp only [block, ha, hb]
      exact Sym2.eq_swap
    · rcases lt_or_gt_of_ne (distinct a b he) with h | h
      · simp [colour, ha, hb, h, not_lt_of_ge h.le]
      · simp [colour, ha, hb, h, not_lt_of_ge h.le]
  have cross (a b : V) (he : s(a,b) ∈ E) (hf : s(a,b) ∉ group z) :
      block a ≠ block b := by
    intro h
    rcases Sym2.eq_iff.mp h with h' | h'
    · exact distinct a b he h'.1
    · apply hf
      refine mem_filter.mpr ⟨he, ?_⟩
      change idx a + idx b = z
      exact eq_sub_iff_add_eq.mp h'.1
  obtain ⟨c, hc⟩ := half_cut_with_blocks E (group z) (filter_subset _ E)
    block colour forced cross
  have h := Nat.mul_le_mul_left n hc
  rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm n 2] at h
  have expand : (n - 1) * E.card + E.card = n * E.card := by
    rw [← Nat.succ_mul, show (n - 1).succ = n by omega]
  refine ⟨c, ?_⟩
  change 2 * n * (internal E c).card ≤ (n - 1) * E.card
  omega

#print axioms balanced_cut

end TuzaSplit.HalfCut
