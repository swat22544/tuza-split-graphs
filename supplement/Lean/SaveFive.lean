/-
SPDX-License-Identifier: Apache-2.0
A spoke discount for owners of movable bases. Uses the cut framework of
TuzaSplit.Blocks and the host packing model of Juan Pablo Traverso Gianini.
-/
module
public import Blocks

@[expose] public section
namespace TuzaSplit.SaveFive
open Finset SplitResidual Blocks
open scoped Sym2
noncomputable section

variable {K I B : Type*} [DecidableEq K] [Fintype K] [DecidableEq I] [Fintype I]
  [DecidableEq B] [Fintype B]

private def flipAt (j : B) : (B → Bool) ≃ (B → Bool) := by
  let flip (f : B → Bool) := Function.update f j (!f j)
  have inv : Function.Involutive flip := by
    intro f
    funext i
    by_cases e : i = j
    · subst i
      simp [flip]
    · simp [flip,Function.update_of_ne e]
  exact ⟨flip,flip,inv,inv⟩

omit [Fintype K] in
/-- Pair every colouring with the one obtained by flipping the anchor block.
The selected spokes of the two colourings are disjoint and avoid both
endpoints of the owned edge. -/
theorem anchor_avg {X : Finset K} {block : K → B} {start : K → Bool} {m : ℕ}
    (j : B) (ha : ∀ x, block x = j → start x = false)
    (E : Finset K) (es : E ⊆ X) (ec : E.card = 2) (eb : ∀ x ∈ E, block x = j)
    (small : X.card ≤ 2*m+1) :
    2*(∑ f : B → Bool, (votes X (paint block start f) (f j)).card) +
      Fintype.card (B → Bool) ≤ Fintype.card (B → Bool) * (2*m) := by
  classical
  let V (f : B → Bool) := votes X (paint block start f) (f j)
  let T := flipAt j
  have out (f) {x} (hx : x ∈ V f) : block x ≠ j := by
    intro e
    exact (mem_filter.mp hx).2 (by simp [paint,e,ha x e])
  have outside (f) : V f ⊆ X \ E := by
    intro x hx
    exact mem_sdiff.mpr ⟨(mem_filter.mp hx).1, fun he => out f hx (eb x he)⟩
  have pair (f) : (V f).card + (V (T f)).card + 1 ≤ 2*m := by
    have disj : Disjoint (V f) (V (T f)) := by
      refine disjoint_left.mpr ?_
      intro x hx hy
      have hj : T f j = !f j := Function.update_self _ _ _
      have eq : paint block start (T f) x = paint block start f x := by
        have hg : T f (block x) = f (block x) := Function.update_of_ne (out f hx) _ _
        simp only [paint,hg]
      have a : paint block start f x ≠ f j := (mem_filter.mp hx).2
      have b : paint block start (T f) x ≠ T f j := (mem_filter.mp hy).2
      rw [eq,hj] at b
      cases h : f j <;> cases k : paint block start f x <;> simp [h,k] at a b
    have hu := card_le_card (union_subset (outside f) (outside (T f)))
    rw [card_union_of_disjoint disj] at hu
    have hs := card_sdiff_add_card_eq_card es
    omega
  have h := sum_le_sum (s := univ) fun f _ => pair f
  rw [sum_add_distrib, sum_add_distrib,
      Equiv.sum_comp T (fun f => (V f).card), sum_const, sum_const,
      card_univ, nsmul_eq_mul, nsmul_eq_mul, mul_one] at h
  simpa only [two_mul,V,Nat.cast_id] using h

theorem owner_avg {N : I → Finset K} {M} (hM : HostPacking N M)
    (hm : ∀ X, HostPacking N X → total X ≤ total M)
    (block : K → B) (start : K → Bool)
    (lock : ∀ u v, s(u,v) ∈ Movable.available N M → block u = block v ∧
       ∀ x, block x = block u → start x = false)
    (small : ∀ i, (M i ∩ Movable.available N M).Nonempty →
      (N i).card ≤ 2*(M i).card+1 ∧ (M i ∩ Movable.available N M).card ≤ 1) (i : I) :
    ∃ a : (B → Bool) → Bool,
      2*(∑ f : B → Bool, (votes (N i) (paint block start f) (a f)).card) +
        Fintype.card (B → Bool) * (M i ∩ Movable.available N M).card ≤
        Fintype.card (B → Bool) * (2*(M i).card) := by
  classical
  by_cases h : (M i ∩ Movable.available N M).Nonempty
  · obtain ⟨sz,one⟩ := small i h
    have exactly : (M i ∩ Movable.available N M).card = 1 := by
      have pos := card_pos.mpr h
      omega
    rw [exactly,mul_one]
    obtain ⟨e,he⟩ := h
    induction e using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨mem,avail⟩ := mem_inter.mp he
      obtain ⟨base,sub⟩ := mem_filter.mp (hM.1 i mem)
      obtain ⟨same,ha⟩ := lock u v avail
      refine ⟨fun f => f (block u),anchor_avg (block u) ha s(u,v).toFinset sub
        (Sym2.card_toFinset_of_not_isDiag _ (mem_filter.mp base).2) ?_ sz⟩
      intro x hx
      simp only [Sym2.toFinset_mk_eq,mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl
      · rfl
      · exact same.symm
  · obtain ⟨a,avg⟩ := spoke_avg (budget_of_locked hM hm block start lock i)
    refine ⟨a,?_⟩
    rw [not_nonempty_iff_eq_empty.mp h,card_empty,mul_zero,add_zero,Nat.mul_left_comm _ 2]
    exact Nat.mul_le_mul_left 2 avg

/-- Summing the owner savings counts each available base exactly once. -/
theorem saved_cover {N : I → Finset K} {M} (hM : HostPacking N M)
    (hm : ∀ X, HostPacking N X → total X ≤ total M)
    (block : K → B) (start : K → Bool) (P S : Finset (Sym2 K))
    (hp : P ⊆ cliqueEdges) (hs : S ⊆ cliqueEdges)
    (hS : ∀ u v, s(u,v) ∈ S → block u = block v ∧ start u ≠ start v)
    (hP : ∀ u v, s(u,v) ∈ (cliqueEdges : Finset (Sym2 K)) →
       block u = block v → start u = start v → s(u,v) ∈ P)
    (lock : ∀ u v, s(u,v) ∈ Movable.available N M → block u = block v ∧
       ∀ x, block x = block u → start x = false)
    (small : ∀ i, (M i ∩ Movable.available N M).Nonempty →
      (N i).card ≤ 2*(M i).card+1 ∧ (M i ∩ Movable.available N M).card ≤ 1) :
    ∃ C, Covers N C ∧ 2*C.card+S.card+(Movable.available N M).card ≤
      (cliqueEdges : Finset (Sym2 K)).card + P.card + 2*total M := by
  classical
  have partition : (∑ i, (M i ∩ Movable.available N M).card) =
      (Movable.available N M).card := by
    have eq : univ.biUnion (fun i => M i ∩ Movable.available N M) =
        Movable.available N M := by
      ext e
      constructor
      · intro h
        obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
        exact (mem_inter.mp hi).2
      · intro h
        obtain ⟨i,hi,he⟩ := mem_biUnion.mp (mem_filter.mp h).1
        exact mem_biUnion.mpr ⟨i,hi,mem_inter.mpr ⟨he,h⟩⟩
    exact (card_biUnion (s := univ) (t := fun i => M i ∩ Movable.available N M)
      (fun i _ j _ ne => Disjoint.mono inter_subset_left inter_subset_left
        (hM.2.2 (by trivial) (by trivial) ne))).symm.trans (congrArg Finset.card eq)
  choose a ha using owner_avg hM hm block start lock small
  choose C hc hw using fun f => assembly N (paint block start f) (fun i => a i f)
  have h1 := base_avg block start P S hp hs hS hP
  have h2 := sum_le_sum (s := univ) fun i _ => ha i
  rw [sum_add_distrib,← mul_sum,← mul_sum,partition,← mul_sum,← mul_sum,
      sum_comm] at h2
  have h3 := sum_le_sum (s := univ) fun f _ => hw f
  rw [sum_add_distrib] at h3
  obtain ⟨f,_,hf⟩ := exists_min_image univ (fun f => (C f).card)
    ⟨fun _ => false,mem_univ _⟩
  have h4 := sum_le_sum hf
  rw [sum_const,nsmul_eq_mul,card_univ,Nat.cast_id] at h4
  refine ⟨C f,hc f,Nat.le_of_mul_le_mul_left ?_ (Fintype.card_pos (α := B → Bool))⟩
  unfold total
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm,Nat.mul_comm _ S.card,Nat.mul_add,
      Nat.mul_comm _ ((cliqueEdges : Finset (Sym2 K)).card + P.card)]
  omega

end
end TuzaSplit.SaveFive
