/-
SPDX-License-Identifier: Apache-2.0
Edges of the request graph outside its triangles have rigid owners
when the request count is maximized among maximum host packings.
-/
module
public import OwnerFive
public import BadFive

@[expose] public section
namespace TuzaSplit.TreeOwner
open Finset SplitResidual Movable MergePairs OwnerFive Redundant
open scoped Sym2
noncomputable section

variable {K I : Type*} [DecidableEq K] [Fintype K] [DecidableEq I] [Fintype I]
variable {N : I → Finset K} {M : I → Finset (Sym2 K)}

/-- A two-stage choice, first by packing size and then by request count. -/
theorem maximal (N : I → Finset K) :
    ∃ M, HostPacking N M ∧ (∀ X, HostPacking N X → total X ≤ total M) ∧
      (∀ X, HostPacking N X → total X = total M →
        (available N X).card ≤ (available N M).card) := by
  classical
  obtain ⟨P,hP,top⟩ := maximum_exists N
  let S := univ.filter (fun X => HostPacking N X ∧ total X = total P)
  have hp : P ∈ S := mem_filter.mpr ⟨mem_univ _,hP,rfl⟩
  obtain ⟨M,inS,best⟩ := exists_max_image S (fun X => (available N X).card) ⟨P,hp⟩
  obtain ⟨hM,eq⟩ := (mem_filter.mp inS).2
  refine ⟨M,hM,fun X hX => (top X hX).trans_eq eq.symm,?_⟩
  exact fun X hX hx => best X (mem_filter.mpr ⟨mem_univ _,hX,hx.trans eq⟩)

omit [Fintype K] in
private theorem thin {D : Finset (Sym2 K)} {W : Finset K} {e : Sym2 K}
    (sub : pairs W ⊆ D) (edge : e ∈ pairs W) (good : e ∉ bad D) :
    W.card ≤ 2 := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    obtain ⟨ha,hb,ab⟩ := mem_pairs.mp edge
    have small : W ⊆ {a,b} := by
      intro c hc
      by_contra h
      rw [mem_insert, mem_singleton,not_or] at h
      have inc : ({a,b,c} : Finset K) ⊆ W :=
        insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))
      apply good
      apply mem_bad.mpr
      refine ⟨sub edge, {a,b,c}, by simp [ab,Ne.symm h.1,Ne.symm h.2],
        mem_pairs.mpr ⟨by simp,by simp,ab⟩,?_⟩
      intro z
      induction z using Sym2.inductionOn with
      | _ v w =>
        intro hzw
        obtain ⟨hv,hw,ne⟩ := mem_pairs.mp hzw
        exact sub (mem_pairs.mpr ⟨inc hv,inc hw,ne⟩)
    exact (card_le_card small).trans (by simp [ab])

omit [DecidableEq I] [Fintype I] in
private theorem on_unmatched {i : I} {e : Sym2 K} (he : freeAt N M i e) :
    e ∈ pairs (N i \ (M i).biUnion Sym2.toFinset) := by
  have untouched (v : K) (hv : v ∈ e.toFinset) :
      v ∈ N i \ (M i).biUnion Sym2.toFinset := by
    refine mem_sdiff.mpr ⟨(mem_filter.mp he.1).2 hv,?_⟩
    intro hu
    obtain ⟨f,hf,hv'⟩ := mem_biUnion.mp hu
    exact disjoint_left.mp (he.2 f hf) hv hv'
  induction e using Sym2.inductionOn with
  | _ a b =>
    exact mem_pairs.mpr ⟨untouched a (by simp [Sym2.toFinset_mk_eq]),
      untouched b (by simp [Sym2.toFinset_mk_eq]),
      Sym2.mk_isDiag_iff.not.mp (mem_filter.mp (mem_filter.mp he.1).1).2⟩

/-- Selective variant of Movable.move, recording who may receive a new base. -/
private theorem transfer (hM : HostPacking N M) (i : I) (R : Finset (Sym2 K))
    (src : R ⊆ M i) (av : R ⊆ available N M) :
    ∃ X, HostPacking N X ∧ bases X = bases M ∧ X i = M i \ R ∧
      ∀ j, ∀ e ∈ X j, e ∈ M j ∨ (e ∈ R ∧ freeAt N M j e) := by
  classical
  have recv (e : Sym2 K) : ∃ j : I, e ∈ R → freeAt N M j e := by
    by_cases h : e ∈ R
    · obtain ⟨j,hj⟩ := (mem_filter.mp (av h)).2
      exact ⟨j,fun _ => hj⟩
    exact ⟨i,fun p => (h p).elim⟩
  choose f hf using recv
  let X := fun j => (M j \ R) ∪ R.filter (fun e => f e = j)
  have parts {j : I} {e : Sym2 K} (h : e ∈ X j) :
      (e ∈ M j ∧ e ∉ R) ∨ (e ∈ R ∧ f e = j) := by
    simpa only [X,mem_union,mem_sdiff,mem_filter] using h
  refine ⟨X,⟨?_,?_,?_⟩,?_,?_,?_⟩
  · intro j e he
    rcases parts he with h | ⟨h,rfl⟩
    · exact hM.1 j h.1
    · exact (hf e h).1
  · intro j e he a ha hne
    rcases parts he with h|⟨h,rfl⟩ <;> rcases parts ha with g|⟨g,eg⟩
    · exact hM.2.1 j h.1 g.1 hne
    · exact ((eg ▸ hf a g : freeAt N M j a).2 e h.1).symm
    · exact (hf e h).2 a g.1
    · exact hM.2.1 i (src h) (src g) hne
  · intro j _ l _ hne
    apply disjoint_left.mpr
    intro e he hl
    rcases parts he with h|h <;> rcases parts hl with g|g
    · exact disjoint_left.mp (hM.2.2 (by trivial) (by trivial) hne) h.1 g.1
    · exact h.2 g.1
    · exact g.2 h.1
    · exact hne (h.2.symm.trans g.2)
  · ext e
    constructor
    · intro he
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp he
      rcases parts hj with h|h
      · exact mem_biUnion.mpr ⟨j,mem_univ _,h.1⟩
      · exact mem_biUnion.mpr ⟨i,mem_univ _,src h.1⟩
    · intro he
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp he
      by_cases hr : e ∈ R
      · exact mem_biUnion.mpr ⟨f e,mem_univ _,mem_union_right _ (mem_filter.mpr ⟨hr,rfl⟩)⟩
      · exact mem_biUnion.mpr ⟨j,mem_univ _,mem_union_left _ (mem_sdiff.mpr ⟨hj,hr⟩)⟩
  · ext e
    constructor
    · intro he
      rcases parts he with h|⟨h,eq⟩
      · exact mem_sdiff.mpr h
      · exact (no_self (src h) (eq ▸ hf e h)).elim
    · intro he
      exact mem_union_left _ he
  · intro j e he
    rcases parts he with h|⟨h,rfl⟩
    · exact Or.inl h.1
    · exact Or.inr ⟨h,hf e h⟩

/-- Move all eligible nontriangle bases at one source. A recipient could
    request only its new edge. That edge is now requested by the source,
    so the whole old request set survives. -/
theorem owner (hM : HostPacking N M)
    (hm : ∀ X, HostPacking N X → total X ≤ total M)
    (ht : ∀ X, HostPacking N X → total X = total M →
      (available N X).card ≤ (available N M).card)
    (i : I) (hi : (M i ∩ (available N M \ bad (available N M))).Nonempty) :
    (N i).card = 2*(M i).card ∧
      (M i ∩ (available N M \ bad (available N M))).card ≤ 1 := by
  classical
  let D := available N M
  let R := M i ∩ (D \ bad D)
  have src : R ⊆ M i := inter_subset_left
  have av : R ⊆ D := fun _ h => (mem_sdiff.mp (mem_inter.mp h).2).1
  have good : ∀ e ∈ R, e ∉ bad D := fun _ h => (mem_sdiff.mp (mem_inter.mp h).2).2
  obtain ⟨X,hX,base,xi,newEdge⟩ := transfer hM i R src av
  have size : total X = total M := by rw [← card_bases hX,base,card_bases hM]
  have hm' : ∀ Y, HostPacking N Y → total Y ≤ total X := by rwa [size]
  have moved (e) (he : e ∈ R) : freeAt N X i e := by
    refine ⟨hM.1 i (src he),?_⟩
    intro f hf
    rw [xi] at hf
    obtain ⟨own,stays⟩ := mem_sdiff.mp hf
    exact hM.2.1 i (src he) own (fun eq => stays (eq ▸ he))
  have all : D ⊆ available N X := by
    intro e he
    by_cases inR : e ∈ R
    · exact available_of_free hX hm' (moved e inR)
    obtain ⟨j,hj⟩ := (mem_filter.mp he).2
    apply available_of_free hX hm' (i := j)
    refine ⟨hj.1,?_⟩
    intro f hf
    rcases newEdge j f hf with old|⟨inF,req⟩
    · exact hj.2 f old
    · let W := N j \ (M j).biUnion Sym2.toFinset
      have small : W.card ≤ 2 := thin (free_pairs hM hm j) (on_unmatched req) (good f inF)
      have only : (pairs W).card ≤ 1 := by
        have p := Nat.mul_le_mul small (show W.card-1 ≤ 1 by omega)
        have q := pairs_count W
        omega
      have eq : f = e := card_le_one.mp only f (on_unmatched req) e (on_unmatched hj)
      exact (inR (eq ▸ inF)).elim
  have keep : D = available N X := eq_of_subset_of_card_le all (ht X hX size)
  obtain ⟨e,he⟩ := hi
  have sub : pairs (N i \ (X i).biUnion Sym2.toFinset) ⊆ D := by
    rw [keep]
    exact free_pairs hX hm' i
  have bound := thin sub (on_unmatched (moved e he)) (good e he)
  have eq := card_sdiff_add_card_eq_card (endpoints hX i).2
  rw [(endpoints hX i).1,congrArg Finset.card xi] at eq
  have xsize := card_sdiff_add_card_eq_card src
  have cap := card_le_card (endpoints hM i).2
  rw [(endpoints hM i).1] at cap
  have pos : 0 < R.card := card_pos.mpr ⟨e,he⟩
  change (N i).card = 2*(M i).card ∧ R.card ≤ 1
  omega

theorem owner_bad (hM : HostPacking N M)
    (hm : ∀ X, HostPacking N X → total X ≤ total M)
    (ht : ∀ X, HostPacking N X → total X = total M →
      (available N X).card ≤ (available N M).card)
    (i : I) (hi : (M i ∩ (available N M \ bad (available N M))).Nonempty) :
    (N i).card ≤ 2*(M i).card ∧
      (M i ∩ (available N M \ bad (available N M))).card ≤ 1 := by
  obtain ⟨h,k⟩ := owner hM hm ht i hi
  exact ⟨h.le,k⟩

end
end TuzaSplit.TreeOwner

#print axioms TuzaSplit.TreeOwner.maximal
#print axioms TuzaSplit.TreeOwner.owner_bad
