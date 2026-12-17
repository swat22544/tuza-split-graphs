/-
SPDX-License-Identifier: Apache-2.0
Simultaneous transfers from one host. Cover assembly is adapted from
TuzaSplit.SplitResidual.cover_lift by Juan Pablo Traverso Gianini.
-/
module
-- Short-paper edition. Drop unrelated threshold imports.
public import ResidualGraph
@[expose] public section
namespace TuzaSplit.Movable
open Finset SplitResidual
open scoped Sym2
noncomputable section
variable {K I : Type*} [DecidableEq K] [Fintype K] [DecidableEq I] [Fintype I]

def freeAt (N : I → Finset K) (M : I → Finset (Sym2 K)) (j : I) (e : Sym2 K) : Prop :=
  e ∈ link N cliqueEdges j ∧ ∀ a ∈ M j, Disjoint e.toFinset a.toFinset

def available (N : I → Finset K) (M : I → Finset (Sym2 K)) : Finset (Sym2 K) := by
  classical
  exact (bases M).filter (fun e => ∃ j, freeAt N M j e)

variable {N : I → Finset K} {M : I → Finset (Sym2 K)}

omit [DecidableEq I] [Fintype I] in
theorem no_self {i : I} {e : Sym2 K} (he : e ∈ M i) (hf : freeAt N M i e) : False := by
  have h := hf.2 e he
  induction e using Sym2.inductionOn with
  | _ v w =>
    have hv : v ∈ s(v,w).toFinset := by simp [Sym2.toFinset_mk_eq]
    exact disjoint_left.mp h hv hv

/-- Relocate all movable bases of i. No assertion about simultaneous transfers
from different source hosts is needed. -/
theorem move (hM : HostPacking N M) (i : I) :
    ∃ X, HostPacking N X ∧ bases X = bases M ∧ X i = M i \ available N M := by
  classical
  let R := M i ∩ available N M
  have recv (e : Sym2 K) : ∃ j : I, e ∈ R → freeAt N M j e := by
    by_cases h : e ∈ R
    · obtain ⟨j,hj⟩ := (mem_filter.mp (mem_inter.mp h).2).2
      exact ⟨j,fun _ => hj⟩
    exact ⟨i,fun p => (h p).elim⟩
  choose f hf using recv
  let X := fun j => (M j \ R) ∪ R.filter (fun e => f e = j)
  have parts {j : I} {e : Sym2 K} (h : e ∈ X j) :
      (e ∈ M j ∧ e ∉ R) ∨ (e ∈ R ∧ f e = j) := by
    simpa only [X,mem_union,mem_sdiff,mem_filter] using h
  have src {e : Sym2 K} (h : e ∈ R) : e ∈ M i := (mem_inter.mp h).1
  refine ⟨X,⟨?_,?_,?_⟩,?_,?_⟩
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
      · exact mem_sdiff.mpr ⟨h.1,fun a => h.2 (mem_inter.mpr ⟨h.1,a⟩)⟩
      · exact (no_self (src h) (eq ▸ hf e h)).elim
    · intro he
      obtain ⟨a,b⟩ := mem_sdiff.mp he
      exact mem_union_left _ (mem_sdiff.mpr ⟨a,fun h => b (mem_inter.mp h).2⟩)

theorem discount (hM : HostPacking N M)
    (hmax : ∀ X, HostPacking N X → total X ≤ total M) (cut : K → Bool) (i : I) :
    ∃ S : Finset K, S.card ≤ (M i \ available N M).card ∧
      ∀ e ∈ link N (cliqueEdges \ bases M) i, e ∉ internal (cliqueEdges \ bases M) cut →
        ∃ v ∈ e.toFinset, v ∈ S := by
  obtain ⟨X,hX,he,hi⟩ := move hM i
  have ht : total M = total X := by rw [← card_bases hM,← card_bases hX,he]
  have H := spoke_cover hX (fun Y hy => (hmax Y hy).trans_eq ht) cut i
  rwa [hi,he] at H

theorem improved_cover {N : I → Finset K} {M} (hM : HostPacking N M)
    (hmax : ∀ X, HostPacking N X → total X ≤ total M) (cut : K → Bool) :
    ∃ C, Covers N C ∧
      C.card + (available N M).card ≤ 2 * total M + (internal (cliqueEdges \ bases M) cut).card := by
  classical
  choose S hS hc using fun i => discount hM hmax cut i
  let D := internal (cliqueEdges \ bases M) cut
  let B : Finset (Edge K I) := (bases M ∪ D).map baseEmbed
  let spokes (i : I) : Finset (Edge K I) :=
    (S i).image fun v => Sum.inr (i,v)
  let W := univ.biUnion spokes
  have hbase {e : Sym2 K} (he : e ∈ bases M ∨ e ∈ D) :
      (Sum.inl e : Edge K I) ∈ B ∪ W :=
    mem_union_left _ (mem_map.mpr ⟨e, mem_union.mpr he,rfl⟩)
  refine ⟨B ∪ W, ?_, ?_⟩
  · intro T hT
    rcases hT with ⟨U,⟨hU,a,b,c,_,_,_,rfl⟩,rfl⟩ | ⟨i,e,he,rfl⟩
    · have hbuy (u v : K) (huv : s(u,v) ∈ SplitResidual.pure a b c) (hs : cut u = cut v) :
          ∃ e ∈ (SplitResidual.pure a b c).map (baseEmbed : Sym2 K ↪ Edge K I), e ∈ B ∪ W := by
        refine ⟨Sum.inl s(u,v),mem_map.mpr ⟨_,huv,rfl⟩,hbase ?_⟩
        by_cases h : s(u,v) ∈ bases M
        · exact Or.inl h
        · exact Or.inr (mem_internal_pair.mpr ⟨mem_sdiff.mpr ⟨hU huv,h⟩,hs⟩)
      cases ha : cut a <;> cases hb : cut b <;> cases hcc : cut c <;>
        first
        | exact hbuy a b (by simp [SplitResidual.pure]) (ha.trans hb.symm)
        | exact hbuy a c (by simp [SplitResidual.pure]) (ha.trans hcc.symm)
        | exact hbuy b c (by simp [SplitResidual.pure]) (hb.trans hcc.symm)
    · by_cases h : e ∈ bases M ∨ e ∈ D
      · exact ⟨Sum.inl e,by simp [hostTriangle],hbase h⟩
      · have hh := mem_filter.mp he
        obtain ⟨v,hv,hvs⟩ := hc i e
          (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hh.1,fun h' => h (Or.inl h')⟩,hh.2⟩)
          (fun h' => h (Or.inr h'))
        refine ⟨Sum.inr (i,v),mem_insert_of_mem (mem_image_of_mem _ hv),mem_union_right _ ?_⟩
        exact mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ hvs⟩
  · have h1 : B.card ≤ total M + D.card := by
      dsimp [B]
      rw [card_map,←card_bases hM]
      exact card_union_le _ _
    let Y := fun i => M i \ available N M
    have Ysub (i : I) : Y i ⊆ M i := sdiff_subset
    have hY : HostPacking N Y := by
      refine ⟨fun i => (Ysub i).trans (hM.1 i),?_,?_⟩
      · intro i e he a ha ne
        exact hM.2.1 i (Ysub i he) (Ysub i ha) ne
      · intro i hi j hj ne
        exact Disjoint.mono (Ysub i) (Ysub j) (hM.2.2 hi hj ne)
    have eq : bases Y = bases M \ available N M := by
      ext e
      simp only [Y,bases,mem_biUnion,mem_univ,true_and,mem_sdiff,exists_and_right]
    have hsum : total Y + (available N M).card = total M := by
      rw [← card_bases hM,← card_bases hY,eq]
      exact card_sdiff_add_card_eq_card (filter_subset _ _)
    have h2 : W.card ≤ total Y :=
      card_biUnion_le.trans (sum_le_sum fun i _ => card_image_le.trans (hS i))
    have h3 := card_union_le B W
    change (B ∪ W).card + (available N M).card ≤ 2 * total M + D.card
    omega


theorem split_of_discount (hM : HostPacking N M)
    (hmax : ∀ X, HostPacking N X → total X ≤ total M)
    {Q : Finset (Finset (Sym2 K))} (hq : PurePacking (cliqueEdges \ bases M) Q)
    (cut : K → Bool)
    (hb : (internal (cliqueEdges \ bases M) cut).card ≤ 2*Q.card + (available N M).card) :
    ∃ P C, Packing N P ∧ Covers N C ∧ C.card ≤ 2*P.card := by
  obtain ⟨P,hP,hp⟩ := pack_lift hM Q hq.1 hq.2
  obtain ⟨C,hC,hc⟩ := improved_cover hM hmax cut
  exact ⟨P,C,hP,hC,by omega⟩


/-- Every pair that can be added freely is already used somewhere. -/
theorem available_of_free (hM : HostPacking N M)
    (hm : ∀ X, HostPacking N X → total X ≤ total M)
    {e : Sym2 K} {i : I} (he : freeAt N M i e) : e ∈ available N M := by
  classical
  suffices h : e ∈ bases M from mem_filter.mpr ⟨h,i,he⟩
  by_contra hx
  let X := Function.update M i (insert e (M i))
  have hi : X i = insert e (M i) := Function.update_self _ _ _
  have ho (j : I) (hj : j ≠ i) : X j = M j := Function.update_of_ne hj _ _
  have out (j : I) : e ∉ M j := fun hj => hx (mem_biUnion.mpr ⟨j,mem_univ _,hj⟩)
  have H : HostPacking N X := by
    refine ⟨?_,?_,?_⟩
    · intro j
      by_cases h : j = i
      · subst j
        rw [hi]
        exact insert_subset he.1 (hM.1 i)
      rw [ho j h]
      exact hM.1 j
    · intro j
      by_cases h : j = i
      · subst j
        rw [hi]
        intro a ha b hb ne
        rcases mem_insert.mp ha with rfl|ha <;> rcases mem_insert.mp hb with eq|hb
        · exact (ne eq.symm).elim
        · exact he.2 b hb
        · subst b
          exact (he.2 a ha).symm
        · exact hM.2.1 i ha hb ne
      rw [ho j h]
      exact hM.2.1 j
    · intro j hj k hk ne
      change Disjoint (X j) (X k)
      by_cases h : j = i
      · subst j
        rw [hi,ho k ne.symm,disjoint_insert_left]
        exact ⟨out k,hM.2.2 hj hk ne⟩
      by_cases g : k = i
      · subst k
        rw [ho j h,hi,disjoint_insert_right]
        exact ⟨out j,hM.2.2 hj hk ne⟩
      rw [ho j h,ho k g]
      exact hM.2.2 hj hk ne
  have eq : bases X = insert e (bases M) := by
    ext a
    constructor
    · intro h
      obtain ⟨j,hj,ha⟩ := mem_biUnion.mp h
      by_cases g : j = i
      · subst j
        rw [hi] at ha
        rcases mem_insert.mp ha with h|h
        · exact mem_insert.mpr (.inl h)
        · exact mem_insert_of_mem (mem_biUnion.mpr ⟨i,hj,h⟩)
      rw [ho j g] at ha
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨j,hj,ha⟩)
    · intro h
      rcases mem_insert.mp h with rfl|h
      · exact mem_biUnion.mpr ⟨i,mem_univ _,hi ▸ mem_insert_self _ _⟩
      obtain ⟨j,hj,hj'⟩ := mem_biUnion.mp h
      refine mem_biUnion.mpr ⟨j,hj,?_⟩
      by_cases g : j = i
      · subst j
        rw [hi]
        exact mem_insert_of_mem hj'
      rwa [ho j g]
  have bad := hm X H
  rw [← card_bases H,← card_bases hM,eq,card_insert_of_notMem hx] at bad
  omega

#print axioms available_of_free
#print axioms move
#print axioms split_of_discount
end
end TuzaSplit.Movable
