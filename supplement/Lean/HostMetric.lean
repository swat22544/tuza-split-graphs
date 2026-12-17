/-
SPDX-License-Identifier: Apache-2.0
Identify the host matching optimum with the maximum number of
edge-disjoint triangles meeting the independent set.
-/
import Metrics

namespace TuzaSplit.Metrics
open Finset SplitResidual
noncomputable section
variable {K I : Type*} [DecidableEq K] [Fintype K] [DecidableEq I] [Fintype I]

/-- The objective in the matching-family model. -/
def hostNumber (N : I → Finset K) : ℕ := total (Classical.choose (maximum_exists N))

theorem hostNumber_spec (N : I → Finset K) :
    ∃ M, HostPacking N M ∧ (∀ X, HostPacking N X → total X ≤ total M) ∧
      total M = hostNumber N := by
  have h := Classical.choose_spec (maximum_exists N)
  exact ⟨_,h.1,h.2,rfl⟩

/-- Every member of this ordinary triangle packing contains a spoke. -/
def ExteriorPacking (N : I → Finset K) (P : Finset (Finset (Edge K I))) : Prop :=
  Packing N P ∧ ∀ T ∈ P, ∃ i v, Sum.inr (i,v) ∈ T

omit [Fintype K] [Fintype I] in
private theorem spoke_exists (i : I) (e : Sym2 K) :
    ∃ v, Sum.inr (i,v) ∈ hostTriangle i e := by
  induction e using Sym2.inductionOn with
  | _ u v => exact ⟨u, by simp [hostTriangle,Sym2.toFinset_mk_eq]⟩

omit [Fintype K] [Fintype I] in
private theorem identify {i j : I} {e f : Sym2 K} (h : hostTriangle i e = hostTriangle j f) :
    i = j ∧ e = f := by
  have he : (Sum.inl e : Edge K I) ∈ hostTriangle j f := by
    rw [← h]
    simp [hostTriangle]
  obtain ⟨v,hv⟩ := spoke_exists i e
  rw [h] at hv
  obtain ⟨x,_,eq⟩ := mem_image.mp ((mem_insert.mp hv).resolve_left (by simp))
  exact ⟨(congrArg Prod.fst (Sum.inr.inj eq)).symm,by simpa [hostTriangle] using he⟩

variable {N : I → Finset K} {P : Finset (Finset (Edge K I))}

/-- Conversion preserves the whole set of triangles and its size. -/
theorem exterior_iff :
    ExteriorPacking N P ↔ ∃ M, HostPacking N M ∧ hostPieces M = P ∧ total M = P.card := by
  classical
  constructor
  · rintro ⟨hp,spokes⟩
    let M (i : I) := (link N cliqueEdges i).filter (fun e => hostTriangle i e ∈ P)
    have packed {i : I} {e : Sym2 K} (he : e ∈ M i) : hostTriangle i e ∈ P :=
      (mem_filter.mp he).2
    have valid : HostPacking N M := by
      refine ⟨fun i => filter_subset _ _,?_,?_⟩
      · intro i e he f hf ne
        have dis := hp.2 (packed he) (packed hf) (fun eq => ne (identify eq).2)
        refine disjoint_left.mpr ?_
        intro v hv hw
        exact disjoint_left.mp dis
          (show Sum.inr (i,v) ∈ hostTriangle i e from mem_insert_of_mem (mem_image_of_mem _ hv))
          (mem_insert_of_mem (mem_image_of_mem _ hw))
      · intro i _ j _ ne
        refine disjoint_left.mpr ?_
        intro e he hf
        have dis := hp.2 (packed he) (packed hf) (fun eq => ne (identify eq).1)
        exact disjoint_left.mp dis
          (show Sum.inl e ∈ hostTriangle i e from mem_insert_self _ _) (mem_insert_self _ _)
    have eq : hostPieces M = P := by
      ext T
      constructor
      · intro ht
        obtain ⟨i,_,hi⟩ := mem_biUnion.mp ht
        obtain ⟨e,he,rfl⟩ := mem_image.mp hi
        exact packed he
      · intro ht
        obtain ⟨i,v,hv⟩ := spokes T ht
        rcases hp.1 T ht with ⟨U,_,rfl⟩ | ⟨j,e,he,rfl⟩
        · obtain ⟨a,_,ha⟩ := mem_map.mp hv
          simp [baseEmbed] at ha
        · exact mem_biUnion.mpr ⟨j,mem_univ _,mem_image.mpr ⟨e,mem_filter.mpr ⟨he,ht⟩,rfl⟩⟩
    exact ⟨M,valid,eq,(host_pack valid).2.symm.trans (congrArg Finset.card eq)⟩
  · rintro ⟨M,hM,rfl,_⟩
    refine ⟨(host_pack hM).1,?_⟩
    intro T ht
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp ht
    obtain ⟨e,_,rfl⟩ := mem_image.mp hi
    exact ⟨i,spoke_exists i e⟩

/-- Characterization by the extremum over actual edge-disjoint triangle sets. -/
theorem hostNumber_exterior_spec (N : I → Finset K) :
    (∃ P, ExteriorPacking N P ∧ P.card = hostNumber N) ∧
      ∀ Q, ExteriorPacking N Q → Q.card ≤ hostNumber N := by
  obtain ⟨M,hM,hm,he⟩ := hostNumber_spec N
  have count := (host_pack hM).2
  refine ⟨⟨hostPieces M,exterior_iff.mpr ⟨M,hM,rfl,count.symm⟩,count.trans he⟩,?_⟩
  intro Q hQ
  obtain ⟨X,hX,_,hx⟩ := exterior_iff.mp hQ
  rw [← hx,← he]
  exact hm X hX

end
end TuzaSplit.Metrics
