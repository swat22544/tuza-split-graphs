module

public import SplitResidual
public import Mathlib.Combinatorics.SimpleGraph.Clique

@[expose] public section


namespace TuzaSplit.ResidualGraph

open Finset SimpleGraph
open scoped Sym2
open TuzaSplit.SplitResidual

variable {V : Type*} [DecidableEq V] [Fintype V]

def graph (E : Finset (Sym2 V)) : SimpleGraph V := fromEdgeSet (↑E : Set (Sym2 V))

instance (E : Finset (Sym2 V)) : DecidableRel (graph E).Adj :=
  inferInstanceAs (DecidableRel (fromEdgeSet (↑E : Set (Sym2 V))).Adj)

theorem edgeFinset_eq {E : Finset (Sym2 V)} (hE : E ⊆ cliqueEdges) :
    (graph E).edgeFinset = E := by
  ext e
  rw [mem_edgeFinset, graph, edgeSet_fromEdgeSet]
  change (e ∈ E ∧ ¬e.IsDiag) ↔ e ∈ E
  exact ⟨And.left,fun h => ⟨h,(mem_filter.mp (hE h)).2⟩⟩

theorem card_cliqueEdges :
    (cliqueEdges : Finset (Sym2 V)).card = (Fintype.card V).choose 2 := by
  have h : (cliqueEdges : Finset (Sym2 V)) = (⊤ : SimpleGraph V).edgeFinset := by
    ext e
    simp [cliqueEdges]
  rw [h,card_edgeFinset_top_eq_card_choose_two]

/-- The unordered pairs of distinct vertices of a finite vertex set. -/
def triangleEdges (T : Finset V) : Finset (Sym2 V) := T.sym2.filter (fun e => ¬e.IsDiag)

omit [Fintype V] in
theorem triangleEdges_triple {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    triangleEdges {a,b,c} = SplitResidual.pure a b c := by
  ext e
  induction e using Sym2.inductionOn with
  | _ u v =>
    simp only [triangleEdges,mem_filter,mk_mem_sym2_iff,Sym2.mk_isDiag_iff]
    refine ⟨?_, ?_⟩
    · simp only [mem_insert, mem_singleton]
      rintro ⟨⟨(rfl | rfl | rfl), (rfl | rfl | rfl)⟩, hne⟩ <;>
        first | exact (hne rfl).elim | simp [SplitResidual.pure]
    · intro h
      have hh {x y : V} (he : s(u,v) = s(x,y))
          (hx : x ∈ ({a,b,c} : Finset V)) (hy : y ∈ ({a,b,c} : Finset V))
          (hn : x ≠ y) : (u ∈ ({a,b,c} : Finset V) ∧ v ∈ ({a,b,c} : Finset V)) ∧ u ≠ v := by
        have hu : u ∈ s(x,y) := by rw [← he]; simp
        have hv : v ∈ s(x,y) := by rw [← he]; simp
        have hn' : ¬s(u,v).IsDiag := by rwa [he, Sym2.mk_isDiag_iff]
        have f (z : V) (hz : z ∈ s(x,y)) : z ∈ ({a,b,c} : Finset V) := by
          rcases Sym2.mem_iff.mp hz with rfl | rfl
          · exact hx
          · exact hy
        exact ⟨⟨f u hu, f v hv⟩, (Sym2.mk_isDiag_iff.not.mp hn')⟩
      simp only [SplitResidual.pure, mem_insert, mem_singleton] at h
      rcases h with h | h | h
      · exact hh h (by simp) (by simp) hab
      · exact hh h (by simp) (by simp) hac
      · exact hh h (by simp) (by simp) hbc

theorem triangle_of_clique (E : Finset (Sym2 V)) {T : Finset V}
    (hT : T ∈ (graph E).cliqueFinset 3) : IsPureTriangle E (triangleEdges T) := by
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := is3Clique_iff.mp (mem_cliqueFinset_iff.mp hT)
  have ha : s(a,b) ∈ E := hab.1
  have hb : s(a,c) ∈ E := hac.1
  have hc : s(b,c) ∈ E := hbc.1
  rw [triangleEdges_triple hab.ne hac.ne hbc.ne]
  refine ⟨?_,a,b,c,hab.ne,hac.ne,hbc.ne,rfl⟩
  intro e he
  simp only [SplitResidual.pure,mem_insert,mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · exact ha
  · exact hb
  · exact hc

theorem clique_of_triangle (E : Finset (Sym2 V)) {U : Finset (Sym2 V)}
    (hU : IsPureTriangle E U) :
    ∃ T ∈ (graph E).cliqueFinset 3, triangleEdges T = U := by
  obtain ⟨hsub,a,b,c,hab,hac,hbc,rfl⟩ := hU
  refine ⟨{a,b,c},mem_cliqueFinset_iff.mpr (is3Clique_triple_iff.mpr ⟨?_,?_,?_⟩),
    triangleEdges_triple hab hac hbc⟩
  exact ⟨hsub (by simp [SplitResidual.pure]),hab⟩
  exact ⟨hsub (by simp [SplitResidual.pure]),hac⟩
  exact ⟨hsub (by simp [SplitResidual.pure]),hbc⟩

theorem clique_vertices (E : Finset (Sym2 V)) {T : Finset V}
    (hT : T ∈ (graph E).cliqueFinset 3) :
    (triangleEdges T).biUnion Sym2.toFinset = T := by
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := is3Clique_iff.mp (mem_cliqueFinset_iff.mp hT)
  rw [triangleEdges_triple hab.ne hac.ne hbc.ne]
  ext x
  simp [SplitResidual.pure, Sym2.mem_iff]
  tauto

/-- Edge sets of vertex triples preserve both the size and disjointness
of every packing, including the packing supplied by Haxell–Rödl. -/
theorem of_vertex_packing (E : Finset (Sym2 V)) (P : Finset (Finset V))
    (hP : P ⊆ (graph E).cliqueFinset 3)
    (hd : ∀ T ∈ P, ∀ U ∈ P, T ≠ U → (T ∩ U).card ≤ 1) :
    PurePacking E (P.image triangleEdges) ∧ (P.image triangleEdges).card = P.card := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro T hT
    obtain ⟨U,hU,rfl⟩ := mem_image.mp hT
    exact triangle_of_clique E (hP hU)
  · intro T hT U hU hne
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hT
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hU
    have H := hd A hA B hB (fun h => hne (congrArg triangleEdges h))
    have hs := card_le_one.mp H
    change Disjoint (triangleEdges A) (triangleEdges B)
    apply Finset.disjoint_left.mpr
    intro e he he'
    induction e using Sym2.inductionOn with
    | _ x y =>
      simp only [triangleEdges, mem_filter,mk_mem_sym2_iff,Sym2.mk_isDiag_iff] at he he'
      exact he.2 (hs x (mem_inter.mpr ⟨he.1.1,he'.1.1⟩) y (mem_inter.mpr ⟨he.1.2,he'.1.2⟩))
  · apply card_image_of_injOn
    intro A hA B hB h
    rw [←clique_vertices E (hP hA),←clique_vertices E (hP hB),h]

noncomputable def edgesIn (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset V) : Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ T)

theorem edgesIn_eq {E : Finset (Sym2 V)} (hE : E ⊆ cliqueEdges) {T : Finset V}
    (hT : T ∈ (graph E).cliqueFinset 3) : edgesIn (graph E) T = triangleEdges T := by
  classical
  have hh := (triangle_of_clique E hT).1
  ext e
  rw [edgesIn, edgeFinset_eq hE, mem_filter, triangleEdges, mem_filter, mem_sym2_iff]
  constructor
  · exact fun h => ⟨h.2, (mem_filter.mp (hE h.1)).2⟩
  · intro h
    have he : e ∈ triangleEdges T := mem_filter.mpr ⟨mem_sym2_iff.mpr h.1,h.2⟩
    exact ⟨hh he,h.1⟩

/-- Apply a graph packing and fractional-cover witness to the same
residual and compare its packing with the fixed maximum. -/
theorem transfer_price_witness {E : Finset (Sym2 V)} (hE : E ⊆ cliqueEdges)
    {Q : Finset (Finset (Sym2 V))}
    (hm : ∀ Z, PurePacking E Z → Z.card ≤ Q.card)
    (P : Finset (Finset V)) (hP : P ⊆ (graph E).cliqueFinset 3)
    (hd : ∀ T ∈ P, ∀ U ∈ P, T ≠ U → (T ∩ U).card ≤ 1)
    (z : Sym2 V → ℝ) (err : ℝ)
    (cover : ∀ T ∈ (graph E).cliqueFinset 3, 1 ≤ ∑ e ∈ edgesIn (graph E) T, z e)
    (budget : ∑ e ∈ (graph E).edgeFinset, z e ≤ (P.card : ℝ) + err) :
    (∀ T, IsPureTriangle E T → 1 ≤ ∑ e ∈ T, z e) ∧
      (∑ e ∈ E, z e ≤ (Q.card : ℝ) + err) := by
  obtain ⟨hPack, hCard⟩ := of_vertex_packing E P hP hd
  have hmax := hm _ hPack
  rw [hCard] at hmax
  refine ⟨?_, ?_⟩
  · intro T hT
    obtain ⟨U,hU,rfl⟩ := clique_of_triangle E hT
    rw [←edgesIn_eq hE hU]
    exact cover U hU
  · rw [edgeFinset_eq hE] at budget
    have hReal : (P.card : ℝ) ≤ (Q.card : ℝ) := by exact_mod_cast hmax
    linarith

#print axioms of_vertex_packing
#print axioms transfer_price_witness

end TuzaSplit.ResidualGraph
