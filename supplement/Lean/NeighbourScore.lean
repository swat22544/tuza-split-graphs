/-
SPDX-License-Identifier: Apache-2.0

Averaging signed endpoint products over all neighbourhoods.
-/
module

public import ResidualCount

@[expose] public section

namespace TuzaSplit.NeighbourScore

open SimpleGraph Finset ResidualCount ResidualGraph
open scoped Sym2
noncomputable section

variable {V : Type*} [DecidableEq V] [Fintype V]

def weight (G : SimpleGraph V) [DecidableRel G.Adj] (a : ℝ) (v u : V) : ℝ :=
  if G.Adj v u then 1-a else 1

def edgeProduct (f : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u w => f u * f w, fun _ _ => mul_comm _ _⟩

omit [DecidableEq V] [Fintype V] in
@[simp] theorem edgeProduct_mk (f : V → ℝ) (u w : V) :
    edgeProduct f s(u,w) = f u * f w := rfl

private theorem flag_edges (G : SimpleGraph V) [DecidableRel G.Adj]
    {T : Finset V} (ht : T ∈ G.cliqueFinset 3) :
    (G.edgeFinset.filter (fun e => e ∈ triangleEdges T)).card = 3 := by
  have sub : triangleEdges T ⊆ G.edgeFinset := by
    obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := is3Clique_iff.mp (mem_cliqueFinset_iff.mp ht)
    rw [triangleEdges_triple hab.ne hac.ne hbc.ne]
    intro e he
    simp only [SplitResidual.pure,mem_insert,mem_singleton] at he
    rcases he with rfl|rfl|rfl
    · exact mem_edgeFinset.mpr hab
    · exact mem_edgeFinset.mpr hac
    · exact mem_edgeFinset.mpr hbc
  have eq : G.edgeFinset.filter (fun e => e ∈ triangleEdges T) = triangleEdges T := by
    ext e
    rw [mem_filter]
    exact ⟨And.right, fun he => ⟨sub he,he⟩⟩
  rw [eq]
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := is3Clique_iff.mp (mem_cliqueFinset_iff.mp ht)
  rw [triangleEdges_triple hab.ne hac.ne hbc.ne]
  have ab := hab.ne
  have ac := hac.ne
  have bc := hbc.ne
  simp [SplitResidual.pure, ab, ac, bc, Ne.symm ab, Ne.symm bc]

/-- Every triangle has exactly three flags, one per edge. -/
theorem flags_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ e ∈ G.edgeFinset, ((G.cliqueFinset 3).filter (fun T => e ∈ triangleEdges T)).card)
      = 3 * (G.cliqueFinset 3).card := by
  calc
    _ = ∑ e ∈ G.edgeFinset, ∑ T ∈ G.cliqueFinset 3,
        if e ∈ triangleEdges T then (1:ℕ) else 0 := by simp [sum_boole]
    _ = ∑ T ∈ G.cliqueFinset 3, (G.edgeFinset.filter (fun e => e ∈ triangleEdges T)).card := by
      rw [sum_comm]
      exact sum_congr rfl fun T _ => sum_boole (R := ℕ) (fun e => e ∈ triangleEdges T) _
    _ = _ := by rw [sum_congr rfl (fun _ ht => flag_edges G ht)]; simp [mul_comm]

/-- A common neighbour of the endpoints completes the edge to a triangle. -/
theorem common_count (G : SimpleGraph V) [DecidableRel G.Adj]
    {b c : V} (hbc : G.Adj b c) :
    (G.neighborFinset b ∩ G.neighborFinset c).card =
      ((G.cliqueFinset 3).filter (fun T => s(b,c) ∈ triangleEdges T)).card := by
  apply card_bij (fun v _ => ({b,c,v} : Finset V))
  · intro v hv
    obtain ⟨hb,hc⟩ := mem_inter.mp hv
    rw [mem_neighborFinset] at hb hc
    refine mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr (is3Clique_triple_iff.mpr
      ⟨hbc,hb,hc⟩),?_⟩
    simp [triangleEdges,hbc.ne]
  · intro v hv w _ h
    obtain ⟨hb,hc⟩ := mem_inter.mp hv
    rw [mem_neighborFinset] at hb hc
    have vb := hb.ne.symm
    have vc := hc.ne.symm
    have hd : v ∈ ({b,c,w} : Finset V) := by rw [← h]; simp
    simpa [vb,vc] using hd
  · intro T ht
    obtain ⟨ht,he⟩ := mem_filter.mp ht
    have hc := mem_cliqueFinset_iff.mp ht
    obtain ⟨hb,hc'⟩ := mk_mem_sym2_iff.mp (mem_filter.mp he).1
    have sub : ({b,c} : Finset V) ⊆ T := insert_subset hb (singleton_subset_iff.mpr hc')
    obtain ⟨v,hv⟩ := card_eq_one.mp (show (T \ {b,c}).card = 1 by
      rw [card_sdiff_of_subset sub,hc.card_eq]; simp [hbc.ne])
    have eq : ({b,c,v} : Finset V) = T := by
      have hh := union_sdiff_of_subset sub
      rw [hv] at hh
      simpa using hh
    rw [← eq] at hc
    obtain ⟨_,h1,h2⟩ := is3Clique_triple_iff.mp hc
    exact ⟨v,mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr h1,(mem_neighborFinset _ _ _).mpr h2⟩,eq⟩

private theorem one_edge (G : SimpleGraph V) [DecidableRel G.Adj] (a : ℝ)
    (e : Sym2 V) (he : e ∈ G.edgeFinset) :
    (∑ v, edgeProduct (weight G a v) e) =
      (Fintype.card V:ℝ) - a*(∑ w ∈ univ.filter (fun w => w ∈ e), G.degree w : ℕ)
        + a^2 * ((G.cliqueFinset 3).filter (fun T => e ∈ triangleEdges T)).card := by
  induction e using Sym2.inductionOn with
  | _ b c =>
    have hbc : G.Adj b c := mem_edgeFinset.mp he
    have hf : univ.filter (fun w => w ∈ s(b,c)) = ({b,c} : Finset V) := by
      ext w
      simp [Sym2.mem_iff]
    rw [hf, sum_pair hbc.ne, ← common_count G hbc]
    let ind (A : Finset V) (v : V) : ℝ := if v ∈ A then 1 else 0
    have cnt (A : Finset V) : ∑ v, ind A v = (A.card : ℝ) := by
      unfold ind
      rw [← sum_filter]
      simp
    have expand (v : V) :
        edgeProduct (weight G a v) s(b,c) =
          1 - a*(ind (G.neighborFinset b) v + ind (G.neighborFinset c) v)
            + a^2*ind (G.neighborFinset b ∩ G.neighborFinset c) v := by
      simp only [edgeProduct_mk,weight,ind,mem_inter,mem_neighborFinset]
      simp only [G.adj_comm b v,G.adj_comm c v]
      by_cases vb : G.Adj v b <;> by_cases vc : G.Adj v c <;> simp [vb,vc]
      ring
    simp_rw [expand]
    rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,sum_add_distrib,cnt,cnt,cnt,
      card_neighborFinset_eq_degree,card_neighborFinset_eq_degree]
    simp

/-- Exact neighbourhood average for every real value of the parameter. -/
theorem identity (G : SimpleGraph V) [DecidableRel G.Adj] (a : ℝ) :
    (∑ v, ∑ e ∈ G.edgeFinset, edgeProduct (weight G a v) e) =
      (Fintype.card V : ℝ) * G.edgeFinset.card - a * score G
        + 3 * a^2 * (G.cliqueFinset 3).card := by
  rw [sum_comm, sum_congr rfl (one_edge G a), sum_add_distrib,sum_sub_distrib,
      ← mul_sum,← mul_sum,← Nat.cast_sum,← Nat.cast_sum,← Nat.cast_sum,← score_eq,flags_eq]
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,Nat.cast_mul,Nat.cast_ofNat]
  ring

#print axioms identity

end
end TuzaSplit.NeighbourScore
