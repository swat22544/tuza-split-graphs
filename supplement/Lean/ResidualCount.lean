/-
SPDX-License-Identifier: Apache-2.0

Cyclic triangle colouring and the degree-square inequality from Casibus Perplexis, "A sufficient condition for Tuza’s inequality from the
density of the residual graph", DENSE.md (16 December 2026),
https://github.com/Ovidio1988/Erdos-167-Tuza/blob/44b710c944b04a76dced10cbf7e87af0311cdb5a/DENSE.md.
Independent Lean proof using the triangle model of Juan Pablo Traverso
Gianini via SplitResidual and ResidualGraph.
-/
module

public import ResidualGraph
import Mathlib.Algebra.Group.Fin.Basic

@[expose] public section

namespace TuzaSplit.ResidualCount

open Finset SimpleGraph SplitResidual ResidualGraph
open scoped Sym2
noncomputable section

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Sum of squares of the vertex degrees. -/
def score (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ∑ v, G.degree v ^ 2

omit [Fintype V] in
/-- Distinct triples with a shared edge have distinct label sums. -/
private theorem same_sum {n : ℕ} [NeZero n] (idx : V ≃ Fin n) {A B : Finset V}
    (ha : A.card = 3) (hb : B.card = 3)
    (he : ∑ x ∈ A, idx x = ∑ x ∈ B, idx x) (hne : A ≠ B) :
    (A ∩ B).card ≤ 1 := by
  by_contra! h
  have al : A ∩ B ⊆ A := inter_subset_left
  have bl : A ∩ B ⊆ B := inter_subset_right
  have lt : (A ∩ B).card < 3 := by
    by_contra! hc
    exact hne ((eq_of_subset_of_card_le al (by omega)).symm.trans
      (eq_of_subset_of_card_le bl (by omega)))
  obtain ⟨a,hA⟩ := card_eq_one.mp (show (A \ (A ∩ B)).card = 1 by
    rw [card_sdiff_of_subset al]; omega)
  obtain ⟨b,hB⟩ := card_eq_one.mp (show (B \ (A ∩ B)).card = 1 by
    rw [card_sdiff_of_subset bl]; omega)
  rw [← sum_sdiff al, ← sum_sdiff bl, hA, hB, sum_singleton, sum_singleton] at he
  have ab := idx.injective (add_right_cancel he)
  apply hne
  calc
    A = A \ (A ∩ B) ∪ (A ∩ B) := (sdiff_union_of_subset al).symm
    _ = B \ (A ∩ B) ∪ (A ∩ B) := by rw [hA,hB,ab]
    _ = B := sdiff_union_of_subset bl

/-- The colour classes of the sum of three labels modulo the order
are edge-disjoint triangle packings. The empty graph is included. -/
theorem cyclic {E : Finset (Sym2 V)} {ρ : ℕ}
    (hm : ∀ Q, PurePacking E Q → Q.card ≤ ρ) :
    ((graph E).cliqueFinset 3).card ≤ Fintype.card V * ρ := by
  classical
  let n := Fintype.card V
  by_cases hn : n = 0
  · have h : (graph E).cliqueFinset 3 = ∅ := by
      apply eq_empty_of_forall_notMem
      intro T ht
      have ha := (mem_cliqueFinset_iff.mp ht).card_eq
      have hb : T.card ≤ n := card_le_univ _
      omega
    simp [h]
  let : NeZero n := ⟨hn⟩
  let idx : V ≃ Fin n := Fintype.equivFin V
  let tag (T : Finset V) : Fin n := ∑ x ∈ T, idx x
  let cl := (graph E).cliqueFinset 3
  let group (z : Fin n) := cl.filter (fun T => tag T = z)
  have small (z : Fin n) : (group z).card ≤ ρ := by
    have hall : group z ⊆ cl := filter_subset _ _
    obtain ⟨hp,hc⟩ := of_vertex_packing E (group z) hall (by
      intro A hA B hB hne
      apply same_sum idx (mem_cliqueFinset_iff.mp (hall hA)).card_eq
        (mem_cliqueFinset_iff.mp (hall hB)).card_eq _ hne
      exact (mem_filter.mp hA).2.trans (mem_filter.mp hB).2.symm)
    exact hc ▸ hm _ hp
  calc
    cl.card = ∑ z : Fin n, (group z).card :=
      card_eq_sum_card_fiberwise (f := tag) (fun _ _ => mem_univ _)
    _ ≤ ∑ _ : Fin n, ρ := sum_le_sum fun z _ => small z
    _ = _ := by simp [n]

private theorem weighted_count {α β : Type*} (A : Finset α) (B : Finset β)
    (R : α → β → Prop) [∀ a b, Decidable (R a b)] (w : β → ℕ) :
    (∑ a ∈ A, ∑ b ∈ B.filter (R a), w b) =
      ∑ b ∈ B, (A.filter (fun a => R a b)).card * w b := by
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [← sum_filter (fun a => R a b) (fun _ => w b), sum_const, smul_eq_mul]

/-- Count the contribution of each vertex once for every incident edge. -/
theorem score_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    score G = ∑ e ∈ G.edgeFinset, ∑ v ∈ univ.filter (fun v => v ∈ e), G.degree v := by
  rw [weighted_count G.edgeFinset univ (fun e v => v ∈ e) (fun v => G.degree v)]
  simp_rw [← G.incidenceFinset_eq_filter, G.card_incidenceFinset_eq_degree, score, sq]

private theorem triangle_card (G : SimpleGraph V) [DecidableRel G.Adj]
    {T : Finset V} (ht : T ∈ G.cliqueFinset 3) :
    (triangleEdges T).card = 3 := by
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := is3Clique_iff.mp (mem_cliqueFinset_iff.mp ht)
  rw [triangleEdges_triple hab.ne hac.ne hbc.ne]
  have ab := hab.ne
  have ac := hac.ne
  have bc := hbc.ne
  simp [SplitResidual.pure, ab, ac, bc, Ne.symm ab, Ne.symm bc]

/-- Count each triangle once at each of its three edges. -/
theorem flags_le (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ e ∈ G.edgeFinset, ((G.cliqueFinset 3).filter (fun T => e ∈ triangleEdges T)).card)
      ≤ 3 * (G.cliqueFinset 3).card := by
  have hc := weighted_count G.edgeFinset (G.cliqueFinset 3)
    (fun e T => e ∈ triangleEdges T) (fun _ => 1)
  simp only [sum_const,smul_eq_mul,mul_one] at hc
  rw [hc]
  calc
    _ ≤ ∑ _ ∈ G.cliqueFinset 3, 3 := by
      refine sum_le_sum fun T ht => ?_
      rw [← triangle_card G ht]
      exact card_le_card fun _ he => (mem_filter.mp he).2
    _ = _ := by simp [mul_comm]

private theorem edge_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : Sym2 V) (he : e ∈ G.edgeFinset) :
    (∑ v ∈ univ.filter (fun v => v ∈ e), G.degree v) ≤
      Fintype.card V + ((G.cliqueFinset 3).filter (fun T => e ∈ triangleEdges T)).card := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    have hab : G.Adj a b := mem_edgeFinset.mp he
    have hf : univ.filter (fun v => v ∈ s(a,b)) = ({a,b} : Finset V) := by
      ext v
      simp [Sym2.mem_iff]
    rw [hf, sum_pair hab.ne, ← card_neighborFinset_eq_degree,
      ← card_neighborFinset_eq_degree, ← card_union_add_card_inter]
    refine Nat.add_le_add (card_le_univ _) ?_
    apply card_le_card_of_injOn (fun c => ({a,b,c} : Finset V))
    · intro c hc
      obtain ⟨hac,hbc⟩ := mem_inter.mp hc
      rw [mem_neighborFinset] at hac hbc
      refine mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr (is3Clique_triple_iff.mpr
        ⟨hab,hac,hbc⟩),?_⟩
      simp [triangleEdges,hab.ne]
    · intro c hc d _ h
      obtain ⟨hac,hbc⟩ := mem_inter.mp hc
      rw [mem_neighborFinset] at hac hbc
      have ca := hac.ne.symm
      have cb := hbc.ne.symm
      dsimp only at h
      have hd : c ∈ ({a,b,d} : Finset V) := by rw [← h]; simp
      simpa [ca,cb] using hd

/-- Sum the common-neighbour inequality over edges and count the flags. -/
theorem score_triangle_bound (G : SimpleGraph V) [DecidableRel G.Adj] :
    score G ≤ Fintype.card V * G.edgeFinset.card + 3 * (G.cliqueFinset 3).card := by
  rw [score_eq G]
  have hi := sum_le_sum (s := G.edgeFinset) (edge_bound G)
  rw [sum_add_distrib, sum_const, smul_eq_mul, Nat.mul_comm G.edgeFinset.card] at hi
  exact hi.trans (Nat.add_le_add_left (flags_le G) _)

/-- Any upper bound on the size of a packing in the residual graph
also yields this degree-square inequality. -/
theorem score_bound {E : Finset (Sym2 V)} (hE : E ⊆ cliqueEdges) {ρ : ℕ}
    (hm : ∀ Q, PurePacking E Q → Q.card ≤ ρ) :
    score (graph E) ≤ Fintype.card V * E.card + 3 * Fintype.card V * ρ := by
  have h := score_triangle_bound (graph E)
  rw [edgeFinset_eq hE] at h
  rw [Nat.mul_assoc 3]
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 3 (cyclic hm)) _)

/-- Equivalent formulation for an arbitrary finite simple graph. -/
theorem score_bound_graph (G : SimpleGraph V) [DecidableRel G.Adj] {ρ : ℕ}
    (hm : ∀ Q, PurePacking G.edgeFinset Q → Q.card ≤ ρ) :
    score G ≤ Fintype.card V * G.edgeFinset.card + 3 * Fintype.card V * ρ := by
  have he : G.edgeFinset ⊆ cliqueEdges := by
    intro e he
    exact mem_filter.mpr ⟨mem_univ _,G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp he)⟩
  have hg : graph G.edgeFinset = G := by
    ext a b
    change s(a,b) ∈ (graph G.edgeFinset).edgeSet ↔ s(a,b) ∈ G.edgeSet
    rw [← SimpleGraph.mem_edgeFinset, edgeFinset_eq he, SimpleGraph.mem_edgeFinset]
  have hs := score_bound he hm
  have eq {A B : SimpleGraph V} [a : DecidableRel A.Adj] [b : DecidableRel B.Adj]
      (hab : A = B) : score A = score B := by
    subst A
    cases Subsingleton.elim a b
    rfl
  rwa [eq hg] at hs

/-- Maximum number of pairwise edge-disjoint triangles in a simple graph. -/
def packingNumber (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (Classical.choose (pure_maximum_exists G.edgeFinset)).card

theorem packingNumber_spec (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∃ Q, PurePacking G.edgeFinset Q ∧ Q.card = packingNumber G) ∧
      (∀ Q, PurePacking G.edgeFinset Q → Q.card ≤ packingNumber G) := by
  have h := Classical.choose_spec (pure_maximum_exists G.edgeFinset)
  exact ⟨⟨_,h.1,rfl⟩,h.2⟩

/-- Degree-square inequality with the actual packing number. -/
theorem degree_square (G : SimpleGraph V) [DecidableRel G.Adj] :
    score G ≤ Fintype.card V * G.edgeFinset.card + 3 * Fintype.card V * packingNumber G :=
  score_bound_graph G (packingNumber_spec G).2

#print axioms cyclic
#print axioms score_bound
#print axioms score_bound_graph
#print axioms degree_square

end
end TuzaSplit.ResidualCount
