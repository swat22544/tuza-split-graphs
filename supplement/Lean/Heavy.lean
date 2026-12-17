/-
SPDX-License-Identifier: Apache-2.0
A common block for vertices of high request degree.
-/
module
public import OwnerFive
public import PairFive

@[expose] public section
namespace TuzaSplit.Heavy
open Finset SplitResidual Movable MergePairs
open scoped Sym2
noncomputable section

variable {K : Type*} [DecidableEq K] [Fintype K]

/-- Edges incident to a fixed vertex. -/
def incident (D : Finset (Sym2 K)) (x : K) : Finset (Sym2 K) :=
  D.filter (fun e => x ∈ e.toFinset)

/-- Vertices whose degree in the request graph is at least the threshold. -/
def high (D : Finset (Sym2 K)) (L : ℕ) : Finset K :=
  univ.filter fun x => L ≤ (incident D x).card

/-- A shared sign for high-degree vertices, and distinct singleton
blocks for the remaining vertices. -/
def block (D : Finset (Sym2 K)) (L : ℕ) (x : K) : Option K :=
  if x ∈ high D L then none else some x

/-- Count all incidences, in both orders. -/
theorem degree_sum (D : Finset (Sym2 K)) (hd : D ⊆ cliqueEdges) :
    ∑ x : K, (incident D x).card = 2*D.card := by
  have cnt (e : Sym2 K) (he : e ∈ D) : e.toFinset.card = 2 :=
    Sym2.card_toFinset_of_not_isDiag e (mem_filter.mp (hd he)).2
  have row (x : K) : (incident D x).card =
      ∑ e ∈ D, if x ∈ e.toFinset then 1 else 0 := by
    rw [sum_boole,Nat.cast_id]
    rfl
  have col (e : Sym2 K) (he : e ∈ D) :
      (∑ x : K, if x ∈ e.toFinset then 1 else 0) = 2 := by
    rw [sum_boole,Nat.cast_id,
      show (univ.filter (fun x => x ∈ e.toFinset)) = e.toFinset by ext; simp]
    exact cnt e he
  simp_rw [row]
  rw [sum_comm,sum_congr rfl col,sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm]

theorem size (D : Finset (Sym2 K)) (L : ℕ) (hd : D ⊆ cliqueEdges) :
    (high D L).card*L ≤ 2*D.card := by
  calc
    (high D L).card*L = ∑ _x ∈ high D L, L := by simp
    _ ≤ ∑ x ∈ high D L, (incident D x).card :=
      sum_le_sum (fun _ hx => (mem_filter.mp hx).2)
    _ ≤ ∑ x : K, (incident D x).card :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = 2*D.card := degree_sum D hd

/-- A clique on more than L vertices lies in the common block. -/
theorem clique_high {D : Finset (Sym2 K)} {L : ℕ} {U : Finset K}
    (sub : pairs U ⊆ D) (large : L < U.card) : U ⊆ high D L := by
  intro x hx
  let f (y : K) := s(x,y)
  have inj : Function.Injective f := by
    intro y z h
    rcases Sym2.eq_iff.mp h with ⟨_,eq⟩ | ⟨a,b⟩
    · exact eq
    · exact b.trans a
  have inc : (U.erase x).image f ⊆ incident D x := by
    intro e he
    obtain ⟨y,hy,rfl⟩ := mem_image.mp he
    obtain ⟨ne,mem⟩ := mem_erase.mp hy
    exact mem_filter.mpr ⟨sub (mem_pairs.mpr ⟨hx,mem,ne.symm⟩),
      by simp [f, Sym2.toFinset_mk_eq]⟩
  refine mem_filter.mpr ⟨mem_univ _,le_trans ?_ (card_le_card inc)⟩
  rw [card_image_of_injective _ inj]
  have := card_erase_add_one hx
  omega

/-- The two cases are the minority colour bound and the common anchor
for all unmatched vertices. Natural division gives the sharper odd case. -/
theorem anchor {I : Type*} [DecidableEq I] [Fintype I]
    {N : I → Finset K} {M : I → Finset (Sym2 K)} (hM : HostPacking N M)
    (hm : ∀ X, HostPacking N X → total X ≤ total M) (L : ℕ) (i : I) :
    Blocks.Budget (N i) (block (available N M) L) (fun _ => false)
      ((M i).card + L/2) := by
  let U := N i \ (M i).biUnion Sym2.toFinset
  obtain ⟨count,sub⟩ := OwnerFive.endpoints hM i
  by_cases small : U.card ≤ L
  · left
    have n : U.card + ((M i).biUnion Sym2.toFinset).card = (N i).card :=
      card_sdiff_add_card_eq_card sub
    omega
  have inside : U ⊆ high (available N M) L :=
    clique_high (OwnerFive.free_pairs hM hm i) (Nat.lt_of_not_ge small)
  refine Or.inr ⟨none,fun _ _ _ => rfl,?_⟩
  refine le_trans (card_le_card ?_) (count.le.trans
    (Nat.mul_le_mul_left 2 (Nat.le_add_right _ (L/2))))
  intro x hx
  obtain ⟨mem,ne⟩ := mem_filter.mp hx
  by_contra missing
  exact ne (ite_eq_left (inside (mem_sdiff.mpr ⟨mem,missing⟩)))

theorem pairs_subset (U : Finset K) :
    pairs U ⊆ (cliqueEdges : Finset (Sym2 K)) := by
  intro e
  induction e using Sym2.inductionOn with
  | _ u v =>
    intro he
    exact mem_filter.mpr ⟨mem_univ _,Sym2.mk_isDiag_iff.not.mpr (mem_pairs.mp he).2.2⟩

/-- Distinct vertices sharing a block must both have high degree. -/
theorem fixed (D : Finset (Sym2 K)) (L : ℕ) :
    ∀ u v, s(u,v) ∈ (cliqueEdges : Finset (Sym2 K)) →
      block D L u = block D L v → s(u,v) ∈ pairs (high D L) := by
  intro u v edge same
  have ne : u ≠ v := Sym2.mk_isDiag_iff.not.mp (mem_filter.mp edge).2
  by_cases hu : u ∈ high D L <;> by_cases hv : v ∈ high D L
  · exact mem_pairs.mpr ⟨hu,hv,ne⟩
  all_goals simp [block,hu,hv,ne] at same

end
end TuzaSplit.Heavy

#print axioms TuzaSplit.Heavy.size
#print axioms TuzaSplit.Heavy.anchor
#print axioms TuzaSplit.Heavy.fixed
