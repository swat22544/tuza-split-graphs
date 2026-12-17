/-
SPDX-License-Identifier: Apache-2.0
Sharpness at clique order four for the supplied-packing theorem.
The four clique vertices are numbered 0, 1, 2, 3. The sole host misses 3.
-/
import Metrics

namespace TuzaSplit.FourTight
open Finset SplitResidual Metrics
open scoped Sym2
noncomputable section

abbrev V := Fin 4
abbrev E := Edge V Unit

/-- This split graph is K₅ with one edge removed. -/
def N (_ : Unit) : Finset V := {0, 1, 2}

private def core (a b c : V) : Finset E :=
  (SplitResidual.pure a b c).map baseEmbed

private def outer (a b : V) : Finset E := hostTriangle () s(a,b)

private def I₄ : Finset (Finset E) :=
  {core 0 1 2, core 0 1 3, core 0 2 3, core 1 2 3}

private def O₃ : Finset (Finset E) :=
  {outer 0 1, outer 0 2, outer 1 2}

private theorem core_triangle (a b c : V) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    IsTriangle N (core a b c) := by
  refine Or.inl ⟨_, ⟨?_, a, b, c, ab, ac, bc, rfl⟩, rfl⟩
  simp [insert_subset_iff, singleton_subset_iff, SplitResidual.pure, cliqueEdges, Sym2.mk_isDiag_iff, ab, ac, bc]

private theorem outer_link (a b : V) (ne : a ≠ b) (ha : a ∈ N ()) (hb : b ∈ N ()) :
    s(a,b) ∈ link N cliqueEdges () := by
  simp [insert_subset_iff, singleton_subset_iff, link, cliqueEdges, Sym2.mk_isDiag_iff, Sym2.toFinset_mk_eq, ne, ha, hb]

private theorem outer_triangle (a b : V) (ne : a ≠ b) (ha : a ∈ N ()) (hb : b ∈ N ()) :
    IsTriangle N (outer a b) :=
  Or.inr ⟨(), _, outer_link a b ne ha hb, rfl⟩

private theorem outer_list (i : Unit) (e : Sym2 V) (he : e ∈ link N cliqueEdges i) :
    hostTriangle i e ∈ O₃ := by
  have check : ∀ a b : V, a ≠ b → a ∈ N () → b ∈ N () → outer a b ∈ O₃ := by
    intro a b ne ha hb
    simp only [N, mem_insert, mem_singleton] at ha hb
    have cases : s(a,b) = s(0,1) ∨ s(a,b) = s(0,2) ∨ s(a,b) = s(1,2) := by
      simp only [Sym2.eq_iff]
      grind
    unfold outer
    rcases cases with eq|eq|eq <;> rw [eq] <;> decide +kernel
  cases i
  induction e using Sym2.inductionOn with
  | _ a b =>
    obtain ⟨hedge, hsub⟩ := mem_filter.mp he
    apply check
    · exact Sym2.mk_isDiag_iff.not.mp (mem_filter.mp hedge).2
    · exact hsub (by simp [Sym2.toFinset_mk_eq])
    · exact hsub (by simp [Sym2.toFinset_mk_eq])

/-- List exactly the seven triangles in the neighborhood model. -/
private theorem listed {T : Finset E} : IsTriangle N T ↔ T ∈ I₄ ∪ O₃ := by
  constructor
  · rintro (⟨U, ⟨_, a, b, c, ab, ac, bc, rfl⟩, rfl⟩ | ⟨i, e, he, rfl⟩)
    · have check : ∀ x y z : V, x ≠ y → x ≠ z → y ≠ z → core x y z ∈ I₄ := by
        intro x y z hxy hxz hyz
        have forms : ({x,y,z} : Finset V) = {0,1,2} ∨ ({x,y,z} : Finset V) = {0,1,3} ∨
            ({x,y,z} : Finset V) = {0,2,3} ∨ ({x,y,z} : Finset V) = {1,2,3} := by
          simp only [Finset.ext_iff, mem_insert, mem_singleton]
          revert x y z
          decide +kernel
        unfold core
        rw [← ResidualGraph.triangleEdges_triple hxy hxz hyz]
        rcases forms with eq|eq|eq|eq <;>
          rw [eq, ResidualGraph.triangleEdges_triple (by decide) (by decide) (by decide)] <;>
          decide +kernel
      exact mem_union_left _ (check _ _ _ ab ac bc)
    · exact mem_union_right _ (outer_list i e he)
  · simp only [mem_union, I₄, O₃, mem_insert, mem_singleton]
    rintro ((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl))
    all_goals first
      | exact core_triangle _ _ _ (by decide) (by decide) (by decide)
      | exact outer_triangle _ _ (by decide) (by decide) (by decide)

private theorem one_of_kind {P H : Finset (Finset E)} (hP : Packing N P)
    (sub : H ⊆ P) (kind : H ⊆ I₄ ∨ H ⊆ O₃) : H.card ≤ 1 := by
  have inner : ∀ T ∈ I₄, ∀ U ∈ I₄, ∃ e ∈ T, e ∈ U := by
    intro T ht U hu
    simp only [I₄, mem_insert, mem_singleton] at ht hu
    rcases ht with rfl|rfl|rfl|rfl <;> rcases hu with rfl|rfl|rfl|rfl <;> decide +kernel
  have exterior : ∀ T ∈ O₃, ∀ U ∈ O₃, ∃ e ∈ T, e ∈ U := by
    intro T ht U hu
    simp only [O₃, mem_insert, mem_singleton] at ht hu
    rcases ht with rfl|rfl|rfl <;> rcases hu with rfl|rfl|rfl <;> decide +kernel
  apply card_le_one.mpr
  intro T ht U hu
  by_contra ne
  have hd : Disjoint T U := hP.2 (sub ht) (sub hu) ne
  have common : ∃ e ∈ T, e ∈ U := kind.elim (fun h => inner T (h ht) U (h hu))
    (fun h => exterior T (h ht) U (h hu))
  obtain ⟨_,h₁,h₂⟩ := common
  exact disjoint_left.mp hd h₁ h₂

private theorem host_max (X : Unit → Finset (Sym2 V)) (hX : HostPacking N X) :
    total X ≤ 1 := by
  obtain ⟨hp, he⟩ := host_pack hX
  rw [← he]
  apply one_of_kind hp (Subset.rfl)
  right
  intro T hT
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hT
  obtain ⟨e, he, rfl⟩ := mem_image.mp hi
  exact outer_list i e (hX.1 i he)

private theorem pair_packing : Packing N {core 0 1 3, outer 0 2} := by
  have hd : Disjoint (core 0 1 3) (outer 0 2) := by decide +kernel
  constructor
  · intro T ht
    exact listed.mpr (by
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl <;> decide +kernel)
  · intro T ht U hu ne
    change T ∈ ({core 0 1 3, outer 0 2} : Finset _) at ht
    change U ∈ ({core 0 1 3, outer 0 2} : Finset _) at hu
    change Disjoint T U
    simp only [mem_insert, mem_singleton] at ht hu
    rcases ht with rfl|rfl <;> rcases hu with rfl|rfl
    · exact (ne rfl).elim
    · exact hd
    · exact hd.symm
    · exact (ne rfl).elim

/-- Each packing uses at most one triangle of each kind, and the two kinds
    have compatible representatives. -/
theorem nu_eq : nu N = 2 := by
  apply Nat.le_antisymm
  · obtain ⟨P,hP,hp⟩ := (nu_spec N).1
    have sub : P ⊆ (P ∩ I₄) ∪ (P ∩ O₃) := by
      intro T hT
      have h := mem_union.mp (listed.mp (hP.1 T hT))
      exact mem_union.mpr (h.imp (fun hi => mem_inter.mpr ⟨hT,hi⟩)
        (fun ho => mem_inter.mpr ⟨hT,ho⟩))
    have left : (P ∩ I₄).card ≤ 1 :=
      one_of_kind hP inter_subset_left (Or.inl inter_subset_right)
    have right : (P ∩ O₃).card ≤ 1 :=
      one_of_kind hP inter_subset_left (Or.inr inter_subset_right)
    have size := (card_le_card sub).trans (card_union_le _ _)
    omega
  · have low := (nu_spec N).2 _ pair_packing
    have size : ({core 0 1 3, outer 0 2} : Finset _).card = 2 := by decide +kernel
    rwa [size] at low

/-- The three edges 01, 02, 12 suffice. Any two-edge cover must take
    one edge of 013 and one of the host triangle on 02. Each of these
    nine choices misses a listed triangle. -/
theorem tau_eq : tau N = 3 := by
  apply Nat.le_antisymm
  · have h : Covers N (core 0 1 2) := by
      have hit : ∀ T ∈ I₄ ∪ O₃, ∃ e ∈ T, e ∈ core 0 1 2 := by
        intro T ht
        simp only [mem_union, I₄, O₃, mem_insert, mem_singleton] at ht
        rcases ht with (rfl|rfl|rfl|rfl)|(rfl|rfl|rfl) <;> decide +kernel
      exact fun T hT => hit T (listed.mp hT)
    obtain ⟨C, hC, hr, le⟩ := AuditCore.prune h
    have upper := (tau_spec N).2 _ ⟨hC,hr⟩
    have size : (core 0 1 2).card = 3 := by decide +kernel
    omega
  · obtain ⟨C, ⟨hC,_⟩, hsize⟩ := (tau_spec N).1
    obtain ⟨e, he, hc⟩ := hC _ (core_triangle 0 1 3 (by decide) (by decide) (by decide))
    obtain ⟨f, hf, hd⟩ := hC _ (outer_triangle 0 2 (by decide) (by decide) (by decide))
    have dis : Disjoint (core 0 1 3) (outer 0 2) := by decide +kernel
    have ne : e ≠ f := by rintro rfl; exact disjoint_left.mp dis he hf
    have miss : ∀ u ∈ core 0 1 3, ∀ v ∈ outer 0 2, ∃ T ∈ I₄ ∪ O₃, u ∉ T ∧ v ∉ T :=
      by decide +kernel
    obtain ⟨T, ht, h₁, h₂⟩ := miss e he f hf
    obtain ⟨g, hg, hg'⟩ := hC T (listed.mpr ht)
    have eg : e ≠ g := by rintro rfl; exact h₁ hg
    have fg : f ≠ g := by rintro rfl; exact h₂ hg
    have sub : ({e, f, g} : Finset _) ⊆ C := by simp [insert_subset_iff, singleton_subset_iff, hc,hd,hg']
    have size : ({e, f, g} : Finset _).card = 3 := by simp [ne,eg,fg]
    have up := card_le_card sub
    omega

/-- The two numerical budgets hold for an actual supplied packing with
    h = k = 1. At this order its doubled size is strictly below tau. -/
theorem sharpness :
    ∃ M P, HostPacking N M ∧ (∀ X, HostPacking N X → total X ≤ total M) ∧
      Packing N P ∧ total M = 1 ∧ P.card = 1 ∧ total M ≤ P.card ∧
      (Fintype.card (Fin 4))^2 + 12*total M ≤ 12*P.card + 4*Fintype.card (Fin 4) ∧
      (Fintype.card (Fin 4))^2 ≤ 4*P.card + 3*Fintype.card (Fin 4) ∧
      2*P.card < tau N ∧ tau N = 3 ∧ nu N = 2 := by
  let M : Unit → Finset (Sym2 V) := fun _ => {s(0,1)}
  have hM : HostPacking N M := by
    refine ⟨?_,?_,?_⟩
    · intro i
      cases i
      exact singleton_subset_iff.mpr (outer_link 0 1 (by decide) (by decide) (by decide))
    · intro i e he f hf ne
      exact (ne ((mem_singleton.mp he).trans (mem_singleton.mp hf).symm)).elim
    · intro i hi j hj ne
      exact (ne (Subsingleton.elim _ _)).elim
  have hm : total M = 1 := by simp [M,total]
  obtain ⟨hp,hsize⟩ := host_pack hM
  refine ⟨M, hostPieces M, hM, fun X hX => (host_max X hX).trans hm.ge,
    hp, hm, hsize.trans hm, hsize.ge, ?_, ?_, ?_, tau_eq, nu_eq⟩
  · rw [hsize,hm,Fintype.card_fin]
    decide
  · rw [hsize,hm,Fintype.card_fin]
    decide
  · rw [hsize,hm,tau_eq]
    decide

end
end TuzaSplit.FourTight

#print axioms TuzaSplit.FourTight.sharpness
