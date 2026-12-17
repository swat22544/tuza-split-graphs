module

/- The proof is reused from the Aristotle return for the Tuza project. -/
public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Tactic.Linarith

@[expose] public section


/-! # König's theorem for finite bipartite edge sets

A finite set `E ⊆ α × β` of bipartite edges has a vertex cover `CA ⊔ CB`
(with `CA` on the left and `CB` on the right) whose size is at most the size
of some matching `M ⊆ E`.  Derived from Hall's theorem by the deficiency trick. -/

namespace ThreeCellShell
open Finset

section Konig
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Right neighbourhood of a set of left vertices. -/
def bipNbr (E : Finset (α × β)) (S : Finset α) : Finset β :=
  (E.filter (fun p => p.1 ∈ S)).image Prod.snd

lemma mem_bipNbr {E : Finset (α × β)} {S : Finset α} {b : β} :
    b ∈ bipNbr E S ↔ ∃ a ∈ S, (a, b) ∈ E := by
  unfold bipNbr
  simp only [mem_image, mem_filter, Prod.exists]
  constructor
  · rintro ⟨a, b', ⟨hE, hS⟩, rfl⟩; exact ⟨a, hS, hE⟩
  · rintro ⟨a, hS, hE⟩; exact ⟨a, b, ⟨hE, hS⟩, rfl⟩

/-- **König's theorem** (finite bipartite form). -/
theorem konig_bipartite (E : Finset (α × β)) :
    ∃ (M : Finset (α × β)) (CA : Finset α) (CB : Finset β),
      M ⊆ E ∧ Set.InjOn Prod.fst (M : Set (α × β)) ∧
      Set.InjOn Prod.snd (M : Set (α × β)) ∧
      CA ⊆ E.image Prod.fst ∧ CB ⊆ E.image Prod.snd ∧
      (∀ p ∈ E, p.1 ∈ CA ∨ p.2 ∈ CB) ∧ CA.card + CB.card ≤ M.card := by
  classical
  set A := E.image Prod.fst with hA
  obtain ⟨S0, hS0A, hS0max⟩ := exists_max_image A.powerset
    (fun S => (S.card : ℤ) - (bipNbr E S).card) ⟨∅, empty_mem_powerset _⟩
  rw [mem_powerset] at hS0A
  have hnn : (0 : ℤ) ≤ (S0.card : ℤ) - (bipNbr E S0).card := by
    have := hS0max ∅ (empty_mem_powerset _)
    simpa [bipNbr] using this
  set δ := ((S0.card : ℤ) - (bipNbr E S0).card).toNat with hδ
  have hδeq : (δ : ℤ) = (S0.card : ℤ) - (bipNbr E S0).card := Int.toNat_of_nonneg hnn
  -- Hall system with δ dummy right vertices adjacent to everything
  let t : A → Finset (β ⊕ Fin δ) := fun a =>
    (bipNbr E {a.1}).image Sum.inl ∪ (univ : Finset (Fin δ)).image Sum.inr
  have hall : ∀ s : Finset A, s.card ≤ (s.biUnion t).card := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨a0, ha0⟩
    · simp
    set s' : Finset α := s.map (Function.Embedding.subtype _) with hs'
    have hs'A : s' ⊆ A := by
      intro z hz
      rw [hs', mem_map] at hz
      obtain ⟨a, -, rfl⟩ := hz
      exact a.2
    have hsub : (bipNbr E s').image Sum.inl ∪ (univ : Finset (Fin δ)).image Sum.inr ⊆
        s.biUnion t := by
      intro z hz
      rw [mem_union] at hz
      rw [mem_biUnion]
      rcases hz with hz | hz
      · rw [mem_image] at hz
        obtain ⟨b, hb, rfl⟩ := hz
        rw [mem_bipNbr] at hb
        obtain ⟨a, has, hab⟩ := hb
        rw [hs', mem_map] at has
        obtain ⟨a', ha', rfl⟩ := has
        refine ⟨a', ha', ?_⟩
        simp only [t, mem_union, mem_image]
        left
        exact ⟨b, mem_bipNbr.mpr ⟨a'.1, mem_singleton_self _, hab⟩, rfl⟩
      · refine ⟨a0, ha0, ?_⟩
        simp only [t, mem_union]
        right; exact hz
    have hcard : ((bipNbr E s').image Sum.inl ∪
        (univ : Finset (Fin δ)).image Sum.inr).card = (bipNbr E s').card + δ := by
      rw [card_union_of_disjoint]
      · rw [card_image_of_injective _ Sum.inl_injective,
          card_image_of_injective _ Sum.inr_injective, card_univ, Fintype.card_fin]
      · rw [disjoint_left]
        intro z hz1 hz2
        simp only [mem_image] at hz1 hz2
        obtain ⟨_, _, rfl⟩ := hz1
        obtain ⟨_, _, h⟩ := hz2
        exact Sum.inr_ne_inl h
    have hmax := hS0max s' (mem_powerset.mpr hs'A)
    have hs'card : s'.card = s.card := card_map _
    have := card_le_card hsub
    rw [hcard] at this
    have h2 : (s.card : ℤ) ≤ (bipNbr E s').card + δ := by
      rw [← hs'card]; linarith
    exact le_trans (by exact_mod_cast h2) this
  obtain ⟨f, hfinj, hft⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hall
  -- the matching
  let M : Finset (α × β) := E.filter (fun p => ∃ a : A, a.1 = p.1 ∧ f a = Sum.inl p.2)
  refine ⟨M, A \ S0, bipNbr E S0, filter_subset _ _, ?_, ?_, sdiff_subset, ?_, ?_, ?_⟩
  · intro p hp q hq hpq
    simp only [M, coe_filter, Set.mem_ofPred_eq] at hp hq
    obtain ⟨-, a, ha, hfa⟩ := hp
    obtain ⟨-, a', ha', hfa'⟩ := hq
    have : a = a' := Subtype.ext (by rw [ha, ha', hpq])
    subst this
    rw [hfa] at hfa'
    exact Prod.ext hpq (Sum.inl_injective hfa')
  · intro p hp q hq hpq
    simp only [M, coe_filter, Set.mem_ofPred_eq] at hp hq
    obtain ⟨-, a, ha, hfa⟩ := hp
    obtain ⟨-, a', ha', hfa'⟩ := hq
    have : a = a' := hfinj (by rw [hfa, hfa', hpq])
    subst this
    exact Prod.ext (by rw [← ha, ← ha']) hpq
  · intro b hb
    rw [mem_bipNbr] at hb
    obtain ⟨a, -, hab⟩ := hb
    exact mem_image_of_mem _ hab
  · intro p hp
    by_cases h1 : p.1 ∈ S0
    · right; exact mem_bipNbr.mpr ⟨p.1, h1, hp⟩
    · left; exact mem_sdiff.mpr ⟨mem_image_of_mem _ hp, h1⟩
  · -- counting
    let Good : Finset A := univ.filter (fun a => ∃ b, f a = Sum.inl b)
    let Bad : Finset A := univ.filter (fun a => ¬ ∃ b, f a = Sum.inl b)
    have hGB : Good.card + Bad.card = A.card := by
      rw [card_filter_add_card_filter_not, card_univ, Fintype.card_coe]
    have hBad : Bad.card ≤ δ := by
      have : Bad.card ≤ ((univ : Finset (Fin δ)).image Sum.inr : Finset (β ⊕ Fin δ)).card := by
        refine card_le_card_of_injOn f ?_ (hfinj.injOn)
        intro a ha
        simp only [Bad, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, not_exists] at ha
        have := hft a
        simp only [t, mem_union, mem_image] at this
        rcases this with ⟨b, -, hb⟩ | hb
        · exact absurd hb.symm (ha b)
        · simpa using hb
      rw [card_image_of_injective _ Sum.inr_injective, card_univ, Fintype.card_fin] at this
      exact this
    have hGood : Good.card ≤ M.card := by
      have h1 : Good.card = (Good.map (Function.Embedding.subtype _)).card := (card_map _).symm
      have h2 : Good.map (Function.Embedding.subtype _) ⊆ M.image Prod.fst := by
        intro z hz
        rw [mem_map] at hz
        obtain ⟨a, ha, rfl⟩ := hz
        simp only [Good, mem_filter, mem_univ, true_and] at ha
        obtain ⟨b, hb⟩ := ha
        have hmem := hft a
        simp only [t, hb, mem_union, mem_image] at hmem
        rcases hmem with ⟨b', hb', hbb⟩ | ⟨_, _, hc⟩
        · have hbb' : b' = b := Sum.inl_injective hbb
          rw [hbb', mem_bipNbr] at hb'
          obtain ⟨a'', ha'', hE⟩ := hb'
          rw [mem_singleton] at ha''
          subst ha''
          rw [mem_image]
          exact ⟨(a.1, b), mem_filter.mpr ⟨hE, a, rfl, hb⟩, rfl⟩
        · exact absurd hc (by simp)
      rw [h1]
      exact (card_le_card h2).trans card_image_le
    have hcardA : (A \ S0).card = A.card - S0.card := card_sdiff_of_subset hS0A
    have hS0le : S0.card ≤ A.card := card_le_card hS0A
    have : ((A \ S0).card : ℤ) + (bipNbr E S0).card ≤ M.card := by
      rw [hcardA, Nat.cast_sub hS0le]
      have : (A.card : ℤ) - δ ≤ M.card := by
        have := hGood; have := hBad; have := hGB; omega
      linarith
    exact_mod_cast this

end Konig
end ThreeCellShell
