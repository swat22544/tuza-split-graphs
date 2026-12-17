module

public import SplitResidual

@[expose] public section


namespace TuzaSplit.HalfCut

open Finset TuzaSplit.SplitResidual
open scoped Sym2

variable {V : Type*} [DecidableEq V] [Fintype V]

private def toggle (a : V) : (V → Bool) ≃ (V → Bool) := by
  let f (c : V → Bool) := Function.update c a (!c a)
  have h : Function.Involutive f := by
    intro c
    funext x
    by_cases h : x = a
    · subst x
      simp [f]
    · simp [f,Function.update_of_ne h]
  exact ⟨f,f,h,h⟩

private theorem equal_colours (a b : V) (hne : a ≠ b) :
    2*((univ : Finset (V → Bool)).filter (fun c => c a = c b)).card =
      Fintype.card (V → Bool) := by
  classical
  let C := (univ : Finset (V → Bool))
  let A := C.filter (fun c => c a = c b)
  let B := C.filter (fun c => ¬c a = c b)
  let f := toggle a
  have hf (c : V → Bool) : f c a = f c b ↔ ¬c a = c b := by
    change Function.update c a (!c a) a = Function.update c a (!c a) b ↔ ¬c a = c b
    rw [Function.update_self,Function.update_of_ne hne.symm]
    cases c a <;> cases c b <;> decide
  have hmap : A.map f.toEmbedding = B := by
    ext c
    constructor
    · intro hc
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hc
      have h := (mem_filter.mp hx).2
      exact mem_filter.mpr ⟨mem_univ _,fun he => (hf x).mp he h⟩
    · intro hc
      have hh := (mem_filter.mp hc).2
      have hff : f (f c) = c := f.left_inv c
      exact mem_map.mpr ⟨f c,mem_filter.mpr ⟨mem_univ _,(hf c).mpr hh⟩,hff⟩
  have he := congrArg Finset.card hmap
  rw [card_map] at he
  have h : A.card+B.card = Fintype.card (V → Bool) := by
    change A.card+B.card = C.card
    exact card_filter_add_card_filter_not (s := C) (fun c : V → Bool => c a = c b)
  change 2*A.card = _
  omega

/-- Averaging all bipartitions pays at most half the edge set. -/
theorem half_cut (E : Finset (Sym2 V)) (hE : E ⊆ cliqueEdges) :
    ∃ c : V → Bool, 2*(internal E c).card ≤ E.card := by
  classical
  let C := (univ : Finset (V → Bool))
  let mono (e : Sym2 V) (c : V → Bool) := ∀ v ∈ e.toFinset, ∀ w ∈ e.toFinset, c v = c w
  have he (e : Sym2 V) (he : e ∈ E) :
      2*(C.filter (mono e)).card = C.card := by
    induction e using Sym2.inductionOn with
    | _ a b =>
      have hne := Sym2.mk_isDiag_iff.not.mp (mem_filter.mp (hE he)).2
      have hfilter : C.filter (mono s(a,b)) = C.filter (fun c => c a = c b) := by
        ext c
        simp only [mem_filter,mono,Sym2.toFinset_mk_eq,mem_insert,mem_singleton]
        refine and_congr_right fun _ => ⟨fun h => h a (Or.inl rfl) b (Or.inr rfl),?_⟩
        rintro h v (rfl | rfl) w (rfl | rfl)
        all_goals first | rfl | exact h | exact h.symm
      rw [hfilter]
      exact equal_colours a b hne
  have hsum : 2*(∑ c ∈ C, (internal E c).card) = C.card*E.card := by
    calc
      _ = 2*(∑ c ∈ C, ∑ e ∈ E, if mono e c then (1 : ℕ) else 0) := by
        simp [internal,mono,sum_boole]
      _ = 2*(∑ e ∈ E, ∑ c ∈ C, if mono e c then (1 : ℕ) else 0) := by rw [sum_comm]
      _ = 2*(∑ e ∈ E, (C.filter (mono e)).card) := by
        apply congrArg (2*·)
        exact sum_congr rfl (fun e _ => sum_boole (R := ℕ) (mono e) C)
      _ = ∑ e ∈ E, 2*(C.filter (mono e)).card := mul_sum _ _ _
      _ = _ := by rw [sum_congr rfl he]; simp [Nat.mul_comm]
  obtain ⟨c,_,hc⟩ := exists_min_image C (fun c => (internal E c).card)
    ⟨fun _ => false,mem_univ _⟩
  have h := sum_le_sum (fun c' h => hc c' h)
  simp only [sum_const,nsmul_eq_mul] at h
  change C.card*(internal E c).card ≤ _ at h
  have h' := Nat.mul_le_mul_left 2 h
  rw [hsum] at h'
  have hm : C.card*(2*(internal E c).card) ≤ C.card*E.card := by
    simpa only [Nat.mul_left_comm] using h'
  exact ⟨c,Nat.le_of_mul_le_mul_left hm (card_pos.mpr ⟨fun _ => false,mem_univ _⟩)⟩

#print axioms half_cut

private theorem xor_eq_iff (a b u v : Bool) :
    (Bool.xor a u = Bool.xor b v) ↔ (if a = b then u = v else u ≠ v) := by
  cases a <;> cases b <;> cases u <;> cases v <;> decide

/-- Flip prescribed two-colourings independently in each block. An edge
inside a block is forced to cross, while each inter-block edge is internal
in exactly half the flips. -/
theorem half_cut_with_blocks (E F : Finset (Sym2 V)) (hF : F ⊆ E)
    {B : Type*} [Fintype B] [DecidableEq B] (block : V → B) (colour : V → Bool)
    (forced : ∀ a b, s(a,b) ∈ F → block a = block b ∧ colour a ≠ colour b)
    (cross : ∀ a b, s(a,b) ∈ E → s(a,b) ∉ F → block a ≠ block b) :
    ∃ c : V → Bool, 2 * (internal E c).card + F.card ≤ E.card := by
  classical
  let C := (univ : Finset (B → Bool))
  let cut (c : B → Bool) (v : V) := Bool.xor (colour v) (c (block v))
  let mono (e : Sym2 V) (c : B → Bool) := e ∈ internal E (cut c)
  have hfreq (e : Sym2 V) (he : e ∈ E) :
      2 * (C.filter (mono e)).card = if e ∈ F then 0 else C.card := by
    induction e using Sym2.inductionOn with
    | _ a b =>
      have hmem (c : B → Bool) : mono s(a,b) c ↔ cut c a = cut c b := by
        simp only [mono, mem_internal_pair, he, true_and]
      by_cases hf : s(a,b) ∈ F
      · have ⟨hb, hc⟩ := forced a b hf
        have hnone (c : B → Bool) : ¬ mono s(a,b) c := by
          rw [hmem]
          change Bool.xor (colour a) (c (block a)) ≠ Bool.xor (colour b) (c (block b))
          simp [hb, hc]
        simp [hf, filter_false_of_mem (fun c _ => hnone c)]
      · rw [ite_eq_right hf]
        have hb := cross a b he hf
        by_cases hc : colour a = colour b
        · have hfilter : C.filter (mono s(a,b)) = C.filter (fun c => c (block a) = c (block b)) := by
            ext c
            simp [hmem, cut, hc]
          rw [hfilter]
          exact equal_colours (block a) (block b) hb
        · have hfilter : C.filter (mono s(a,b)) = C.filter (fun c => ¬ c (block a) = c (block b)) := by
            ext c
            simp [hmem, cut, xor_eq_iff, hc]
          rw [hfilter]
          have h := equal_colours (block a) (block b) hb
          have hsplit := card_filter_add_card_filter_not (s := C) (fun c => c (block a) = c (block b))
          change 2*(C.filter fun c => c (block a) = c (block b)).card = C.card at h
          omega
  have hsum : 2 * (∑ c ∈ C, (internal E (cut c)).card) = C.card * (E \ F).card := by
    calc
      _ = 2 * (∑ c ∈ C, ∑ e ∈ E, if mono e c then (1 : ℕ) else 0) := by
        congr 1
        apply sum_congr rfl
        intro c _
        rw [sum_boole]
        congr 1
        ext e
        simp only [mem_filter, mono, internal]
        tauto
      _ = ∑ e ∈ E, 2 * (C.filter (mono e)).card := by
        rw [sum_comm, mul_sum]
        exact sum_congr rfl (fun e _ => congrArg (2*·) (sum_boole (R := ℕ) (mono e) C))
      _ = _ := by
        rw [sum_congr rfl hfreq]
        have hfilter : (∑ x ∈ E, if x ∈ F then 0 else C.card) =
            ∑ x ∈ E, if x ∉ F then C.card else 0 := by
          apply sum_congr rfl
          intro e _
          by_cases hef : e ∈ F <;> simp [hef]
        rw [hfilter, ← sum_filter, ← sdiff_eq_filter, sum_const, nsmul_eq_mul, Nat.mul_comm]
        rfl
  obtain ⟨c, _, hc⟩ := exists_min_image C (fun c => (internal E (cut c)).card)
    ⟨fun _ => false, mem_univ _⟩
  have h := sum_le_sum (fun c' h => hc c' h)
  simp only [sum_const, nsmul_eq_mul] at h
  change C.card * (internal E (cut c)).card ≤ (∑ c' ∈ C, (internal E (cut c')).card) at h
  have h' := Nat.mul_le_mul_left 2 h
  rw [hsum] at h'
  have hm : C.card * (2 * (internal E (cut c)).card) ≤ C.card * (E \ F).card := by
    simpa only [Nat.mul_left_comm] using h'
  have hk := Nat.le_of_mul_le_mul_left hm (card_pos.mpr ⟨fun _ => false, mem_univ _⟩)
  exact ⟨cut c, (Nat.add_le_add_right hk F.card).trans_eq (card_sdiff_add_card_eq_card hF)⟩

#print axioms half_cut_with_blocks

end TuzaSplit.HalfCut
