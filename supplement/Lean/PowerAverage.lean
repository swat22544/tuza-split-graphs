/-
SPDX-License-Identifier: Apache-2.0
Averaging covers with a prepaid set of clique edges.
Assembly adapted from Blocks.assembly and Traverso Gianini's SplitResidual.
-/
import MainFive
import Mathlib.Analysis.Real.Sqrt

namespace TuzaSplit.Power
open Finset SplitResidual Metrics Blocks MergePairs Movable
open scoped Sym2
noncomputable section
variable {K I B : Type*} [DecidableEq K] [Fintype K] [DecidableEq I] [Fintype I]
  [DecidableEq B] [Fintype B]

def hits (N : I → Finset K) (E : Finset (Sym2 K)) (i : I) (c : K → Bool) (W : Finset K) :=
  ∀ u ∈ N i, ∀ v ∈ N i, u ≠ v → s(u,v) ∉ E → c u ≠ c v → u ∈ W ∨ v ∈ W

theorem assemble (N : I → Finset K) (E : Finset (Sym2 K)) (c : K → Bool)
    (W : I → Finset K) (hw : ∀ i, hits N E i c (W i)) :
    tau N ≤ E.card + (internal (cliqueEdges \ E) c).card + ∑ i, (W i).card := by
  classical
  let B : Finset (Edge K I) := (E ∪ internal (cliqueEdges \ E) c).map baseEmbed
  let A := univ.biUnion (fun i => (W i).image fun v => (Sum.inr (i,v) : Edge K I))
  have base {u v : K} (he : s(u,v) ∈ (cliqueEdges : Finset (Sym2 K)))
      (hs : s(u,v) ∈ E ∨ c u = c v) : (Sum.inl s(u,v) : Edge K I) ∈ B ∪ A := by
    refine mem_union_left _ (mem_map.mpr ⟨s(u,v),?_,rfl⟩)
    by_cases h : s(u,v) ∈ E
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_internal_pair.mpr ⟨mem_sdiff.mpr ⟨he,h⟩,hs.resolve_left h⟩)
  have cv : Covers N (B ∪ A) := by
    intro T hT
    rcases hT with ⟨U,⟨hU,u,v,w,_,_,_,rfl⟩,rfl⟩ | ⟨i,e,he,rfl⟩
    · have buy (x y : K) (hxy : s(x,y) ∈ SplitResidual.pure u v w) (eq : c x = c y) :
          ∃ e ∈ (SplitResidual.pure u v w).map (baseEmbed : Sym2 K ↪ Edge K I), e ∈ B ∪ A :=
        ⟨Sum.inl s(x,y),mem_map.mpr ⟨_,hxy,rfl⟩,base (hU hxy) (.inr eq)⟩
      cases hu : c u <;> cases hv : c v <;> cases hw' : c w <;>
        first
        | exact buy u v (by simp [SplitResidual.pure]) (hu.trans hv.symm)
        | exact buy u w (by simp [SplitResidual.pure]) (hu.trans hw'.symm)
        | exact buy v w (by simp [SplitResidual.pure]) (hv.trans hw'.symm)
    · induction e using Sym2.inductionOn with
      | _ u v =>
        obtain ⟨hb,hx⟩ := mem_filter.mp he
        by_cases h : s(u,v) ∈ E ∨ c u = c v
        · exact ⟨Sum.inl s(u,v),mem_insert_self _ _,base hb h⟩
        push Not at h
        have spoke (a : K) (ha : a ∈ s(u,v).toFinset) (hin : a ∈ W i) :
            ∃ e ∈ hostTriangle i s(u,v), e ∈ B ∪ A :=
          ⟨Sum.inr (i,a), mem_insert_of_mem (mem_image_of_mem _ ha),
           mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ hin⟩)⟩
        have hu : u ∈ s(u,v).toFinset := by simp [Sym2.toFinset_mk_eq]
        have hv : v ∈ s(u,v).toFinset := by simp [Sym2.toFinset_mk_eq]
        exact (hw i u (hx hu) v (hx hv) (fun e => h.2 (congrArg c e)) h.1 h.2).elim
          (spoke u hu) (spoke v hv)
  refine (cover_bound cv).trans ((card_union_le B A).trans (Nat.add_le_add ?_ ?_))
  · unfold B
    rw [card_map]
    exact card_union_le _ _
  · exact card_biUnion_le.trans (sum_le_sum fun i _ => card_image_le)

def avg {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card Ω

theorem avg_cover (N : I → Finset K) (E : Finset (Sym2 K)) (c : (B → Bool) → K → Bool)
    (W : I → (B → Bool) → Finset K) (hw : ∀ i f, hits N E i (c f) (W i f)) :
    (tau N : ℝ) ≤ E.card + avg (fun f => ((internal (cliqueEdges \ E) (c f)).card : ℝ)) +
      ∑ i, avg (fun f => ((W i f).card : ℝ)) := by
  have h (f : B → Bool) : (tau N : ℝ) ≤ E.card +
      ((internal (cliqueEdges \ E) (c f)).card : ℝ) + ∑ i, ((W i f).card : ℝ) := by
    exact_mod_cast assemble N E (c f) (fun i => W i f) (fun i => hw i f)
  have H := sum_le_sum (s:=univ) (fun f _ => h f)
  rw [sum_const,nsmul_eq_mul,card_univ,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,
      card_univ,sum_comm (s:=univ) (t:=univ) (f:=fun f i => ((W i f).card : ℝ))] at H
  unfold avg
  rw [← sum_div]
  have nn : (0:ℝ) < Fintype.card (B → Bool) := by positivity
  field_simp
  linarith

-- The next double count adapts HalfCut.half_cut by J. P. Traverso Gianini.
section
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

theorem plain_avg (E : Finset (Sym2 V)) (hE : E ⊆ cliqueEdges) :
    2*avg (fun f : V → Bool => ((internal E f).card : ℝ)) ≤ E.card := by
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
  have H : 2*(∑ c : V → Bool, ((internal E c).card:ℝ)) =
      (Fintype.card (V → Bool) : ℝ)*E.card := by
    dsimp [C] at hsum
    exact_mod_cast hsum
  unfold avg
  rw [← mul_div_assoc, H,mul_div_cancel_left₀ _ (by positivity)]
end

theorem mono_avg (D : Finset (Sym2 K)) (c : (B → Bool) → K → Bool) :
    avg (fun f => ((internal (cliqueEdges \ D) (c f)).card : ℝ)) ≤
      avg (fun f => ((internal cliqueEdges (c f)).card : ℝ)) := by
  unfold avg
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun f _ => Nat.cast_le.mpr (card_le_card ?_)
  intro e he
  exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp he).1).1,(mem_filter.mp he).2⟩

theorem locked_cost (f : K → B) (P : Finset (Sym2 K))
    (hp : P ⊆ cliqueEdges)
    (hf : ∀ u v, s(u,v) ∈ (cliqueEdges : Finset (Sym2 K)) → f u = f v → s(u,v) ∈ P) :
    2*avg (fun b => ((internal cliqueEdges (paint f (fun _ => false) b)).card:ℝ)) ≤
      ((Fintype.card K).choose 2:ℝ) + P.card := by
  have H := Blocks.base_avg f (fun _ => false) P ∅ hp (empty_subset _) (by simp)
    (fun u v h e _ => hf u v h e)
  rw [card_empty,zero_mul,add_zero,ResidualGraph.card_cliqueEdges] at H
  unfold avg
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (by positivity)).mpr
  dsimp only
  exact_mod_cast H

end
end TuzaSplit.Power
