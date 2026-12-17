/-
SPDX-License-Identifier: Apache-2.0
Second cover using one block of high request degree and the cheaper
of two local spoke bounds at each host.
-/
import PowerAverage
import Heavy

namespace TuzaSplit.Power
open Finset SplitResidual Metrics Blocks MergePairs Movable
open scoped Sym2
noncomputable section
variable {K I : Type*} [DecidableEq K] [Fintype K] [DecidableEq I] [Fintype I]
variable {N : I → Finset K} {M : I → Finset (Sym2 K)}

/-- The extra cost of the common block is at most the square of the
number of requests divided by the square of the threshold. -/
private theorem block_price (D : Finset (Sym2 K)) (hd : D ⊆ cliqueEdges)
    (L : ℕ) (hl : 0 < L) :
    ((pairs (Heavy.high D L)).card : ℝ)/2 ≤ (D.card:ℝ)^2/(L:ℝ)^2 := by
  let H := Heavy.high D L
  have ps : 2*(pairs H).card ≤ H.card^2 := by
    rw [pairs_count,pow_two]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have ha : 2*((pairs H).card:ℝ) ≤ (H.card:ℝ)^2 := by exact_mod_cast ps
  have hb : (H.card:ℝ)*L ≤ 2*(D.card:ℝ) := by exact_mod_cast Heavy.size D L hd
  have hc := pow_le_pow_left₀ (by positivity) hb 2
  have he := mul_le_mul_of_nonneg_right ha (sq_nonneg (L:ℝ))
  apply (le_div_iff₀ (by positivity : (0:ℝ) < (L:ℝ)^2)).mpr
  change ((pairs H).card:ℝ)/2*(L:ℝ)^2 ≤ _
  linarith only [hc,he]

private theorem local_choice (hM : HostPacking N M)
    (hm : ∀ X, HostPacking N X → total X ≤ total M)
    (L : ℕ) (i : I) (a : ℝ)
    (hc : ∃ V : Finset K, (V.card:ℝ) ≤ (M i).card + a ∧
      ∀ u ∈ N i, ∀ v ∈ N i, u ≠ v → s(u,v) ∉ available N M → u ∈ V ∨ v ∈ V) :
    ∃ W : (Option K → Bool) → Finset K,
      (∀ f, hits N (available N M) i
          (paint (Heavy.block (available N M) L) (fun _ => false) f) (W f)) ∧
      avg (fun f => ((W f).card:ℝ)) ≤ (M i).card + min ((L:ℝ)/2) a := by
  let c := paint (Heavy.block (available N M) L) (fun _ => false)
  have pos : (0:ℝ) < Fintype.card (Option K → Bool) := by positivity
  rcases le_total ((L:ℝ)/2) a with ha|ha
  · rw [min_eq_left ha]
    obtain ⟨b,hb⟩ := spoke_avg (Heavy.anchor hM hm L i)
    refine ⟨fun f => votes (N i) (c f) (b f),?_,?_⟩
    · intro f u hu v hv _ _ diff
      by_cases h : c f u = b f
      · exact Or.inr (mem_filter.mpr ⟨hv,fun e => diff (h.trans e.symm)⟩)
      exact Or.inl (mem_filter.mpr ⟨hu,h⟩)
    · have avgBound : avg (fun f => ((votes (N i) (c f) (b f)).card:ℝ)) ≤
          (((M i).card + L/2 : ℕ):ℝ) := by
        unfold avg
        apply (div_le_iff₀ pos).mpr
        rw [mul_comm]
        dsimp only [c]
        exact_mod_cast hb
      have half : (((L/2:ℕ):ℝ))*2 ≤ L := by exact_mod_cast Nat.div_mul_le_self L 2
      rw [Nat.cast_add] at avgBound
      exact avgBound.trans (add_le_add_right (by linarith only [half]) _)
  · rw [min_eq_right ha]
    obtain ⟨V,sz,cover⟩ := hc
    refine ⟨fun _ => V,fun _ u hu v hv ne edge _ => cover u hu v hv ne edge,?_⟩
    unfold avg
    rw [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ pos.ne']
    exact sz

/-- A high-degree lock and a separate cover of all nonrequested pairs
give two alternatives for each host. Choose the cheaper in expectation. -/
theorem second (hM : HostPacking N M)
    (hm : ∀ X, HostPacking N X → total X ≤ total M)
    (L : ℕ) (hl : 0 < L) (cost : I → ℝ)
    (hcost : ∀ i, ∃ V : Finset K, (V.card:ℝ) ≤ (M i).card + cost i ∧
      ∀ u ∈ N i, ∀ v ∈ N i, u ≠ v → s(u,v) ∉ available N M → u ∈ V ∨ v ∈ V) :
    (tau N:ℝ) ≤ ((Fintype.card K).choose 2:ℝ)/2 + total M + (available N M).card +
      ((available N M).card:ℝ)^2/(L:ℝ)^2 + ∑ i, min ((L:ℝ)/2) (cost i) := by
  classical
  let D := available N M
  let P := pairs (Heavy.high D L)
  let b := Heavy.block D L
  let c := paint b (fun _ => false)
  have hd : D ⊆ cliqueEdges := fun _ he => bases_subset hM (mem_filter.mp he).1
  choose W hw bound using fun i => local_choice hM hm L i (cost i) (hcost i)
  have base := locked_cost b P (Heavy.pairs_subset _) (Heavy.fixed D L)
  have sp := sum_le_sum (s:=univ) (fun i _ => bound i)
  rw [sum_add_distrib,← Nat.cast_sum] at sp
  have initial := avg_cover N D c W hw
  have m := mono_avg D c
  have p := block_price D hd L hl
  dsimp only [c,b,P,D,total] at *
  linarith only [initial,m,base,p,sp]

#print axioms second
end
end TuzaSplit.Power
