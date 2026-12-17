/-
SPDX-License-Identifier: Apache-2.0
Neighbourhood-dependent two-colourings and a residual cut theorem.
-/
import ResidualDensity
import NeighbourScore
import BiasedCut

namespace TuzaSplit.RootThree
open Finset SimpleGraph SplitResidual Metrics ResidualGraph ResidualCount NeighbourScore
open scoped Sym2
noncomputable section
variable {K I : Type*} [DecidableEq K] [Fintype K] [DecidableEq I] [Fintype I]

/-- A one-parameter upper bound on the minimum number of internal edges. -/
theorem cut_family (G : SimpleGraph K) [DecidableRel G.Adj] (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 2) :
    ∃ c : K → Bool,
      2*(Fintype.card K:ℝ)*(internal G.edgeFinset c).card + a*score G ≤
      2*(Fintype.card K:ℝ)*G.edgeFinset.card + 3*a^2*(G.cliqueFinset 3).card := by
  classical
  have he : G.edgeFinset ⊆ cliqueEdges := fun e h =>
    mem_filter.mpr ⟨mem_univ _,G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp h)⟩
  obtain ⟨c,_,low⟩ := exists_min_image univ (fun c => (internal G.edgeFinset c).card)
    ⟨fun _ => false,mem_univ _⟩
  have each (v : K) : 2*((internal G.edgeFinset c).card:ℝ) ≤ G.edgeFinset.card +
      ∑ e ∈ G.edgeFinset, edgeProduct (weight G a v) e := by
    have hw (u : K) : |weight G a v u| ≤ 1 := by
      unfold weight
      split
      · rw [abs_le]; constructor <;> linarith
      · norm_num
    obtain ⟨d,hd⟩ := BiasedCut.biased_cut G.edgeFinset he (weight G a v) hw
    have hh : ((internal G.edgeFinset c).card:ℝ) ≤ (internal G.edgeFinset d).card :=
      Nat.cast_le.mpr (low d (mem_univ _))
    exact (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)).trans hd
  have H := sum_le_sum (s:=univ) fun v _ => each v
  rw [sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_univ,
    NeighbourScore.identity] at H
  exact ⟨c,by linarith only [H]⟩

theorem cut_bound (G : SimpleGraph K) [DecidableRel G.Adj] :
    ∃ c : K → Bool, (Fintype.card K:ℝ)*(internal G.edgeFinset c).card + score G / Real.sqrt 3 ≤
      (Fintype.card K:ℝ)*G.edgeFinset.card + 2*(G.cliqueFinset 3).card := by
  have s : 1 ≤ Real.sqrt 3 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have eq : 3*(2/Real.sqrt 3)^2 = 4 := by
    rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  obtain ⟨c,h⟩ := cut_family G (2/Real.sqrt 3) (by positivity)
    ((div_le_iff₀ (by positivity)).mpr (by linarith))
  rw [eq] at h
  rw [div_mul_eq_mul_div,mul_div_assoc] at h
  exact ⟨c,by linarith only [h]⟩

theorem score_cut {E : Finset (Sym2 K)} (he : E ⊆ cliqueEdges)
    {ρ : ℕ} (hm : ∀ Q, PurePacking E Q → Q.card ≤ ρ)
    (hs : 3*(Fintype.card K)^2*E.card^2 ≤ (score (graph E))^2) :
    ∃ c : K → Bool, (internal E c).card ≤ 2*ρ := by
  classical
  by_cases hn : Fintype.card K = 0
  · have em : E.card ≤ (cliqueEdges : Finset (Sym2 K)).card := card_le_card he
    rw [card_cliqueEdges,hn] at em
    refine ⟨fun _ => false,?_⟩
    exact (card_le_card (filter_subset _ E)).trans (em.trans (by simp))
  obtain ⟨c,h⟩ := cut_bound (graph E)
  rw [edgeFinset_eq he] at h
  have s : (Fintype.card K:ℝ)*E.card ≤ score (graph E) / Real.sqrt 3 := by
    apply (le_div_iff₀ (by positivity)).mpr
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    have ha : 3*(Fintype.card K:ℝ)^2*(E.card:ℝ)^2 ≤ (score (graph E):ℝ)^2 := by exact_mod_cast hs
    linarith only [ha]
  have t : (((graph E).cliqueFinset 3).card:ℝ) ≤ (Fintype.card K:ℝ)*ρ := by
    exact_mod_cast cyclic hm
  have b : ((internal E c).card:ℝ) ≤ 2*ρ := by
    apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card K:ℝ) by positivity)
    linarith only [t,s,h]
  exact ⟨c,by exact_mod_cast b⟩

theorem dense_cut_root {E : Finset (Sym2 K)} (he : E ⊆ cliqueEdges)
    {ρ : ℕ} (hm : ∀ Q, PurePacking E Q → Q.card ≤ ρ)
    (hd : 3*(Fintype.card K)^4 ≤ 16*E.card^2) :
    ∃ c : K → Bool, (internal E c).card ≤ 2*ρ := by
  by_cases hn : Fintype.card K = 0
  · apply score_cut he hm
    simp [hn]
  apply score_cut he hm
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (Nat.pos_of_ne_zero hn) (n:=2))
  have h := Nat.pow_le_pow_left (cauchy_edges he) 2
  nlinarith only [h,
    Nat.mul_le_mul_right (E.card^2) hd]

theorem bipartize (G : SimpleGraph K) [DecidableRel G.Adj]
    (hd : 3*(Fintype.card K)^4 ≤ 16*G.edgeFinset.card^2) :
    ∃ c : K → Bool, (internal G.edgeFinset c).card ≤ 2*packingNumber G := by
  have he : G.edgeFinset ⊆ cliqueEdges := fun _ h =>
    mem_filter.mpr ⟨mem_univ _,G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp h)⟩
  exact dense_cut_root he (packingNumber_spec G).2 hd

theorem split_score {N : I → Finset K} {M} (hM : HostPacking N M)
    (hm : total M = hostNumber N)
    (hs : let E := cliqueEdges \ bases M
          3*(Fintype.card K)^2*E.card^2 ≤ (score (graph E))^2) :
    tau N ≤ 2*nu N := by
  obtain ⟨c,h⟩ := score_cut sdiff_subset (residual_packing hM hm) hs
  have maxM : ∀ X, HostPacking N X → total X ≤ total M := by
    obtain ⟨X,hX,hx,he⟩ := hostNumber_spec N
    intro Y hY
    exact (hx Y hY).trans_eq (he.trans hm.symm)
  obtain ⟨C,hC,cs⟩ := Movable.improved_cover hM maxM c
  have pay := cover_bound hC
  have := host_le_nu hM
  omega

theorem split_density (N : I → Finset K)
    (hd : 3*(Fintype.card K)^4 ≤ 16*((Fintype.card K).choose 2 - hostNumber N)^2) :
    tau N ≤ 2*nu N := by
  obtain ⟨M,hM,hm,e⟩ := hostNumber_spec N
  have eq := card_sdiff_add_card_eq_card (bases_subset hM)
  rw [card_bases hM,card_cliqueEdges,e] at eq
  rw [show (Fintype.card K).choose 2 - hostNumber N = (cliqueEdges \ bases M).card by omega] at hd
  obtain ⟨c,h⟩ := dense_cut_root sdiff_subset (residual_packing hM e) hd
  obtain ⟨C,hC,cs⟩ := Movable.improved_cover hM hm c
  have pay := cover_bound hC
  have := host_le_nu hM
  omega

end
end TuzaSplit.RootThree
