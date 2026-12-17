/-
SPDX-License-Identifier: Apache-2.0

Strengthening the density bound via a near-perfect matching in the
high minimum degree case and a variance correction in the other case.
-/
import ResidualDensity

namespace TuzaSplit.ResidualCount
open Finset SimpleGraph SplitResidual ResidualGraph Metrics Movable
open scoped Sym2
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]

private def moved (f : V → V) := univ.filter (fun v => f v ≠ v)

private def admissible (G : SimpleGraph V) (f : V → V) :=
  Function.Involutive f ∧ ∀ v, f v ≠ v → G.Adj v (f v)

/-- A maximum matching leaves at most one vertex unmatched if the
minimum degree is greater than half the order. -/
private theorem pairing (G : SimpleGraph V) [DecidableRel G.Adj]
    (hd : ∀ v, Fintype.card V < 2 * G.degree v) :
    ∃ f, admissible G f ∧ Fintype.card V ≤ (moved f).card + 1 := by
  classical
  have hid : admissible G id := ⟨fun _ => rfl, fun _ h => (h rfl).elim⟩
  obtain ⟨f,hf,hm⟩ := exists_max_image (univ.filter (admissible G))
    (fun f => (moved f).card) ⟨id,mem_filter.mpr ⟨mem_univ _,hid⟩⟩
  obtain ⟨inv,adj⟩ := (mem_filter.mp hf).2
  have improve (g : V → V) (hg : admissible G g) (incl : ∀ w, f w ≠ w → g w ≠ w)
      (x : V) (fx : f x = x) (gx : g x ≠ x) : False := by
    have sub : moved f ⊂ moved g := by
      refine ⟨fun w hw => mem_filter.mpr ⟨mem_univ _,incl w (mem_filter.mp hw).2⟩,?_⟩
      intro h
      exact (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ x,gx⟩))).2 fx
    exact (card_lt_card sub).not_ge (hm g (mem_filter.mpr ⟨mem_univ _,hg⟩))
  have taken (x u : V) (fx : f x = x) (h : G.Adj x u) : f u ≠ u := by
    intro fu
    let g (w : V) := if w = x then u else if w = u then x else f w
    have gx : g x = u := by simp [g]
    have gu : g u = x := by simp [g,h.ne.symm]
    have other (w : V) (a : w ≠ x) (b : w ≠ u) : g w = f w := by simp [g,a,b]
    apply improve g _ _ x fx (gx ▸ h.ne.symm)
    · constructor
      · intro w
        by_cases a : w = x
        · rw [a,gx,gu]
        by_cases b : w = u
        · rw [b,gu,gx]
        rw [other w a b,other _ (by rw [← fx]; exact inv.injective.ne a)
          (by rw [← fu]; exact inv.injective.ne b),inv w]
      · intro w hw
        by_cases a : w = x
        · rwa [a,gx]
        by_cases b : w = u
        · rw [b,gu]; exact h.symm
        rw [other w a b] at hw ⊢
        exact adj w hw
    · intro w hw
      rw [other w (by rintro rfl; contradiction) (by rintro rfl; contradiction)]
      exact hw
  have unique (x y : V) (fx : f x = x) (fy : f y = y) : x = y := by
    by_contra xy
    have big : ((G.neighborFinset x) ∩ ((G.neighborFinset y).image f)).Nonempty := by
      have hu := card_union_add_card_inter (G.neighborFinset x) ((G.neighborFinset y).image f)
      rw [card_image_of_injective _ inv.injective,card_neighborFinset_eq_degree,
        card_neighborFinset_eq_degree] at hu
      have le := card_le_univ (G.neighborFinset x ∪ (G.neighborFinset y).image f)
      have := hd x
      have := hd y
      exact card_pos.mp (by omega)
    obtain ⟨v,hv⟩ := big
    obtain ⟨hxv,hv'⟩ := mem_inter.mp hv
    obtain ⟨u,hyu,fu⟩ := mem_image.mp hv'
    rw [mem_neighborFinset] at hxv hyu
    have fv : f v = u := by rw [← fu,inv u]
    have uv : u ≠ v := by exact fun h => taken y u fy hyu (fu.trans h.symm)
    have xu : x ≠ u := by rintro rfl; exact hxv.ne (fx.symm.trans fu)
    have yv : y ≠ v := by rintro rfl; exact hyu.ne (fy.symm.trans fv)
    have xv := hxv.ne
    have yu := hyu.ne
    let g (w : V) := if w = x then v else if w = v then x else
      if w = y then u else if w = u then y else f w
    have gx : g x = v := by simp [g]
    have gv : g v = x := by simp [g,xv.symm]
    have gy : g y = u := by simp [g,Ne.symm xy,yv]
    have gu : g u = y := by simp [g,xu.symm,uv,yu.symm]
    have other (w : V) (a : w ≠ x) (b : w ≠ v) (c : w ≠ y) (d : w ≠ u) :
        g w = f w := by simp [g,a,b,c,d]
    apply improve g _ _ x fx (by rw [gx]; exact xv.symm)
    · constructor
      · intro w
        by_cases a : w = x
        · rw [a,gx,gv]
        by_cases b : w = v
        · rw [b,gv,gx]
        by_cases c : w = y
        · rw [c,gy,gu]
        by_cases d : w = u
        · rw [d,gu,gy]
        rw [other w a b c d,other _ (by rw [← fx]; exact inv.injective.ne a)
          (by rw [← fu]; exact inv.injective.ne d)
          (by rw [← fy]; exact inv.injective.ne c)
          (by rw [← fv]; exact inv.injective.ne b),inv w]
      · intro w hw
        by_cases a : w = x
        · rwa [a,gx]
        by_cases b : w = v
        · rw [b,gv]; exact hxv.symm
        by_cases c : w = y
        · rwa [c,gy]
        by_cases d : w = u
        · rw [d,gu]; exact hyu.symm
        rw [other w a b c d] at hw ⊢
        exact adj w hw
    · intro w hw
      by_cases b : w = v
      · rw [b,gv]; exact xv
      by_cases d : w = u
      · rw [d,gu]; exact yu
      rw [other w (by rintro rfl; contradiction) b (by rintro rfl; contradiction) d]
      exact hw
  refine ⟨f,⟨inv,adj⟩,?_⟩
  have le : (univ \ moved f).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    simp [moved] at hx hy
    exact unique x y hx hy
  have eq := card_sdiff_add_card_eq_card (subset_univ (moved f))
  rw [card_univ] at eq
  omega

/-- Force the two ends of each matched pair to receive opposite colours. -/
theorem dense_cut {E : Finset (Sym2 V)} (hE : E ⊆ cliqueEdges)
    (hd : ∀ v, Fintype.card V < 2 * (graph E).degree v) :
    ∃ c : V → Bool, 4 * (internal E c).card + Fintype.card V ≤ 2 * E.card + 1 := by
  classical
  obtain ⟨f,⟨inv,adj⟩,many⟩ := pairing (graph E) hd
  let idx := Fintype.equivFin V
  let block (v : V) := s(v,f v)
  let F := (moved f).image block
  let colour (v : V) := decide (idx v < idx (f v))
  have sub : F ⊆ E := by
    intro e he
    obtain ⟨v,hv,rfl⟩ := mem_image.mp he
    exact (adj v (mem_filter.mp hv).2).1
  have mate (a b : V) (he : s(a,b) ∈ F) : f a = b := by
    obtain ⟨v,_,h⟩ := mem_image.mp he
    rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · exact inv _
  have ne (a b : V) (he : s(a,b) ∈ E) : a ≠ b :=
    Sym2.mk_isDiag_iff.not.mp (mem_filter.mp (hE he)).2
  have forced (a b : V) (he : s(a,b) ∈ F) :
      block a = block b ∧ colour a ≠ colour b := by
    have ha := mate a b he
    have hb : f b = a := by rw [← ha,inv a]
    constructor
    · simp only [block,ha,hb]
      exact Sym2.eq_swap
    · rcases lt_or_gt_of_ne (idx.injective.ne (ne a b (sub he))) with h | h
      · simp [colour,ha,hb,h,not_lt_of_ge h.le]
      · simp [colour,ha,hb,h,not_lt_of_ge h.le]
  have cross (a b : V) (he : s(a,b) ∈ E) (hn : s(a,b) ∉ F) :
      block a ≠ block b := by
    intro eq
    rcases Sym2.eq_iff.mp eq with h|h
    · exact ne a b he h.1
    · apply hn
      have fa := h.2
      exact mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,by rw [fa]; exact (ne a b he).symm⟩,
        by simp only [block,fa]⟩
  obtain ⟨c,hc⟩ := HalfCut.half_cut_with_blocks E F sub block colour forced cross
  have hs : moved f ⊆ F.biUnion Sym2.toFinset := by
    intro v hv
    exact mem_biUnion.mpr ⟨block v,mem_image_of_mem _ hv,by simp [block]⟩
  have cnt (e) (he : e ∈ F) : e.toFinset.card = 2 :=
    Sym2.card_toFinset_of_not_isDiag e (mem_filter.mp (hE (sub he))).2
  have bound := (card_le_card hs).trans card_biUnion_le
  rw [sum_congr rfl cnt, sum_const, smul_eq_mul] at bound
  exact ⟨c,by omega⟩

omit [DecidableEq V] in
/-- Keeping a single degree separate in Cauchy-Schwarz. -/
theorem variance (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    let n := Fintype.card V
    let m := G.edgeFinset.card
    let d := G.degree v
    4*m^2*n + 4*m^2 + n^2*d^2 ≤ n^2*score G + 4*m*n*d := by
  classical
  let U := (univ : Finset V).erase v
  have h := sq_sum_le_card_mul_sum_sq (s := U) (f := fun w => G.degree w)
  rw [Nat.cast_id] at h
  have d1 : ∑ w ∈ U, G.degree w + G.degree v = 2 * G.edgeFinset.card := by
    rw [sum_erase_add _ _ (mem_univ v), G.sum_degrees_eq_twice_card_edges]
  have d2 : ∑ w ∈ U, G.degree w ^ 2 + G.degree v ^ 2 = score G := by
    exact sum_erase_add _ _ (mem_univ v)
  have du : U.card + 1 = Fintype.card V := by
    rw [← card_univ]
    exact card_erase_add_one (mem_univ _)
  have hi : 4*G.edgeFinset.card^2 + score G + Fintype.card V * G.degree v ^ 2 ≤
      Fintype.card V * score G + 4*G.edgeFinset.card*G.degree v := by
    nlinarith only [h,congrArg (fun t : ℕ => t^2) d1,congrArg (fun t : ℕ => t*G.degree v) d1,
      d2,congrArg (fun t : ℕ => t*U.card) d2,congrArg (fun t : ℕ => t*score G) du,
      congrArg (fun t : ℕ => t*G.degree v^2) du]
  dsimp only
  nlinarith only [Nat.mul_le_mul_left (Fintype.card V) hi, cauchy G]

/-- The interpolation parameter d measures how far the residual is below
seven sixteenths of the squared order. -/
private theorem peak_final (n h d x z r : ℕ) (hn : 2 ≤ n)
    (hc : 16*h + 8*n = n^2 + d) (hd : d ≤ 8*n)
    (he : 2*(z+4*r+h)+n = n^2) (hz : 48*z ≤ 7*d)
    (hx : 12*x ≤ 4*n+3) (hpos : 0 < x) :
    2*z + max 1 ((x-2)^2) < 2*h + n + 3 := by
  by_cases big : 13 ≤ n
  · have hr : 12 * max 1 (x-2) ≤ 4*n-21 := by omega
    have hp : max 1 ((x-2)^2) ≤ (max 1 (x-2))^2 :=
      max_le (Nat.one_le_pow _ _ (by omega)) (Nat.pow_le_pow_left (le_max_right _ _) _)
    have hq : 12^2 * max 1 ((x-2)^2) ≤ (4*n-21)^2 := by
      apply (Nat.mul_le_mul_left _ hp).trans
      rw [← mul_pow]
      exact Nat.pow_le_pow_left hr 2
    have hs : (4*n-21)^2 + 168*n = 16*n^2 + 441 := by
      have hx' : 4*n-21+21 = 4*n := by omega
      nlinarith only [hx',congrArg (fun t : ℕ => t^2) hx']
    have nn : 13*n ≤ n^2 := by nlinarith only [Nat.mul_le_mul_right n big]
    omega
  have hx4 : x ≤ 4 := by omega
  by_cases hx3 : x ≤ 3
  · have hp : (x-2)^2 ≤ 1 := Nat.pow_le_pow_left (show x-2 ≤ 1 by omega) 2
    interval_cases n <;> omega
  have hp : (x-2)^2 ≤ 4 := Nat.pow_le_pow_left (show x-2 ≤ 2 by omega) 2
  interval_cases n <;> omega

/-- If one vertex has degree at most n/2, the variance correction
recovers the loss from using a balanced cut. -/
private theorem low_degree (n h m r d z x S a : ℕ)
    (hn : 7 ≤ n) (he : 2*(m+h)+n = n^2) (hh : 16*h ≤ n^2)
    (ed : 7*n^2 = d+16*m) (ez : m = z+4*r) (hd : d ≤ 8*n)
    (hS : S ≤ 3*n*r+n*m) (hm : 16*m ≤ 7*n^2)
    (hx : 2*n*x + m ≤ n*z) (ha : 2*a ≤ n)
    (hv : 4*m^2*n + 4*m^2 + n^2*a^2 ≤ n^2*S + 4*m*n*a) :
    12*x ≤ 4*n+3 := by
  have c : n*(3*n-8) + 8*n*a ≤ 16*m := by
    rw [Nat.mul_sub]
    have h8 : n*8 ≤ n*(3*n) := Nat.mul_le_mul_left n (by omega)
    have hp := Nat.mul_le_mul_left n ha
    have hb : n*(3*n) + 8*n*a ≤ 16*m + n*8 := by nlinarith only [hp,he,hh]
    omega
  have square : n^2*(3*n-8)^2 + 256*m*n*a ≤ 256*m^2+64*n^2*a^2 := by
    have l : n*(3*n-8) ≤ 16*m-8*n*a := by omega
    have eq : 16*m-8*n*a + 8*n*a = 16*m := by omega
    nlinarith only [Nat.pow_le_pow_left l 2,congrArg (fun t : ℕ => t^2) eq,
      congrArg (fun t : ℕ => t*n*a) eq]
  have var : 48*n^3*z + n^2*(3*n-8)^2 ≤ 16*n*d*m := by
    nlinarith only [square,hv,Nat.mul_le_mul_left (n^2) hS,
      congrArg (fun t : ℕ => n^3*t) ez,congrArg (fun t : ℕ => n*m*t) ed]
  have l : 3*n^2 ≤ (3*n-8)^2 := by
    have eq : 3*n-8+8 = 3*n := by omega
    nlinarith only [eq,congrArg (fun t : ℕ => t^2) eq,hn,Nat.mul_le_mul_right n hn]
  have zle : 48*z ≤ 53*n := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by omega : 0 < n) (n := 3))
    nlinarith only [var,Nat.mul_le_mul_left (n^2) l,Nat.mul_le_mul_left (n*m) hd,
      Nat.mul_le_mul_left (n^2) hm]
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < n)
  nlinarith only [hx,Nat.mul_le_mul_left n zle,he,hh]

private theorem exact_cost (n h m r S t : ℕ) (hn : 2 ≤ n)
    (he : 2*(m+h)+n = n^2) (hh : 16*h ≤ n^2)
    (hS : S ≤ 3*n*r+n*m) (hC : 4*m^2 ≤ n*S)
    (hbal : 2*n*(2*r+t+1)+m ≤ n*m)
    (alt : 4*(2*r+t+1)+n ≤ 2*m+1 ∨
      ∃ a, 2*a ≤ n ∧ 4*m^2*n + 4*m^2 + n^2*a^2 ≤ n^2*S + 4*m*n*a) :
    4*m + Peak.penalty t + 1 < 2*(m+h) + 8*r + 4 + n := by
  let x := t+1
  have hpos : 0 < x := by omega
  have hx : 2*n*(x+2*r)+m ≤ n*m := by rwa [show x+2*r = 2*r+t+1 by omega]
  have hs : 4*m^2 ≤ n^2*m+3*n^2*r := by nlinarith only [hC,Nat.mul_le_mul_left n hS]
  have hn' : 0 < n := by omega
  have hnm : 4*r < m := by
    by_contra! h
    nlinarith only [hx, Nat.mul_le_mul_left n h, Nat.mul_pos hn' hpos]
  let z := m - 4*r
  have ez : m = z + 4*r := by unfold z; omega
  have hz : 0 < z := by omega
  have h1 : 3*n^2*z + 16*m*m ≤ 7*n^2*m := by
    nlinarith only [hs, congrArg (fun v : ℕ => n^2*v) ez]
  have hd' : 16*m < 7*n^2 := by
    by_contra! h
    nlinarith only [h1, Nat.mul_le_mul_right m h, Nat.mul_pos (Nat.pow_pos hn' (n := 2)) hz]
  let d := 7*n^2 - 16*m
  have ed : 7*n^2 = d + 16*m := by unfold d; omega
  have hc : 16*h + 8*n = n^2 + d := by omega
  have hd : d ≤ 8*n := by omega
  have h2 : 3*n^2*z ≤ d*m := by
    nlinarith only [h1, congrArg (fun v : ℕ => v*m) ed]
  have hz' : 48*z ≤ 7*d := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hn' (n := 2))
    nlinarith only [h2,Nat.mul_le_mul_left d hd'.le]
  have h3 : 2*n*x + m ≤ n*z := by
    nlinarith only [hx,congrArg (fun v : ℕ => n*v) ez]
  have hx' : 12*x ≤ 4*n+3 := by
    rcases alt with hcut|⟨a,ha,hv⟩
    · omega
    by_cases big : 7 ≤ n
    · exact low_degree n h m r d z x S a big he hh ed ez hd hS hd'.le h3 ha hv
    have h4 : 6*n^2*x+3*n*m ≤ d*m := by
      nlinarith only [Nat.mul_le_mul_left (3*n) h3,h2]
    have small : 96*x ≤ 35*n := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hn' (n := 2))
      nlinarith only [h4,Nat.mul_le_mul_right m hd,Nat.mul_le_mul_left n hd'.le]
    omega
  have hfin := peak_final n h d x z r hn hc hd (by rwa [← ez]) hz' hx' hpos
  have hp : Peak.penalty t ≤ max 1 ((x-2)^2) := by
    unfold Peak.penalty
    split
    · exact le_max_left _ _
    · rw [show t-1 = x-2 by omega]
      exact le_max_right _ _
  omega

variable {K I : Type*} [DecidableEq K] [Fintype K] [DecidableEq I] [Fintype I]

/-- Density criterion with no linear error term. -/
theorem density_exact (N : I → Finset K) (hh : 16*hostNumber N ≤ (Fintype.card K)^2) :
    tau N ≤ 2*nu N := by
  classical
  let n := Fintype.card K
  by_cases hn : 2 ≤ n
  · obtain ⟨M,hM,hm,ht⟩ := TreeOwner.maximal N
    have eq := host_eq hM hm
    let h := hostNumber N
    let E := (cliqueEdges : Finset (Sym2 K)) \ bases M
    let m := E.card
    let r := nu N - h
    let t := (available N M).card
    have he : E ⊆ cliqueEdges := sdiff_subset
    have eh : m + h = n.choose 2 := by
      have h0 := card_sdiff_add_card_eq_card (bases_subset hM)
      rwa [card_bases hM,card_cliqueEdges,eq] at h0
    have eh' : 2*(m+h)+n = n^2 := by rw [eh,Uniform.pairs,sq]
    have hnu : h+r = nu N := by exact Nat.add_sub_of_le (eq.symm.le.trans (host_le_nu hM))
    by_contra fail
    have lower (c : K → Bool) : 2*r + t + 1 ≤ (internal E c).card := by
      obtain ⟨C,hC,hcost⟩ := improved_cover hM hm c
      have hl := cover_bound hC
      change C.card + t ≤ 2*total M + (internal E c).card at hcost
      change total M = h at eq
      omega
    have hbal : 2*n*(2*r+t+1)+m ≤ n*m := by
      obtain ⟨c,hc⟩ := HalfCut.balanced_cut E he hn
      have h0 := (Nat.mul_le_mul_left (2*n) (lower c)).trans hc
      change 2*n*(2*r+t+1) ≤ (n-1)*m at h0
      have eq' : (n-1)*m + m = n*m := by
        rw [← Nat.succ_mul, show (n-1).succ = n by omega]
      omega
    have alt : 4*(2*r+t+1)+n ≤ 2*m+1 ∨
        ∃ a, 2*a ≤ n ∧ 4*m^2*n + 4*m^2 + n^2*a^2 ≤
          n^2*score (graph E) + 4*m*n*a := by
      by_cases hd : ∀ v, n < 2 * (graph E).degree v
      · obtain ⟨c,hc⟩ := dense_cut he hd
        have hl := lower c
        change 4*(internal E c).card+n ≤ 2*m+1 at hc
        exact Or.inl (by omega)
      push Not at hd
      obtain ⟨v,hv⟩ := hd
      have hv' := variance (graph E) v
      dsimp only at hv'
      rw [edgeFinset_eq he] at hv'
      exact Or.inr ⟨_,hv,hv'⟩
    have cost := exact_cost n h m r _ t hn eh' hh (residual_bound hM eq)
      (cauchy_edges he) hbal alt
    obtain ⟨C,hC,hc⟩ := Peak.cover_peak hM hm ht
    have hl := cover_bound hC
    change 4*C.card+n ≤ 2*n.choose 2+4*total M+Peak.penalty t+1 at hc
    change total M = h at eq
    omega
  · obtain ⟨C,hC,hc⟩ := full_base_cover N
    rw [card_cliqueEdges,Nat.choose_eq_zero_of_lt (show Fintype.card K < 2 by omega)] at hc
    exact (cover_bound hC).trans (by omega)

#print axioms dense_cut
#print axioms variance
#print axioms density_exact

end
end TuzaSplit.ResidualCount
