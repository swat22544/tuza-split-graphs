/-
SPDX-License-Identifier: Apache-2.0

An improved block budget.  Pair singleton fibres with opposite initial
colours, but leave all other fibres monochromatic.  The two vertices of
a prescribed edge always lie in a non-singleton fibre.
-/
module
public import MergePairs

@[expose] public section
namespace TuzaSplit.PairFive
open Finset SplitResidual MergePairs
open scoped Sym2

variable {K : Type*} [DecidableEq K]

/-- All but at most one element of U are paired. The relabelling g
identifies the endpoints of each pair, with opposite bits under bit.
The pair of maps remains injective. -/
private theorem pair_up (U : Finset K) :
    ∃ (g : K → K) (bit : K → Bool) (S : Finset (Sym2 K)),
      (∀ u, u ∈ U → g u ∈ U) ∧
      (∀ u, u ∉ U → g u = u ∧ bit u = false) ∧
      (∀ u v, g u = g v → bit u = bit v → u = v) ∧
      (∀ u v, s(u,v) ∈ S → u ∈ U ∧ v ∈ U ∧ g u = g v ∧ bit u ≠ bit v) ∧
      U.card ≤ 2*S.card+1 := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases small : U.card ≤ 1
    · exact ⟨id,fun _ => false,∅,fun _ h => h,fun _ _ => ⟨rfl,rfl⟩,
        fun _ _ e _ => e,by simp,by simpa using small⟩
    obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (by omega : 1 < U.card)
    let V := (U.erase a).erase b
    have sub : V ⊆ U := (erase_subset _ _).trans (erase_subset _ _)
    have outA : a ∉ V := by simp [V]
    have outB : b ∉ V := by simp [V]
    have strict : V ⊂ U := ⟨sub,fun h => outA (h ha)⟩
    have cells : V.card + 2 = U.card := by
      have h₁ := card_erase_add_one ha
      have h₂ := card_erase_add_one (mem_erase.mpr ⟨hab.symm,hb⟩ : b ∈ U.erase a)
      unfold V
      omega
    obtain ⟨g,bit,S,inV,outV,inj,paired,sz⟩ := ih V strict
    let G (u : K) := if u = b then a else g u
    let B (u : K) := if u = b then true else bit u
    have noA : s(a,b) ∉ S := fun e => outA (paired a b e).1
    have unique (x : K) (hx : x ≠ b) (eq : G x = a) (yes : B x = true) : False := by
      simp only [G,B,ite_eq_right hx] at eq yes
      by_cases take : x ∈ V
      · exact outA (eq ▸ inV x take)
      · exact Bool.false_ne_true ((outV x take).2.symm.trans yes)
    refine ⟨G,B,insert s(a,b) S,?_,?_,?_,?_,?_⟩
    · intro u hu
      by_cases e : u = b
      · simpa [G,e] using ha
      · rw [show G u = g u by simp [G,e]]
        by_cases hv : u ∈ V
        · exact sub (inV _ hv)
        · exact (outV u hv).1.symm ▸ hu
    · intro u hu
      have ne : u ≠ b := fun e => hu (e.symm ▸ hb)
      simpa [G,B,ne] using outV u (fun h => hu (sub h))
    · intro u v eg eb
      by_cases eu : u = b
      · by_cases ev : v = b
        · exact eu.trans ev.symm
        · exact (unique v ev (by simpa [G,eu] using eg.symm)
            (by simpa [B,eu] using eb.symm)).elim
      · by_cases ev : v = b
        · exact (unique u eu (by simpa [G,ev] using eg)
            (by simpa [B,ev] using eb)).elim
        · exact inj u v (by simpa [G,eu,ev] using eg) (by simpa [B,eu,ev] using eb)
    · intro u v he
      rcases mem_insert.mp he with eq|old
      · have ⟨ga,ba⟩ := outV _ outA
        have s : G a = G b := by simp [G,hab,ga]
        have c : B a ≠ B b := by simp [B,hab,ba]
        rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact ⟨ha,hb,s,c⟩
        · exact ⟨hb,ha,s.symm,Ne.symm c⟩
      · obtain ⟨hu,hv,eg,eb⟩ := paired _ _ old
        have neb := (mem_erase.mp hu).1
        have nvb := (mem_erase.mp hv).1
        exact ⟨sub hu,sub hv,by simpa [G,neb,nvb] using eg,by simpa [B,neb,nvb] using eb⟩
    · rw [card_insert_of_notMem noA]
      omega

/-- A singleton contributes zero to this cost. The rank of a block of
size r+1 is r, and positive ranks have superadditive cost. -/
private def cost (r : ℕ) : ℕ := if r = 0 then 0 else (r+1)^2

private theorem add_cost (a b : ℕ) : cost a + cost b ≤ cost (a+b) := by
  by_cases ha : a = 0
  · simp [ha,cost]
  by_cases hb : b = 0
  · simp [hb,cost]
  have hp : 1 ≤ a*b := Nat.mul_pos (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb)
  simp only [cost,ite_eq_right ha,ite_eq_right hb,ite_eq_right (by omega : a+b ≠ 0)]
  nlinarith

private theorem sum_cost (R : Finset K) (rank : K → ℕ) :
    ∑ a ∈ R, cost (rank a) ≤ cost (∑ a ∈ R, rank a) := by
  induction R using Finset.induction_on with
  | empty => simp
  | @insert a R ha ih =>
    rw [sum_insert ha,sum_insert ha]
    exact (Nat.add_le_add_left ih _).trans (add_cost _ _)

variable [Fintype K]

private def singles (f : K → K) := univ.filter fun x => (fibre f (f x)).card ≤ 1

private theorem single_eq {f : K → K} {u v : K}
    (h : u ∈ singles f) (e : f u = f v) : u = v :=
  card_le_one_iff.mp (mem_filter.mp h).2
    (mem_filter.mpr ⟨mem_univ _,rfl⟩) (mem_filter.mpr ⟨mem_univ _,e.symm⟩)

/-- The cost of the unpaired partition is controlled by the quadratic
cost of positive ranks plus one for each singleton. -/
private theorem block_bound {f : K → K} {m : ℕ}
    (h : (univ : Finset K).card ≤ (univ.image f).card + m) :
    2*(within f).card + Fintype.card K ≤ (m+1)^2 + (singles f).card := by
  let R := univ.image f
  let rank (a : K) := (fibre f a).card-1
  have rank_le : (∑ a ∈ R, rank a) ≤ m := by
    have hs := sum_ranks f
    dsimp only [R,rank]
    omega
  have bound : ∑ a ∈ R, cost (rank a) ≤ (m+1)^2 := by
    refine (sum_cost R rank).trans ?_
    unfold cost
    split
    · omega
    · exact Nat.pow_le_pow_left (by omega) _
  have one (a : K) (ha : a ∈ R) :
      2*(pairs (fibre f a)).card + (fibre f a).card ≤
        cost (rank a) + if rank a = 0 then 1 else 0 := by
    rw [pairs_count]
    have size : (fibre f a).card = rank a + 1 := by
      obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
      have pos : 0 < (fibre f (f u)).card := card_pos.mpr ⟨u,mem_filter.mpr ⟨hu,rfl⟩⟩
      unfold rank
      omega
    unfold cost
    rw [size,Nat.add_sub_cancel]
    split <;> nlinarith
  have rem : (∑ a ∈ R, if rank a = 0 then 1 else 0 : ℕ) ≤ (singles f).card := by
    rw [sum_boole]
    have sub : R.filter (fun a => rank a = 0) ⊆ (singles f).image f := by
      intro a ha
      obtain ⟨ha,hzero⟩ := mem_filter.mp ha
      obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
      unfold rank at hzero
      exact mem_image.mpr ⟨u,mem_filter.mpr ⟨hu,by omega⟩,rfl⟩
    exact (card_le_card sub).trans card_image_le
  have size : Fintype.card K = ∑ a ∈ R, (fibre f a).card := by
    rw [← card_univ]
    exact card_eq_sum_card_image f univ
  calc
    _ ≤ 2*(∑ a ∈ R, (pairs (fibre f a)).card) + Fintype.card K :=
      Nat.add_le_add_right (Nat.mul_le_mul_left 2 card_biUnion_le) _
    _ = ∑ a ∈ R, (2*(pairs (fibre f a)).card + (fibre f a).card) := by
      rw [size,mul_sum,sum_add_distrib]
    _ ≤ ∑ a ∈ R, (cost (rank a) + if rank a = 0 then 1 else 0) := sum_le_sum one
    _ ≤ _ := by rw [sum_add_distrib]; exact Nat.add_le_add bound rem

/-- The choice of labels and initial colours for the improved cover. -/
theorem pair_five (D : Finset (Sym2 K)) (hD : D ⊆ cliqueEdges) :
    ∃ (block : K → K) (start : K → Bool) (P S : Finset (Sym2 K)),
      P ⊆ cliqueEdges ∧ S ⊆ cliqueEdges ∧
      (∀ u v, s(u,v) ∈ S → block u = block v ∧ start u ≠ start v) ∧
      (∀ u v, s(u,v) ∈ (cliqueEdges : Finset (Sym2 K)) →
        block u = block v → start u = start v → s(u,v) ∈ P) ∧
      (∀ u v, s(u,v) ∈ D → block u = block v ∧ ∀ x, block x = block u → start x = false) ∧
      2*P.card + Fintype.card K ≤ (D.card+1)^2 + 1 + 2*S.card := by
  obtain ⟨f,locked,hf⟩ := collapse D
  obtain ⟨g,bit,S,hg,outside,inj,paired,sz⟩ := pair_up (singles f)
  refine ⟨f ∘ g,bit,within f,S,?_,?_,?_,?_,?_,?_⟩
  · intro e he
    induction e using Sym2.inductionOn with
    | _ u v =>
      exact mem_filter.mpr ⟨mem_univ _,Sym2.mk_isDiag_iff.not.mpr (mem_within.mp he).1⟩
  · intro e he
    induction e using Sym2.inductionOn with
    | _ u v =>
      have ne : u ≠ v := fun eq => (paired _ _ he).2.2.2 (congrArg bit eq)
      exact mem_filter.mpr ⟨mem_univ _,Sym2.mk_isDiag_iff.not.mpr ne⟩
  · intro u v he
    obtain ⟨_,_,eq,ne⟩ := paired u v he
    exact ⟨congrArg f eq,ne⟩
  · intro u v he same agree
    have ne := Sym2.mk_isDiag_iff.not.mp (mem_filter.mp he).2
    refine mem_within.mpr ⟨ne,?_⟩
    change f (g u) = f (g v) at same
    by_cases hu : u ∈ singles f
    · exact (ne (inj u v (single_eq (hg u hu) same) agree)).elim
    by_cases hv : v ∈ singles f
    · exact (ne (inj u v (single_eq (hg v hv) same.symm).symm agree)).elim
    rwa [(outside u hu).1,(outside v hv).1] at same
  · intro u v he
    have ne := Sym2.mk_isDiag_iff.not.mp (mem_filter.mp (hD he)).2
    have eq := locked u v he
    have hu : u ∉ singles f := fun h => ne (single_eq h eq)
    have hv : v ∉ singles f := fun h => ne (single_eq h eq.symm).symm
    refine ⟨by simpa [Function.comp_apply,(outside u hu).1,(outside v hv).1] using eq,?_⟩
    intro x same
    change f (g x) = f (g u) at same
    rw [(outside u hu).1] at same
    have hx : x ∉ singles f := by
      intro h
      have e : g x = u := single_eq (hg x h) same
      exact hu (e ▸ hg x h)
    exact (outside x hx).2
  · have bound := block_bound hf
    omega

#print axioms pair_five
end TuzaSplit.PairFive
