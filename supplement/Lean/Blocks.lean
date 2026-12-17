/-
SPDX-License-Identifier: Apache-2.0
Blocks and isolated pairs for split graphs. The flip counting below adapts
TuzaSplit.HalfCut and cover assembly adapts TuzaSplit.SplitResidual
by Juan Pablo Traverso Gianini. See upstream/ and project attribution.
-/
module
public import Movable
@[expose] public section
namespace TuzaSplit.Blocks
open Finset SplitResidual
open scoped Sym2
noncomputable section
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

private theorem xor_eq_iff (a b u v : Bool) :
    (Bool.xor a u = Bool.xor b v) ↔ (if a = b then u = v else u ≠ v) := by
  cases a <;> cases b <;> cases u <;> cases v <;> decide


variable {K I B : Type*} [DecidableEq K] [Fintype K] [DecidableEq I] [Fintype I]
  [DecidableEq B] [Fintype B]

def paint (block : K → B) (start : K → Bool) (f : B → Bool) (v : K) :=
  Bool.xor (start v) (f (block v))

def votes (X : Finset K) (c : K → Bool) (a : Bool) : Finset K :=
  X.filter fun v => c v ≠ a

omit [DecidableEq K] [Fintype K] in
theorem minority (X : Finset K) (c : K → Bool) (m : ℕ) (h : X.card ≤ 2*m+1) :
    ∃ a, (votes X c a).card ≤ m := by
  have hs := card_filter_add_card_filter_not (s := X) (fun v => c v = true)
  have he : votes X c false = X.filter (fun v => c v = true) := by
    ext v
    simp [votes]
  by_cases h1 : (votes X c false).card ≤ m
  · exact ⟨false,h1⟩
  rw [he] at h1
  refine ⟨true,?_⟩
  simp only [votes,ne_eq]
  omega

/-- Small neighbourhoods buy the minority colour. In the second branch all but
at most 2m neighbours follow the same anchor. The anchor block has no flipped
vertices in the neighbourhood. -/
def Budget (X : Finset K) (block : K → B) (start : K → Bool) (m : ℕ) :=
  X.card ≤ 2*m+1 ∨ ∃ j, (∀ v ∈ X, block v = j → start v = false) ∧
    (X.filter fun v => block v ≠ j).card ≤ 2*m

private theorem freq (i j : B) (u v : Bool) (ne : i ≠ j) :
    2 * (univ.filter (fun c : B → Bool => Bool.xor u (c i) = Bool.xor v (c j))).card =
      Fintype.card (B → Bool) := by
  have h := equal_colours i j ne
  by_cases e : u = v
  · simpa [e] using h
  simp only [xor_eq_iff,ite_eq_right e,ne_eq]
  have hs := card_filter_add_card_filter_not (s := univ) (fun c : B → Bool => c i = c j)
  rw [card_univ] at hs
  omega

omit [DecidableEq K] [Fintype K] in
theorem spoke_avg {X : Finset K} {block : K → B} {start : K → Bool} {m : ℕ}
    (h : Budget X block start m) :
    ∃ a : (B → Bool) → Bool,
      ∑ f : B → Bool, (votes X (paint block start f) (a f)).card ≤
        Fintype.card (B → Bool) * m := by
  classical
  rcases h with small | ⟨j,ha,hj⟩
  · choose a H using fun f => minority X (paint block start f) m small
    refine ⟨a, ?_⟩
    simpa using (sum_le_sum (s := univ) fun f _ => H f)
  let W := X.filter fun v => block v ≠ j
  let C := (univ : Finset (B → Bool))
  let A (v : K) (f : B → Bool) := paint block start f v ≠ f j
  have eq (v : K) (hv : v ∈ W) : 2*(C.filter (A v)).card = C.card := by
    have hh := freq (block v) j (start v) false (mem_filter.mp hv).2
    simp only [Bool.false_xor] at hh
    have hs := card_filter_add_card_filter_not (s := C) (fun f => paint block start f v = f j)
    unfold A
    unfold paint at *
    dsimp [C] at *
    omega
  have eq2 (f : B → Bool) : votes X (paint block start f) (f j) =
      W.filter fun v => A v f := by
    ext v
    simp only [votes,W,A,mem_filter,and_assoc]
    refine and_congr_right fun hv => ⟨fun hx => ⟨?_,hx⟩,And.right⟩
    intro e
    exact hx (by simp [paint,e,ha v hv e])
  have total : 2 * (∑ f ∈ C, (votes X (paint block start f) (f j)).card) =
      W.card * C.card := by
    have eq3 (f : B → Bool) :
        (votes X (paint block start f) (f j)).card = ∑ v ∈ W, if A v f then 1 else 0 := by
      rw [sum_boole,Nat.cast_id,eq2]
    simp_rw [eq3]
    rw [sum_comm,mul_sum]
    trans ∑ v ∈ W, C.card
    · apply sum_congr rfl
      intro v hv
      rw [sum_boole,Nat.cast_id,eq v hv]
    · simp
  refine ⟨fun f => f j, Nat.le_of_mul_le_mul_left ?_ (by decide : 0<2)⟩
  rw [total]
  calc
    _ ≤ 2*m*C.card := Nat.mul_le_mul_right _ hj
    _ = _ := by simp only [C,card_univ]; ring


theorem base_avg (block : K → B) (start : K → Bool) (P S : Finset (Sym2 K))
    (hp : P ⊆ cliqueEdges) (hs : S ⊆ cliqueEdges)
    (hS : ∀ u v, s(u,v) ∈ S → block u = block v ∧ start u ≠ start v)
    (hP : ∀ u v, s(u,v) ∈ (cliqueEdges : Finset (Sym2 K)) →
       block u = block v → start u = start v → s(u,v) ∈ P) :
    2*(∑ f : B → Bool, (internal cliqueEdges (paint block start f)).card) +
        S.card * Fintype.card (B → Bool) ≤
      ((cliqueEdges : Finset (Sym2 K)).card + P.card) * Fintype.card (B → Bool) := by
  classical
  let E : Finset (Sym2 K) := cliqueEdges
  let C := (univ : Finset (B → Bool))
  let A (e : Sym2 K) (f : B → Bool) := e ∈ internal E (paint block start f)
  have count (e : Sym2 K) (he : e ∈ E) :
      2*(C.filter (A e)).card + (if e ∈ S then 1 else 0)*C.card ≤
        C.card + (if e ∈ P then 1 else 0)*C.card := by
    induction e using Sym2.inductionOn with
    | _ u v =>
      have iff' (f : B → Bool) : A s(u,v) f ↔ paint block start f u = paint block start f v := by
        simp [A,mem_internal_pair,he]
      by_cases eq : block u = block v
      · by_cases same : start u = start v
        · have e1 := hP u v he eq same
          have e2 : s(u,v) ∉ S := fun p => (hS u v p).2 same
          have sub := card_filter_le C (A s(u,v))
          simp only [e1,e2,↓reduceIte,one_mul,zero_mul]
          omega
        · have z : C.filter (A s(u,v)) = ∅ := by
            ext f
            simp [iff',paint,eq,same]
          rw [z,card_empty]
          split_ifs <;> simp
      · have e2 : s(u,v) ∉ S := fun p => eq (hS u v p).1
        have c : C.filter (A s(u,v)) = C.filter
            (fun f => Bool.xor (start u) (f (block u)) = Bool.xor (start v) (f (block v))) := by
          ext f
          simp [iff',paint]
        rw [c,freq _ _ _ _ eq]
        simp [e2,C]
  have h := sum_le_sum count
  have trans : 2*(∑ f ∈ C, (internal E (paint block start f)).card) =
      ∑ e ∈ E, 2*(C.filter (A e)).card := by
    have eq (f : B → Bool) : (internal E (paint block start f)).card =
        ∑ e ∈ E, if A e f then 1 else 0 := by
      rw [sum_boole]
      congr 1
      ext e
      simp only [A,mem_filter,internal]
      tauto
    simp_rw [eq]
    rw [sum_comm,mul_sum]
    exact sum_congr rfl (fun e _ => congrArg (2*·) (sum_boole (R := ℕ) (A e) C))
  have ep : E.filter (· ∈ P) = P := by ext e; exact mem_filter.trans ⟨And.right, fun he => ⟨hp he,he⟩⟩
  have es : E.filter (· ∈ S) = S := by ext e; exact mem_filter.trans ⟨And.right, fun he => ⟨hs he,he⟩⟩
  rw [sum_add_distrib,sum_add_distrib,← trans,← sum_mul,← sum_mul,sum_boole,sum_boole,
      es,ep,sum_const,nsmul_eq_mul,← add_mul] at h
  simpa only [C,E,card_univ,Nat.cast_id] using h


theorem assembly (N : I → Finset K) (cut : K → Bool) (a : I → Bool) :
    ∃ C, Covers N C ∧ C.card ≤ (internal cliqueEdges cut).card +
        ∑ i, (votes (N i) cut (a i)).card := by
  classical
  let B : Finset (Edge K I) := (internal cliqueEdges cut).map baseEmbed
  let spokes (i : I) : Finset (Edge K I) :=
    (votes (N i) cut (a i)).image fun v => Sum.inr (i,v)
  let W := univ.biUnion spokes
  have hbase {u v : K} (he : s(u,v) ∈ (cliqueEdges : Finset (Sym2 K))) (hc : cut u = cut v) :
      (Sum.inl s(u,v) : Edge K I) ∈ B ∪ W :=
    mem_union_left _ (mem_map.mpr ⟨s(u,v),mem_internal_pair.mpr ⟨he,hc⟩,rfl⟩)
  refine ⟨B ∪ W,?_,?_⟩
  · intro T hT
    rcases hT with ⟨U,⟨hU,u,v,w,_,_,_,rfl⟩,rfl⟩ | ⟨i,e,he,rfl⟩
    · have hbuy (x y : K) (hxy : s(x,y) ∈ SplitResidual.pure u v w) (eq : cut x = cut y) :
          ∃ e ∈ (SplitResidual.pure u v w).map (baseEmbed : Sym2 K ↪ Edge K I), e ∈ B ∪ W :=
        ⟨Sum.inl s(x,y),mem_map.mpr ⟨_,hxy,rfl⟩,hbase (hU hxy) eq⟩
      cases hu : cut u <;> cases hv : cut v <;> cases hw : cut w <;>
        first
        | exact hbuy u v (by simp [SplitResidual.pure]) (hu.trans hv.symm)
        | exact hbuy u w (by simp [SplitResidual.pure]) (hu.trans hw.symm)
        | exact hbuy v w (by simp [SplitResidual.pure]) (hv.trans hw.symm)
    · obtain ⟨hb,hs⟩ := mem_filter.mp he
      have good (x : K) (hx : x ∈ e.toFinset) (hne : cut x ≠ a i) :
          ∃ f ∈ hostTriangle i e, f ∈ B ∪ W := by
        refine ⟨Sum.inr (i,x),mem_insert_of_mem (mem_image_of_mem _ hx),mem_union_right _ ?_⟩
        exact mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ (mem_filter.mpr ⟨hs hx,hne⟩)⟩
      induction e using Sym2.inductionOn with
      | _ x y =>
        by_cases h : cut x = a i
        · by_cases h' : cut y = a i
          · exact ⟨Sum.inl s(x,y),by simp [hostTriangle],hbase hb (h.trans h'.symm)⟩
          exact good y (by simp [Sym2.toFinset_mk_eq]) h'
        exact good x (by simp [Sym2.toFinset_mk_eq]) h
  · apply (card_union_le B W).trans
    exact Nat.add_le_add (card_map _).le (card_biUnion_le.trans (sum_le_sum fun i _ => card_image_le))

theorem cover (N : I → Finset K) (M : I → Finset (Sym2 K))
    (block : K → B) (start : K → Bool) (P S : Finset (Sym2 K))
    (hp : P ⊆ cliqueEdges) (hs : S ⊆ cliqueEdges)
    (hS : ∀ u v, s(u,v) ∈ S → block u = block v ∧ start u ≠ start v)
    (hP : ∀ u v, s(u,v) ∈ (cliqueEdges : Finset (Sym2 K)) →
       block u = block v → start u = start v → s(u,v) ∈ P)
    (hb : ∀ i, Budget (N i) block start (M i).card) :
    ∃ C, Covers N C ∧ 2*C.card+S.card ≤
      (cliqueEdges : Finset (Sym2 K)).card + P.card + 2*total M := by
  classical
  choose a ha using fun i => spoke_avg (hb i)
  choose C hc hw using fun f => assembly N (paint block start f) (fun i => a i f)
  have h1 := base_avg block start P S hp hs hS hP
  have h2 := sum_le_sum (s := univ) fun i _ => ha i
  rw [sum_comm,← mul_sum] at h2
  have h3 := sum_le_sum (s := univ) fun f _ => hw f
  rw [sum_add_distrib] at h3
  obtain ⟨f,_,hf⟩ := exists_min_image univ (fun f => (C f).card)
    ⟨fun _ => false,mem_univ _⟩
  have h4 := sum_le_sum hf
  rw [sum_const,nsmul_eq_mul,card_univ,Nat.cast_id] at h4
  refine ⟨C f,hc f,Nat.le_of_mul_le_mul_left ?_ (Fintype.card_pos (α := B → Bool))⟩
  unfold total
  rw [Nat.mul_add,Nat.mul_left_comm,Nat.mul_comm _ S.card,Nat.mul_add,
      Nat.mul_comm _ ((cliqueEdges : Finset (Sym2 K)).card + P.card),Nat.mul_left_comm _ 2]
  omega


omit [Fintype B] in
/-- Concrete host budgets follow when every movable pair is locked in one
unflipped block. Different isolated vertices may share a paired block. -/
theorem budget_of_locked {N : I → Finset K} {M} (hM : HostPacking N M)
    (hm : ∀ X, HostPacking N X → total X ≤ total M)
    (block : K → B) (start : K → Bool)
    (lock : ∀ u v, s(u,v) ∈ Movable.available N M → block u = block v ∧
       ∀ x, block x = block u → start x = false) (i : I) :
    Budget (N i) block start (M i).card := by
  classical
  let D := (M i).biUnion Sym2.toFinset
  let U := N i \ D
  have bound : D.card ≤ 2*(M i).card := by
    have cnt (e) (he : e ∈ M i) : e.toFinset.card = 2 :=
      Sym2.card_toFinset_of_not_isDiag e (mem_filter.mp (mem_filter.mp (hM.1 i he)).1).2
    have sum := card_biUnion_le (s := M i) (t := Sym2.toFinset)
    rw [sum_congr rfl cnt,sum_const,nsmul_eq_mul,Nat.mul_comm] at sum
    exact sum
  have free {x y} (hx : x ∈ U) (hy : y ∈ U) (ne : x ≠ y) :
      s(x,y) ∈ Movable.available N M := by
    have hx' := mem_sdiff.mp hx
    have hy' := mem_sdiff.mp hy
    apply Movable.available_of_free hM hm (i := i)
    constructor
    · apply mem_filter.mpr
      refine ⟨mem_filter.mpr ⟨mem_univ _,Sym2.mk_isDiag_iff.not.mpr ne⟩,?_⟩
      intro v hv
      simp only [Sym2.toFinset_mk_eq,mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl
      · exact hx'.1
      · exact hy'.1
    · intro e he
      apply disjoint_left.mpr
      intro v hv ha
      have h : v ∈ D := mem_biUnion.mpr ⟨e,he,ha⟩
      simp only [Sym2.toFinset_mk_eq,mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl
      · exact hx'.2 h
      · exact hy'.2 h
  by_cases small : U.card ≤ 1
  · left
    have sub : N i ⊆ D ∪ U := by
      intro v hv
      by_cases g : v ∈ D
      · exact mem_union_left _ g
      exact mem_union_right _ (mem_sdiff.mpr ⟨hv,g⟩)
    exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add bound small))
  obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp (by omega : 1 < U.card)
  refine .inr ⟨block u,fun x _ he => (lock u v (free hu hv ne)).2 x he,?_⟩
  apply le_trans _ bound
  apply card_le_card
  intro x hx
  obtain ⟨inN,hne⟩ := mem_filter.mp hx
  by_contra h
  have xu : x ≠ u := fun e => hne (congrArg block e)
  exact hne (lock x u (free (mem_sdiff.mpr ⟨inN,h⟩) hu xu)).1

theorem locked_cover {N : I → Finset K} {M} (hM : HostPacking N M)
    (hm : ∀ X, HostPacking N X → total X ≤ total M)
    (block : K → B) (start : K → Bool) (P S : Finset (Sym2 K))
    (hp : P ⊆ cliqueEdges) (hs : S ⊆ cliqueEdges)
    (hS : ∀ u v, s(u,v) ∈ S → block u = block v ∧ start u ≠ start v)
    (hP : ∀ u v, s(u,v) ∈ (cliqueEdges : Finset (Sym2 K)) →
       block u = block v → start u = start v → s(u,v) ∈ P)
    (lock : ∀ u v, s(u,v) ∈ Movable.available N M → block u = block v ∧
       ∀ x, block x = block u → start x = false) :
    ∃ C, Covers N C ∧ 2*C.card+S.card ≤
      (cliqueEdges : Finset (Sym2 K)).card + P.card + 2*total M :=
  cover N M block start P S hp hs hS hP (budget_of_locked hM hm block start lock)

#print axioms cover
#print axioms locked_cover
end
end TuzaSplit.Blocks
