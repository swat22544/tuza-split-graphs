module

public import Mathlib.Tactic
public import Mathlib.Data.Sym.Sym2
public import Konig

@[expose] public section


/-! The two types of edges of a split graph, indexed by its clique and
independent part. The graph on the clique after reservation is allowed to
have arbitrary missing edges. -/

namespace TuzaSplit.SplitResidual

open Finset
open scoped Sym2

variable {K I : Type*} [DecidableEq K] [DecidableEq I]

abbrev Edge (K I : Type*) := Sym2 K ⊕ (I × K)

def cliqueEdges [Fintype K] : Finset (Sym2 K) :=
  univ.filter fun e => ¬e.IsDiag

def pure (a b c : K) : Finset (Sym2 K) := {s(a,b), s(a,c), s(b,c)}

noncomputable section

variable [Fintype K] [Fintype I]

def link (N : I → Finset K) (E : Finset (Sym2 K)) (i : I) : Finset (Sym2 K) :=
  E.filter fun e => e.toFinset ⊆ N i

def bases (M : I → Finset (Sym2 K)) : Finset (Sym2 K) := univ.biUnion M

def HostPacking (N : I → Finset K) (M : I → Finset (Sym2 K)) : Prop :=
  (∀ i, M i ⊆ link N cliqueEdges i) ∧
  (∀ i, (M i : Set (Sym2 K)).PairwiseDisjoint Sym2.toFinset) ∧
  (Set.univ : Set I).PairwiseDisjoint M

def total (M : I → Finset (Sym2 K)) : ℕ := ∑ i, (M i).card

theorem maximum_exists (N : I → Finset K) :
    ∃ M, HostPacking N M ∧ ∀ X, HostPacking N X → total X ≤ total M := by
  classical
  have h : HostPacking N (fun _ => ∅) := by
    refine ⟨by simp, ?_, ?_⟩
    · intro i e he
      simp at he
    · intro i hi j hj hij
      simp
  obtain ⟨M,hM,hmax⟩ := exists_max_image (univ.filter (HostPacking N)) total
    ⟨fun _ => ∅, by simpa⟩
  exact ⟨M,(mem_filter.mp hM).2,fun X hx => hmax X (by simpa)⟩

omit [DecidableEq I] in
theorem card_bases {N : I → Finset K} {M} (hM : HostPacking N M) :
    (bases M).card = total M := by
  apply card_biUnion
  intro i hi j hj hij
  exact hM.2.2 (by trivial) (by trivial) hij

omit [DecidableEq I] in
theorem bases_subset {N : I → Finset K} {M} (hM : HostPacking N M) :
    bases M ⊆ cliqueEdges := by
  intro e he
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
  exact (mem_filter.mp (hM.1 i hi)).1

theorem local_bound {N : I → Finset K} {M} (hM : HostPacking N M)
    (hmax : ∀ X, HostPacking N X → total X ≤ total M)
    (i : I) (Q : Finset (Sym2 K))
    (hQ : Q ⊆ link N (cliqueEdges \ bases M) i)
    (hm : (Q : Set (Sym2 K)).PairwiseDisjoint Sym2.toFinset) :
    Q.card ≤ (M i).card := by
  classical
  let X := Function.update M i Q
  have hXi : X i = Q := Function.update_self i Q M
  have hob (j : I) (hj : j ≠ i) : X j = M j := Function.update_of_ne hj Q M
  have havoid (j : I) : Disjoint Q (M j) := by
    apply disjoint_left.mpr
    intro e he hj
    have hh := hQ he
    simp only [link, mem_filter, mem_sdiff] at hh
    exact hh.1.2
      (mem_biUnion.mpr ⟨j,mem_univ _,hj⟩)
  have hX : HostPacking N X := by
    refine ⟨?_, ?_, ?_⟩
    · intro j
      by_cases hj : j = i
      · subst j
        rw [hXi]
        intro e he
        have H := mem_filter.mp (hQ he)
        exact mem_filter.mpr ⟨(mem_sdiff.mp H.1).1,H.2⟩
      · rw [hob j hj]
        exact hM.1 j
    · intro j
      by_cases hj : j = i
      · subst j
        simpa [hXi] using hm
      · rw [hob j hj]
        exact hM.2.1 j
    · intro j hj l hl hjl
      change Disjoint (X j) (X l)
      by_cases hji : j = i
      · subst j
        rw [hXi,hob l (Ne.symm hjl)]
        exact havoid l
      · by_cases hli : l = i
        · subst l
          rw [hob j hji,hXi]
          exact (havoid j).symm
        · rw [hob j hji,hob l hli]
          exact hM.2.2 hj hl hjl
  have h := hmax X hX
  unfold total at h
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_univ i), hXi] at h
  have hsum : ∑ j ∈ (univ.erase i), (X j).card =
      ∑ j ∈ (univ.erase i), (M j).card := by
    apply sum_congr rfl
    intro j hj
    rw [hob j (mem_erase.mp hj).1]
  omega

def IsPureTriangle (E : Finset (Sym2 K)) (T : Finset (Sym2 K)) : Prop :=
  T ⊆ E ∧ ∃ a b c : K, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ T = pure a b c

def baseEmbed : Sym2 K ↪ Edge K I := ⟨Sum.inl, Sum.inl_injective⟩

def hostTriangle (i : I) (e : Sym2 K) : Finset (Edge K I) :=
  insert (Sum.inl e) (e.toFinset.image fun v => Sum.inr (i,v))

def IsTriangle (N : I → Finset K) (T : Finset (Edge K I)) : Prop :=
  (∃ U, IsPureTriangle cliqueEdges U ∧ T = U.map baseEmbed) ∨
    ∃ i e, e ∈ link N cliqueEdges i ∧ T = hostTriangle i e

def Packing (N : I → Finset K) (P : Finset (Finset (Edge K I))) : Prop :=
  (∀ T ∈ P, IsTriangle N T) ∧ (↑P : Set (Finset (Edge K I))).PairwiseDisjoint id

def Covers (N : I → Finset K) (C : Finset (Edge K I)) : Prop :=
  ∀ T, IsTriangle N T → ∃ e ∈ T, e ∈ C

omit [Fintype I] in
private theorem hostTriangle_disjoint {N : I → Finset K} {M}
    (hM : HostPacking N M) {i j : I} {e f : Sym2 K} (he : e ∈ M i) (hf : f ∈ M j)
    (hne : i ≠ j ∨ e ≠ f) : Disjoint (hostTriangle i e) (hostTriangle j f) := by
  apply disjoint_left.mpr
  intro z hz hz'
  cases z with
  | inl z =>
    simp [hostTriangle] at hz hz'
    subst e
    subst f
    exact (disjoint_left.mp (hM.2.2 (by trivial) (by trivial)
      (hne.resolve_right (fun h => h rfl)))) he hf
  | inr z =>
    obtain ⟨x,v⟩ := z
    simp only [hostTriangle, mem_insert, Sum.inr_ne_inl, false_or, mem_image,
      Sum.inr.injEq, Prod.mk.injEq] at hz hz'
    obtain ⟨u, hu, hi, rfl⟩ := hz
    obtain ⟨w, hw, hj, rfl⟩ := hz'
    subst i
    subst j
    exact disjoint_left.mp (hM.2.1 x he hf (hne.resolve_left (fun h => h rfl)))
      hu hw

def hostPieces (M : I → Finset (Sym2 K)) : Finset (Finset (Edge K I)) :=
  univ.biUnion fun i => (M i).image (hostTriangle i)

theorem host_pack {N : I → Finset K} {M} (hM : HostPacking N M) :
    Packing N (hostPieces M) ∧ (hostPieces M).card = total M := by
  classical
  have hmem {T : Finset (Edge K I)} (hT : T ∈ hostPieces M) :
      ∃ i e, e ∈ M i ∧ hostTriangle i e = T := by
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hT
    obtain ⟨e, he, ht⟩ := mem_image.mp hi
    exact ⟨i, e, he, ht⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro T hT
    obtain ⟨i,e,he,rfl⟩ := hmem hT
    exact Or.inr ⟨i,e,hM.1 i he,rfl⟩
  · intro T hT U hU hne
    obtain ⟨i,e,he,rfl⟩ := hmem hT
    obtain ⟨j,f,hf,rfl⟩ := hmem hU
    apply hostTriangle_disjoint hM he hf
    by_contra h
    push Not at h
    exact hne (by rw [h.1,h.2])
  · unfold hostPieces total
    rw [card_biUnion]
    · apply sum_congr rfl
      intro i hi
      apply card_image_of_injOn
      intro e he f hf h
      have H : (Sum.inl e : Edge K I) ∈ hostTriangle i f := by
        rw [← h]
        simp [hostTriangle]
      simpa [hostTriangle] using H
    · intro i hi j hj hij
      apply disjoint_left.mpr
      intro T hT hU
      obtain ⟨e,he,rfl⟩ := mem_image.mp hT
      obtain ⟨f,hf,h⟩ := mem_image.mp hU
      have hd := hostTriangle_disjoint hM he hf (Or.inl hij)
      rw [h] at hd
      exact disjoint_left.mp hd (by simp [hostTriangle] : Sum.inl e ∈ hostTriangle i e)
        (by simp [hostTriangle])

theorem pack_lift {N : I → Finset K} {M} (hM : HostPacking N M)
    (Q : Finset (Finset (Sym2 K)))
    (hQ : ∀ T ∈ Q, IsPureTriangle (cliqueEdges \ bases M) T)
    (hd : (↑Q : Set (Finset (Sym2 K))).PairwiseDisjoint id) :
    ∃ P, Packing N P ∧ P.card = total M + Q.card := by
  classical
  let embed : Finset (Sym2 K) ↪ Finset (Edge K I) :=
    ⟨map baseEmbed, map_injective _⟩
  have hc := host_pack hM
  have hsep (A : Finset (Edge K I)) (hA : A ∈ hostPieces M)
      (B : Finset (Sym2 K)) (hB : B ∈ Q) : Disjoint A (B.map baseEmbed) := by
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hA
    obtain ⟨e, he, rfl⟩ := mem_image.mp hi
    apply disjoint_left.mpr
    intro z hzB hz
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hz
    have H : b = e := by simpa [baseEmbed,hostTriangle] using hzB
    subst b
    exact (mem_sdiff.mp ((hQ B hB).1 hb)).2 (mem_biUnion.mpr ⟨i,mem_univ _,he⟩)
  refine ⟨hostPieces M ∪ Q.map embed, ⟨?_, ?_⟩, ?_⟩
  · intro T hT
    rcases mem_union.mp hT with h | h
    · exact hc.1.1 T h
    · obtain ⟨U,hU,rfl⟩ := mem_map.mp h
      exact Or.inl ⟨U,⟨(hQ U hU).1.trans sdiff_subset,(hQ U hU).2⟩,rfl⟩
  · intro T hT U hU hne
    change Disjoint T U
    rcases mem_union.mp hT with ht | ht <;> rcases mem_union.mp hU with hu | hu
    · exact hc.1.2 ht hu hne
    · obtain ⟨V,hV,rfl⟩ := mem_map.mp hu
      exact hsep _ ht V hV
    · obtain ⟨V,hV,rfl⟩ := mem_map.mp ht
      exact (hsep _ hu V hV).symm
    · obtain ⟨V,hV,rfl⟩ := mem_map.mp ht
      obtain ⟨W,hW,rfl⟩ := mem_map.mp hu
      have h0 := hd hV hW (fun h => hne (congrArg embed h))
      apply disjoint_left.mpr
      intro z hz hw
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hz
      obtain ⟨w,hw',heq⟩ := mem_map.mp hw
      exact disjoint_left.mp h0 hv (baseEmbed.injective heq ▸ hw')
  · rw [card_union_of_disjoint, hc.2, card_map]
    apply disjoint_left.mpr
    intro T hT hQ'
    obtain ⟨U,hU,rfl⟩ := mem_map.mp hQ'
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hT
    obtain ⟨e,he,heq⟩ := mem_image.mp hi
    have hx : (Sum.inl e : Edge K I) ∈ embed U := by
      rw [←heq]
      simp [hostTriangle]
    exact disjoint_left.mp (hsep _ hT _ hU) hx hx

def internal (E : Finset (Sym2 K)) (cut : K → Bool) : Finset (Sym2 K) :=
  E.filter fun e => ∀ v ∈ e.toFinset, ∀ w ∈ e.toFinset, cut v = cut w

theorem mem_internal_pair {E : Finset (Sym2 K)} {cut : K → Bool} {v w : K} :
    s(v,w) ∈ internal E cut ↔ s(v,w) ∈ E ∧ cut v = cut w := by
  simp only [internal, mem_filter, Sym2.toFinset_mk_eq, mem_insert, mem_singleton]
  refine and_congr_right fun _ => ⟨fun h => h _ (Or.inl rfl) _ (Or.inr rfl), ?_⟩
  rintro h x (rfl | rfl) y (rfl | rfl)
  all_goals first | rfl | exact h | exact h.symm

def crossLink (N : I → Finset K) (E : Finset (Sym2 K)) (cut : K → Bool)
    (i : I) : Finset (K × K) :=
  univ.filter fun p => cut p.1 = false ∧ cut p.2 = true ∧ s(p.1,p.2) ∈ link N E i

theorem spoke_cover {N : I → Finset K} {M} (hM : HostPacking N M)
    (hmax : ∀ X, HostPacking N X → total X ≤ total M) (cut : K → Bool) (i : I) :
    ∃ S : Finset K, S.card ≤ (M i).card ∧
      ∀ e ∈ link N (cliqueEdges \ bases M) i, e ∉ internal (cliqueEdges \ bases M) cut →
        ∃ v ∈ e.toFinset, v ∈ S := by
  classical
  let H := crossLink N (cliqueEdges \ bases M) cut i
  obtain ⟨Q,A,B,hQ,hfst,hsnd,_,_,hcover,hsize⟩ := ThreeCellShell.konig_bipartite H
  let base (p : K × K) := s(p.1,p.2)
  have hadj {p} (hp : p ∈ Q) :
      cut p.1 = false ∧ cut p.2 = true ∧ base p ∈ link N (cliqueEdges \ bases M) i :=
    (mem_filter.mp (hQ hp)).2
  have hinj : Set.InjOn base (Q : Set (K × K)) := by
    intro p hp q hq h
    rcases Sym2.mk_eq_mk_iff.mp h with h' | h'
    · exact h'
    · have hx := congrArg (cut ∘ Prod.fst) h'
      change cut p.1 = cut q.2 at hx
      rw [(hadj hp).1, (hadj hq).2.1] at hx
      contradiction
  have hmatch : (Q.image base : Set (Sym2 K)).PairwiseDisjoint Sym2.toFinset := by
    intro e he f hf hne
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hf
    have hp' := hadj hp
    have hq' := hadj hq
    apply disjoint_left.mpr
    intro v hv hv'
    simp only [base, Sym2.toFinset_mk_eq, mem_insert, mem_singleton] at hv hv'
    rcases hv with hv | hv <;> rcases hv' with hv' | hv'
    · exact hne (congrArg base (hfst hp hq (hv.symm.trans hv')))
    · have hx := congrArg cut (hv.symm.trans hv')
      rw [hp'.1, hq'.2.1] at hx
      contradiction
    · have hx := congrArg cut (hv.symm.trans hv')
      rw [hp'.2.1, hq'.1] at hx
      contradiction
    · exact hne (congrArg base (hsnd hp hq (hv.symm.trans hv')))
  have hloc := local_bound hM hmax i (Q.image base)
    (by intro e he; obtain ⟨p,hp,rfl⟩ := mem_image.mp he; exact (hadj hp).2.2) hmatch
  rw [card_image_of_injOn hinj] at hloc
  refine ⟨A ∪ B, (card_union_le _ _).trans (hsize.trans hloc), ?_⟩
  intro e he hn
  induction e using Sym2.inductionOn with
  | _ v w =>
    have sep : cut v ≠ cut w := fun h => hn (mem_internal_pair.mpr
      ⟨(mem_filter.mp he).1,h⟩)
    cases hv : cut v <;> cases hw : cut w
    · exact (sep (hv.trans hw.symm)).elim
    · have hin : (v,w) ∈ H := mem_filter.mpr ⟨mem_univ _,hv,hw,he⟩
      rcases hcover _ hin with h | h
      · exact ⟨v, by simp [Sym2.toFinset_mk_eq], mem_union_left _ h⟩
      · exact ⟨w, by simp [Sym2.toFinset_mk_eq], mem_union_right _ h⟩
    · have hin : (w,v) ∈ H :=
        mem_filter.mpr ⟨mem_univ _,hw,hv,by rwa [Sym2.eq_swap]⟩
      rcases hcover _ hin with h | h
      · exact ⟨w, by simp [Sym2.toFinset_mk_eq], mem_union_left _ h⟩
      · exact ⟨v, by simp [Sym2.toFinset_mk_eq], mem_union_right _ h⟩
    · exact (sep (hv.trans hw.symm)).elim

theorem cover_lift {N : I → Finset K} {M} (hM : HostPacking N M)
    (hmax : ∀ X, HostPacking N X → total X ≤ total M) (cut : K → Bool) :
    ∃ C, Covers N C ∧
      C.card ≤ 2 * total M + (internal (cliqueEdges \ bases M) cut).card := by
  classical
  choose S hS hc using fun i => spoke_cover hM hmax cut i
  let D := internal (cliqueEdges \ bases M) cut
  let B : Finset (Edge K I) := (bases M ∪ D).map baseEmbed
  let spokes (i : I) : Finset (Edge K I) :=
    (S i).image fun v => Sum.inr (i,v)
  let W := univ.biUnion spokes
  have hbase {e : Sym2 K} (he : e ∈ bases M ∨ e ∈ D) :
      (Sum.inl e : Edge K I) ∈ B ∪ W :=
    mem_union_left _ (mem_map.mpr ⟨e, mem_union.mpr he,rfl⟩)
  refine ⟨B ∪ W, ?_, ?_⟩
  · intro T hT
    rcases hT with ⟨U,⟨hU,a,b,c,_,_,_,rfl⟩,rfl⟩ | ⟨i,e,he,rfl⟩
    · have hbuy (u v : K) (huv : s(u,v) ∈ pure a b c) (hs : cut u = cut v) :
          ∃ e ∈ (pure a b c).map (baseEmbed : Sym2 K ↪ Edge K I), e ∈ B ∪ W := by
        refine ⟨Sum.inl s(u,v),mem_map.mpr ⟨_,huv,rfl⟩,hbase ?_⟩
        by_cases h : s(u,v) ∈ bases M
        · exact Or.inl h
        · exact Or.inr (mem_internal_pair.mpr ⟨mem_sdiff.mpr ⟨hU huv,h⟩,hs⟩)
      cases ha : cut a <;> cases hb : cut b <;> cases hcc : cut c <;>
        first
        | exact hbuy a b (by simp [pure]) (ha.trans hb.symm)
        | exact hbuy a c (by simp [pure]) (ha.trans hcc.symm)
        | exact hbuy b c (by simp [pure]) (hb.trans hcc.symm)
    · by_cases h : e ∈ bases M ∨ e ∈ D
      · exact ⟨Sum.inl e,by simp [hostTriangle],hbase h⟩
      · have hh := mem_filter.mp he
        obtain ⟨v,hv,hvs⟩ := hc i e
          (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hh.1,fun h' => h (Or.inl h')⟩,hh.2⟩)
          (fun h' => h (Or.inr h'))
        refine ⟨Sum.inr (i,v),mem_insert_of_mem (mem_image_of_mem _ hv),mem_union_right _ ?_⟩
        exact mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ hvs⟩
  · have h1 : B.card ≤ total M + D.card := by
      dsimp [B]
      rw [card_map,←card_bases hM]
      exact card_union_le _ _
    have h2 : W.card ≤ total M :=
      card_biUnion_le.trans (sum_le_sum fun i _ => card_image_le.trans (hS i))
    have h3 := card_union_le B W
    change (B ∪ W).card ≤ 2 * total M + D.card
    omega

omit [Fintype I] in
theorem full_base_cover (N : I → Finset K) :
    ∃ C, Covers N C ∧ C.card = (cliqueEdges : Finset (Sym2 K)).card := by
  refine ⟨cliqueEdges.map baseEmbed, ?_, card_map _⟩
  intro T hT
  rcases hT with ⟨U,⟨hU,a,b,c,_,_,_,rfl⟩,rfl⟩ | ⟨i,e,he,rfl⟩
  · have h : s(a,b) ∈ pure a b c := by simp [pure]
    exact ⟨Sum.inl s(a,b),mem_map.mpr ⟨_,h,rfl⟩,mem_map.mpr ⟨_,hU h,rfl⟩⟩
  · exact ⟨Sum.inl e,by simp [hostTriangle],mem_map.mpr ⟨_,(mem_filter.mp he).1,rfl⟩⟩

def PurePacking (E : Finset (Sym2 K)) (Q : Finset (Finset (Sym2 K))) : Prop :=
  (∀ T ∈ Q, IsPureTriangle E T) ∧ (↑Q : Set (Finset (Sym2 K))).PairwiseDisjoint id

theorem pure_maximum_exists (E : Finset (Sym2 K)) :
    ∃ Q, PurePacking E Q ∧ ∀ Z, PurePacking E Z → Z.card ≤ Q.card := by
  classical
  have h : PurePacking E ∅ := by simp [PurePacking,Set.PairwiseDisjoint,Set.Pairwise]
  obtain ⟨Q,hQ,hmax⟩ := exists_max_image (univ.filter (PurePacking E)) card
    ⟨∅,by simpa⟩
  exact ⟨Q,(mem_filter.mp hQ).2,fun Z hz => hmax Z (by simpa)⟩

def ResidualCut (K : Type*) [DecidableEq K] [Fintype K] : Prop :=
  ∀ E ⊆ (cliqueEdges : Finset (Sym2 K)), ∀ Q, PurePacking E Q →
    (∀ Z, PurePacking E Z → Z.card ≤ Q.card) →
    (cliqueEdges : Finset (Sym2 K)).card + 2*Q.card + 1 ≤ 2*E.card →
    ∃ cut, (internal E cut).card ≤ 2*Q.card

/-- The residual cut suffices for Tuza on every split with this clique part. -/
theorem split_of_residual (N : I → Finset K) (hcut : ResidualCut K) :
    ∃ P C, Packing N P ∧ Covers N C ∧ C.card ≤ 2*P.card := by
  classical
  obtain ⟨M,hM,hm⟩ := maximum_exists N
  let E := (cliqueEdges : Finset (Sym2 K)) \ bases M
  obtain ⟨Q,hQ,hq⟩ := pure_maximum_exists E
  obtain ⟨P,hP,hp⟩ := pack_lift hM Q hQ.1 hQ.2
  by_cases h : (cliqueEdges : Finset (Sym2 K)).card ≤ 2*P.card
  · obtain ⟨C,hC,hc⟩ := full_base_cover N
    exact ⟨P,C,hP,hC,hc ▸ h⟩
  · have he : E.card + total M = (cliqueEdges : Finset (Sym2 K)).card := by
      change (cliqueEdges \ bases M).card + total M = _
      rw [←card_bases hM, card_sdiff_add_card_eq_card (bases_subset hM)]
    obtain ⟨cut,hc⟩ := hcut E sdiff_subset Q hQ hq (by omega)
    obtain ⟨C,hC,hcost⟩ := cover_lift hM hm cut
    change C.card ≤ 2*total M + (internal E cut).card at hcost
    exact ⟨P,C,hP,hC,by omega⟩

#print axioms split_of_residual

end
end TuzaSplit.SplitResidual
