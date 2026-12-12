module

public import WOWII418b.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Push

/-!
# Proof of Written on the Wall II, Conjecture 418b

A complete, elementary, zero-`sorry` proof of
$$i(G) \le \alpha(G[V \setminus A]) + |E(G[N(A)])| \, p(G)$$
for every finite simple connected graph $G$ on $n > 3$ vertices.
-/

@[expose] public section

namespace WOWII418b

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### Helper lemmas for maximal independent sets -/

omit [Fintype α] in
/-- Any independent subset `I₀` of `S` can be extended to a maximal independent subset `I` of `S`. -/
private lemma exists_maximal_indep_subset (G : SimpleGraph α)
    (S I₀ : Finset α) (hsub : I₀ ⊆ S) (hind : G.IsIndepSet (I₀ : Set α)) :
    ∃ I : Finset α, I₀ ⊆ I ∧ I ⊆ S ∧ G.IsIndepSet (I : Set α) ∧
      ∀ v ∈ S, v ∉ I → ∃ w ∈ I, G.Adj v w := by
  classical
  let T : Finset (Finset α) :=
    S.powerset.filter fun I => I₀ ⊆ I ∧ G.IsIndepSet (I : Set α)
  have hTne : T.Nonempty := ⟨I₀, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, subset_rfl, hind⟩⟩
  obtain ⟨I, hI_mem, hI_max⟩ := Finset.exists_max_image T Finset.card hTne
  obtain ⟨hI_pow, hI₀, hI_ind⟩ := Finset.mem_filter.mp hI_mem
  have hIS : I ⊆ S := Finset.mem_powerset.mp hI_pow
  refine ⟨I, hI₀, hIS, hI_ind, ?_⟩
  intro v hvS hvI
  by_contra hno
  push Not at hno
  let I' := insert v I
  have hI'_ind : G.IsIndepSet (I' : Set α) := by
    intro x hx y hy hxy
    simp only [I', Finset.coe_insert, Set.mem_insert_iff] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact (hxy rfl).elim
    · exact hno y hy
    · exact fun hadj => hno x hx hadj.symm
    · exact hI_ind hx hy hxy
  have hI'_mem : I' ∈ T := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hvS, hIS⟩),
      hI₀.trans (Finset.subset_insert v I), hI'_ind⟩
  have hle := hI_max I' hI'_mem
  have hlt : I.card < I'.card := by
    rw [Finset.card_insert_of_notMem hvI]
    exact Nat.lt_succ_self _
  omega

/-- An independent subset of `Aᶜ` has cardinality at most `(G.induce (↑Aᶜ : Set α)).indepNum`. -/
private lemma card_le_indepNum_induce (G : SimpleGraph α) (A I : Finset α)
    (hsub : I ⊆ Aᶜ) (hind : G.IsIndepSet (I : Set α)) :
    I.card ≤ (G.induce (↑Aᶜ : Set α)).indepNum := by
  classical
  let s : Finset (↑(Aᶜ : Finset α) : Set α) := I.attach.map
    ⟨fun x => ⟨x.1, by exact Finset.mem_coe.mpr (hsub x.2)⟩,
     fun x y h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
  have hcard : s.card = I.card := by simp [s]
  have hs_ind : (G.induce (↑Aᶜ : Set α)).IsIndepSet (s : Set (↑(Aᶜ : Finset α) : Set α)) := by
    intro x hx y hy hxy
    simp only [s, Finset.coe_map, Set.mem_image, Finset.mem_coe, Finset.mem_attach, true_and] at hx hy
    obtain ⟨⟨x₀, hx₀⟩, rfl⟩ := hx
    obtain ⟨⟨y₀, hy₀⟩, rfl⟩ := hy
    have hne : x₀ ≠ y₀ := fun h => hxy (Subtype.ext h)
    exact hind hx₀ hy₀ hne
  rw [← hcard]
  exact hs_ind.card_le_indepNum

/-! ### Helper lemmas for internal edges -/

/-- If `U, V ⊆ S` are disjoint and every vertex in `U` has a neighbor in `V`,
then `U.card ≤ (WOWII418b.internalEdges G S).card`. -/
private lemma card_le_internalEdges_of_adj_disjoint (G : SimpleGraph α) [DecidableRel G.Adj]
    (S U V : Finset α) (hUS : U ⊆ S) (hVS : V ⊆ S) (hdisj : Disjoint U V)
    (hadj : ∀ u ∈ U, ∃ v ∈ V, G.Adj u v) :
    U.card ≤ (WOWII418b.internalEdges G S).card := by
  classical
  choose f hfV hfadj using hadj
  let g : {u // u ∈ U} → Sym2 α := fun u => s(u.1, f u.1 u.2)
  have hginj : Function.Injective g := by
    intro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ h
    simp only [g, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
    rcases h with ⟨rfl, _⟩ | ⟨h1, _⟩
    · rfl
    · exfalso
      have : u₁ ∈ V := h1 ▸ hfV u₂ hu₂
      exact Finset.disjoint_left.mp hdisj hu₁ this
  have hmem : ∀ u : {u // u ∈ U}, g u ∈ WOWII418b.internalEdges G S := by
    intro ⟨u, hu⟩
    simp only [internalEdges, Finset.mem_filter, mem_edgeFinset, mem_edgeSet, g]
    refine ⟨hfadj u hu, ?_⟩
    intro x hx
    simp only [Sym2.mem_toFinset, Sym2.mem_iff] at hx
    rcases hx with rfl | rfl
    · exact hUS hu
    · exact hVS (hfV u hu)
  have hsub : (Finset.univ.image g) ⊆ WOWII418b.internalEdges G S := by
    intro e he
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp he
    exact hmem u
  calc U.card = Fintype.card {u // u ∈ U} := (Fintype.card_coe U).symm
    _ = (Finset.univ.image g).card := by
        rw [Finset.card_image_of_injective _ hginj, Finset.card_univ]
    _ ≤ (WOWII418b.internalEdges G S).card := Finset.card_le_card hsub

/-- Internal edges of two disjoint subsets of `S` are disjoint subsets of `WOWII418b.internalEdges G S`. -/
private lemma card_internalEdges_add_le (G : SimpleGraph α) [DecidableRel G.Adj]
    (S S₁ S₂ : Finset α) (h₁ : S₁ ⊆ S) (h₂ : S₂ ⊆ S) (hdisj : Disjoint S₁ S₂) :
    (WOWII418b.internalEdges G S₁).card + (WOWII418b.internalEdges G S₂).card ≤ (WOWII418b.internalEdges G S).card := by
  have hd : Disjoint (WOWII418b.internalEdges G S₁) (WOWII418b.internalEdges G S₂) := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    obtain ⟨_, hsub₁⟩ := Finset.mem_filter.mp he₁
    obtain ⟨_, hsub₂⟩ := Finset.mem_filter.mp he₂
    induction e using Sym2.ind with
    | _ u v =>
      have hu₁ : u ∈ S₁ := hsub₁ (by simp)
      have hu₂ : u ∈ S₂ := hsub₂ (by simp)
      exact Finset.disjoint_left.mp hdisj hu₁ hu₂
  have hunion : WOWII418b.internalEdges G S₁ ∪ WOWII418b.internalEdges G S₂ ⊆ WOWII418b.internalEdges G S := by
    intro e he
    rcases Finset.mem_union.mp he with he₁ | he₂
    · obtain ⟨heG, hsub₁⟩ := Finset.mem_filter.mp he₁
      exact Finset.mem_filter.mpr ⟨heG, hsub₁.trans h₁⟩
    · obtain ⟨heG, hsub₂⟩ := Finset.mem_filter.mp he₂
      exact Finset.mem_filter.mpr ⟨heG, hsub₂.trans h₂⟩
  rw [← Finset.card_union_of_disjoint hd]
  exact Finset.card_le_card hunion

/-! ### Helper lemmas for walks and path covers -/

/-- A path cover exists for any finite graph (singleton paths), so `pathCoverNumber` is attained. -/
private lemma exists_min_pathCover (G : SimpleGraph α) :
    ∃ P : Finset (Finset α), P.card = WOWII418b.pathCoverNumber G ∧ WOWII418b.IsPathCover G P := by
  have hne : {k | ∃ P : Finset (Finset α), P.card = k ∧ WOWII418b.IsPathCover G P}.Nonempty := by
    refine ⟨Fintype.card α, Finset.univ.image (fun v => ({v} : Finset α)), ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ]
    · refine ⟨?_, ?_, ?_⟩
      · intro s₁ hs₁ s₂ hs₂ hne
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hs₁
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hs₂
        have huv : u ≠ v := fun h => hne (by subst h; rfl)
        exact Finset.disjoint_singleton.mpr huv
      · intro v _
        rw [Finset.mem_biUnion]
        exact ⟨{v}, Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩, Finset.mem_singleton_self v⟩
      · intro s hs
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hs
        exact ⟨v, v, Walk.nil, Walk.IsPath.nil, by simp⟩
  exact Nat.sInf_mem hne

/-- For any nonempty graph, a path cover is nonempty. -/
private lemma pathCover_card_pos (G : SimpleGraph α) [Nonempty α]
    {P : Finset (Finset α)} (hP : WOWII418b.IsPathCover G P) : 0 < P.card := by
  obtain ⟨v⟩ := ‹Nonempty α›
  have hv : v ∈ P.biUnion id := hP.2.1 (Finset.mem_univ v)
  obtain ⟨s, hs, _⟩ := Finset.mem_biUnion.mp hv
  exact Finset.card_pos.mpr ⟨s, hs⟩

omit [Fintype α] [DecidableEq α] in
/-- In a walk of positive length, every vertex in its support has a neighbor in its support. -/
private lemma walk_exists_adj_in_support (G : SimpleGraph α) :
    ∀ {u v : α} (p : G.Walk u v), 0 < p.length → ∀ a ∈ p.support, ∃ w ∈ p.support, G.Adj a w
  | _, _, Walk.nil, hpos, _, _ => (Nat.lt_irrefl 0 hpos).elim
  | u, _, Walk.cons hadj Walk.nil, _, a, ha => by
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at ha ⊢
      rcases ha with rfl | rfl
      · exact ⟨_, Or.inr rfl, hadj⟩
      · exact ⟨u, Or.inl rfl, hadj.symm⟩
  | u, _, Walk.cons hadj (Walk.cons hadj' q), _, a, ha => by
      rw [Walk.support_cons, List.mem_cons] at ha
      rcases ha with rfl | ha'
      · exact ⟨_, by simp, hadj⟩
      · obtain ⟨w, hw, haw⟩ := walk_exists_adj_in_support G (Walk.cons hadj' q)
          (by simp) a ha'
        exact ⟨w, List.mem_cons_of_mem u hw, haw⟩

omit [Fintype α] [DecidableEq α] in
/-- An internal vertex of a path has two distinct neighbors in `G`. -/
private lemma path_internal_two_adj (G : SimpleGraph α) :
    ∀ {u v : α} (p : G.Walk u v), p.IsPath → ∀ a ∈ p.support, a ≠ u → a ≠ v →
      ∃ w₁ w₂ : α, w₁ ≠ w₂ ∧ G.Adj a w₁ ∧ G.Adj a w₂
  | _, _, Walk.nil, _, a, ha, hau, _ => by
      simp only [Walk.support_nil, List.mem_singleton] at ha
      exact (hau ha).elim
  | u, _, Walk.cons hadj Walk.nil, _, a, ha, hau, hav => by
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at ha
      rcases ha with rfl | rfl
      · exact (hau rfl).elim
      · exact (hav rfl).elim
  | u, v, Walk.cons (v := z) hadj (Walk.cons (v := y) hadj' q), hp, a, ha, hau, hav => by
      have hnd := hp.support_nodup
      simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
      have hu_not_q : u ∉ q.support := (not_or.mp hnd.1).2
      have hnd_q : (Walk.cons hadj' q).support.Nodup := by
        simpa only [Walk.support_cons, List.nodup_cons] using hnd.2
      have hp' : (Walk.cons hadj' q).IsPath := Walk.IsPath.mk' hnd_q
      simp only [Walk.support_cons, List.mem_cons] at ha
      rcases ha with rfl | rfl | ha_q
      · exact (hau rfl).elim
      · refine ⟨u, y, ?_, hadj.symm, hadj'⟩
        intro huy
        subst huy
        exact hu_not_q (by simp)
      · exact path_internal_two_adj G (Walk.cons hadj' q) hp' a (List.mem_cons_of_mem z ha_q)
          (by
            intro haz
            subst haz
            exact hnd.2.1 ha_q)
          hav

omit [Fintype α] in
/-- If a path `p : G.Walk x y` has distinct endpoints `x ≠ y` whose unique neighbor in `G` is `u`,
then `p.support.toFinset = {x, u, y}`. -/
private lemma path_support_eq_three_of_unique_adj (G : SimpleGraph α)
    {x y u : α} (p : G.Walk x y) (hp : p.IsPath) (hxy : x ≠ y)
    (hx : ∀ w, G.Adj x w → w = u) (hy : ∀ w, G.Adj y w → w = u) :
    p.support.toFinset = {x, u, y} := by
  cases p with
  | nil => exact (hxy rfl).elim
  | cons hadj q =>
    rename_i z
    have hzu : z = u := hx z hadj
    subst z
    cases q with
    | nil =>
      exact (hadj.ne (hy x hadj.symm)).elim
    | cons hadj' r =>
      cases r with
      | nil =>
        simp [Walk.support_cons, Walk.support_nil]
      | cons hadj'' r' =>
        exfalso
        obtain ⟨t, ht, hyt⟩ := walk_exists_adj_in_support G (Walk.cons hadj'' r') (by simp) y
          (Walk.end_mem_support _)
        have htu : t = u := hy t hyt
        subst t
        have hnd := hp.support_nodup
        simp only [Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.2.1 ht

omit [Fintype α] in
/-- For a path `p`, if every neighbor of `I` lies in `C` and `I` is disjoint from `C`,
then `(p.support.toFinset ∩ I).card ≤ (p.support.toFinset ∩ C).card + 1`. -/
private lemma path_card_inter_le_add_one (G : SimpleGraph α) (I C : Finset α)
    (hdisj : Disjoint I C) (hnb : ∀ a ∈ I, ∀ w, G.Adj a w → w ∈ C) :
    ∀ {u v : α} (p : G.Walk u v), p.IsPath →
      (p.support.toFinset ∩ I).card ≤ (p.support.toFinset ∩ C).card + 1
  | u, _, Walk.nil, _ => by
      have h1 : ({u} ∩ I : Finset α).card ≤ 1 := by
        calc ({u} ∩ I : Finset α).card ≤ ({u} : Finset α).card := Finset.card_le_card Finset.inter_subset_left
          _ = 1 := Finset.card_singleton u
      simpa using h1.trans (Nat.le_add_left 1 _)
  | u, v, Walk.cons hadj Walk.nil, _ => by
      by_cases hu : u ∈ I
      · have hvC : v ∈ C := hnb u hu v hadj
        have hvI : v ∉ I := Finset.disjoint_right.mp hdisj hvC
        have h1 : (({u, v} : Finset α) ∩ I).card ≤ 1 := by
          have : ({u, v} : Finset α) ∩ I ⊆ {u} := by
            intro x hx
            simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
            rcases hx.1 with rfl | rfl
            · rfl
            · exact (hvI hx.2).elim
          exact (Finset.card_le_card this).trans (by simp)
        simpa [Walk.support_cons, Walk.support_nil] using h1.trans (Nat.le_add_left 1 _)
      · have h1 : (({u, v} : Finset α) ∩ I).card ≤ 1 := by
          have : ({u, v} : Finset α) ∩ I ⊆ {v} := by
            intro x hx
            simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
            rcases hx.1 with rfl | rfl
            · exact (hu hx.2).elim
            · rfl
          exact (Finset.card_le_card this).trans (by simp)
        simpa [Walk.support_cons, Walk.support_nil] using h1.trans (Nat.le_add_left 1 _)
  | u, _, Walk.cons (v := z) hadj (Walk.cons hadj' r), hp => by
      have hnd := hp.support_nodup
      simp only [Walk.support_cons, List.nodup_cons] at hnd
      have hu_not_q : u ∉ (Walk.cons hadj' r).support := hnd.1
      have hp_q : (Walk.cons hadj' r).IsPath :=
        Walk.IsPath.mk' (by simpa only [Walk.support_cons, List.nodup_cons] using hnd.2)
      have hz_not_r : z ∉ r.support := hnd.2.1
      have hp_r : r.IsPath := Walk.IsPath.mk' hnd.2.2
      have hu_not_r : u ∉ r.support := fun h => hu_not_q (List.mem_cons_of_mem z h)
      by_cases hu : u ∈ I
      · have hzC : z ∈ C := hnb u hu z hadj
        have hzI : z ∉ I := Finset.disjoint_right.mp hdisj hzC
        have huC : u ∉ C := Finset.disjoint_left.mp hdisj hu
        have ih := path_card_inter_le_add_one G I C hdisj hnb r hp_r
        have hIeq : ((Walk.cons hadj (Walk.cons hadj' r)).support.toFinset ∩ I) =
            insert u (r.support.toFinset ∩ I) := by
          ext x
          simp only [Walk.support_cons, List.toFinset_cons, Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | rfl | hx, hxI⟩
            · exact Or.inl rfl
            · exact (hzI hxI).elim
            · exact Or.inr ⟨hx, hxI⟩
          · rintro (rfl | ⟨hx, hxI⟩)
            · exact ⟨Or.inl rfl, hu⟩
            · exact ⟨Or.inr (Or.inr hx), hxI⟩
        have hCeq : ((Walk.cons hadj (Walk.cons hadj' r)).support.toFinset ∩ C) =
            insert z (r.support.toFinset ∩ C) := by
          ext x
          simp only [Walk.support_cons, List.toFinset_cons, Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | rfl | hx, hxC⟩
            · exact (huC hxC).elim
            · exact Or.inl rfl
            · exact Or.inr ⟨hx, hxC⟩
          · rintro (rfl | ⟨hx, hxC⟩)
            · exact ⟨Or.inr (Or.inl rfl), hzC⟩
            · exact ⟨Or.inr (Or.inr hx), hxC⟩
        have hu_notin : u ∉ r.support.toFinset ∩ I := fun h =>
          hu_not_r (List.mem_toFinset.mp (Finset.mem_inter.mp h).1)
        have hz_notin : z ∉ r.support.toFinset ∩ C := fun h =>
          hz_not_r (List.mem_toFinset.mp (Finset.mem_inter.mp h).1)
        rw [hIeq, hCeq, Finset.card_insert_of_notMem hu_notin, Finset.card_insert_of_notMem hz_notin]
        omega
      · have ih := path_card_inter_le_add_one G I C hdisj hnb (Walk.cons hadj' r) hp_q
        have hIsub : (Walk.cons hadj (Walk.cons hadj' r)).support.toFinset ∩ I ⊆
            (Walk.cons hadj' r).support.toFinset ∩ I := by
          intro x hx
          simp only [Walk.support_cons, List.toFinset_cons, Finset.mem_inter, Finset.mem_insert] at hx ⊢
          rcases hx.1 with rfl | hx'
          · exact (hu hx.2).elim
          · exact ⟨hx', hx.2⟩
        have hCsub : (Walk.cons hadj' r).support.toFinset ∩ C ⊆
            (Walk.cons hadj (Walk.cons hadj' r)).support.toFinset ∩ C := by
          intro x hx
          simp only [Walk.support_cons, List.toFinset_cons, Finset.mem_inter, Finset.mem_insert] at hx ⊢
          exact ⟨Or.inr hx.1, hx.2⟩
        calc ((Walk.cons hadj (Walk.cons hadj' r)).support.toFinset ∩ I).card
            ≤ ((Walk.cons hadj' r).support.toFinset ∩ I).card := Finset.card_le_card hIsub
          _ ≤ ((Walk.cons hadj' r).support.toFinset ∩ C).card + 1 := ih
          _ ≤ ((Walk.cons hadj (Walk.cons hadj' r)).support.toFinset ∩ C).card + 1 :=
              Nat.add_le_add_right (Finset.card_le_card hCsub) 1

omit [Fintype α] in
/-- If in addition a path `p` contains a vertex outside `I ∪ C`, then
`(p.support.toFinset ∩ I).card ≤ (p.support.toFinset ∩ C).card`. -/
private lemma path_card_inter_le_of_exists_outside (G : SimpleGraph α) (I C : Finset α)
    (hdisj : Disjoint I C) (hnb : ∀ a ∈ I, ∀ w, G.Adj a w → w ∈ C) :
    ∀ {u v : α} (p : G.Walk u v), p.IsPath → (∃ w ∈ p.support, w ∉ I ∧ w ∉ C) →
      (p.support.toFinset ∩ I).card ≤ (p.support.toFinset ∩ C).card
  | u, _, Walk.nil, _, ⟨w, hw, hwI, _⟩ => by
      simp only [Walk.support_nil, List.mem_singleton] at hw
      subst hw
      have : ({w} ∩ I : Finset α) = ∅ := by
        ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rintro ⟨rfl, hxI⟩; exact hwI hxI
      simp [this]
  | u, _, Walk.cons (v := z) hadj q, hp, ⟨w, hw, hwI, hwC⟩ => by
      have hnd := hp.support_nodup
      simp only [Walk.support_cons, List.nodup_cons] at hnd
      have hu_not_q : u ∉ q.support := hnd.1
      have hp_q : q.IsPath := Walk.IsPath.mk' hnd.2
      by_cases huC : u ∈ C
      · have huI : u ∉ I := Finset.disjoint_right.mp hdisj huC
        have hle := path_card_inter_le_add_one G I C hdisj hnb q hp_q
        have hIeq : (Walk.cons hadj q).support.toFinset ∩ I = q.support.toFinset ∩ I := by
          ext x
          simp only [Walk.support_cons, List.toFinset_cons, Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hx, hxI⟩
            · exact (huI hxI).elim
            · exact ⟨hx, hxI⟩
          · rintro ⟨hx, hxI⟩; exact ⟨Or.inr hx, hxI⟩
        have hCeq : (Walk.cons hadj q).support.toFinset ∩ C = insert u (q.support.toFinset ∩ C) := by
          ext x
          simp only [Walk.support_cons, List.toFinset_cons, Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hx, hxC⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hx, hxC⟩
          · rintro (rfl | ⟨hx, hxC⟩)
            · exact ⟨Or.inl rfl, huC⟩
            · exact ⟨Or.inr hx, hxC⟩
        have hu_notin : u ∉ q.support.toFinset ∩ C := fun h =>
          hu_not_q (List.mem_toFinset.mp (Finset.mem_inter.mp h).1)
        rw [hIeq, hCeq, Finset.card_insert_of_notMem hu_notin]
        exact hle
      · by_cases huI : u ∈ I
        · have hzC : z ∈ C := hnb u huI z hadj
          have hzI : z ∉ I := Finset.disjoint_right.mp hdisj hzC
          cases q with
          | nil =>
            simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
              or_false] at hw
            rcases hw with rfl | rfl
            · exact (hwI huI).elim
            · exact (hwC hzC).elim
          | cons hadj' r =>
            have hnd_q := hp_q.support_nodup
            simp only [Walk.support_cons, List.nodup_cons] at hnd_q
            have hz_not_r : z ∉ r.support := hnd_q.1
            have hp_r : r.IsPath := Walk.IsPath.mk' hnd_q.2
            have hu_not_r : u ∉ r.support := fun h => hu_not_q (List.mem_cons_of_mem z h)
            have hw_r : w ∈ r.support := by
              simp only [Walk.support_cons, List.mem_cons] at hw
              rcases hw with rfl | rfl | hr
              · exact (hwI huI).elim
              · exact (hwC hzC).elim
              · exact hr
            have ih := path_card_inter_le_of_exists_outside G I C hdisj hnb r hp_r ⟨w, hw_r, hwI, hwC⟩
            have hIeq : (Walk.cons hadj (Walk.cons hadj' r)).support.toFinset ∩ I =
                insert u (r.support.toFinset ∩ I) := by
              ext x
              simp only [Walk.support_cons, List.toFinset_cons, Finset.mem_inter, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | rfl | hx, hxI⟩
                · exact Or.inl rfl
                · exact (hzI hxI).elim
                · exact Or.inr ⟨hx, hxI⟩
              · rintro (rfl | ⟨hx, hxI⟩)
                · exact ⟨Or.inl rfl, huI⟩
                · exact ⟨Or.inr (Or.inr hx), hxI⟩
            have hCeq : (Walk.cons hadj (Walk.cons hadj' r)).support.toFinset ∩ C =
                insert z (r.support.toFinset ∩ C) := by
              ext x
              simp only [Walk.support_cons, List.toFinset_cons, Finset.mem_inter, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | rfl | hx, hxC⟩
                · exact (huC hxC).elim
                · exact Or.inl rfl
                · exact Or.inr ⟨hx, hxC⟩
              · rintro (rfl | ⟨hx, hxC⟩)
                · exact ⟨Or.inr (Or.inl rfl), hzC⟩
                · exact ⟨Or.inr (Or.inr hx), hxC⟩
            have hu_notin : u ∉ r.support.toFinset ∩ I := fun h =>
              hu_not_r (List.mem_toFinset.mp (Finset.mem_inter.mp h).1)
            have hz_notin : z ∉ r.support.toFinset ∩ C := fun h =>
              hz_not_r (List.mem_toFinset.mp (Finset.mem_inter.mp h).1)
            rw [hIeq, hCeq, Finset.card_insert_of_notMem hu_notin, Finset.card_insert_of_notMem hz_notin]
            omega
        · have hzI : z ∉ I := fun h => huC (hnb z h u hadj.symm)
          have hIeq : (Walk.cons hadj q).support.toFinset ∩ I = q.support.toFinset ∩ I := by
            ext x
            simp only [Walk.support_cons, List.toFinset_cons, Finset.mem_inter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hx, hxI⟩
              · exact (huI hxI).elim
              · exact ⟨hx, hxI⟩
            · rintro ⟨hx, hxI⟩; exact ⟨Or.inr hx, hxI⟩
          have hCeq : (Walk.cons hadj q).support.toFinset ∩ C = q.support.toFinset ∩ C := by
            ext x
            simp only [Walk.support_cons, List.toFinset_cons, Finset.mem_inter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hx, hxC⟩
              · exact (huC hxC).elim
              · exact ⟨hx, hxC⟩
            · rintro ⟨hx, hxC⟩; exact ⟨Or.inr hx, hxC⟩
          rw [hIeq, hCeq]
          by_cases hzC : z ∈ C
          · cases q with
            | nil =>
              simp only [Walk.support_nil, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
                Finset.singleton_inter_of_notMem hzI, Finset.card_empty, Nat.zero_le]
            | cons hadj' r =>
              have hnd_q := hp_q.support_nodup
              simp only [Walk.support_cons, List.nodup_cons] at hnd_q
              have hz_not_r : z ∉ r.support := hnd_q.1
              have hp_r : r.IsPath := Walk.IsPath.mk' hnd_q.2
              have hle := path_card_inter_le_add_one G I C hdisj hnb r hp_r
              have hIeq' : (Walk.cons hadj' r).support.toFinset ∩ I = r.support.toFinset ∩ I := by
                ext x
                simp only [Walk.support_cons, List.toFinset_cons, Finset.mem_inter, Finset.mem_insert]
                constructor
                · rintro ⟨rfl | hx, hxI⟩
                  · exact (hzI hxI).elim
                  · exact ⟨hx, hxI⟩
                · rintro ⟨hx, hxI⟩; exact ⟨Or.inr hx, hxI⟩
              have hCeq' : (Walk.cons hadj' r).support.toFinset ∩ C = insert z (r.support.toFinset ∩ C) := by
                ext x
                simp only [Walk.support_cons, List.toFinset_cons, Finset.mem_inter, Finset.mem_insert]
                constructor
                · rintro ⟨rfl | hx, hxC⟩
                  · exact Or.inl rfl
                  · exact Or.inr ⟨hx, hxC⟩
                · rintro (rfl | ⟨hx, hxC⟩)
                  · exact ⟨Or.inl rfl, hzC⟩
                  · exact ⟨Or.inr hx, hxC⟩
              have hz_notin : z ∉ r.support.toFinset ∩ C := fun h =>
                hz_not_r (List.mem_toFinset.mp (Finset.mem_inter.mp h).1)
              rw [hIeq', hCeq', Finset.card_insert_of_notMem hz_notin]
              exact hle
          · exact path_card_inter_le_of_exists_outside G I C hdisj hnb q hp_q
              ⟨z, Walk.start_mem_support q, hzI, hzC⟩

/-- If `L` is a set of degree-1 vertices whose unique neighbor is `u`, and there is a vertex `w`
outside `insert u L`, then `L.card ≤ P.card` for any path cover `P`. -/
private lemma card_leaves_at_vertex_le_pathCover (G : SimpleGraph α)
    (u w : α) (L : Finset α) (P : Finset (Finset α)) (hP : WOWII418b.IsPathCover G P)
    (hL_uniq : ∀ a ∈ L, ∀ z, G.Adj a z → z = u)
    (hw_ne_u : w ≠ u) (hw_notL : w ∉ L) :
    L.card ≤ P.card := by
  classical
  have hu_cov : u ∈ P.biUnion id := hP.2.1 (Finset.mem_univ u)
  obtain ⟨s_u, hs_uP, hus_u⟩ := Finset.mem_biUnion.mp hu_cov
  obtain ⟨x, y, p, hp, hsu_eq⟩ := hP.2.2 s_u hs_uP
  have hsing : ∀ a ∈ L \ s_u, ({a} : Finset α) ∈ P := by
    intro a ha
    obtain ⟨haL, ha_notsu⟩ := Finset.mem_sdiff.mp ha
    have ha_cov : a ∈ P.biUnion id := hP.2.1 (Finset.mem_univ a)
    obtain ⟨s_a, hs_aP, has_a⟩ := Finset.mem_biUnion.mp ha_cov
    have hne_s : s_a ≠ s_u := fun heq => ha_notsu (heq ▸ has_a)
    have hu_notsa : u ∉ s_a := fun hu_in =>
      Finset.disjoint_left.mp (hP.1 s_a hs_aP s_u hs_uP hne_s) hu_in hus_u
    obtain ⟨x_a, y_a, p_a, _, hsa_eq⟩ := hP.2.2 s_a hs_aP
    cases p_a with
    | nil =>
      have hx_eq : x_a = a := by
        simp only [id_eq, hsa_eq, Walk.support_nil, List.toFinset_cons, List.toFinset_nil,
          insert_empty_eq, Finset.mem_singleton] at has_a
        exact has_a.symm
      subst hx_eq
      rw [hsa_eq] at hs_aP
      simpa using hs_aP
    | cons hadj' q' =>
      exfalso
      have ha_supp : a ∈ (Walk.cons hadj' q').support := by
        simp only [id_eq, hsa_eq, List.mem_toFinset] at has_a
        exact has_a
      obtain ⟨z, hz_supp, haz⟩ :=
        walk_exists_adj_in_support G (Walk.cons hadj' q') (by simp) a ha_supp
      have hzu : z = u := hL_uniq a haL z haz
      subst hzu
      exact hu_notsa (by rw [hsa_eq, List.mem_toFinset]; exact hz_supp)
  have hend : ∀ a ∈ L ∩ s_u, a = x ∨ a = y := by
    intro a ha
    obtain ⟨haL, hasu⟩ := Finset.mem_inter.mp ha
    by_contra hnot
    push Not at hnot
    have ha_supp : a ∈ p.support := by rw [hsu_eq, List.mem_toFinset] at hasu; exact hasu
    obtain ⟨w₁, w₂, hne, h1, h2⟩ := path_internal_two_adj G p hp a ha_supp hnot.1 hnot.2
    exact hne ((hL_uniq a haL w₁ h1).trans (hL_uniq a haL w₂ h2).symm)
  have hsub_xy : L ∩ s_u ⊆ ({x, y} : Finset α) := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact hend a ha
  have hinter_le2 : (L ∩ s_u).card ≤ 2 :=
    (Finset.card_le_card hsub_xy).trans Finset.card_le_two
  have hcard_split : L.card = (L ∩ s_u).card + (L \ s_u).card :=
    (Finset.card_inter_add_card_sdiff L s_u).symm
  let S_sing : Finset (Finset α) := (L \ s_u).image (fun a => ({a} : Finset α))
  have hS_sing_card : S_sing.card = (L \ s_u).card :=
    Finset.card_image_of_injective _ Finset.singleton_injective
  have hS_sing_sub : S_sing ⊆ P := by
    intro s hs
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
    exact hsing a ha
  have hsu_not_sing : s_u ∉ S_sing := by
    intro hmem
    obtain ⟨a, ha, h_eq⟩ := Finset.mem_image.mp hmem
    have ha_notsu := (Finset.mem_sdiff.mp ha).2
    have : a ∈ s_u := h_eq ▸ Finset.mem_singleton_self a
    exact ha_notsu this
  by_cases h2 : (L ∩ s_u).card ≤ 1
  · have hsubP : insert s_u S_sing ⊆ P := Finset.insert_subset_iff.mpr ⟨hs_uP, hS_sing_sub⟩
    have hle := Finset.card_le_card hsubP
    rw [Finset.card_insert_of_notMem hsu_not_sing, hS_sing_card] at hle
    omega
  · have heq2 : (L ∩ s_u).card = 2 := by omega
    have hxy : x ≠ y := by
      intro hxy_eq
      subst hxy_eq
      have : (L ∩ s_u).card ≤ 1 := by
        calc (L ∩ s_u).card ≤ ({x, x} : Finset α).card := Finset.card_le_card hsub_xy
          _ = 1 := by simp
      omega
    have hcard_xy : ({x, y} : Finset α).card = 2 := Finset.card_pair hxy
    have heq_xy : L ∩ s_u = {x, y} := Finset.eq_of_subset_of_card_le hsub_xy (by omega)
    have hxL : x ∈ L := (Finset.mem_inter.mp (heq_xy ▸ Finset.mem_insert_self x {y})).1
    have hyL : y ∈ L :=
      (Finset.mem_inter.mp (heq_xy ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))).1
    have hsu_three : s_u = {x, u, y} := by
      rw [hsu_eq]
      exact path_support_eq_three_of_unique_adj G p hp hxy (hL_uniq x hxL) (hL_uniq y hyL)
    have hw_cov : w ∈ P.biUnion id := hP.2.1 (Finset.mem_univ w)
    obtain ⟨s_w, hs_wP, hws_w⟩ := Finset.mem_biUnion.mp hw_cov
    have hw_notsu : w ∉ s_u := by
      rw [hsu_three]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hw_notL (h ▸ hxL), hw_ne_u, fun h => hw_notL (h ▸ hyL)⟩
    have hsw_ne_su : s_w ≠ s_u := fun h => hw_notsu (h ▸ hws_w)
    have hsw_not_sing : s_w ∉ S_sing := by
      intro hmem
      obtain ⟨a, ha, h_eq⟩ := Finset.mem_image.mp hmem
      have haL := (Finset.mem_sdiff.mp ha).1
      have hwa : w = a := Finset.mem_singleton.mp (h_eq ▸ hws_w)
      exact hw_notL (hwa ▸ haL)
    have hsubP : insert s_w (insert s_u S_sing) ⊆ P :=
      Finset.insert_subset_iff.mpr ⟨hs_wP, Finset.insert_subset_iff.mpr ⟨hs_uP, hS_sing_sub⟩⟩
    have hle := Finset.card_le_card hsubP
    rw [Finset.card_insert_of_notMem (by simp [hsw_ne_su, hsw_not_sing]),
        Finset.card_insert_of_notMem hsu_not_sing, hS_sing_card] at hle
    omega

/--
WOWII [Conjecture 418b](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html):

For a simple connected graph $G$ on $n > 3$ vertices,
$$i(G) \le \alpha(G[V - A]) + |E(G[N(A)])| \, p(G),$$
where $i(G)$ is the independent domination number (the minimum size of an independent dominating
set), $\alpha(H)$ is the independence number of $H$, $A$ is the set of vertices of minimum degree,
$N(S)$ is the set of vertices adjacent to a vertex of $S$, and $p(G)$ is the path covering number.
-/
theorem conjecture418b_proof (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 3 < Fintype.card α) :
    let A := Finset.univ.filter fun v => G.degree v = G.minDegree
    let N : Finset α → Finset α := fun S => Finset.univ.filter fun v => ∃ u ∈ S, G.Adj u v
    WOWII418b.indepDominationNumber G ≤
      (G.induce (↑Aᶜ : Set α)).indepNum + (WOWII418b.internalEdges G (N A)).card * WOWII418b.pathCoverNumber G := by
  classical
  intro A N
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hdeg_pos : ∀ v : α, 1 ≤ G.degree v := by
    intro v
    obtain ⟨w, hw⟩ := exists_ne v
    obtain ⟨p⟩ := h v w
    cases p with
    | nil => exact (hw rfl).elim
    | @cons _ z _ hadj _ =>
      have hz : z ∈ G.neighborFinset v := (mem_neighborFinset G v z).mpr hadj
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨z, hz⟩
  have hmind_pos : 1 ≤ G.minDegree := by
    obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    rw [hv]
    exact hdeg_pos v
  let B : Finset α := N A \ A
  let A₁ : Finset α := A.filter fun a => ∃ a' ∈ A, G.Adj a a'
  let A₀ : Finset α := A \ A₁
  have hB_sub_NA : B ⊆ N A := Finset.sdiff_subset
  have hA₁_sub_NA : A₁ ⊆ N A := by
    intro a ha
    obtain ⟨_, a', ha'A, hadj⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, a', ha'A, hadj.symm⟩
  have hdisj_BA₁ : Disjoint B A₁ := by
    rw [Finset.disjoint_left]
    intro x hxB hxA₁
    exact (Finset.mem_sdiff.mp hxB).2 (Finset.mem_filter.mp hxA₁).1
  have hedges_split :
      (WOWII418b.internalEdges G B).card + (WOWII418b.internalEdges G A₁).card ≤ (WOWII418b.internalEdges G (N A)).card :=
    card_internalEdges_add_le G (N A) B A₁ hB_sub_NA hA₁_sub_NA hdisj_BA₁
  obtain ⟨J, _, hJB, hJ_ind, hJ_max⟩ :=
    exists_maximal_indep_subset G B ∅ (Finset.empty_subset B) (by simp [IsIndepSet])
  let C : Finset α := B \ J
  have hC_le_eB : C.card ≤ (WOWII418b.internalEdges G B).card := by
    apply card_le_internalEdges_of_adj_disjoint G B C J Finset.sdiff_subset hJB
    · exact Finset.sdiff_disjoint
    · intro u hu
      obtain ⟨huB, huJ⟩ := Finset.mem_sdiff.mp hu
      exact hJ_max u huB huJ
  have hJ_sub_Ac : J ⊆ Aᶜ := by
    intro x hx
    exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp (hJB hx)).2
  obtain ⟨I₁, hJI₁, hI₁Ac, hI₁_ind, hI₁_max⟩ :=
    exists_maximal_indep_subset G Aᶜ J hJ_sub_Ac hJ_ind
  have hI₁_le_alpha : I₁.card ≤ (G.induce (↑Aᶜ : Set α)).indepNum :=
    card_le_indepNum_induce G A I₁ hI₁Ac hI₁_ind
  obtain ⟨I, hI₁I, _, hI_ind, hI_max⟩ :=
    exists_maximal_indep_subset G Finset.univ I₁ (Finset.subset_univ I₁) hI₁_ind
  have hI_dom : WOWII418b.IsDominating G (I : Set α) := by
    intro v
    by_cases hv : v ∈ I
    · exact Or.inl hv
    · obtain ⟨w, hw, hadj⟩ := hI_max v (Finset.mem_univ v) hv
      exact Or.inr ⟨w, hw, hadj⟩
  have hi_le_I : WOWII418b.indepDominationNumber G ≤ I.card :=
    Nat.sInf_le ⟨I, ⟨hI_ind, hI_dom, rfl⟩⟩
  let IA : Finset α := I \ I₁
  have hIA_sub_A : IA ⊆ A := by
    intro v hv
    obtain ⟨hvI, hvI₁⟩ := Finset.mem_sdiff.mp hv
    by_contra hvA
    have hvAc : v ∈ Aᶜ := Finset.mem_compl.mpr hvA
    obtain ⟨w, hwI₁, hadj⟩ := hI₁_max v hvAc hvI₁
    exact hI_ind hvI (hI₁I hwI₁) hadj.ne hadj
  let IA₀ : Finset α := IA ∩ A₀
  let IA₁ : Finset α := IA ∩ A₁
  have hI_card_eq : I.card = I₁.card + IA₀.card + IA₁.card := by
    have h1 : I.card = I₁.card + IA.card := by
      have hsd : IA.card + I₁.card = I.card := Finset.card_sdiff_add_card_eq_card hI₁I
      omega
    have h2 : IA.card = IA₀.card + IA₁.card := by
      have hdisj : Disjoint IA₀ IA₁ := by
        rw [Finset.disjoint_left]
        intro x hx₀ hx₁
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx₀).2).2 (Finset.mem_inter.mp hx₁).2
      have hunion : IA₀ ∪ IA₁ = IA := by
        ext x
        simp only [IA₀, IA₁, A₀, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        constructor
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
        · intro hx
          by_cases hxA₁ : x ∈ A₁
          · exact Or.inr ⟨hx, hxA₁⟩
          · exact Or.inl ⟨hx, hIA_sub_A hx, hxA₁⟩
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    omega
  obtain ⟨P, hP_card, hP⟩ := exists_min_pathCover G
  have hP_pos : 1 ≤ P.card := pathCover_card_pos G hP
  have hIA₁_le : IA₁.card ≤ (WOWII418b.internalEdges G A₁).card * P.card := by
    have hIA₁_le_eA₁ : IA₁.card ≤ (WOWII418b.internalEdges G A₁).card := by
      apply card_le_internalEdges_of_adj_disjoint G A₁ IA₁ (A₁ \ IA₁)
        Finset.inter_subset_right Finset.sdiff_subset Finset.disjoint_sdiff
      intro a ha
      obtain ⟨haIA, haA₁⟩ := Finset.mem_inter.mp ha
      obtain ⟨haA, a', ha'A, hadj⟩ := Finset.mem_filter.mp haA₁
      have ha'A₁ : a' ∈ A₁ := Finset.mem_filter.mpr ⟨ha'A, a, haA, hadj.symm⟩
      have ha'_not_IA₁ : a' ∉ IA₁ := by
        intro ha'IA₁
        have haI : a ∈ I := (Finset.mem_sdiff.mp haIA).1
        have ha'I : a' ∈ I := (Finset.mem_sdiff.mp (Finset.mem_inter.mp ha'IA₁).1).1
        exact hI_ind haI ha'I hadj.ne hadj
      exact ⟨a', Finset.mem_sdiff.mpr ⟨ha'A₁, ha'_not_IA₁⟩, hadj⟩
    calc IA₁.card ≤ (WOWII418b.internalEdges G A₁).card := hIA₁_le_eA₁
      _ = (WOWII418b.internalEdges G A₁).card * 1 := (Nat.mul_one _).symm
      _ ≤ (WOWII418b.internalEdges G A₁).card * P.card := Nat.mul_le_mul_left _ hP_pos
  have hIA₀_nb_C : ∀ a ∈ IA₀, ∀ w, G.Adj a w → w ∈ C := by
    intro a ha w hadj
    obtain ⟨haIA, haA₀⟩ := Finset.mem_inter.mp ha
    obtain ⟨haA, ha_notA₁⟩ := Finset.mem_sdiff.mp haA₀
    have hw_notA : w ∉ A := by
      intro hwA
      exact ha_notA₁ (Finset.mem_filter.mpr ⟨haA, w, hwA, hadj⟩)
    have hwB : w ∈ B := Finset.mem_sdiff.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ w, a, haA, hadj⟩, hw_notA⟩
    have hw_notJ : w ∉ J := by
      intro hwJ
      have haI : a ∈ I := (Finset.mem_sdiff.mp haIA).1
      have hwI : w ∈ I := hI₁I (hJI₁ hwJ)
      exact hI_ind haI hwI hadj.ne hadj
    exact Finset.mem_sdiff.mpr ⟨hwB, hw_notJ⟩
  have hdisj_IA₀_C : Disjoint IA₀ C := by
    rw [Finset.disjoint_left]
    intro x hx₀ hxC
    have hxA : x ∈ A := hIA_sub_A (Finset.mem_inter.mp hx₀).1
    have hx_notA : x ∉ A := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxC).1).2
    exact hx_notA hxA
  have hIA₀_le : IA₀.card ≤ (WOWII418b.internalEdges G B).card * P.card := by
    suffices hC_bound : IA₀.card ≤ C.card * P.card from
      hC_bound.trans (Nat.mul_le_mul_right P.card hC_le_eB)
    by_cases hIA₀_empty : IA₀ = ∅
    · simp [hIA₀_empty]
    obtain ⟨a₀, ha₀⟩ := Finset.nonempty_iff_ne_empty.mpr hIA₀_empty
    have ha₀A : a₀ ∈ A := hIA_sub_A (Finset.mem_inter.mp ha₀).1
    have ha₀_deg : G.degree a₀ = G.minDegree := (Finset.mem_filter.mp ha₀A).2
    by_cases hmind1 : G.minDegree = 1
    · let L : α → Finset α := fun u => IA₀.filter fun a => G.Adj a u
      have hIA₀_sub : IA₀ ⊆ C.biUnion L := by
        intro a ha
        have hpos : 0 < (G.neighborFinset a).card := by
          rw [G.card_neighborFinset_eq_degree]; exact hdeg_pos a
        obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
        have hau : G.Adj a u := (mem_neighborFinset G a u).mp hu
        exact Finset.mem_biUnion.mpr ⟨u, hIA₀_nb_C a ha u hau, Finset.mem_filter.mpr ⟨ha, hau⟩⟩
      have hsum_le : IA₀.card ≤ ∑ u ∈ C, (L u).card :=
        (Finset.card_le_card hIA₀_sub).trans Finset.card_biUnion_le
      have hLu_le : ∀ u ∈ C, (L u).card ≤ P.card := by
        intro u huC
        obtain ⟨huB, huJ⟩ := Finset.mem_sdiff.mp huC
        obtain ⟨w, hwJ, _⟩ := hJ_max u huB huJ
        have hw_ne_u : w ≠ u := fun h => huJ (h ▸ hwJ)
        have hw_notL : w ∉ L u := by
          intro hwL
          have hwA : w ∈ A := hIA_sub_A (Finset.mem_inter.mp (Finset.mem_filter.mp hwL).1).1
          exact (Finset.mem_sdiff.mp (hJB hwJ)).2 hwA
        apply card_leaves_at_vertex_le_pathCover G u w (L u) P hP
        · intro a ha z haz
          obtain ⟨haIA₀, hau⟩ := Finset.mem_filter.mp ha
          have haA : a ∈ A := hIA_sub_A (Finset.mem_inter.mp haIA₀).1
          have hdeg1 : (G.neighborFinset a).card = 1 := by
            rw [G.card_neighborFinset_eq_degree, (Finset.mem_filter.mp haA).2, hmind1]
          obtain ⟨t, ht⟩ := Finset.card_eq_one.mp hdeg1
          have hz_eq : z = t := Finset.mem_singleton.mp (ht ▸ (mem_neighborFinset G a z).mpr haz)
          have hu_eq : u = t := Finset.mem_singleton.mp (ht ▸ (mem_neighborFinset G a u).mpr hau)
          exact hz_eq.trans hu_eq.symm
        · exact hw_ne_u
        · exact hw_notL
      calc IA₀.card ≤ ∑ u ∈ C, (L u).card := hsum_le
        _ ≤ ∑ _u ∈ C, P.card := Finset.sum_le_sum hLu_le
        _ = C.card * P.card := by simp
    · have hmind2 : 2 ≤ G.minDegree := by omega
      have hC_ge2 : 2 ≤ C.card := by
        have hsub : G.neighborFinset a₀ ⊆ C := by
          intro w hw
          exact hIA₀_nb_C a₀ ha₀ w ((mem_neighborFinset G a₀ w).mp hw)
        calc 2 ≤ G.minDegree := hmind2
          _ = G.degree a₀ := ha₀_deg.symm
          _ = (G.neighborFinset a₀).card := (G.card_neighborFinset_eq_degree a₀).symm
          _ ≤ C.card := Finset.card_le_card hsub
      by_cases hP1 : P.card = 1
      · obtain ⟨s₀, hs₀⟩ := Finset.card_eq_one.mp hP1
        have hs₀P : s₀ ∈ P := hs₀ ▸ Finset.mem_singleton_self s₀
        obtain ⟨x, y, p, hp, hs₀_eq⟩ := hP.2.2 s₀ hs₀P
        have hs₀_univ : s₀ = Finset.univ := by
          ext v
          simp only [Finset.mem_univ, iff_true]
          have hv := hP.2.1 (Finset.mem_univ v)
          rw [hs₀] at hv
          simpa using hv
        obtain ⟨u₀, hu₀C⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
        obtain ⟨hu₀B, hu₀J⟩ := Finset.mem_sdiff.mp hu₀C
        obtain ⟨w, hwJ, _⟩ := hJ_max u₀ hu₀B hu₀J
        have hw_supp : w ∈ p.support := by
          have : w ∈ s₀ := hs₀_univ ▸ Finset.mem_univ w
          rw [hs₀_eq, List.mem_toFinset] at this
          exact this
        have hw_notIA₀ : w ∉ IA₀ := by
          intro hwIA₀
          have hwA : w ∈ A := hIA_sub_A (Finset.mem_inter.mp hwIA₀).1
          exact (Finset.mem_sdiff.mp (hJB hwJ)).2 hwA
        have hw_notC : w ∉ C := fun h => (Finset.mem_sdiff.mp h).2 hwJ
        have hle := path_card_inter_le_of_exists_outside G IA₀ C hdisj_IA₀_C hIA₀_nb_C p hp
          ⟨w, hw_supp, hw_notIA₀, hw_notC⟩
        rw [← hs₀_eq, hs₀_univ, Finset.univ_inter, Finset.univ_inter] at hle
        rw [hP1, Nat.mul_one]
        exact hle
      · have hP2 : 2 ≤ P.card := by omega
        have hsum_I : IA₀.card = ∑ s ∈ P, (s ∩ IA₀).card := by
          have hunion : P.biUnion (fun s => s ∩ IA₀) = IA₀ := by
            ext x
            simp only [Finset.mem_biUnion, Finset.mem_inter]
            constructor
            · rintro ⟨_, _, _, hx⟩; exact hx
            · intro hx
              obtain ⟨s, hsP, hxs⟩ := Finset.mem_biUnion.mp (hP.2.1 (Finset.mem_univ x))
              exact ⟨s, hsP, hxs, hx⟩
          calc IA₀.card = (P.biUnion fun s => s ∩ IA₀).card := congrArg Finset.card hunion.symm
            _ = ∑ s ∈ P, (s ∩ IA₀).card := Finset.card_biUnion fun s₁ hs₁ s₂ hs₂ hne =>
                (hP.1 s₁ hs₁ s₂ hs₂ hne).mono Finset.inter_subset_left Finset.inter_subset_left
        have hsum_C : C.card = ∑ s ∈ P, (s ∩ C).card := by
          have hunion : P.biUnion (fun s => s ∩ C) = C := by
            ext x
            simp only [Finset.mem_biUnion, Finset.mem_inter]
            constructor
            · rintro ⟨_, _, _, hx⟩; exact hx
            · intro hx
              obtain ⟨s, hsP, hxs⟩ := Finset.mem_biUnion.mp (hP.2.1 (Finset.mem_univ x))
              exact ⟨s, hsP, hxs, hx⟩
          calc C.card = (P.biUnion fun s => s ∩ C).card := congrArg Finset.card hunion.symm
            _ = ∑ s ∈ P, (s ∩ C).card := Finset.card_biUnion fun s₁ hs₁ s₂ hs₂ hne =>
                (hP.1 s₁ hs₁ s₂ hs₂ hne).mono Finset.inter_subset_left Finset.inter_subset_left
        have hstep : ∀ s ∈ P, (s ∩ IA₀).card ≤ (s ∩ C).card + 1 := by
          intro s hsP
          obtain ⟨x, y, p, hp, hs_eq⟩ := hP.2.2 s hsP
          rw [hs_eq]
          exact path_card_inter_le_add_one G IA₀ C hdisj_IA₀_C hIA₀_nb_C p hp
        have hadd : IA₀.card ≤ C.card + P.card := by
          rw [hsum_I, hsum_C]
          calc ∑ s ∈ P, (s ∩ IA₀).card
              ≤ ∑ s ∈ P, ((s ∩ C).card + 1) := Finset.sum_le_sum hstep
            _ = (∑ s ∈ P, (s ∩ C).card) + P.card := by simp [Finset.sum_add_distrib]
        have hmul : C.card + P.card ≤ C.card * P.card := by
          nlinarith
        exact hadd.trans hmul
  rw [← hP_card]
  calc WOWII418b.indepDominationNumber G
      ≤ I.card := hi_le_I
    _ = I₁.card + IA₀.card + IA₁.card := hI_card_eq
    _ ≤ (G.induce (↑Aᶜ : Set α)).indepNum +
          (WOWII418b.internalEdges G B).card * P.card + (WOWII418b.internalEdges G A₁).card * P.card := by
        omega
    _ = (G.induce (↑Aᶜ : Set α)).indepNum +
          ((WOWII418b.internalEdges G B).card + (WOWII418b.internalEdges G A₁).card) * P.card := by
        ring
    _ ≤ (G.induce (↑Aᶜ : Set α)).indepNum + (WOWII418b.internalEdges G (N A)).card * P.card := by
        exact Nat.add_le_add_left (Nat.mul_le_mul_right P.card hedges_split) _

end WOWII418b
