import OMAStatements.S_arxiv_2507_14473
import Mathlib

/-!
# Disproof of Conjecture 1 of arXiv 2507.14473

Conjecture 1 of Sheffield and Xi says that every pair `(r, c)` realised by a triangle-regular
graph is also realised by a triangle-regular abelian Cayley graph. The icosahedron is
`(5, 5)`-triangle-regular: every vertex has five neighbours, which span a five-cycle. No abelian
Cayley graph is `(5, 5)`-triangle-regular.

Proof outline for the Cayley side. Let `S` be the connection set, so `|S| = 5`, `S = -S` and
`0 ∉ S`. The neighbourhood of `0` is `S`, and twice its number of edges is the number `N` of
pairs `(x, y) ∈ S × S` with `y - x ∈ S`, so `N = 10`.
* The map `(x, y) ↦ (y - x, -x)` permutes these pairs and has order three; its fixed points are
  the pairs `(x, -x)` with `3x = 0`. Hence `N ≡ z (mod 3)` where `z` counts the elements of `S` of
  order three, so `z ≡ 1 (mod 3)`, and `z ∈ {1, 4}`.
* `z = 1` is impossible since the elements of order three come in pairs `x ≠ -x`.
* If `z = 4`, the remaining element `e` satisfies `e = -e`. Every pair `(x, y)` counted by `N` has
  `x`, `y`, `y - x` all of order three, and then `y = -x` (otherwise `x, -x, y, -y, y - x` would
  be five distinct elements of order three). So `N ≤ 4`, a contradiction.
-/

namespace OMA.P_arxiv_2507_14473

open Finset OMA.S_arxiv_2507_14473


theorem two_mul_card_induce {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s : Finset V) :
    2 * Nat.card (G.induce (s : Set V)).edgeSet =
      ((s ×ˢ s).filter fun p => G.Adj p.1 p.2).card := by
  classical
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
    ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  have hdeg : ∀ v : (s : Set V), (G.induce (s : Set V)).degree v =
      (s.filter fun y => G.Adj v y).card := by
    intro v
    rw [← SimpleGraph.card_neighborSet_eq_degree, Fintype.card_subtype]
    apply Finset.card_bij (fun x _ => x.1)
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborSet,
        SimpleGraph.comap_adj, Function.Embedding.coe_subtype] at ha ⊢
      exact ⟨a.2, ha⟩
    · intro a _ b _ h
      exact Subtype.ext h
    · intro b hb
      simp only [Finset.mem_filter] at hb
      exact ⟨⟨b, hb.1⟩, by simpa using hb.2, rfl⟩
  rw [Finset.sum_congr rfl (fun v _ => hdeg v), Finset.card_filter, Finset.sum_product]
  simp only [← Finset.card_filter]
  exact Finset.sum_coe_sort s (fun x => (s.filter fun y => G.Adj x y).card)


theorem core {B : Type*} [AddCommGroup B] [DecidableEq B] (T : Finset B) (h0 : (0 : B) ∉ T) (hneg : ∀ x ∈ T, -x ∈ T)
    (h5 : T.card = 5) (h10 : ((T ×ˢ T).filter fun p => p.2 - p.1 ∈ T).card = 10) : False := by
  set P := (T ×ˢ T).filter fun p => p.2 - p.1 ∈ T with hP
  set Z := T.filter fun x => x + x + x = 0 with hZ
  have memP : ∀ {x y : B}, (x, y) ∈ P ↔ x ∈ T ∧ y ∈ T ∧ y - x ∈ T := by
    intro x y; simp [hP, and_assoc]
  have memZ : ∀ {x : B}, x ∈ Z ↔ x ∈ T ∧ x + x + x = 0 := by
    intro x; simp [hZ]
  -- the rotation of order three on P
  have hrot : ∀ p ∈ P, (p.2 - p.1, -p.1) ∈ P := by
    rintro ⟨x, y⟩ hp
    rw [memP] at hp ⊢
    obtain ⟨hx, hy, hyx⟩ := hp
    refine ⟨hyx, hneg x hx, ?_⟩
    have : -x - (y - x) = -y := by abel
    rw [this]; exact hneg y hy
  let f : Function.End {p // p ∈ P} := fun p => ⟨(p.1.2 - p.1.1, -p.1.1), hrot p.1 p.2⟩
  have hf : f ^ 3 ^ 1 = 1 := by
    funext p
    apply Subtype.ext
    obtain ⟨⟨x, y⟩, hp⟩ := p
    show (f (f (f ⟨(x, y), hp⟩))).1 = (x, y)
    simp only [f, Prod.mk.injEq]
    constructor <;> abel
  have hmod := Equiv.Perm.card_fixedPoints_modEq (p := 3) (n := 1) hf
  rw [Fintype.card_coe, h10] at hmod
  have hfx : ∀ q : {p // p ∈ P}, f q = q → q.1.2 = -q.1.1 ∧ q.1.1 + q.1.1 + q.1.1 = 0 := by
    rintro ⟨⟨x, y⟩, hp⟩ h
    have h1 := congrArg (fun r : {p // p ∈ P} => r.1.1) h
    have h2 := congrArg (fun r : {p // p ∈ P} => r.1.2) h
    simp only [f] at h1 h2
    refine ⟨h2.symm, ?_⟩
    rw [← h2] at h1
    have : x + x + x = x - (-x - x) := by abel
    show x + x + x = 0
    rw [this, h1, sub_self]
  have hfix : Fintype.card (Function.fixedPoints f) = Z.card := by
    rw [← Fintype.card_coe Z]
    refine Fintype.card_congr
      { toFun := fun q => ⟨q.1.1.1, memZ.2 ⟨(memP.1 q.1.2).1, (hfx q.1 q.2).2⟩⟩
        invFun := fun x => ⟨⟨(x.1, -x.1), ?_⟩, ?_⟩
        left_inv := ?_
        right_inv := ?_ }
    · obtain ⟨hx, h3⟩ := memZ.1 x.2
      refine memP.2 ⟨hx, hneg _ hx, ?_⟩
      have : -x.1 - x.1 = x.1 := by linear_combination (norm := module) -h3
      rw [this]; exact hx
    · obtain ⟨hx, h3⟩ := memZ.1 x.2
      apply Subtype.ext
      simp only [f, Prod.mk.injEq, and_true]
      linear_combination (norm := module) -h3
    · rintro ⟨q, hq⟩
      have := (hfx q hq).1
      apply Subtype.ext; apply Subtype.ext
      ext
      · rfl
      · exact this.symm
    · intro x; rfl
  rw [hfix] at hmod
  have hZT : Z ⊆ T := Finset.filter_subset _ _
  have hZ5 : Z.card ≤ 5 := h5 ▸ Finset.card_le_card hZT
  have hT0 : ∀ x ∈ T, x ≠ 0 := fun x hx h => h0 (h ▸ hx)
  have hnz : ∀ x ∈ Z, x ≠ -x := by
    intro x hx hxx
    obtain ⟨hxT, h3⟩ := memZ.1 hx
    apply hT0 x hxT
    linear_combination (norm := module) h3 - hxx
  have hZneg : ∀ x ∈ Z, -x ∈ Z := by
    intro x hx
    obtain ⟨hxT, h3⟩ := memZ.1 hx
    exact memZ.2 ⟨hneg x hxT, by linear_combination (norm := module) -h3⟩
  have hc3 : Z.card % 3 = 1 := by
    have := hmod.symm
    unfold Nat.ModEq at this
    omega
  have hc : Z.card = 1 ∨ Z.card = 4 := by omega
  rcases hc with hc | hc
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc
    have haZ : a ∈ Z := by rw [ha]; exact Finset.mem_singleton_self a
    have hna := hZneg a haZ
    rw [ha, Finset.mem_singleton] at hna
    exact hnz a haZ hna.symm
  · have hsd : (T \ Z).card = 1 := by
      have := Finset.card_sdiff_add_card_eq_card hZT
      omega
    obtain ⟨e, he⟩ := Finset.card_eq_one.mp hsd
    have key : ∀ x ∈ T, x ∉ Z → x = e := by
      intro x hx hxZ
      have : x ∈ T \ Z := Finset.mem_sdiff.2 ⟨hx, hxZ⟩
      rw [he, Finset.mem_singleton] at this
      exact this
    have heTZ : e ∈ T \ Z := by rw [he]; exact Finset.mem_singleton_self e
    obtain ⟨heT, heZ⟩ := Finset.mem_sdiff.1 heTZ
    have hee : -e = e := by
      apply key _ (hneg e heT)
      intro hm
      apply heZ
      obtain ⟨_, h3⟩ := memZ.1 hm
      exact memZ.2 ⟨heT, by linear_combination (norm := module) -h3⟩
    have hcase : ∀ a ∈ T, a ∈ Z ∨ a = e := by
      intro a ha
      by_cases h : a ∈ Z
      · exact Or.inl h
      · exact Or.inr (key a ha h)
    have h3of : ∀ {a}, a ∈ Z → a + a + a = 0 := fun h => (memZ.1 h).2
    have hsub : P ⊆ Z.image (fun x => (x, -x)) := by
      rintro ⟨x, y⟩ hp
      obtain ⟨hx, hy, hyx⟩ := memP.1 hp
      have hxZ : x ∈ Z := by
        rcases hcase x hx with h | hxe
        · exact h
        exfalso
        subst hxe
        rcases hcase y hy with hyZ | hye
        · rcases hcase _ hyx with hd | hd
          · apply heZ
            exact memZ.2 ⟨heT, by linear_combination (norm := module) h3of hyZ - h3of hd⟩
          · apply hT0 y hy
            linear_combination (norm := module) hd - hee
        · subst hye
          exact hT0 _ hyx (sub_self _)
      have hyZ : y ∈ Z := by
        rcases hcase y hy with h | hye
        · exact h
        exfalso
        subst hye
        rcases hcase _ hyx with hd | hd
        · apply heZ
          exact memZ.2 ⟨heT, by linear_combination (norm := module) h3of hd + h3of hxZ⟩
        · apply hT0 x hx
          linear_combination (norm := module) -hd
      have hx3 := h3of hxZ
      have hy3 := h3of hyZ
      have hyxZ : y - x ∈ Z := memZ.2 ⟨hyx, by linear_combination (norm := module) hy3 - hx3⟩
      have hyx0 : y - x ≠ 0 := hT0 _ hyx
      have hx0 : x ≠ 0 := hT0 _ hx
      have hy0 : y ≠ 0 := hT0 _ hy
      by_cases hne : y = -x
      · exact Finset.mem_image.2 ⟨x, hxZ, by rw [hne]⟩
      exfalso
      have d1 : x ≠ -x := hnz x hxZ
      have d2 : x ≠ y := fun h => hyx0 (by rw [h, sub_self])
      have d3 : x ≠ -y := fun h => hne (by rw [h, neg_neg])
      have d4 : x ≠ y - x := fun h => hne (by linear_combination (norm := module) -h + hx3)
      have d5 : -x ≠ y := fun h => hne h.symm
      have d6 : -x ≠ -y := fun h => d2 (neg_injective h)
      have d7 : -x ≠ y - x := fun h => hy0 (by linear_combination (norm := module) -h)
      have d8 : y ≠ -y := hnz y hyZ
      have d9 : y ≠ y - x := fun h => hx0 (by linear_combination (norm := module) h)
      have d10 : -y ≠ y - x := fun h => hne (by linear_combination (norm := module) h + hy3)
      have hs : ({x, -x, y, -y, y - x} : Finset B) ⊆ Z := by
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl
        · exact hxZ
        · exact hZneg _ hxZ
        · exact hyZ
        · exact hZneg _ hyZ
        · exact hyxZ
      have hc5 : ({x, -x, y, -y, y - x} : Finset B).card = 5 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        all_goals simp [d1, d2, d3, d4, d5, d6, d7, d8, d9, d10]
      have := Finset.card_le_card hs
      omega
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_image_le (s := Z) (f := fun x => (x, -x))
    omega

/-- The icosahedron: a top vertex `0`, an upper five-cycle `1..5`, a lower five-cycle `6..10`
and a bottom vertex `11`. -/
def icoEdges : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 5), (1, 6), (1, 7), (2, 3), (2, 7),
    (2, 8), (3, 4), (3, 8), (3, 9), (4, 5), (4, 9), (4, 10), (5, 6), (5, 10), (6, 7), (6, 10),
    (6, 11), (7, 8), (7, 11), (8, 9), (8, 11), (9, 10), (9, 11), (10, 11)]

abbrev ico : SimpleGraph (Fin 12) :=
  SimpleGraph.fromRel fun a b => (a.1, b.1) ∈ icoEdges

instance : DecidableRel ico.Adj := fun a b =>
  decidable_of_iff (a ≠ b ∧ ((a.1, b.1) ∈ icoEdges ∨ (b.1, a.1) ∈ icoEdges))
    (SimpleGraph.fromRel_adj (fun a b : Fin 12 => (a.1, b.1) ∈ icoEdges) a b).symm

theorem ico_reg : TriangleRegular ico 5 5 := by
  intro v
  constructor
  · rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]
    revert v
    decide +kernel
  · rw [← SimpleGraph.coe_neighborFinset]
    have h10 : ((ico.neighborFinset v ×ˢ ico.neighborFinset v).filter
        fun p => ico.Adj p.1 p.2).card = 10 := by
      revert v
      decide +kernel
    have h := two_mul_card_induce ico (ico.neighborFinset v)
    omega

theorem no_cayley {B : Type} [AddCommGroup B] [Finite B] (S : Set B) (h0 : (0 : B) ∉ S)
    (hneg : ∀ x ∈ S, -x ∈ S) (h : TriangleRegular (SimpleGraph.addCayley S) 5 5) : False := by
  classical
  have := Fintype.ofFinite B
  obtain ⟨h1, h2⟩ := h 0
  have hadj : ∀ x y : B, (SimpleGraph.addCayley S).Adj x y ↔ y - x ∈ S := by
    intro x y
    rw [SimpleGraph.addCayley_adj]
    constructor
    · rintro ⟨_, h | h⟩
      · rwa [neg_add_eq_sub] at h
      · have := hneg _ h
        rwa [neg_add_eq_sub, neg_sub] at this
    · intro hm
      refine ⟨fun hxy => h0 ?_, Or.inl (by rwa [neg_add_eq_sub])⟩
      rw [hxy, sub_self] at hm
      exact hm
  have hN : (SimpleGraph.addCayley S).neighborSet 0 = (S.toFinset : Set B) := by
    ext v
    simp [SimpleGraph.mem_neighborSet, hadj]
  rw [hN] at h1 h2
  have h5 : S.toFinset.card = 5 := by simpa using h1
  have hc := two_mul_card_induce (SimpleGraph.addCayley S) S.toFinset
  rw [h2] at hc
  refine core S.toFinset (by simpa using h0) (fun x hx => by simpa using hneg x (by simpa using hx))
    h5 ?_
  rw [← Finset.filter_congr (p := fun p : B × B => (SimpleGraph.addCayley S).Adj p.1 p.2)
    (fun p _ => by rw [hadj, Set.mem_toFinset])]
  omega

end OMA.P_arxiv_2507_14473

open OMA.P_arxiv_2507_14473 OMA.S_arxiv_2507_14473 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2507_14473.main) := by
  intro h
  obtain ⟨B, _, _, S, h0, hneg, hreg⟩ := h 5 5 ⟨12, ico, by norm_num, ico_reg⟩
  exact no_cayley S h0 hneg hreg
