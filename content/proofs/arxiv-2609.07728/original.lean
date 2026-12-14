import OMAStatements.S_arxiv_2609_07728
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

namespace OMA.P_arxiv_2609_07728

open OMA.S_arxiv_2609_07728
open scoped BigOperators

/-!
# Disproof of Conjecture 8.1 (`arxiv-2609.07728`)

We construct two connected, 2-connected, planar, simple graphs `G13` and `H13` on
13 vertices and 21 edges with `tutteSymmetric G13 = tutteSymmetric H13` and
`loopy G13 ≠ loopy H13`.

The graphs share the 9-vertex minimal chiral 3-rotor `R_0` on `{0..8}` with
terminals `{0, 1, 2}` and attach a 6-vertex 2-terminal coboundary gadget `B`
on `{0, 1}` in opposite orientations (`B(0 → 1)` in `G13`, `B(1 → 0)` in `H13`).
For every finite color palette, the antisymmetric part of `B`'s transfer weight
is an exact coboundary `g(w a) - g(w b)`, which telescopes to zero against the
cyclic symmetry of `R_0`; power-sum injectivity then gives
`tutteSymmetric G13 = tutteSymmetric H13`.
On the other hand, evaluating `loopy` at `t = 1` and
`x_j = 2·2^j + 4·3^j + 3·4^j` in `ZMod 5` equals a 3-color edge-weighted sum
(via Crapo's activity-interval partition), yielding `2 ≠ 3` in `ZMod 5`.
-/

/-! ## Section 1: Explicit 13-vertex counterexample graphs -/

def rotorEdges : List (Edge 13) :=
  [(0, 3), (1, 3), (0, 6), (3, 6),
   (1, 4), (2, 4), (1, 7), (4, 7),
   (2, 5), (0, 5), (2, 8), (5, 8)]

def gadgetGEdges : List (Edge 13) :=
  [(0, 9), (0, 10), (0, 11), (0, 12),
   (1, 9), (1, 10), (9, 10), (9, 11), (10, 12)]

def gadgetHEdges : List (Edge 13) :=
  [(1, 9), (1, 10), (1, 11), (1, 12),
   (0, 9), (0, 10), (9, 10), (9, 11), (10, 12)]

def edgesG13List : List (Edge 13) := rotorEdges ++ gadgetGEdges
def edgesH13List : List (Edge 13) := rotorEdges ++ gadgetHEdges

def adjList (L : List (Edge 13)) (u v : Fin 13) : Prop :=
  (u, v) ∈ L ∨ (v, u) ∈ L

instance instDecidableAdjList (L : List (Edge 13)) (u v : Fin 13) :
    Decidable (adjList L u v) :=
  inferInstanceAs (Decidable ((u, v) ∈ L ∨ (v, u) ∈ L))

def G13 : SimpleGraph (Fin 13) where
  Adj := adjList edgesG13List
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨by decide⟩

def H13 : SimpleGraph (Fin 13) where
  Adj := adjList edgesH13List
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨by decide⟩

instance instDecidableAdjG13 : DecidableRel G13.Adj := instDecidableAdjList edgesG13List
instance instDecidableAdjH13 : DecidableRel H13.Adj := instDecidableAdjList edgesH13List

lemma edgesG13List_nodup : edgesG13List.Nodup := by decide
lemma edgesH13List_nodup : edgesH13List.Nodup := by decide

lemma edges_G13_eq : edges G13 = edgesG13List.toFinset := by
  ext ⟨u, v⟩
  simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
  fin_cases u <;> (revert v; decide)

lemma edges_H13_eq : edges H13 = edgesH13List.toFinset := by
  ext ⟨u, v⟩
  simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
  fin_cases u <;> (revert v; decide)

/-! ## Section 2: Connected components and spanning graph lemmas -/

section Components

variable {n : ℕ}

noncomputable def compOf (F : Finset (Edge n)) (u : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun v => (spanningGraph F).Reachable u v

lemma mem_compOf_iff (F : Finset (Edge n)) (u v : Fin n) :
    v ∈ compOf F u ↔ (spanningGraph F).Reachable u v := by
  classical
  simp [compOf]

lemma self_mem_compOf (F : Finset (Edge n)) (u : Fin n) : u ∈ compOf F u :=
  (mem_compOf_iff F u u).mpr (SimpleGraph.Reachable.refl u)

lemma compOf_mem_components (F : Finset (Edge n)) (u : Fin n) :
    compOf F u ∈ components F := by
  classical
  simp only [components, compOf, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨u, rfl⟩

lemma compOf_eq_of_mem {F : Finset (Edge n)} {u v : Fin n} (h : v ∈ compOf F u) :
    compOf F v = compOf F u := by
  rw [mem_compOf_iff] at h
  ext w
  simp only [mem_compOf_iff]
  exact ⟨fun hvw => h.trans hvw, fun huw => h.symm.trans huw⟩

lemma mem_components_iff (F : Finset (Edge n)) (B : Finset (Fin n)) :
    B ∈ components F ↔ ∃ u : Fin n, compOf F u = B := by
  classical
  simp [components, compOf]

lemma component_nonempty {F : Finset (Edge n)} {B : Finset (Fin n)} (hB : B ∈ components F) :
    B.Nonempty := by
  rw [mem_components_iff] at hB
  rcases hB with ⟨u, rfl⟩
  exact ⟨u, self_mem_compOf F u⟩

lemma component_eq_compOf {F : Finset (Edge n)} {B : Finset (Fin n)}
    (hB : B ∈ components F) {u : Fin n} (hu : u ∈ B) : B = compOf F u := by
  rw [mem_components_iff] at hB
  rcases hB with ⟨w, rfl⟩
  exact (compOf_eq_of_mem hu).symm

lemma components_pairwiseDisjoint (F : Finset (Edge n)) :
    (components F : Set (Finset (Fin n))).PairwiseDisjoint id := by
  intro B₁ hB₁ B₂ hB₂ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro u hu₁ hu₂
  apply hne
  rw [component_eq_compOf hB₁ hu₁, component_eq_compOf hB₂ hu₂]

lemma components_biUnion (F : Finset (Edge n)) :
    (components F).biUnion id = Finset.univ := by
  ext u
  simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
  exact ⟨compOf F u, compOf_mem_components F u, self_mem_compOf F u⟩

lemma sum_card_components (F : Finset (Edge n)) :
    ∑ B ∈ components F, B.card = n := by
  have h := Finset.card_biUnion (s := components F) (t := id)
    (fun B₁ hB₁ B₂ hB₂ hne => components_pairwiseDisjoint F hB₁ hB₂ hne)
  rw [components_biUnion, Finset.card_univ, Fintype.card_fin] at h
  exact h.symm

lemma card_components_le (F : Finset (Edge n)) : (components F).card ≤ n := by
  calc (components F).card
      = ∑ _B ∈ components F, 1 := by simp
    _ ≤ ∑ B ∈ components F, B.card :=
        Finset.sum_le_sum fun B hB => (component_nonempty hB).card_pos
    _ = n := sum_card_components F

lemma spanningGraph_adj_iff (F : Finset (Edge n)) (u v : Fin n) :
    (spanningGraph F).Adj u v ↔ u ≠ v ∧ ((u, v) ∈ F ∨ (v, u) ∈ F) := by
  simp [spanningGraph, SimpleGraph.fromRel_adj]

lemma reachable_of_mem {F : Finset (Edge n)} {e : Edge n} (he : e ∈ F) :
    (spanningGraph F).Reachable e.1 e.2 := by
  by_cases h : e.1 = e.2
  · rw [h]
  · exact SimpleGraph.Adj.reachable ((spanningGraph_adj_iff F e.1 e.2).mpr ⟨h, Or.inl he⟩)

lemma eq_on_reachable_iff {α : Type*} (F : Finset (Edge n)) (κ : Fin n → α) :
    (∀ e ∈ F, κ e.1 = κ e.2) ↔
      (∀ u v, (spanningGraph F).Reachable u v → κ u = κ v) := by
  constructor
  · intro h u v huv
    rcases huv with ⟨p⟩
    induction p with
    | nil => rfl
    | @cons a b c hab _ ih =>
      rw [← ih]
      rw [spanningGraph_adj_iff] at hab
      rcases hab.2 with h1 | h2
      · exact h (a, b) h1
      · exact (h (b, a) h2).symm
  · intro h e he
    exact h e.1 e.2 (reachable_of_mem he)

lemma internalEdges_disjoint {F : Finset (Edge n)} (A : Finset (Edge n)) :
    (components F : Set (Finset (Fin n))).PairwiseDisjoint (internalEdges A) := by
  intro B₁ hB₁ B₂ hB₂ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro e he₁ he₂
  simp only [internalEdges, Finset.mem_filter] at he₁ he₂
  have hdisj := components_pairwiseDisjoint F hB₁ hB₂ hne
  exact Finset.disjoint_left.mp hdisj he₁.2.1 he₂.2.1

lemma biUnion_internalEdges {F A : Finset (Edge n)}
    (hA : ∀ e ∈ A, (spanningGraph F).Reachable e.1 e.2) :
    (components F).biUnion (internalEdges A) = A := by
  ext e
  simp only [Finset.mem_biUnion, internalEdges, Finset.mem_filter]
  constructor
  · rintro ⟨_, _, he, _, _⟩; exact he
  · intro he
    refine ⟨compOf F e.1, compOf_mem_components F e.1, he, self_mem_compOf F e.1, ?_⟩
    rw [mem_compOf_iff]
    exact hA e he

lemma prod_over_components_eq_univ {R : Type*} [CommMonoid R] (F : Finset (Edge n))
    (g : Fin n → R) :
    ∏ B ∈ components F, ∏ v ∈ B, g v = ∏ v : Fin n, g v := by
  have h := Finset.prod_biUnion (s := components F) (t := id) (f := g)
    (fun B₁ hB₁ B₂ hB₂ hne => components_pairwiseDisjoint F hB₁ hB₂ hne)
  rw [components_biUnion] at h
  exact h.symm

lemma prod_internalEdges_eq {R : Type*} [CommMonoid R] {F A : Finset (Edge n)}
    (hA : ∀ e ∈ A, (spanningGraph F).Reachable e.1 e.2) (g : Edge n → R) :
    ∏ B ∈ components F, ∏ e ∈ internalEdges A B, g e = ∏ e ∈ A, g e := by
  have h := Finset.prod_biUnion (s := components F) (t := internalEdges A) (f := g)
    (fun B₁ hB₁ B₂ hB₂ hne => internalEdges_disjoint A hB₁ hB₂ hne)
  rw [biUnion_internalEdges hA] at h
  exact h.symm

/-- Bijection between colorings constant on edges of `A` and color assignments to `components A`. -/
lemma sum_const_colorings_prod {R : Type*} [CommSemiring R] {N : ℕ}
    (A : Finset (Edge n)) (w : Fin N → R) (β : Fin N → R) :
    ∑ κ ∈ Finset.univ.filter (fun κ : Fin n → Fin N => ∀ e ∈ A, κ e.1 = κ e.2),
      (∏ v : Fin n, w (κ v)) * (∏ e ∈ A, β (κ e.1)) =
    ∏ B ∈ components A, ∑ c : Fin N, w c ^ B.card * β c ^ (internalEdges A B).card := by
  classical
  rw [Finset.prod_sum]
  symm
  refine Finset.sum_bij
    (fun (φ : ∀ B ∈ components A, Fin N) _ => fun v => φ (compOf A v) (compOf_mem_components A v))
    ?_ ?_ ?_ ?_
  · intro φ _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun e he => ?_⟩
    have hreach : (spanningGraph A).Reachable e.1 e.2 := reachable_of_mem he
    have hcomp : compOf A e.2 = compOf A e.1 :=
      compOf_eq_of_mem ((mem_compOf_iff A e.1 e.2).mpr hreach)
    simp only [hcomp]
  · intro φ₁ _ φ₂ _ h
    funext B hB
    obtain ⟨u, hu⟩ := component_nonempty hB
    have hBu : B = compOf A u := component_eq_compOf hB hu
    subst hBu
    exact congrFun h u
  · intro κ hκ
    rw [Finset.mem_filter] at hκ
    have hconst := (eq_on_reachable_iff A κ).mp hκ.2
    refine ⟨fun B hB => κ (component_nonempty hB).choose,
            Finset.mem_pi.mpr (fun _ _ => Finset.mem_univ _), ?_⟩
    funext v
    have hmem : (component_nonempty (compOf_mem_components A v)).choose ∈ compOf A v :=
      (component_nonempty (compOf_mem_components A v)).choose_spec
    rw [mem_compOf_iff] at hmem
    exact (hconst v _ hmem).symm
  · intro φ _
    have hA : ∀ e ∈ A, (spanningGraph A).Reachable e.1 e.2 := fun e he => reachable_of_mem he
    rw [← prod_over_components_eq_univ A, ← prod_internalEdges_eq hA, ← Finset.prod_mul_distrib,
        ← Finset.prod_attach (components A)]
    refine Finset.prod_congr rfl fun ⟨B, hB⟩ _ => ?_
    have h1 : ∏ v ∈ B, w (φ (compOf A v) (compOf_mem_components A v)) = w (φ B hB) ^ B.card := by
      rw [← Finset.prod_const]
      refine Finset.prod_congr rfl fun v hv => ?_
      have hBv : compOf A v = B := (component_eq_compOf hB hv).symm
      congr 1
      cases hBv
      rfl
    have h2 : ∏ e ∈ internalEdges A B, β (φ (compOf A e.1) (compOf_mem_components A e.1)) =
        β (φ B hB) ^ (internalEdges A B).card := by
      rw [← Finset.prod_const]
      refine Finset.prod_congr rfl fun e he => ?_
      have hv : e.1 ∈ B := (Finset.mem_filter.mp he).2.1
      have hBv : compOf A e.1 = B := (component_eq_compOf hB hv).symm
      congr 1
      cases hBv
      rfl
    rw [h1, h2]

end Components

/-! ## Section 3: Tutte coloring sum and power-sum injectivity -/

section TutteColoring

variable {n : ℕ}

noncomputable def tutteEval {R : Type*} [CommRing R] {N : ℕ}
    (q : R) (w : Fin N → R) : GraphPolynomial →+* R :=
  MvPolynomial.eval₂Hom (Int.castRingHom R) fun
    | none => q
    | some k => ∑ c : Fin N, w c ^ k

noncomputable def eFac {R : Type*} [CommRing R] {N : ℕ} (t : R) (x y : Fin N) : R :=
  if x = y then t else 1

noncomputable def coloringSum {R : Type*} [CommRing R] {N : ℕ}
    (G : SimpleGraph (Fin n)) (t : R) (w : Fin N → R) : R :=
  ∑ κ : Fin n → Fin N,
    (∏ v : Fin n, w (κ v)) * ∏ e ∈ edges G, eFac t (κ e.1) (κ e.2)

lemma tutteEval_tutteSymmetric {R : Type*} [CommRing R] {N : ℕ}
    (G : SimpleGraph (Fin n)) (q : R) (w : Fin N → R) :
    tutteEval q w (tutteSymmetric G) = coloringSum G (1 + q) w := by
  classical
  unfold coloringSum
  have hexp : ∀ κ : Fin n → Fin N,
      ∏ e ∈ edges G, eFac (1 + q) (κ e.1) (κ e.2) =
      ∑ A ∈ (edges G).powerset, if (∀ e ∈ A, κ e.1 = κ e.2) then q ^ A.card else 0 := by
    intro κ
    have h1 : ∀ e ∈ edges G, eFac (1 + q) (κ e.1) (κ e.2) =
        (if κ e.1 = κ e.2 then q else 0) + 1 := by
      intro e _
      unfold eFac
      split_ifs <;> ring
    rw [Finset.prod_congr rfl h1, Finset.prod_add]
    refine Finset.sum_congr rfl fun A _ => ?_
    simp only [Finset.prod_const_one, mul_one]
    by_cases hA : ∀ e ∈ A, κ e.1 = κ e.2
    · rw [if_pos hA]
      have h2 : ∀ e ∈ A, (if κ e.1 = κ e.2 then q else 0) = q := fun e he => if_pos (hA e he)
      rw [Finset.prod_congr rfl h2, Finset.prod_const]
    · rw [if_neg hA]
      push Not at hA
      rcases hA with ⟨e, he, hne⟩
      exact Finset.prod_eq_zero he (if_neg hne)
  simp_rw [hexp, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [tutteSymmetric, map_sum, map_mul, map_pow, map_prod, tutteEval,
    MvPolynomial.eval₂Hom_X']
  refine Finset.sum_congr rfl fun A _ => ?_
  have hfilter : ∑ κ : Fin n → Fin N,
      (∏ v : Fin n, w (κ v)) * (if ∀ e ∈ A, κ e.1 = κ e.2 then q ^ A.card else 0) =
      q ^ A.card * ∑ κ ∈ Finset.univ.filter (fun κ : Fin n → Fin N => ∀ e ∈ A, κ e.1 = κ e.2),
        ∏ v : Fin n, w (κ v) := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun κ _ => ?_
    split_ifs <;> ring
  rw [hfilter]
  congr 1
  have hcol := sum_const_colorings_prod A w (fun _ => (1 : R))
  simp only [one_pow, mul_one, Finset.prod_const_one] at hcol
  exact hcol.symm

/-- Total number of `some k` variable factors (with multiplicity) in a monomial `d`. -/
def someDeg (d : Option ℕ →₀ ℕ) : ℕ :=
  d.sum fun v a => match v with
    | none => 0
    | some _ => a

lemma someDeg_zero : someDeg 0 = 0 := by simp [someDeg]

lemma someDeg_add (d₁ d₂ : Option ℕ →₀ ℕ) :
    someDeg (d₁ + d₂) = someDeg d₁ + someDeg d₂ := by
  unfold someDeg
  rw [Finsupp.sum_add_index']
  · intro _; split <;> rfl
  · intro _ _ _; split <;> rfl

lemma someDeg_single_none (a : ℕ) : someDeg (Finsupp.single none a) = 0 := by
  simp [someDeg]

lemma someDeg_single_some (k a : ℕ) : someDeg (Finsupp.single (some k) a) = a := by
  by_cases ha : a = 0
  · subst ha; simp [someDeg]
  · simp [someDeg, Finsupp.sum_single_index]

lemma someDeg_tutteSymmetric_le (G : SimpleGraph (Fin n)) :
    ∀ d ∈ (tutteSymmetric G).support, d (some 0) = 0 ∧ someDeg d ≤ n := by
  classical
  intro d hd
  have hterm : ∃ A ∈ (edges G).powerset,
      d ∈ (MvPolynomial.X none ^ A.card *
        ∏ B ∈ components A, MvPolynomial.X (some B.card) : GraphPolynomial).support := by
    by_contra hall
    push Not at hall
    rw [MvPolynomial.mem_support_iff] at hd
    apply hd
    rw [tutteSymmetric, MvPolynomial.coeff_sum]
    exact Finset.sum_eq_zero fun A hA => by
      have := hall A hA
      rwa [MvPolynomial.mem_support_iff, not_not] at this
  rcases hterm with ⟨A, _, hAd⟩
  have hmon : (MvPolynomial.X none ^ A.card *
      ∏ B ∈ components A, MvPolynomial.X (some B.card) : GraphPolynomial) =
      MvPolynomial.monomial
        (Finsupp.single none A.card + ∑ B ∈ components A, Finsupp.single (some B.card) 1) 1 := by
    rw [MvPolynomial.X_pow_eq_monomial]
    have hprod : (∏ B ∈ components A, (MvPolynomial.X (some B.card) : GraphPolynomial)) =
        MvPolynomial.monomial (∑ B ∈ components A, Finsupp.single (some B.card) 1) 1 := by
      clear hAd
      induction (components A) using Finset.induction with
      | empty => simp [MvPolynomial.monomial_zero']
      | @insert B s hBs ih =>
        rw [Finset.prod_insert hBs, Finset.sum_insert hBs, ih, MvPolynomial.X,
          MvPolynomial.monomial_mul, one_mul]
    rw [hprod, MvPolynomial.monomial_mul, one_mul]
  rw [hmon, MvPolynomial.support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hAd
  subst hAd
  constructor
  · simp only [Finsupp.add_apply, Finsupp.single_apply, reduceCtorEq, ↓reduceIte, zero_add,
      Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun B hB => ?_
    have hne : some B.card ≠ some 0 := fun heq =>
      (component_nonempty hB).card_pos.ne' (Option.some.inj heq)
    rw [if_neg hne]
  · rw [someDeg_add, someDeg_single_none, zero_add]
    have hsum : someDeg (∑ B ∈ components A, Finsupp.single (some B.card) 1) = (components A).card := by
      clear hmon
      induction (components A) using Finset.induction with
      | empty => simp [someDeg_zero]
      | @insert B s hBs ih =>
        rw [Finset.sum_insert hBs, someDeg_add, someDeg_single_some, ih,
            Finset.card_insert_of_notMem hBs]
        omega
    rw [hsum]
    exact card_components_le A

/-- List of `some`-variable indices appearing in `d` (with multiplicity), length = `someDeg d`. -/
noncomputable def someList (d : Option ℕ →₀ ℕ) : List ℕ :=
  d.support.toList.flatMap fun v => match v with
    | none => []
    | some k => List.replicate (d (some k)) k

lemma someList_length (d : Option ℕ →₀ ℕ) : (someList d).length = someDeg d := by
  unfold someList someDeg
  rw [List.length_flatMap, Finsupp.sum]
  have h1 : ∀ v : Option ℕ,
      (match v with | none => ([] : List ℕ) | some k => List.replicate (d (some k)) k).length =
      (match v with | none => 0 | some _ => d v) := by
    intro v; cases v <;> simp
  simp_rw [h1]
  have hsum : ∀ (l : List (Option ℕ)), l.Nodup →
      (l.map fun v => match v with | none => 0 | some _ => d v).sum =
      ∑ v ∈ l.toFinset, match v with | none => 0 | some _ => d v := by
    intro l hl
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.nodup_cons] at hl
      rw [List.map_cons, List.sum_cons, ih hl.2, List.toFinset_cons,
          Finset.sum_insert (by simp [hl.1])]
  have hto : d.support.toList.toFinset = d.support := by ext x; simp
  rw [hsum _ (Finset.nodup_toList d.support), hto]

lemma someList_count (d : Option ℕ →₀ ℕ) (k : ℕ) : (someList d).count k = d (some k) := by
  classical
  unfold someList
  have hnodup : d.support.toList.Nodup := Finset.nodup_toList d.support
  have hsum : ∀ (l : List (Option ℕ)), l.Nodup →
      (l.flatMap fun v => match v with | none => [] | some j => List.replicate (d (some j)) j).count k =
      if some k ∈ l then d (some k) else 0 := by
    intro l hl
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.nodup_cons] at hl
      rw [List.flatMap_cons, List.count_append, ih hl.2]
      cases a with
      | none => simp
      | some j =>
        by_cases hjk : j = k
        · subst hjk
          simp [hl.1]
        · have hne : some j ≠ some k := fun h => hjk (Option.some.inj h)
          simp [List.count_replicate, hjk, Ne.symm hne]
  rw [hsum _ hnodup]
  by_cases hmem : some k ∈ d.support.toList
  · rw [if_pos hmem]
  · rw [if_neg hmem]
    rw [Finset.mem_toList, Finsupp.mem_support_iff, not_not] at hmem
    exact hmem.symm

lemma card_filter_get_eq_count (l : List ℕ) (k : ℕ) :
    (Finset.univ.filter fun j : Fin l.length => l.get j = k).card = l.count k := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have hstep : (Finset.univ.filter fun j : Fin (a :: t).length => (a :: t).get j = k).card =
        (if a = k then 1 else 0) + (Finset.univ.filter fun j : Fin t.length => t.get j = k).card := by
      rw [Finset.card_filter, Finset.card_filter]
      change (∑ j : Fin (t.length + 1), if (a :: t).get j = k then 1 else 0) = _
      rw [Fin.sum_univ_succ]
      rfl
    rw [hstep, ih, List.count_cons]
    by_cases hak : a = k
    · subst hak; simp; omega
    · simp [hak, beq_iff_eq]

/-- Power-sum evaluation into `MvPolynomial (Option (Fin n)) ℤ` is injective on polynomials
    whose monomials have `d (some 0) = 0` and `someDeg d ≤ n`. -/
lemma tutteEval_injective_of_someDeg_le {P : GraphPolynomial}
    (hP : ∀ d ∈ P.support, d (some 0) = 0 ∧ someDeg d ≤ n)
    (heval : tutteEval (MvPolynomial.X none : MvPolynomial (Option (Fin n)) ℤ)
      (fun i : Fin n => MvPolynomial.X (some i)) P = 0) :
    P = 0 := by
  classical
  by_contra hne
  have hsupp : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hne
  obtain ⟨d₀, hd₀_mem, hd₀_max⟩ := Finset.exists_max_image P.support someDeg hsupp
  set r := someDeg d₀
  have hr_le : r ≤ n := (hP d₀ hd₀_mem).2
  let L₀ := someList d₀
  have hL₀_len : L₀.length = r := someList_length d₀
  let slot : Fin n → ℕ := fun i =>
    if hi : i.val < r then L₀.get ⟨i.val, by omega⟩ else 0
  have hslot_pos : ∀ i : Fin n, i.val < r → 0 < slot i := by
    intro i hi
    simp only [slot, dif_pos hi]
    have hmem : L₀.get ⟨i.val, by omega⟩ ∈ L₀ := List.get_mem _ _
    have hcnt : 0 < L₀.count (L₀.get ⟨i.val, by omega⟩) := List.count_pos_iff.mpr hmem
    rw [someList_count] at hcnt
    by_contra h0
    have hz : L₀.get ⟨i.val, by omega⟩ = 0 := by omega
    rw [hz, (hP d₀ hd₀_mem).1] at hcnt
    omega
  have hslot_count : ∀ k : ℕ, 0 < k →
      (Finset.univ.filter fun i : Fin n => slot i = k).card = d₀ (some k) := by
    intro k hk
    rw [← someList_count d₀ k, ← card_filter_get_eq_count L₀ k]
    refine Finset.card_bij
      (fun (i : Fin n) hi => (⟨i.val, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, slot] at hi
        by_contra hge
        have hge' : ¬ i.val < r := by omega
        rw [dif_neg hge'] at hi
        omega⟩ : Fin L₀.length))
      ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, slot] at hi ⊢
      have hlt : i.val < r := by
        by_contra hge; rw [dif_neg hge] at hi; omega
      rw [dif_pos hlt] at hi
      exact hi
    · intro i₁ _ i₂ _ h
      exact Fin.ext (congrArg (Fin.val : Fin L₀.length → ℕ) h)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hjr : j.val < r := by omega
      refine ⟨⟨j.val, lt_of_lt_of_le hjr hr_le⟩, ?_, Fin.ext rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, slot, dif_pos hjr]
      exact hj
  let m₀ : Option (Fin n) →₀ ℕ :=
    Finsupp.single none (d₀ none) + ∑ i : Fin n, Finsupp.single (some i) (slot i)
  have hm₀_none : m₀ none = d₀ none := by
    simp [m₀]
  have hm₀_some : ∀ i : Fin n, m₀ (some i) = slot i := by
    intro i
    simp [m₀, Finsupp.single_apply]
  have hcoeff0 : MvPolynomial.coeff m₀
      (tutteEval (MvPolynomial.X none : MvPolynomial (Option (Fin n)) ℤ)
        (fun i : Fin n => MvPolynomial.X (some i)) P) = 0 := by
    rw [heval, MvPolynomial.coeff_zero]
  have hP_sum : P = ∑ d ∈ P.support, MvPolynomial.monomial d (MvPolynomial.coeff d P) :=
    MvPolynomial.as_sum P
  rw [hP_sum, map_sum, MvPolynomial.coeff_sum] at hcoeff0
  let Xvar : Option ℕ → MvPolynomial (Option (Fin n)) ℤ := fun
    | none => MvPolynomial.X none
    | some k => ∑ i : Fin n, MvPolynomial.X (some i) ^ k
  have hprod_list_eq : ∀ d : Option ℕ →₀ ℕ,
      ∏ v ∈ d.support.erase none, (Xvar v) ^ d v =
      ∏ j : Fin (someList d).length,
        ∑ i : Fin n, (MvPolynomial.X (some i) : MvPolynomial (Option (Fin n)) ℤ) ^ (someList d).get j := by
    intro d
    have h1 : ∀ (l : List (Option ℕ)), l.Nodup →
        ((l.flatMap fun v => match v with | none => [] | some k => List.replicate (d (some k)) k).map
          fun k => ∑ i : Fin n, (MvPolynomial.X (some i) : MvPolynomial (Option (Fin n)) ℤ) ^ k).prod =
        ∏ v ∈ l.toFinset.erase none, (Xvar v) ^ d v := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.nodup_cons] at hl
        rw [List.flatMap_cons, List.map_append, List.prod_append, ih hl.2]
        cases a with
        | none =>
          have hto : (none :: t).toFinset.erase none = t.toFinset.erase none := by
            ext x; simp
          rw [hto]; simp
        | some k =>
          have hnot : some k ∉ t.toFinset.erase none := by simp [hl.1]
          have hto : (some k :: t).toFinset.erase none = insert (some k) (t.toFinset.erase none) := by
            ext x; cases x <;> simp
          rw [hto, Finset.prod_insert hnot]
          simp [List.map_replicate, List.prod_replicate, Xvar]
    have h2 := h1 d.support.toList (Finset.nodup_toList d.support)
    have hto : d.support.toList.toFinset = d.support := by ext x; simp
    rw [hto] at h2
    rw [← h2]
    have hlist_fin : ∀ (l : List ℕ) (g : ℕ → MvPolynomial (Option (Fin n)) ℤ),
        (l.map g).prod = ∏ j : Fin l.length, g (l.get j) := by
      intro l g
      induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.map_cons, List.prod_cons, ih]
        change g a * _ = ∏ j : Fin (t.length + 1), g ((a :: t).get j)
        rw [Fin.prod_univ_succ]
        rfl
    exact hlist_fin (someList d) fun k => ∑ i : Fin n, (MvPolynomial.X (some i) : MvPolynomial (Option (Fin n)) ℤ) ^ k
  have hmon_eval : ∀ d ∈ P.support,
      tutteEval (MvPolynomial.X none : MvPolynomial (Option (Fin n)) ℤ)
        (fun i : Fin n => MvPolynomial.X (some i))
        (MvPolynomial.monomial d (MvPolynomial.coeff d P)) =
      MvPolynomial.C (MvPolynomial.coeff d P) *
        (MvPolynomial.X none ^ d none *
          ∏ j : Fin (someList d).length,
            ∑ i : Fin n, (MvPolynomial.X (some i) : MvPolynomial (Option (Fin n)) ℤ) ^
              (someList d).get j) := by
    intro d _
    rw [tutteEval, MvPolynomial.eval₂Hom_monomial]
    have hC : Int.castRingHom (MvPolynomial (Option (Fin n)) ℤ) (MvPolynomial.coeff d P) =
        MvPolynomial.C (MvPolynomial.coeff d P) :=
      RingHom.congr_fun (Subsingleton.elim _ _) _
    rw [hC]
    congr 1
    rw [Finsupp.prod]
    change (∏ v ∈ d.support, Xvar v ^ d v) = _
    by_cases hnone : none ∈ d.support
    · rw [← Finset.mul_prod_erase d.support _ hnone, hprod_list_eq d]
    · have hd_none : d none = 0 := by rwa [Finsupp.mem_support_iff, not_not] at hnone
      rw [hd_none, pow_zero, one_mul, ← Finset.erase_eq_of_notMem hnone, hprod_list_eq d]
  have hcoeff_mon : ∀ d ∈ P.support,
      MvPolynomial.coeff m₀
        (tutteEval (MvPolynomial.X none : MvPolynomial (Option (Fin n)) ℤ)
          (fun i : Fin n => MvPolynomial.X (some i))
          (MvPolynomial.monomial d (MvPolynomial.coeff d P))) =
      MvPolynomial.coeff d P *
        ((Finset.univ.filter fun f : Fin (someList d).length → Fin n =>
          Finsupp.single none (d none) +
            ∑ j : Fin (someList d).length,
              Finsupp.single (some (f j)) ((someList d).get j) = m₀).card : ℤ) := by
    intro d hd
    rw [hmon_eval d hd, MvPolynomial.coeff_C_mul]
    congr 1
    rw [Fintype.prod_sum, Finset.mul_sum, MvPolynomial.coeff_sum]
    have hterm_mon : ∀ f : Fin (someList d).length → Fin n,
        (MvPolynomial.X none ^ d none *
          ∏ j : Fin (someList d).length,
            (MvPolynomial.X (some (f j)) : MvPolynomial (Option (Fin n)) ℤ) ^
              (someList d).get j) =
        MvPolynomial.monomial
          (Finsupp.single none (d none) +
            ∑ j : Fin (someList d).length, Finsupp.single (some (f j)) ((someList d).get j)) 1 := by
      intro f
      rw [MvPolynomial.X_pow_eq_monomial]
      have hp : ∀ (s : Finset (Fin (someList d).length)),
          (∏ j ∈ s, (MvPolynomial.X (some (f j)) : MvPolynomial (Option (Fin n)) ℤ) ^
            (someList d).get j) =
          MvPolynomial.monomial (∑ j ∈ s, Finsupp.single (some (f j)) ((someList d).get j)) 1 := by
        intro s
        induction s using Finset.induction with
        | empty => simp [MvPolynomial.monomial_zero']
        | @insert j s' hjs' ih =>
          rw [Finset.prod_insert hjs', Finset.sum_insert hjs', ih,
            MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul]
      rw [hp Finset.univ, MvPolynomial.monomial_mul, one_mul]
    simp_rw [hterm_mon, MvPolynomial.coeff_monomial]
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    split_ifs <;> simp
  have honly_d0 : ∀ d ∈ P.support, d ≠ d₀ →
      (Finset.univ.filter fun f : Fin (someList d).length → Fin n =>
        Finsupp.single none (d none) +
          ∑ j : Fin (someList d).length,
            Finsupp.single (some (f j)) ((someList d).get j) = m₀).card = 0 := by
    intro d hd hne_d
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro f _ hf
    have hnone_eq : d none = d₀ none := by
      have := congrArg (fun m => m none) hf
      simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte, Finsupp.finsetSum_apply,
        reduceCtorEq, Finset.sum_const_zero, add_zero, hm₀_none] at this
      exact this
    have hsub : (Finset.univ.filter fun i : Fin n => i.val < r) ⊆ Finset.univ.image f := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hpos : 0 < m₀ (some i) := by rw [hm₀_some]; exact hslot_pos i hi
      rw [← hf] at hpos
      simp only [Finsupp.add_apply, Finsupp.single_apply, reduceCtorEq, ↓reduceIte, zero_add,
        Finsupp.finsetSum_apply] at hpos
      obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
      rw [Finset.mem_image]
      refine ⟨j, Finset.mem_univ _, ?_⟩
      by_contra hne_f
      apply hj
      simp [hne_f]
    have hcard_lt : (Finset.univ.filter fun i : Fin n => i.val < r).card = r := by
      have : (Finset.univ.filter fun i : Fin n => i.val < r).card = (Finset.univ : Finset (Fin r)).card := by
        refine Finset.card_bij (fun (i : Fin n) hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin r)) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin r → ℕ) h)
        · intro j _; exact ⟨⟨j.val, lt_of_lt_of_le j.isLt hr_le⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩
      simpa using this
    have hlen_le : (someList d).length ≤ r := by
      rw [someList_length]
      exact hd₀_max d hd
    have himg_le : (Finset.univ.image f).card ≤ (someList d).length := by
      simpa using Finset.card_image_le (s := Finset.univ) (f := f)
    have hcard_eq : (Finset.univ.image f).card = (someList d).length := by
      have := Finset.card_le_card hsub
      omega
    have hfinj : Function.Injective f := by
      have hinj_on := Finset.injOn_of_card_image_eq (s := Finset.univ) (f := f) (by simpa using hcard_eq)
      intro j₁ j₂ h
      exact hinj_on (Finset.mem_univ j₁) (Finset.mem_univ j₂) h
    have himg_eq : Finset.univ.image f = Finset.univ.filter fun i : Fin n => i.val < r :=
      (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    have hget_eq : ∀ j : Fin (someList d).length, slot (f j) = (someList d).get j := by
      intro j
      have h := congrArg (fun m => m (some (f j))) hf
      simp only [Finsupp.add_apply, Finsupp.single_apply, reduceCtorEq, ↓reduceIte, zero_add,
        Finsupp.finsetSum_apply, hm₀_some] at h
      rw [Finset.sum_eq_single j] at h
      · simpa [Finsupp.single_apply] using h.symm
      · intro j' _ hne'
        have : f j' ≠ f j := fun heq => hne' (hfinj heq)
        simp [this]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hsome_eq : ∀ k : ℕ, d (some k) = d₀ (some k) := by
      intro k
      by_cases hk : k = 0
      · subst hk; rw [(hP d hd).1, (hP d₀ hd₀_mem).1]
      · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
        rw [← hslot_count k hk_pos, ← someList_count d k, ← card_filter_get_eq_count (someList d) k]
        refine Finset.card_bij (fun (j : Fin (someList d).length) _ => f j) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          rw [hget_eq j, hj]
        · intro j₁ _ j₂ _ h; exact hfinj h
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have hilt : i.val < r := by
            by_contra hge
            simp only [slot, dif_neg hge] at hi
            omega
          have him : i ∈ Finset.univ.image f := by
            rw [himg_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hilt⟩
          rcases Finset.mem_image.mp him with ⟨j, _, rfl⟩
          refine ⟨j, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← hget_eq j, hi]
    apply hne_d
    ext v
    cases v with
    | none => exact hnone_eq
    | some k => exact hsome_eq k
  have hsingle : ∑ d ∈ P.support,
      MvPolynomial.coeff m₀
        (tutteEval (MvPolynomial.X none : MvPolynomial (Option (Fin n)) ℤ)
          (fun i : Fin n => MvPolynomial.X (some i))
          (MvPolynomial.monomial d (MvPolynomial.coeff d P))) =
      MvPolynomial.coeff m₀
        (tutteEval (MvPolynomial.X none : MvPolynomial (Option (Fin n)) ℤ)
          (fun i : Fin n => MvPolynomial.X (some i))
          (MvPolynomial.monomial d₀ (MvPolynomial.coeff d₀ P))) := by
    refine Finset.sum_eq_single d₀ (fun d hd hne_d => ?_) (fun h => absurd hd₀_mem h)
    rw [hcoeff_mon d hd, honly_d0 d hd hne_d]
    simp
  rw [hsingle, hcoeff_mon d₀ hd₀_mem] at hcoeff0
  have hpos_card : 0 < (Finset.univ.filter fun f : Fin (someList d₀).length → Fin n =>
      Finsupp.single none (d₀ none) +
        ∑ j : Fin (someList d₀).length,
          Finsupp.single (some (f j)) ((someList d₀).get j) = m₀).card := by
    rw [Finset.card_pos]
    let f₀ : Fin (someList d₀).length → Fin n :=
      fun j => ⟨j.val, lt_of_lt_of_le (by rw [← hL₀_len]; exact j.isLt) hr_le⟩
    refine ⟨f₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    ext v
    cases v with
    | none =>
      simp [Finsupp.add_apply, Finsupp.finsetSum_apply, hm₀_none]
    | some i =>
      simp only [Finsupp.add_apply, Finsupp.single_apply, reduceCtorEq, ↓reduceIte, zero_add,
        Finsupp.finsetSum_apply, hm₀_some]
      by_cases hi : i.val < r
      · let j₀ : Fin (someList d₀).length := ⟨i.val, by rw [hL₀_len]; exact hi⟩
        rw [Finset.sum_eq_single j₀]
        · have hf0 : f₀ j₀ = i := Fin.ext rfl
          simp [hf0, slot, dif_pos hi, L₀, j₀]
        · intro j _ hne_j
          have : f₀ j ≠ i := fun heq => hne_j (Fin.ext (congrArg (Fin.val : Fin n → ℕ) heq))
          simp [this]
        · intro h; exact absurd (Finset.mem_univ j₀) h
      · rw [Finset.sum_eq_zero]
        · simp [slot, dif_neg hi]
        · intro j _
          have : f₀ j ≠ i := fun heq => hi (by rw [← congrArg Fin.val heq, ← hL₀_len]; exact j.isLt)
          simp [this]
  have hmul := mul_eq_zero.mp hcoeff0
  rcases hmul with hc0 | hcard0
  · exact (MvPolynomial.mem_support_iff.mp hd₀_mem) hc0
  · omega

lemma tutteSymmetric_eq_of_coloringSum_eq {G H : SimpleGraph (Fin n)}
    (h : ∀ (R : Type) [CommRing R] (N : ℕ) (t : R) (w : Fin N → R),
      coloringSum G t w = coloringSum H t w) :
    tutteSymmetric G = tutteSymmetric H := by
  have hev : tutteEval (MvPolynomial.X none : MvPolynomial (Option (Fin n)) ℤ)
      (fun i : Fin n => MvPolynomial.X (some i))
      (tutteSymmetric G - tutteSymmetric H) = 0 := by
    rw [map_sub, tutteEval_tutteSymmetric, tutteEval_tutteSymmetric]
    rw [h (MvPolynomial (Option (Fin n)) ℤ) n (1 + MvPolynomial.X none)
      (fun i => MvPolynomial.X (some i)), sub_self]
  have hsupp : ∀ d ∈ (tutteSymmetric G - tutteSymmetric H).support,
      d (some 0) = 0 ∧ someDeg d ≤ n := by
    intro d hd
    rw [MvPolynomial.mem_support_iff] at hd
    have hsub : MvPolynomial.coeff d (tutteSymmetric G - tutteSymmetric H) =
        MvPolynomial.coeff d (tutteSymmetric G) - MvPolynomial.coeff d (tutteSymmetric H) := by
      simp [MvPolynomial.coeff, Finsupp.coe_sub]
    rw [hsub] at hd
    by_cases hG : MvPolynomial.coeff d (tutteSymmetric G) ≠ 0
    · exact someDeg_tutteSymmetric_le G d (MvPolynomial.mem_support_iff.mpr hG)
    · push Not at hG
      have hH : MvPolynomial.coeff d (tutteSymmetric H) ≠ 0 := by
        intro hH0; apply hd; rw [hG, hH0, sub_zero]
      exact someDeg_tutteSymmetric_le H d (MvPolynomial.mem_support_iff.mpr hH)
  exact sub_eq_zero.mp (tutteEval_injective_of_someDeg_le hsupp hev)

end TutteColoring

/-! ## Section 4: Coboundary algebraic proof of `coloringSum G13 = coloringSum H13` -/

section AlgebraicProof

variable {R : Type*} [CommRing R] {N : ℕ}

noncomputable def armSum (t : R) (w : Fin N → R) (a b : Fin N) : R :=
  ∑ x : Fin N, ∑ y : Fin N,
    w x * w y * eFac t a x * eFac t b x * eFac t a y * eFac t x y

noncomputable def earSum (t : R) (w : Fin N → R) (x y : Fin N) : R :=
  ∑ z : Fin N, w z * eFac t x z * eFac t y z

noncomputable def gadgetSum (t : R) (w : Fin N → R) (a b : Fin N) : R :=
  ∑ x : Fin N, ∑ y : Fin N,
    w x * w y * eFac t a x * eFac t b x * eFac t a y * eFac t b y *
      eFac t x y * earSum t w a x * earSum t w a y

lemma eFac_eq_one_add (t : R) (x y : Fin N) :
    eFac t x y = 1 + (if x = y then t - 1 else 0) := by
  unfold eFac; split_ifs <;> ring

lemma eFac_comm (t : R) (x y : Fin N) : eFac t x y = eFac t y x := by
  unfold eFac; by_cases h : x = y <;> simp [h, Ne.symm]

lemma earSum_closed (t : R) (w : Fin N → R) (x y : Fin N) :
    earSum t w x y =
      (∑ z : Fin N, w z) + (t - 1) * (w x + w y) +
        (if x = y then (t - 1) ^ 2 * w x else 0) := by
  unfold earSum
  set q := t - 1
  have hterm : ∀ z : Fin N,
      w z * eFac t x z * eFac t y z =
        w z + (if z = x then q * w z else 0) + (if z = y then q * w z else 0) +
          (if z = x ∧ z = y then q ^ 2 * w z else 0) := by
    intro z
    unfold eFac
    by_cases h1 : x = z <;> by_cases h2 : y = z
    · subst h1; subst h2; simp [q]; ring
    · subst h1; simp [h2, Ne.symm h2, q]; ring
    · subst h2; simp [h1, Ne.symm h1, q]; ring
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]
  simp_rw [hterm, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hboth : (∑ z : Fin N, if z = x ∧ z = y then q ^ 2 * w z else 0) =
      if x = y then q ^ 2 * w x else 0 := by
    by_cases hxy : x = y
    · subst hxy; simp [Finset.sum_ite_eq']
    · rw [if_neg hxy]
      refine Finset.sum_eq_zero fun z _ => ?_
      rw [if_neg]
      rintro ⟨rfl, rfl⟩
      exact hxy rfl
  rw [hboth]
  ring

lemma gadgetSum_split (t : R) (w : Fin N → R) (a b : Fin N) :
    gadgetSum t w a b =
      (∑ x : Fin N, w x * eFac t a x * eFac t b x * earSum t w a x) ^ 2 +
        (t - 1) * ∑ x : Fin N, (w x * eFac t a x * eFac t b x * earSum t w a x) ^ 2 := by
  unfold gadgetSum
  let f : Fin N → R := fun x => w x * eFac t a x * eFac t b x * earSum t w a x
  have h1 : ∀ x y : Fin N,
      w x * w y * eFac t a x * eFac t b x * eFac t a y * eFac t b y *
        eFac t x y * earSum t w a x * earSum t w a y =
      f x * f y + (if x = y then (t - 1) * (f x) ^ 2 else 0) := by
    intro x y
    unfold f
    rw [eFac_eq_one_add t x y]
    by_cases h : x = y
    · subst h; simp; ring
    · simp [h]; ring
  simp_rw [h1, Finset.sum_add_distrib]
  have hsq : (∑ x : Fin N, ∑ y : Fin N, f x * f y) = (∑ x : Fin N, f x) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
  have hdiag : (∑ x : Fin N, ∑ y : Fin N, if x = y then (t - 1) * f x ^ 2 else 0) =
      (t - 1) * ∑ x : Fin N, f x ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [Finset.sum_ite_eq]
  rw [hsq, hdiag]

/-- The coboundary identity: `gadgetSum t w a b - gadgetSum t w b a = g (w a) - g (w b)`. -/
lemma gadgetSum_coboundary (t : R) (w : Fin N → R) :
    ∃ g : R → R, ∀ a b : Fin N, gadgetSum t w a b - gadgetSum t w b a = g (w a) - g (w b) := by
  set q := t - 1
  set W := ∑ z : Fin N, w z
  set p2 := ∑ z : Fin N, w z ^ 2
  set p3 := ∑ z : Fin N, w z ^ 3
  set p4 := ∑ z : Fin N, w z ^ 4
  set C := W ^ 2 + q * p2
  let X : R → R := fun u => C + 2 * q * W * u + q ^ 2 * (3 + q) * u ^ 2
  let Y : R → R := fun u =>
    W ^ 2 * p2 + 2 * q * W * p3 + q ^ 2 * p4 +
    (2 * q * W * p2 + 2 * q ^ 2 * p3) * u +
    q ^ 2 * p2 * u ^ 2 +
    u ^ 2 * ((W + 2 * q * u + q ^ 2 * u) ^ 2 - (W + 2 * q * u) ^ 2) +
    q * (2 + q) * u ^ 2 * (W + 2 * q * u + q ^ 2 * u) ^ 2
  let g : R → R := fun u =>
    X u ^ 2 + q * Y u -
      q * (2 * C * W * u + (2 * q * C + q * (3 + q) * W ^ 2) * u ^ 2 +
           2 * q ^ 2 * (3 + q) * W * u ^ 3 + q ^ 3 * (3 + q) * u ^ 4)
  refine ⟨g, fun a b => ?_⟩
  by_cases hab : a = b
  · subst hab; ring
  have hba : b ≠ a := Ne.symm hab
  have hS1 : ∀ x y : Fin N, x ≠ y →
      (∑ z : Fin N, w z * eFac t x z * eFac t y z * earSum t w x z) =
      X (w x) + q * w y * (W + q * (w x + w y)) := by
    intro x y hxy
    have hsplit : ∀ z : Fin N,
        w z * eFac t x z * eFac t y z * earSum t w x z =
        w z * (W + q * w x + q * w z) +
          (if z = x then w z * (q ^ 2 * w x + q * (W + 2 * q * w x + q ^ 2 * w x)) else 0) +
          (if z = y then q * w z * (W + q * (w x + w y)) else 0) := by
      intro z
      rw [earSum_closed]
      unfold eFac
      by_cases hzx : x = z <;> by_cases hzy : y = z
      · exfalso; exact hxy (hzx.trans hzy.symm)
      · subst hzx; simp [hzy, Ne.symm hzy, q, W]; ring
      · subst hzy; simp [hzx, Ne.symm hzx, q, W]; ring
      · simp [hzx, hzy, Ne.symm hzx, Ne.symm hzy, q, W]; ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hbase : (∑ z : Fin N, w z * (W + q * w x + q * w z)) =
        W ^ 2 + q * W * w x + q * p2 := by
      have h2 : ∀ z : Fin N, w z * (W + q * w x + q * w z) =
          (W + q * w x) * w z + q * w z ^ 2 := fun z => by ring
      simp_rw [h2, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [W, p2]; ring
    rw [hbase]
    simp only [X, C]
    ring
  have hS2 : ∀ x y : Fin N, x ≠ y →
      (∑ z : Fin N, (w z * eFac t x z * eFac t y z * earSum t w x z) ^ 2) =
      Y (w x) + q * (2 + q) * w y ^ 2 * (W + q * (w x + w y)) ^ 2 := by
    intro x y hxy
    have hsplit : ∀ z : Fin N,
        (w z * eFac t x z * eFac t y z * earSum t w x z) ^ 2 =
        (w z * (W + q * w x + q * w z)) ^ 2 +
          (if z = x then w z ^ 2 * ((W + 2 * q * w x + q ^ 2 * w x) ^ 2 - (W + 2 * q * w x) ^ 2) +
                         q * (2 + q) * w z ^ 2 * (W + 2 * q * w x + q ^ 2 * w x) ^ 2 else 0) +
          (if z = y then q * (2 + q) * w z ^ 2 * (W + q * (w x + w y)) ^ 2 else 0) := by
      intro z
      rw [earSum_closed]
      unfold eFac
      by_cases hzx : x = z <;> by_cases hzy : y = z
      · exfalso; exact hxy (hzx.trans hzy.symm)
      · subst hzx; simp [hzy, Ne.symm hzy, q, W]; ring
      · subst hzy; simp [hzx, Ne.symm hzx, q, W]; ring
      · simp [hzx, hzy, Ne.symm hzx, Ne.symm hzy, q, W]; ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hbase : (∑ z : Fin N, (w z * (W + q * w x + q * w z)) ^ 2) =
        W ^ 2 * p2 + 2 * q * W * p3 + q ^ 2 * p4 +
        (2 * q * W * p2 + 2 * q ^ 2 * p3) * w x +
        q ^ 2 * p2 * w x ^ 2 := by
      have h2 : ∀ z : Fin N, (w z * (W + q * w x + q * w z)) ^ 2 =
          (W + q * w x) ^ 2 * w z ^ 2 + 2 * q * (W + q * w x) * w z ^ 3 + q ^ 2 * w z ^ 4 :=
        fun z => by ring
      simp_rw [h2, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [p2, p3, p4]; ring
    rw [hbase]
    simp only [Y]
    ring
  rw [gadgetSum_split t w a b, gadgetSum_split t w b a,
      hS1 a b hab, hS1 b a hba, hS2 a b hab, hS2 b a hba]
  simp only [g, X, Y, C, q]
  ring

/-- Equivalence factoring `Fin 13 → α` into terminals, 3 rotor arms, and 4 gadget vertices. -/
def fin13Equiv (α : Type*) :
    (Fin 13 → α) ≃
      (α × α × α) × ((α × α) × (α × α) × (α × α)) × ((α × α) × (α × α)) where
  toFun κ :=
    ((κ 0, κ 1, κ 2),
     ((κ 3, κ 6), (κ 4, κ 7), (κ 5, κ 8)),
     ((κ 9, κ 10), (κ 11, κ 12)))
  invFun p i :=
    match i with
    | ⟨0, _⟩ => p.1.1
    | ⟨1, _⟩ => p.1.2.1
    | ⟨2, _⟩ => p.1.2.2
    | ⟨3, _⟩ => p.2.1.1.1
    | ⟨4, _⟩ => p.2.1.2.1.1
    | ⟨5, _⟩ => p.2.1.2.2.1
    | ⟨6, _⟩ => p.2.1.1.2
    | ⟨7, _⟩ => p.2.1.2.1.2
    | ⟨8, _⟩ => p.2.1.2.2.2
    | ⟨9, _⟩ => p.2.2.1.1
    | ⟨10, _⟩ => p.2.2.1.2
    | ⟨11, _⟩ => p.2.2.2.1
    | ⟨12, _⟩ => p.2.2.2.2
  left_inv κ := by
    funext i
    fin_cases i <;> rfl
  right_inv p := by
    rcases p with ⟨⟨c0, c1, c2⟩, ⟨⟨c3, c6⟩, ⟨c4, c7⟩, ⟨c5, c8⟩⟩, ⟨⟨c9, c10⟩, ⟨c11, c12⟩⟩⟩
    rfl

lemma sum_fin13Equiv {α β : Type*} [Fintype α] [AddCommMonoid β] (f : (Fin 13 → α) → β) :
    ∑ κ : Fin 13 → α, f κ =
      ∑ a : α, ∑ b : α, ∑ c : α,
      ∑ c3 : α, ∑ c6 : α, ∑ c4 : α, ∑ c7 : α, ∑ c5 : α, ∑ c8 : α,
      ∑ c9 : α, ∑ c10 : α, ∑ c11 : α, ∑ c12 : α,
        f ((fin13Equiv α).symm ((a, b, c), ((c3, c6), (c4, c7), (c5, c8)), ((c9, c10), (c11, c12)))) := by
  rw [← Equiv.sum_comp (fin13Equiv α).symm]
  refine (Fintype.sum_prod_type _).trans ?_
  refine (Fintype.sum_prod_type _).trans ?_
  refine Finset.sum_congr rfl fun a _ => (Fintype.sum_prod_type _).trans ?_
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  refine (Fintype.sum_prod_type _).trans ?_
  refine (Fintype.sum_prod_type _).trans ?_
  refine (Fintype.sum_prod_type _).trans ?_
  refine Finset.sum_congr rfl fun c3 _ => Finset.sum_congr rfl fun c6 _ => ?_
  refine (Fintype.sum_prod_type _).trans ?_
  refine (Fintype.sum_prod_type _).trans ?_
  refine Finset.sum_congr rfl fun c4 _ => Finset.sum_congr rfl fun c7 _ => ?_
  refine (Fintype.sum_prod_type _).trans ?_
  refine Finset.sum_congr rfl fun c5 _ => Finset.sum_congr rfl fun c8 _ => ?_
  refine (Fintype.sum_prod_type _).trans ?_
  refine (Fintype.sum_prod_type _).trans ?_
  refine Finset.sum_congr rfl fun c9 _ => Finset.sum_congr rfl fun c10 _ => ?_
  exact Fintype.sum_prod_type _

lemma prod_edges_G13 (t : R) (κ : Fin 13 → Fin N) :
    ∏ e ∈ edges G13, eFac t (κ e.1) (κ e.2) =
      (eFac t (κ 0) (κ 3) * eFac t (κ 1) (κ 3) * eFac t (κ 0) (κ 6) * eFac t (κ 3) (κ 6)) *
      (eFac t (κ 1) (κ 4) * eFac t (κ 2) (κ 4) * eFac t (κ 1) (κ 7) * eFac t (κ 4) (κ 7)) *
      (eFac t (κ 2) (κ 5) * eFac t (κ 0) (κ 5) * eFac t (κ 2) (κ 8) * eFac t (κ 5) (κ 8)) *
      (eFac t (κ 0) (κ 9) * eFac t (κ 1) (κ 9) * eFac t (κ 0) (κ 10) * eFac t (κ 1) (κ 10) *
        eFac t (κ 9) (κ 10) *
        (eFac t (κ 0) (κ 11) * eFac t (κ 9) (κ 11)) *
        (eFac t (κ 0) (κ 12) * eFac t (κ 10) (κ 12))) := by
  rw [edges_G13_eq, List.prod_toFinset _ edgesG13List_nodup]
  simp only [edgesG13List, rotorEdges, gadgetGEdges, List.cons_append,
    List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [eFac_comm t (κ 0) (κ 5)]
  ring

lemma prod_edges_H13 (t : R) (κ : Fin 13 → Fin N) :
    ∏ e ∈ edges H13, eFac t (κ e.1) (κ e.2) =
      (eFac t (κ 0) (κ 3) * eFac t (κ 1) (κ 3) * eFac t (κ 0) (κ 6) * eFac t (κ 3) (κ 6)) *
      (eFac t (κ 1) (κ 4) * eFac t (κ 2) (κ 4) * eFac t (κ 1) (κ 7) * eFac t (κ 4) (κ 7)) *
      (eFac t (κ 2) (κ 5) * eFac t (κ 0) (κ 5) * eFac t (κ 2) (κ 8) * eFac t (κ 5) (κ 8)) *
      (eFac t (κ 1) (κ 9) * eFac t (κ 0) (κ 9) * eFac t (κ 1) (κ 10) * eFac t (κ 0) (κ 10) *
        eFac t (κ 9) (κ 10) *
        (eFac t (κ 1) (κ 11) * eFac t (κ 9) (κ 11)) *
        (eFac t (κ 1) (κ 12) * eFac t (κ 10) (κ 12))) := by
  rw [edges_H13_eq, List.prod_toFinset _ edgesH13List_nodup]
  simp only [edgesH13List, rotorEdges, gadgetHEdges, List.cons_append,
    List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [eFac_comm t (κ 0) (κ 5)]
  ring

lemma prod_fin13 (f : Fin 13 → R) :
    ∏ v : Fin 13, f v =
      (f 0 * f 1 * f 2) * (f 3 * f 6) * (f 4 * f 7) * (f 5 * f 8) *
      (f 9 * f 10) * f 11 * f 12 := by
  have h : ∏ v : Fin 13, f v =
      f 0 * (f 1 * (f 2 * (f 3 * (f 4 * (f 5 * (f 6 * (f 7 * (f 8 * (f 9 * (f 10 * (f 11 * (f 12 * 1)))))))))))) := by
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero]
    rfl
  rw [h]
  ring

/-- Clean factoring helper for nested sums of a product of independent block weights. -/
lemma nested_factor_helper {α : Type*} [Fintype α]
    (K : R) (f1 f2 f3 : α → α → R) (g : α → α → R) (e1 e2 : α → α → R) :
    (∑ c3 : α, ∑ c6 : α, ∑ c4 : α, ∑ c7 : α, ∑ c5 : α, ∑ c8 : α,
      ∑ c9 : α, ∑ c10 : α, ∑ c11 : α, ∑ c12 : α,
        K * f1 c3 c6 * f2 c4 c7 * f3 c5 c8 * g c9 c10 * e1 c9 c11 * e2 c10 c12) =
    K * (∑ c3, ∑ c6, f1 c3 c6) * (∑ c4, ∑ c7, f2 c4 c7) * (∑ c5, ∑ c8, f3 c5 c8) *
      (∑ c9, ∑ c10, g c9 c10 * (∑ c11, e1 c9 c11) * (∑ c12, e2 c10 c12)) := by
  have h12 : ∀ c3 c6 c4 c7 c5 c8 c9 c10 : α,
      (∑ c11 : α, ∑ c12 : α,
        K * f1 c3 c6 * f2 c4 c7 * f3 c5 c8 * g c9 c10 * e1 c9 c11 * e2 c10 c12) =
      K * f1 c3 c6 * f2 c4 c7 * f3 c5 c8 *
        (g c9 c10 * (∑ c11, e1 c9 c11) * (∑ c12, e2 c10 c12)) := by
    intro c3 c6 c4 c7 c5 c8 c9 c10
    simp_rw [← Finset.mul_sum]
    have : ∀ c11 : α, K * f1 c3 c6 * f2 c4 c7 * f3 c5 c8 * g c9 c10 * e1 c9 c11 * ∑ c12, e2 c10 c12 =
        (K * f1 c3 c6 * f2 c4 c7 * f3 c5 c8 * g c9 c10 * ∑ c12, e2 c10 c12) * e1 c9 c11 :=
      fun _ => by ring
    simp_rw [this, ← Finset.mul_sum]
    ring
  simp_rw [h12, ← Finset.mul_sum]
  set Gtot := ∑ c9 : α, ∑ c10 : α, g c9 c10 * (∑ c11, e1 c9 c11) * (∑ c12, e2 c10 c12)
  have h58 : ∀ c3 c6 c4 c7 : α,
      (∑ c5 : α, ∑ c8 : α, K * f1 c3 c6 * f2 c4 c7 * f3 c5 c8 * Gtot) =
      K * f1 c3 c6 * f2 c4 c7 * (∑ c5, ∑ c8, f3 c5 c8) * Gtot := by
    intro c3 c6 c4 c7
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
  simp_rw [h58]
  set F3 := ∑ c5 : α, ∑ c8 : α, f3 c5 c8
  have h47 : ∀ c3 c6 : α,
      (∑ c4 : α, ∑ c7 : α, K * f1 c3 c6 * f2 c4 c7 * F3 * Gtot) =
      K * f1 c3 c6 * (∑ c4, ∑ c7, f2 c4 c7) * F3 * Gtot := by
    intro c3 c6
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
  simp_rw [h47]
  simp_rw [← Finset.sum_mul, ← Finset.mul_sum]

lemma coloringSum_G13_factored (t : R) (w : Fin N → R) :
    coloringSum G13 t w =
      ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N,
        w a * w b * w c * armSum t w a b * armSum t w b c * armSum t w c a * gadgetSum t w a b := by
  unfold coloringSum
  rw [sum_fin13Equiv]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  have hterm : ∀ c3 c6 c4 c7 c5 c8 c9 c10 c11 c12 : Fin N,
      (∏ v : Fin 13, w ((fin13Equiv (Fin N)).symm
          ((a, b, c), ((c3, c6), (c4, c7), (c5, c8)), ((c9, c10), (c11, c12))) v)) *
        ∏ e ∈ edges G13, eFac t
          ((fin13Equiv (Fin N)).symm ((a, b, c), ((c3, c6), (c4, c7), (c5, c8)), ((c9, c10), (c11, c12))) e.1)
          ((fin13Equiv (Fin N)).symm ((a, b, c), ((c3, c6), (c4, c7), (c5, c8)), ((c9, c10), (c11, c12))) e.2) =
      (w a * w b * w c) *
      (w c3 * w c6 * eFac t a c3 * eFac t b c3 * eFac t a c6 * eFac t c3 c6) *
      (w c4 * w c7 * eFac t b c4 * eFac t c c4 * eFac t b c7 * eFac t c4 c7) *
      (w c5 * w c8 * eFac t c c5 * eFac t a c5 * eFac t c c8 * eFac t c5 c8) *
      (w c9 * w c10 * eFac t a c9 * eFac t b c9 * eFac t a c10 * eFac t b c10 * eFac t c9 c10) *
      (w c11 * eFac t a c11 * eFac t c9 c11) *
      (w c12 * eFac t a c12 * eFac t c10 c12) := by
    intro c3 c6 c4 c7 c5 c8 c9 c10 c11 c12
    rw [prod_fin13, prod_edges_G13]
    simp only [fin13Equiv, Equiv.coe_fn_symm_mk]
    ring
  calc _ = ∑ c3 : Fin N, ∑ c6 : Fin N, ∑ c4 : Fin N, ∑ c7 : Fin N, ∑ c5 : Fin N, ∑ c8 : Fin N,
            ∑ c9 : Fin N, ∑ c10 : Fin N, ∑ c11 : Fin N, ∑ c12 : Fin N,
            (w a * w b * w c) *
            (w c3 * w c6 * eFac t a c3 * eFac t b c3 * eFac t a c6 * eFac t c3 c6) *
            (w c4 * w c7 * eFac t b c4 * eFac t c c4 * eFac t b c7 * eFac t c4 c7) *
            (w c5 * w c8 * eFac t c c5 * eFac t a c5 * eFac t c c8 * eFac t c5 c8) *
            (w c9 * w c10 * eFac t a c9 * eFac t b c9 * eFac t a c10 * eFac t b c10 * eFac t c9 c10) *
            (w c11 * eFac t a c11 * eFac t c9 c11) *
            (w c12 * eFac t a c12 * eFac t c10 c12) :=
          Finset.sum_congr rfl fun c3 _ => Finset.sum_congr rfl fun c6 _ =>
          Finset.sum_congr rfl fun c4 _ => Finset.sum_congr rfl fun c7 _ =>
          Finset.sum_congr rfl fun c5 _ => Finset.sum_congr rfl fun c8 _ =>
          Finset.sum_congr rfl fun c9 _ => Finset.sum_congr rfl fun c10 _ =>
          Finset.sum_congr rfl fun c11 _ => Finset.sum_congr rfl fun c12 _ =>
            hterm c3 c6 c4 c7 c5 c8 c9 c10 c11 c12
    _ = _ := nested_factor_helper (w a * w b * w c)
          (fun c3 c6 => w c3 * w c6 * eFac t a c3 * eFac t b c3 * eFac t a c6 * eFac t c3 c6)
          (fun c4 c7 => w c4 * w c7 * eFac t b c4 * eFac t c c4 * eFac t b c7 * eFac t c4 c7)
          (fun c5 c8 => w c5 * w c8 * eFac t c c5 * eFac t a c5 * eFac t c c8 * eFac t c5 c8)
          (fun c9 c10 => w c9 * w c10 * eFac t a c9 * eFac t b c9 * eFac t a c10 * eFac t b c10 * eFac t c9 c10)
          (fun c9 c11 => w c11 * eFac t a c11 * eFac t c9 c11)
          (fun c10 c12 => w c12 * eFac t a c12 * eFac t c10 c12)

lemma coloringSum_H13_factored (t : R) (w : Fin N → R) :
    coloringSum H13 t w =
      ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N,
        w a * w b * w c * armSum t w a b * armSum t w b c * armSum t w c a * gadgetSum t w b a := by
  unfold coloringSum
  rw [sum_fin13Equiv]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  have hterm : ∀ c3 c6 c4 c7 c5 c8 c9 c10 c11 c12 : Fin N,
      (∏ v : Fin 13, w ((fin13Equiv (Fin N)).symm
          ((a, b, c), ((c3, c6), (c4, c7), (c5, c8)), ((c9, c10), (c11, c12))) v)) *
        ∏ e ∈ edges H13, eFac t
          ((fin13Equiv (Fin N)).symm ((a, b, c), ((c3, c6), (c4, c7), (c5, c8)), ((c9, c10), (c11, c12))) e.1)
          ((fin13Equiv (Fin N)).symm ((a, b, c), ((c3, c6), (c4, c7), (c5, c8)), ((c9, c10), (c11, c12))) e.2) =
      (w a * w b * w c) *
      (w c3 * w c6 * eFac t a c3 * eFac t b c3 * eFac t a c6 * eFac t c3 c6) *
      (w c4 * w c7 * eFac t b c4 * eFac t c c4 * eFac t b c7 * eFac t c4 c7) *
      (w c5 * w c8 * eFac t c c5 * eFac t a c5 * eFac t c c8 * eFac t c5 c8) *
      (w c9 * w c10 * eFac t b c9 * eFac t a c9 * eFac t b c10 * eFac t a c10 * eFac t c9 c10) *
      (w c11 * eFac t b c11 * eFac t c9 c11) *
      (w c12 * eFac t b c12 * eFac t c10 c12) := by
    intro c3 c6 c4 c7 c5 c8 c9 c10 c11 c12
    rw [prod_fin13, prod_edges_H13]
    simp only [fin13Equiv, Equiv.coe_fn_symm_mk]
    ring
  calc _ = ∑ c3 : Fin N, ∑ c6 : Fin N, ∑ c4 : Fin N, ∑ c7 : Fin N, ∑ c5 : Fin N, ∑ c8 : Fin N,
            ∑ c9 : Fin N, ∑ c10 : Fin N, ∑ c11 : Fin N, ∑ c12 : Fin N,
            (w a * w b * w c) *
            (w c3 * w c6 * eFac t a c3 * eFac t b c3 * eFac t a c6 * eFac t c3 c6) *
            (w c4 * w c7 * eFac t b c4 * eFac t c c4 * eFac t b c7 * eFac t c4 c7) *
            (w c5 * w c8 * eFac t c c5 * eFac t a c5 * eFac t c c8 * eFac t c5 c8) *
            (w c9 * w c10 * eFac t b c9 * eFac t a c9 * eFac t b c10 * eFac t a c10 * eFac t c9 c10) *
            (w c11 * eFac t b c11 * eFac t c9 c11) *
            (w c12 * eFac t b c12 * eFac t c10 c12) :=
          Finset.sum_congr rfl fun c3 _ => Finset.sum_congr rfl fun c6 _ =>
          Finset.sum_congr rfl fun c4 _ => Finset.sum_congr rfl fun c7 _ =>
          Finset.sum_congr rfl fun c5 _ => Finset.sum_congr rfl fun c8 _ =>
          Finset.sum_congr rfl fun c9 _ => Finset.sum_congr rfl fun c10 _ =>
          Finset.sum_congr rfl fun c11 _ => Finset.sum_congr rfl fun c12 _ =>
            hterm c3 c6 c4 c7 c5 c8 c9 c10 c11 c12
    _ = _ := nested_factor_helper (w a * w b * w c)
          (fun c3 c6 => w c3 * w c6 * eFac t a c3 * eFac t b c3 * eFac t a c6 * eFac t c3 c6)
          (fun c4 c7 => w c4 * w c7 * eFac t b c4 * eFac t c c4 * eFac t b c7 * eFac t c4 c7)
          (fun c5 c8 => w c5 * w c8 * eFac t c c5 * eFac t a c5 * eFac t c c8 * eFac t c5 c8)
          (fun c9 c10 => w c9 * w c10 * eFac t b c9 * eFac t a c9 * eFac t b c10 * eFac t a c10 * eFac t c9 c10)
          (fun c9 c11 => w c11 * eFac t b c11 * eFac t c9 c11)
          (fun c10 c12 => w c12 * eFac t b c12 * eFac t c10 c12)

lemma coloringSum_G13_eq_H13 (t : R) (w : Fin N → R) :
    coloringSum G13 t w = coloringSum H13 t w := by
  apply sub_eq_zero.mp
  rw [coloringSum_G13_factored, coloringSum_H13_factored]
  obtain ⟨g, hg⟩ := gadgetSum_coboundary t w
  let Z : Fin N → Fin N → Fin N → R := fun a b c =>
    w a * w b * w c * armSum t w a b * armSum t w b c * armSum t w c a
  have hdiff :
      (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, Z a b c * gadgetSum t w a b) -
      (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, Z a b c * gadgetSum t w b a) =
      (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, Z a b c * g (w a)) -
      (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, Z a b c * g (w b)) := by
    simp_rw [← Finset.sum_sub_distrib, ← mul_sub, hg]
  rw [hdiff]
  apply sub_eq_zero.mpr
  let cyc : (Fin N × Fin N × Fin N) ≃ (Fin N × Fin N × Fin N) :=
    { toFun := fun ⟨a, b, c⟩ => (b, c, a)
      invFun := fun ⟨a, b, c⟩ => (c, a, b)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  have h1 : (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, Z a b c * g (w a)) =
      ∑ p : Fin N × Fin N × Fin N, Z p.1 p.2.1 p.2.2 * g (w p.1) := by
    simp only [Fintype.sum_prod_type]
  have h2 : (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, Z a b c * g (w b)) =
      ∑ p : Fin N × Fin N × Fin N, Z p.1 p.2.1 p.2.2 * g (w p.2.1) := by
    simp only [Fintype.sum_prod_type]
  rw [h1, h2, ← Equiv.sum_comp cyc]
  refine Finset.sum_congr rfl fun ⟨a, b, c⟩ _ => ?_
  simp only [cyc, Equiv.coe_fn_mk, Z]
  ring

lemma tutteSymmetric_G13_eq_H13 : tutteSymmetric G13 = tutteSymmetric H13 :=
  tutteSymmetric_eq_of_coloringSum_eq fun _ _ _ t w => coloringSum_G13_eq_H13 t w

end AlgebraicProof

/-! ## Section 5: Crapo activity-interval partition and 3-color mod-5 loopy evaluation -/

section LoopyEvaluation

variable {n : ℕ}

lemma edgeKey_injective : Function.Injective (@edgeKey n) := by
  intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  simp only [edgeKey] at h
  have h1 : a₁.val = a₂.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : a₁.val * n + b₁.val < a₂.val * n + b₂.val := by nlinarith [b₁.isLt, b₂.isLt]
      omega
    · have : a₂.val * n + b₂.val < a₁.val * n + b₁.val := by nlinarith [b₁.isLt, b₂.isLt]
      omega
  have h2 : b₁.val = b₂.val := by
    rw [h1] at h
    omega
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

/-- Adding an edge between two unreachable vertices preserves acyclicity. -/
lemma isAcyclic_insert_of_not_reachable {F : Finset (Edge n)} {e : Edge n}
    (hF : (spanningGraph F).IsAcyclic) (hne : e.1 ≠ e.2)
    (hnr : ¬ (spanningGraph F).Reachable e.1 e.2) :
    (spanningGraph (insert e F)).IsAcyclic := by
  intro v c hc
  by_cases he_in : s(e.1, e.2) ∈ c.edges
  · have hnd : c.edges.Nodup := hc.edges_nodup
    have hsplit : ∀ {u w : Fin n} (p : (spanningGraph (insert e F)).Walk u w),
        p.edges.Nodup → s(e.1, e.2) ∈ p.edges →
        ∃ (a b : Fin n), s(a, b) = s(e.1, e.2) ∧
          (spanningGraph F).Reachable u a ∧ (spanningGraph F).Reachable b w := by
      intro u w p
      induction p with
      | nil => simp
      | @cons x y z hxy q ih =>
        intro hnod hmem
        simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnod hmem
        by_cases hcur : s(x, y) = s(e.1, e.2)
        · refine ⟨x, y, hcur, SimpleGraph.Reachable.refl x, ?_⟩
          have hqnot : s(e.1, e.2) ∉ q.edges := by rw [← hcur]; exact hnod.1
          have hlift : ∀ {r s : Fin n} (q' : (spanningGraph (insert e F)).Walk r s),
              s(e.1, e.2) ∉ q'.edges → (spanningGraph F).Reachable r s := by
            intro r s q'
            induction q' with
            | nil => intro _; exact SimpleGraph.Reachable.refl _
            | @cons a b c hab q'' ihq =>
              intro hn
              simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hn
              have habF : (spanningGraph F).Adj a b := by
                rw [spanningGraph_adj_iff] at hab ⊢
                refine ⟨hab.1, ?_⟩
                rcases hab.2 with h1 | h2
                · rcases Finset.mem_insert.mp h1 with hEq | hIn
                  · exfalso; apply hn.1; cases hEq; rfl
                  · exact Or.inl hIn
                · rcases Finset.mem_insert.mp h2 with hEq | hIn
                  · exfalso; apply hn.1; cases hEq; exact Sym2.eq_swap
                  · exact Or.inr hIn
              exact (SimpleGraph.Adj.reachable habF).trans (ihq hn.2)
          exact hlift q hqnot
        · have hmemq : s(e.1, e.2) ∈ q.edges := by
            rcases hmem with h1 | h2
            · exact absurd h1.symm hcur
            · exact h2
          have hxyF : (spanningGraph F).Adj x y := by
            rw [spanningGraph_adj_iff] at hxy ⊢
            refine ⟨hxy.1, ?_⟩
            rcases hxy.2 with h1 | h2
            · rcases Finset.mem_insert.mp h1 with hEq | hIn
              · exfalso; apply hcur; cases hEq; rfl
              · exact Or.inl hIn
            · rcases Finset.mem_insert.mp h2 with hEq | hIn
              · exfalso; apply hcur; cases hEq; exact Sym2.eq_swap
              · exact Or.inr hIn
          obtain ⟨a, b, hab_eq, hya, hbz⟩ := ih hnod.2 hmemq
          exact ⟨a, b, hab_eq, (SimpleGraph.Adj.reachable hxyF).trans hya, hbz⟩
    obtain ⟨a, b, hab_eq, hva, hbv⟩ := hsplit c hnd he_in
    have hba : (spanningGraph F).Reachable b a := hbv.trans hva
    rw [Sym2.eq_iff] at hab_eq
    rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnr hba.symm
    · exact hnr hba
  · have hlift_walk : ∀ {u w : Fin n} (p : (spanningGraph (insert e F)).Walk u w),
        s(e.1, e.2) ∉ p.edges →
        ∃ p' : (spanningGraph F).Walk u w,
          p'.edges = p.edges ∧ p'.support = p.support := by
      intro u w p
      induction p with
      | nil => intro _; exact ⟨SimpleGraph.Walk.nil, rfl, rfl⟩
      | @cons a b c hab q ih =>
        intro hn
        simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hn
        have habF : (spanningGraph F).Adj a b := by
          rw [spanningGraph_adj_iff] at hab ⊢
          refine ⟨hab.1, ?_⟩
          rcases hab.2 with h1 | h2
          · rcases Finset.mem_insert.mp h1 with hEq | hIn
            · exfalso; apply hn.1; cases hEq; rfl
            · exact Or.inl hIn
          · rcases Finset.mem_insert.mp h2 with hEq | hIn
            · exfalso; apply hn.1; cases hEq; exact Sym2.eq_swap
            · exact Or.inr hIn
        obtain ⟨q', hqe, hqs⟩ := ih hn.2
        refine ⟨SimpleGraph.Walk.cons habF q', ?_, ?_⟩
        · simp [hqe]
        · simp [hqs]
    obtain ⟨c', hc'e, hc's⟩ := hlift_walk c he_in
    have hc' : c'.IsCycle := by
      refine ⟨⟨⟨by rw [hc'e]; exact hc.edges_nodup⟩, ?_⟩, ?_⟩
      · intro hnil
        have : c.edges = [] := by rw [← hc'e, hnil]; rfl
        cases c with
        | nil => exact hc.ne_nil rfl
        | cons _ _ => simp at this
      · rw [hc's]; exact hc.support_nodup
    exact hF c' hc'

/-- Removing an edge from a cycle-free graph leaves its endpoints unreachable. -/
lemma not_reachable_erase_of_isAcyclic {F : Finset (Edge n)} {e : Edge n}
    (hF : (spanningGraph F).IsAcyclic) (he : e ∈ F)
    (hdir : ∀ f ∈ F, f.1 < f.2) :
    ¬ (spanningGraph (F.erase e)).Reachable e.1 e.2 := by
  intro hreach
  obtain ⟨p⟩ := hreach
  let q := p.toPath
  have hlt : e.1 < e.2 := hdir e he
  have hne : e.1 ≠ e.2 := ne_of_lt hlt
  have hadj : (spanningGraph F).Adj e.1 e.2 :=
    (spanningGraph_adj_iff F e.1 e.2).mpr ⟨hne, Or.inl he⟩
  have hsub : spanningGraph (F.erase e) ≤ spanningGraph F := by
    intro u v huv
    rw [spanningGraph_adj_iff] at huv ⊢
    exact ⟨huv.1, huv.2.imp (Finset.mem_of_mem_erase) (Finset.mem_of_mem_erase)⟩
  let qF : (spanningGraph F).Walk e.1 e.2 := q.1.mapLe hsub
  have hqF_path : qF.IsPath := q.2.mapLe hsub
  have hnot_in : s(e.1, e.2) ∉ qF.edges := by
    intro hmem
    have hq_mem : s(e.1, e.2) ∈ q.1.edges := by
      simpa [qF, SimpleGraph.Walk.edges_map] using hmem
    have hadj_er : (spanningGraph (F.erase e)).Adj e.1 e.2 :=
      SimpleGraph.Walk.adj_of_mem_edges q.1 hq_mem
    rw [spanningGraph_adj_iff] at hadj_er
    rcases hadj_er.2 with h1 | h2
    · exact (Finset.notMem_erase e F) h1
    · have := hdir (e.2, e.1) (Finset.mem_of_mem_erase h2)
      exact absurd (lt_trans hlt this) (lt_irrefl _)
  have hcyc : (SimpleGraph.Walk.cons hadj.symm qF).IsCycle := by
    refine ⟨⟨⟨?_⟩, by rintro ⟨⟩⟩, ?_⟩
    · rw [SimpleGraph.Walk.edges_cons, List.nodup_cons]
      exact ⟨by simpa [Sym2.eq_swap] using hnot_in, hqF_path.isTrail.edges_nodup⟩
    · simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
      exact hqF_path.support_nodup
  exact hF _ hcyc

/-- Tree edge-count formula: for an acyclic directed edge set `F`, every component `B`
    satisfies `(internalEdges F B).card + 1 = B.card`. -/
lemma card_internalEdges_forest {F : Finset (Edge n)}
    (hF : (spanningGraph F).IsAcyclic) (hdir : ∀ f ∈ F, f.1 < f.2) :
    ∀ B ∈ components F, (internalEdges F B).card + 1 = B.card := by
  classical
  induction F using Finset.induction with
  | empty =>
    intro B hB
    rw [mem_components_iff] at hB
    rcases hB with ⟨u, rfl⟩
    have hcomp : compOf (∅ : Finset (Edge n)) u = {u} := by
      ext v
      rw [mem_compOf_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨p⟩
        cases p with
        | nil => rfl
        | @cons a b c hab _ =>
          rw [spanningGraph_adj_iff] at hab
          simp at hab
      · rintro rfl; exact SimpleGraph.Reachable.refl v
    rw [hcomp]
    simp [internalEdges]
  | @insert e F' heF' ih =>
    have hdir' : ∀ f ∈ F', f.1 < f.2 := fun f hf => hdir f (Finset.mem_insert_of_mem hf)
    have hF' : (spanningGraph F').IsAcyclic := by
      have hsub : spanningGraph F' ≤ spanningGraph (insert e F') := by
        intro u v huv
        rw [spanningGraph_adj_iff] at huv ⊢
        exact ⟨huv.1, huv.2.imp Finset.mem_insert_of_mem Finset.mem_insert_of_mem⟩
      intro v c hc
      exact hF (c.mapLe hsub) (hc.mapLe hsub)
    have hnr : ¬ (spanningGraph F').Reachable e.1 e.2 := by
      have her := not_reachable_erase_of_isAcyclic hF (Finset.mem_insert_self e F') hdir
      rwa [Finset.erase_insert heF'] at her
    let B1 := compOf F' e.1
    let B2 := compOf F' e.2
    have hdisj12 : Disjoint B1 B2 := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      rw [mem_compOf_iff] at hw1 hw2
      exact hnr (hw1.trans hw2.symm)
    have hreach_ins : ∀ u v : Fin n,
        (spanningGraph (insert e F')).Reachable u v ↔
          (spanningGraph F').Reachable u v ∨
          ((spanningGraph F').Reachable u e.1 ∧ (spanningGraph F').Reachable e.2 v) ∨
          ((spanningGraph F').Reachable u e.2 ∧ (spanningGraph F').Reachable e.1 v) := by
      intro u v
      constructor
      · rintro ⟨p⟩
        induction p with
        | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
        | @cons a b c hab _ ihp =>
          rw [spanningGraph_adj_iff] at hab
          have hab' : (spanningGraph F').Adj a b ∨ (a = e.1 ∧ b = e.2) ∨ (a = e.2 ∧ b = e.1) := by
            rcases hab.2 with h1 | h2
            · rcases Finset.mem_insert.mp h1 with hEq | hIn
              · right; left; exact ⟨congrArg Prod.fst hEq, congrArg Prod.snd hEq⟩
              · left; exact (spanningGraph_adj_iff F' a b).mpr ⟨hab.1, Or.inl hIn⟩
            · rcases Finset.mem_insert.mp h2 with hEq | hIn
              · right; right; exact ⟨congrArg Prod.snd hEq, congrArg Prod.fst hEq⟩
              · left; exact (spanningGraph_adj_iff F' a b).mpr ⟨hab.1, Or.inr hIn⟩
          rcases hab' with hF_ab | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have h_ab := SimpleGraph.Adj.reachable hF_ab
            rcases ihp with hbc | ⟨hb1, h2c⟩ | ⟨hb2, h1c⟩
            · exact Or.inl (h_ab.trans hbc)
            · exact Or.inr (Or.inl ⟨h_ab.trans hb1, h2c⟩)
            · exact Or.inr (Or.inr ⟨h_ab.trans hb2, h1c⟩)
          · rcases ihp with h2c | ⟨h21, _⟩ | ⟨_, h1c⟩
            · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h2c⟩)
            · exact absurd h21.symm hnr
            · exact Or.inl h1c
          · rcases ihp with h1c | ⟨_, h2c⟩ | ⟨h12, _⟩
            · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, h1c⟩)
            · exact Or.inl h2c
            · exact absurd h12 hnr
      · intro h
        have hsub : spanningGraph F' ≤ spanningGraph (insert e F') := by
          intro a b hab; rw [spanningGraph_adj_iff] at hab ⊢
          exact ⟨hab.1, hab.2.imp Finset.mem_insert_of_mem Finset.mem_insert_of_mem⟩
        have he_r : (spanningGraph (insert e F')).Reachable e.1 e.2 :=
          reachable_of_mem (Finset.mem_insert_self e F')
        rcases h with huv | ⟨hu1, h2v⟩ | ⟨hu2, h1v⟩
        · exact huv.mono hsub
        · exact (hu1.mono hsub).trans (he_r.trans (h2v.mono hsub))
        · exact (hu2.mono hsub).trans (he_r.symm.trans (h1v.mono hsub))
    intro B hB
    rw [mem_components_iff] at hB
    rcases hB with ⟨u, rfl⟩
    by_cases hu : u ∈ B1 ∨ u ∈ B2
    · have hB_eq : compOf (insert e F') u = B1 ∪ B2 := by
        ext v
        simp only [mem_compOf_iff, Finset.mem_union, B1, B2, hreach_ins]
        rcases hu with hu1 | hu2
        · rw [mem_compOf_iff] at hu1
          constructor
          · rintro (huv | ⟨_, h2v⟩ | ⟨hu2, _⟩)
            · exact Or.inl (hu1.trans huv)
            · exact Or.inr h2v
            · exact absurd (hu1.trans hu2) hnr
          · rintro (h1v | h2v)
            · exact Or.inl (hu1.symm.trans h1v)
            · exact Or.inr (Or.inl ⟨hu1.symm, h2v⟩)
        · rw [mem_compOf_iff] at hu2
          constructor
          · rintro (huv | ⟨hu1, _⟩ | ⟨_, h1v⟩)
            · exact Or.inr (hu2.trans huv)
            · exact absurd (hu1.symm.trans hu2.symm) hnr
            · exact Or.inl h1v
          · rintro (h1v | h2v)
            · exact Or.inr (Or.inr ⟨hu2.symm, h1v⟩)
            · exact Or.inl (hu2.symm.trans h2v)
      rw [hB_eq, Finset.card_union_of_disjoint hdisj12]
      have hie : internalEdges (insert e F') (B1 ∪ B2) =
          insert e (internalEdges F' B1 ∪ internalEdges F' B2) := by
        ext f
        simp only [internalEdges, Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
        constructor
        · rintro ⟨hfe | hf', hf1, hf2⟩
          · exact Or.inl hfe
          · right
            have hr := reachable_of_mem hf'
            rcases hf1 with h11 | h12
            · left
              refine ⟨hf', h11, ?_⟩
              rw [mem_compOf_iff] at h11 ⊢; exact h11.trans hr
            · right
              refine ⟨hf', h12, ?_⟩
              rw [mem_compOf_iff] at h12 ⊢; exact h12.trans hr
        · rintro (hfe | ⟨hf', h1, h2⟩ | ⟨hf', h1, h2⟩)
          · rw [hfe]
            exact ⟨Or.inl rfl, Or.inl (self_mem_compOf F' e.1), Or.inr (self_mem_compOf F' e.2)⟩
          · exact ⟨Or.inr hf', Or.inl h1, Or.inl h2⟩
          · exact ⟨Or.inr hf', Or.inr h1, Or.inr h2⟩
      have he_notin : e ∉ internalEdges F' B1 ∪ internalEdges F' B2 := by
        simp only [Finset.mem_union, internalEdges, Finset.mem_filter, not_or]
        exact ⟨fun h => heF' h.1, fun h => heF' h.1⟩
      have hdisj_e : Disjoint (internalEdges F' B1) (internalEdges F' B2) := by
        rw [Finset.disjoint_left]
        intro f hf1 hf2
        simp only [internalEdges, Finset.mem_filter] at hf1 hf2
        exact Finset.disjoint_left.mp hdisj12 hf1.2.1 hf2.2.1
      rw [hie, Finset.card_insert_of_notMem he_notin, Finset.card_union_of_disjoint hdisj_e]
      have h1 := ih hF' hdir' B1 (compOf_mem_components F' e.1)
      have h2 := ih hF' hdir' B2 (compOf_mem_components F' e.2)
      omega
    · push Not at hu
      have hB_eq : compOf (insert e F') u = compOf F' u := by
        ext v
        simp only [mem_compOf_iff, hreach_ins]
        constructor
        · rintro (huv | ⟨hu1, _⟩ | ⟨hu2, _⟩)
          · exact huv
          · exact absurd ((mem_compOf_iff F' e.1 u).mpr hu1.symm) hu.1
          · exact absurd ((mem_compOf_iff F' e.2 u).mpr hu2.symm) hu.2
        · exact Or.inl
      rw [hB_eq]
      have hie : internalEdges (insert e F') (compOf F' u) = internalEdges F' (compOf F' u) := by
        ext f
        simp only [internalEdges, Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hfe | hf', h1, h2⟩
          · rw [hfe] at h1
            rw [mem_compOf_iff] at h1
            exact absurd ((mem_compOf_iff F' e.1 u).mpr h1.symm) hu.1
          · exact ⟨hf', h1, h2⟩
        · rintro ⟨hf', h1, h2⟩; exact ⟨Or.inr hf', h1, h2⟩
      rw [hie]
      exact ih hF' hdir' (compOf F' u) (compOf_mem_components F' u)

/-- Greedy maximum spanning forest in decreasing `edgeKey` order. -/
noncomputable def greedyForest : List (Edge n) → Finset (Edge n) → Finset (Edge n)
  | [], F => F
  | e :: es, F =>
    open Classical in
    if (spanningGraph F).Reachable e.1 e.2 then greedyForest es F
    else greedyForest es (insert e F)

lemma greedyForest_subset (es : List (Edge n)) (F : Finset (Edge n)) :
    F ⊆ greedyForest es F := by
  classical
  induction es generalizing F with
  | nil => exact Finset.Subset.refl _
  | cons e es ih =>
    unfold greedyForest
    split_ifs
    · exact ih F
    · exact (Finset.subset_insert e F).trans (ih (insert e F))

lemma greedyForest_subset_union (es : List (Edge n)) (F : Finset (Edge n)) :
    greedyForest es F ⊆ es.toFinset ∪ F := by
  classical
  induction es generalizing F with
  | nil => simp [greedyForest]
  | cons e es ih =>
    unfold greedyForest
    split_ifs
    · exact (ih F).trans (by
        intro x hx; simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert] at hx ⊢
        tauto)
    · exact (ih (insert e F)).trans (by
        intro x hx; simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert] at hx ⊢
        tauto)

lemma greedyForest_isAcyclic (es : List (Edge n)) (F : Finset (Edge n))
    (hF : (spanningGraph F).IsAcyclic) (hne : ∀ e ∈ es, e.1 ≠ e.2) :
    (spanningGraph (greedyForest es F)).IsAcyclic := by
  classical
  induction es generalizing F with
  | nil => exact hF
  | cons e es ih =>
    unfold greedyForest
    have hne_e : e.1 ≠ e.2 := hne e List.mem_cons_self
    have hne_es : ∀ f ∈ es, f.1 ≠ f.2 := fun f hf => hne f (List.mem_cons_of_mem e hf)
    split_ifs with h
    · exact ih F hF hne_es
    · exact ih (insert e F) (isAcyclic_insert_of_not_reachable hF hne_e h) hne_es

lemma greedyForest_filter_eq (es : List (Edge n)) (F : Finset (Edge n)) (k : ℕ)
    (hF_gt : ∀ f ∈ F, k < edgeKey f) (hes_le : ∀ f ∈ es, edgeKey f ≤ k) :
    (greedyForest es F).filter (fun f => k < edgeKey f) = F := by
  ext f
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hmem, hgt⟩
    have hsub := greedyForest_subset_union es F hmem
    rw [Finset.mem_union, List.mem_toFinset] at hsub
    rcases hsub with h1 | h2
    · exact absurd (hes_le f h1) (not_le.mpr hgt)
    · exact h2
  · intro hf
    exact ⟨greedyForest_subset es F hf, hF_gt f hf⟩

lemma greedyForest_active_spec (es : List (Edge n)) (F : Finset (Edge n))
    (hsorted : es.Pairwise fun e₁ e₂ => edgeKey e₂ < edgeKey e₁)
    (hF_gt : ∀ f ∈ F, ∀ e ∈ es, edgeKey e < edgeKey f) :
    ∀ e ∈ es, e ∉ greedyForest es F →
      (spanningGraph ((greedyForest es F).filter fun f => edgeKey e < edgeKey f)).Reachable e.1 e.2 := by
  classical
  induction es generalizing F with
  | nil => intro e he; simp at he
  | cons a es ih =>
    rw [List.pairwise_cons] at hsorted
    intro e he hnot
    rcases List.mem_cons.mp he with rfl | hes
    · unfold greedyForest at hnot ⊢
      have hreach : (spanningGraph F).Reachable e.1 e.2 := by
        by_contra hnr
        rw [if_neg hnr] at hnot
        exact hnot (greedyForest_subset es (insert e F) (Finset.mem_insert_self e F))
      rw [if_pos hreach]
      have hfilt : (greedyForest es F).filter (fun f => edgeKey e < edgeKey f) = F :=
        greedyForest_filter_eq es F (edgeKey e)
          (fun f hf => hF_gt f hf e List.mem_cons_self)
          (fun f hf => le_of_lt (hsorted.1 f hf))
      rw [hfilt]
      exact hreach
    · unfold greedyForest at hnot ⊢
      split_ifs at hnot ⊢ with h
      · exact ih F hsorted.2 (fun f hf x hx => hF_gt f hf x (List.mem_cons_of_mem a hx)) e hes hnot
      · refine ih (insert a F) hsorted.2 ?_ e hes hnot
        intro f hf x hx
        rcases Finset.mem_insert.mp hf with rfl | hfF
        · exact hsorted.1 x hx
        · exact hF_gt f hfF x (List.mem_cons_of_mem a hx)

def edgeKeyGe (e₁ e₂ : Edge n) : Prop := edgeKey e₂ ≤ edgeKey e₁

instance instDecidableEdgeKeyGe : DecidableRel (@edgeKeyGe n) :=
  fun e₁ e₂ => inferInstanceAs (Decidable (edgeKey e₂ ≤ edgeKey e₁))

instance instIsTransEdgeKeyGe : IsTrans (Edge n) (@edgeKeyGe n) :=
  ⟨fun _ _ _ h1 h2 => le_trans h2 h1⟩

instance instAntisymmEdgeKeyGe : Std.Antisymm (@edgeKeyGe n) :=
  ⟨fun _ _ h1 h2 => edgeKey_injective (le_antisymm h2 h1)⟩

instance instTotalEdgeKeyGe : Std.Total (@edgeKeyGe n) :=
  ⟨fun e₁ e₂ => le_total (edgeKey e₂) (edgeKey e₁)⟩

/-- Maximum spanning forest of `E' ⊆ edges G` with respect to `edgeKey`. -/
noncomputable def maxForest (E' : Finset (Edge n)) : Finset (Edge n) :=
  greedyForest (E'.sort (@edgeKeyGe n)) ∅

lemma maxForest_sort_strict (E' : Finset (Edge n)) :
    (E'.sort (@edgeKeyGe n)).Pairwise fun e₁ e₂ => edgeKey e₂ < edgeKey e₁ := by
  have h1 := Finset.pairwise_sort E' (@edgeKeyGe n)
  have h2 := Finset.sort_nodup E' (@edgeKeyGe n)
  unfold List.Nodup at h2
  rw [List.pairwise_iff_getElem] at h1 h2 ⊢
  intro i j hi hj hij
  have hle : edgeKey ((E'.sort (@edgeKeyGe n))[j]) ≤ edgeKey ((E'.sort (@edgeKeyGe n))[i]) :=
    h1 i j hi hj hij
  have hne := h2 i j hi hj hij
  have hkne : edgeKey ((E'.sort (@edgeKeyGe n))[i]) ≠ edgeKey ((E'.sort (@edgeKeyGe n))[j]) :=
    fun heq => hne (edgeKey_injective heq)
  omega

lemma maxForest_subset (E' : Finset (Edge n)) : maxForest E' ⊆ E' := by
  have h := greedyForest_subset_union (E'.sort (@edgeKeyGe n)) ∅
  intro e he
  have h1 := h he
  simp only [Finset.union_empty, List.mem_toFinset, Finset.mem_sort] at h1
  exact h1

lemma maxForest_mem_forests {G : SimpleGraph (Fin n)} {E' : Finset (Edge n)}
    (hE' : E' ⊆ edges G) : maxForest E' ∈ forests G := by
  classical
  simp only [forests, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨(maxForest_subset E').trans hE', ?_⟩
  apply greedyForest_isAcyclic
  · intro v c hc
    cases c with
    | nil => exact hc.ne_nil rfl
    | @cons a b _ hab _ => rw [spanningGraph_adj_iff] at hab; simp at hab
  · intro e he
    rw [Finset.mem_sort] at he
    have := (Finset.mem_filter.mp (hE' he)).2.1
    exact ne_of_lt this

lemma subset_maxForest_union_active {G : SimpleGraph (Fin n)} {E' : Finset (Edge n)}
    (hE' : E' ⊆ edges G) :
    E' ⊆ maxForest E' ∪ activeEdges G (maxForest E') := by
  classical
  intro e he
  by_cases hmem : e ∈ maxForest E'
  · exact Finset.mem_union_left _ hmem
  · apply Finset.mem_union_right
    simp only [activeEdges, Finset.mem_filter, Finset.mem_sdiff]
    refine ⟨⟨hE' he, hmem⟩, ?_⟩
    exact greedyForest_active_spec _ ∅ (maxForest_sort_strict E') (by simp) e
      ((Finset.mem_sort _).mpr he) hmem

/-- Crapo uniqueness: every `E' ⊆ edges G` lies in a UNIQUE activity interval `[F, F ∪ activeEdges G F]`. -/
lemma eq_maxForest_of_interval {G : SimpleGraph (Fin n)} {E' F : Finset (Edge n)}
    (hE' : E' ⊆ edges G) (hF : F ∈ forests G)
    (hsub1 : F ⊆ E') (hsub2 : E' ⊆ F ∪ activeEdges G F) :
    F = maxForest E' := by
  classical
  let M := maxForest E'
  have hM : M ∈ forests G := maxForest_mem_forests hE'
  have hM_sub1 : M ⊆ E' := maxForest_subset E'
  have hM_sub2 : E' ⊆ M ∪ activeEdges G M := subset_maxForest_union_active hE'
  have hdirG : ∀ f ∈ edges G, f.1 < f.2 := fun f hf => (Finset.mem_filter.mp hf).2.1
  by_contra hne
  let D := symmDiff F M
  have hD : D.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    exact hne (symmDiff_eq_bot.mp hemp)
  obtain ⟨e, heD, he_max⟩ := Finset.exists_max_image D edgeKey hD
  have hagree : ∀ f : Edge n, edgeKey e < edgeKey f → (f ∈ F ↔ f ∈ M) := by
    intro f hgt
    by_contra hdiff
    have hfD : f ∈ D := by
      simp only [D, Finset.mem_symmDiff]
      tauto
    exact not_le.mpr hgt (he_max f hfD)
  have hfilt_eq : F.filter (fun f => edgeKey e < edgeKey f) =
      M.filter (fun f => edgeKey e < edgeKey f) := by
    ext f
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hf, hgt⟩; exact ⟨(hagree f hgt).mp hf, hgt⟩
    · rintro ⟨hf, hgt⟩; exact ⟨(hagree f hgt).mpr hf, hgt⟩
  have hF_acyc : (spanningGraph F).IsAcyclic := (Finset.mem_filter.mp hF).2
  have hM_acyc : (spanningGraph M).IsAcyclic := (Finset.mem_filter.mp hM).2
  have hF_subG : F ⊆ edges G := Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1
  have hM_subG : M ⊆ edges G := Finset.mem_powerset.mp (Finset.mem_filter.mp hM).1
  simp only [D, Finset.mem_symmDiff] at heD
  rcases heD with ⟨heF, heNotM⟩ | ⟨heM, heNotF⟩
  · have heE' : e ∈ E' := hsub1 heF
    have heActM : e ∈ activeEdges G M := by
      rcases Finset.mem_union.mp (hM_sub2 heE') with h | h
      · exact absurd h heNotM
      · exact h
    have hreach_M : (spanningGraph (M.filter fun f => edgeKey e < edgeKey f)).Reachable e.1 e.2 :=
      (Finset.mem_filter.mp heActM).2
    rw [← hfilt_eq] at hreach_M
    have hsub_er : spanningGraph (F.filter fun f => edgeKey e < edgeKey f) ≤
        spanningGraph (F.erase e) := by
      intro u v huv
      rw [spanningGraph_adj_iff] at huv ⊢
      refine ⟨huv.1, huv.2.imp ?_ ?_⟩ <;>
        (intro hf; rw [Finset.mem_filter] at hf
         exact Finset.mem_erase.mpr ⟨fun heq => by subst heq; omega, hf.1⟩)
    exact not_reachable_erase_of_isAcyclic hF_acyc heF (fun f hf => hdirG f (hF_subG hf))
      (hreach_M.mono hsub_er)
  · have heE' : e ∈ E' := hM_sub1 heM
    have heActF : e ∈ activeEdges G F := by
      rcases Finset.mem_union.mp (hsub2 heE') with h | h
      · exact absurd h heNotF
      · exact h
    have hreach_F : (spanningGraph (F.filter fun f => edgeKey e < edgeKey f)).Reachable e.1 e.2 :=
      (Finset.mem_filter.mp heActF).2
    rw [hfilt_eq] at hreach_F
    have hsub_er : spanningGraph (M.filter fun f => edgeKey e < edgeKey f) ≤
        spanningGraph (M.erase e) := by
      intro u v huv
      rw [spanningGraph_adj_iff] at huv ⊢
      refine ⟨huv.1, huv.2.imp ?_ ?_⟩ <;>
        (intro hf; rw [Finset.mem_filter] at hf
         exact Finset.mem_erase.mpr ⟨fun heq => by subst heq; omega, hf.1⟩)
    exact not_reachable_erase_of_isAcyclic hM_acyc heM (fun f hf => hdirG f (hM_subG hf))
      (hreach_F.mono hsub_er)

lemma activeEdge_reachable {G : SimpleGraph (Fin n)} {F : Finset (Edge n)} {e : Edge n}
    (he : e ∈ activeEdges G F) : (spanningGraph F).Reachable e.1 e.2 := by
  classical
  have h1 := (Finset.mem_filter.mp he).2
  have hsub : spanningGraph (F.filter fun f => edgeKey e < edgeKey f) ≤ spanningGraph F := by
    intro u v huv
    rw [spanningGraph_adj_iff] at huv ⊢
    exact ⟨huv.1, huv.2.imp (fun h => (Finset.mem_filter.mp h).1) (fun h => (Finset.mem_filter.mp h).1)⟩
  exact h1.mono hsub

lemma components_union_subset_active {G : SimpleGraph (Fin n)} {F S : Finset (Edge n)}
    (hS : S ⊆ activeEdges G F) : components (F ∪ S) = components F := by
  classical
  have hreach_eq : ∀ u v : Fin n,
      (spanningGraph (F ∪ S)).Reachable u v ↔ (spanningGraph F).Reachable u v := by
    intro u v
    constructor
    · rintro ⟨p⟩
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b c hab _ ih =>
        rw [spanningGraph_adj_iff] at hab
        have h_ab : (spanningGraph F).Reachable a b := by
          rcases hab.2 with h1 | h2
          · rcases Finset.mem_union.mp h1 with hF | hSm
            · exact reachable_of_mem hF
            · exact activeEdge_reachable (hS hSm)
          · rcases Finset.mem_union.mp h2 with hF | hSm
            · exact (reachable_of_mem hF).symm
            · exact (activeEdge_reachable (hS hSm)).symm
        exact h_ab.trans ih
    · intro h
      have hsub : spanningGraph F ≤ spanningGraph (F ∪ S) := by
        intro a b hab
        rw [spanningGraph_adj_iff] at hab ⊢
        exact ⟨hab.1, hab.2.imp (Finset.mem_union_left S) (Finset.mem_union_left S)⟩
      exact h.mono hsub
  simp only [components, hreach_eq]

/-- 3-color parameters in `ZMod 5`: `β = (2, 3, 4)`, `α = (2, 4, 3)` satisfy `α_c * (β_c - 1) = β_c`. -/
def β5 : Fin 3 → ZMod 5
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 3
  | ⟨2, _⟩ => 4

def α5 : Fin 3 → ZMod 5
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 4
  | ⟨2, _⟩ => 3

lemma α5_mul_β5_sub_one (c : Fin 3) : α5 c * (β5 c - 1) = β5 c := by
  fin_cases c <;> decide

noncomputable def loopyEval5 : GraphPolynomial →+* ZMod 5 :=
  MvPolynomial.eval₂Hom (Int.castRingHom (ZMod 5)) fun
    | none => 1
    | some j => ∑ c : Fin 3, α5 c * β5 c ^ j

noncomputable def coloringSum5 (G : SimpleGraph (Fin n)) : ZMod 5 :=
  ∑ κ : Fin n → Fin 3,
    (∏ v : Fin n, α5 (κ v)) *
      ∏ e ∈ edges G, (if κ e.1 = κ e.2 then β5 (κ e.1) else 1)

/-- Main 3-color loopy evaluation theorem in `ZMod 5`. -/
theorem loopyEval5_loopy (G : SimpleGraph (Fin n)) :
    loopyEval5 (loopy G) = coloringSum5 G := by
  classical
  have hstep1 : coloringSum5 G =
      ∑ E' ∈ (edges G).powerset,
        ∏ D ∈ components E', ∑ c : Fin 3,
          α5 c ^ D.card * (β5 c - 1) ^ (internalEdges E' D).card := by
    unfold coloringSum5
    have hexp : ∀ κ : Fin n → Fin 3,
        ∏ e ∈ edges G, (if κ e.1 = κ e.2 then β5 (κ e.1) else 1) =
        ∑ E' ∈ (edges G).powerset,
          if (∀ e ∈ E', κ e.1 = κ e.2) then ∏ e ∈ E', (β5 (κ e.1) - 1) else 0 := by
      intro κ
      have h1 : ∀ e ∈ edges G, (if κ e.1 = κ e.2 then β5 (κ e.1) else 1) =
          (if κ e.1 = κ e.2 then β5 (κ e.1) - 1 else 0) + 1 := by
        intro e _; split_ifs <;> ring
      rw [Finset.prod_congr rfl h1, Finset.prod_add]
      refine Finset.sum_congr rfl fun E' _ => ?_
      simp only [Finset.prod_const_one, mul_one]
      by_cases hE' : ∀ e ∈ E', κ e.1 = κ e.2
      · rw [if_pos hE']
        refine Finset.prod_congr rfl fun e he => if_pos (hE' e he)
      · rw [if_neg hE']
        push Not at hE'
        rcases hE' with ⟨e, he, hne⟩
        exact Finset.prod_eq_zero he (if_neg hne)
    simp_rw [hexp, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun E' _ => ?_
    have hf : ∑ κ : Fin n → Fin 3,
        (∏ v : Fin n, α5 (κ v)) *
          (if ∀ e ∈ E', κ e.1 = κ e.2 then ∏ e ∈ E', (β5 (κ e.1) - 1) else 0) =
        ∑ κ ∈ Finset.univ.filter (fun κ : Fin n → Fin 3 => ∀ e ∈ E', κ e.1 = κ e.2),
          (∏ v : Fin n, α5 (κ v)) * ∏ e ∈ E', (β5 (κ e.1) - 1) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun κ _ => ?_
      split_ifs <;> ring
    rw [hf]
    exact sum_const_colorings_prod E' α5 (fun c => β5 c - 1)
  rw [hstep1]
  have hfib : (∑ E' ∈ (edges G).powerset,
      ∏ D ∈ components E', ∑ c : Fin 3,
        α5 c ^ D.card * (β5 c - 1) ^ (internalEdges E' D).card) =
      ∑ F ∈ forests G, ∑ S ∈ (activeEdges G F).powerset,
        ∏ B ∈ components F, ∑ c : Fin 3,
          α5 c ^ B.card * (β5 c - 1) ^ ((internalEdges F B).card + (internalEdges S B).card) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := maxForest) (t := forests G)
      (fun E' hE' => maxForest_mem_forests (Finset.mem_powerset.mp hE'))]
    refine Finset.sum_congr rfl fun F hF => ?_
    have hF_sub : F ⊆ edges G := Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1
    have hA_sub : activeEdges G F ⊆ edges G \ F := Finset.filter_subset _ _
    symm
    refine Finset.sum_bij (fun S _ => F ∪ S) ?_ ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_powerset] at hS
      rw [Finset.mem_filter, Finset.mem_powerset]
      have hFS_sub : F ∪ S ⊆ edges G :=
        Finset.union_subset hF_sub (hS.trans (hA_sub.trans Finset.sdiff_subset))
      refine ⟨hFS_sub, (eq_maxForest_of_interval hFS_sub hF Finset.subset_union_left
        (Finset.union_subset_union_right hS)).symm⟩
    · intro S₁ hS₁ S₂ hS₂ hEq
      rw [Finset.mem_powerset] at hS₁ hS₂
      have hd1 : Disjoint F S₁ :=
        Disjoint.mono_right (hS₁.trans hA_sub) disjoint_sdiff_self_right
      have hd2 : Disjoint F S₂ :=
        Disjoint.mono_right (hS₂.trans hA_sub) disjoint_sdiff_self_right
      ext e
      constructor
      · intro he
        have : e ∈ F ∪ S₂ := hEq ▸ Finset.mem_union_right F he
        rcases Finset.mem_union.mp this with h1 | h2
        · exact absurd he (Finset.disjoint_left.mp hd1 h1)
        · exact h2
      · intro he
        have : e ∈ F ∪ S₁ := hEq.symm ▸ Finset.mem_union_right F he
        rcases Finset.mem_union.mp this with h1 | h2
        · exact absurd he (Finset.disjoint_left.mp hd2 h1)
        · exact h2
    · intro E' hE'
      rw [Finset.mem_filter, Finset.mem_powerset] at hE'
      rcases hE' with ⟨hE'_sub, hmax⟩
      refine ⟨E' \ F, ?_, ?_⟩
      · rw [Finset.mem_powerset]
        intro e he
        rw [Finset.mem_sdiff] at he
        have := subset_maxForest_union_active hE'_sub he.1
        rw [hmax] at this
        rcases Finset.mem_union.mp this with h1 | h2
        · exact absurd h1 he.2
        · exact h2
      · exact Finset.union_sdiff_of_subset (hmax ▸ maxForest_subset E')
    · intro S hS
      rw [Finset.mem_powerset] at hS
      rw [components_union_subset_active hS]
      refine Finset.prod_congr rfl fun B _ => Finset.sum_congr rfl fun c _ => ?_
      congr 2
      have hdisjFS : Disjoint F S :=
        Disjoint.mono_right (hS.trans hA_sub) disjoint_sdiff_self_right
      have hun : internalEdges (F ∪ S) B = internalEdges F B ∪ internalEdges S B := by
        ext e; simp [internalEdges]; tauto
      have hd : Disjoint (internalEdges F B) (internalEdges S B) :=
        Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisjFS
      rw [hun, Finset.card_union_of_disjoint hd]
  rw [hfib]
  simp only [loopy, map_sum, map_mul, map_pow, map_prod, loopyEval5,
    MvPolynomial.eval₂Hom_X', one_pow, one_mul]
  refine Finset.sum_congr rfl fun F hF => ?_
  have hF_sub : F ⊆ edges G := Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1
  have hF_acyc : (spanningGraph F).IsAcyclic := (Finset.mem_filter.mp hF).2
  have hF_dir : ∀ f ∈ F, f.1 < f.2 := fun f hf => (Finset.mem_filter.mp (hF_sub hf)).2.1
  let A := activeEdges G F
  have hA_reach : ∀ e ∈ A, (spanningGraph F).Reachable e.1 e.2 := fun e he => activeEdge_reachable he
  have hfactor :
      (∑ S ∈ A.powerset, ∏ B ∈ components F, ∑ c : Fin 3,
        α5 c ^ B.card * (β5 c - 1) ^ ((internalEdges F B).card + (internalEdges S B).card)) =
      ∏ B ∈ components F, ∑ SB ∈ (internalEdges A B).powerset, ∑ c : Fin 3,
        α5 c ^ B.card * (β5 c - 1) ^ ((internalEdges F B).card + SB.card) := by
    rw [Finset.prod_sum]
    symm
    refine Finset.sum_bij
      (fun (φ : ∀ B ∈ components F, Finset (Edge n)) _ =>
        (components F).attach.biUnion fun ⟨B, hB⟩ => φ B hB)
      ?_ ?_ ?_ ?_
    · intro φ hφ
      rw [Finset.mem_pi] at hφ
      rw [Finset.mem_powerset]
      intro e he
      rw [Finset.mem_biUnion] at he
      rcases he with ⟨⟨B, hB⟩, _, heB⟩
      have hsub := Finset.mem_powerset.mp (hφ B hB) heB
      exact (Finset.mem_filter.mp hsub).1
    · intro φ₁ hφ₁ φ₂ hφ₂ hEq
      rw [Finset.mem_pi] at hφ₁ hφ₂
      funext B hB
      ext e
      have hmem_iff : ∀ (φ : ∀ B ∈ components F, Finset (Edge n)),
          (∀ B' (hB' : B' ∈ components F), φ B' hB' ∈ (internalEdges A B').powerset) →
          (e ∈ ((components F).attach.biUnion fun ⟨B', hB'⟩ => φ B' hB') ∧ e ∈ internalEdges A B ↔
          e ∈ φ B hB) := by
        intro φ hφ
        constructor
        · rintro ⟨hbi, heB⟩
          rw [Finset.mem_biUnion] at hbi
          rcases hbi with ⟨⟨B', hB'⟩, _, heB'⟩
          have he_in' : e ∈ internalEdges A B' := Finset.mem_powerset.mp (hφ B' hB') heB'
          have hBB' : B' = B := by
            by_contra hne
            exact Finset.disjoint_left.mp (internalEdges_disjoint A hB' hB hne) he_in' heB
          subst hBB'
          exact heB'
        · intro heφ
          refine ⟨Finset.mem_biUnion.mpr ⟨⟨B, hB⟩, Finset.mem_attach _ _, heφ⟩,
                  Finset.mem_powerset.mp (hφ B hB) heφ⟩
      rw [← hmem_iff φ₁ hφ₁, ← hmem_iff φ₂ hφ₂, hEq]
    · intro S hS
      rw [Finset.mem_powerset] at hS
      refine ⟨fun B _ => internalEdges S B, ?_, ?_⟩
      · rw [Finset.mem_pi]
        intro B _
        rw [Finset.mem_powerset]
        intro e he
        simp only [internalEdges, Finset.mem_filter] at he ⊢
        exact ⟨hS he.1, he.2⟩
      · ext e
        simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨B, _, heB⟩; exact (Finset.mem_filter.mp heB).1
        · intro heS
          refine ⟨compOf F e.1, compOf_mem_components F e.1, ?_⟩
          simp only [internalEdges, Finset.mem_filter]
          exact ⟨heS, self_mem_compOf F e.1, (mem_compOf_iff F e.1 e.2).mpr (hA_reach e (hS heS))⟩
    · intro φ hφ
      rw [Finset.mem_pi] at hφ
      rw [← Finset.prod_attach (components F)]
      refine Finset.prod_congr rfl fun ⟨B, hB⟩ _ => Finset.sum_congr rfl fun c _ => ?_
      have hie_eq : internalEdges ((components F).attach.biUnion fun ⟨B', hB'⟩ => φ B' hB') B = φ B hB := by
        ext e
        simp only [internalEdges, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_attach,
          true_and, Subtype.exists]
        constructor
        · rintro ⟨⟨B', hB', heφ'⟩, he1, _⟩
          have he_in' : e ∈ internalEdges A B' := Finset.mem_powerset.mp (hφ B' hB') heφ'
          have hBB' : B' = B := by
            by_contra hne
            have hd := components_pairwiseDisjoint F hB' hB hne
            exact Finset.disjoint_left.mp hd (Finset.mem_filter.mp he_in').2.1 he1
          subst hBB'
          exact heφ'
        · intro heφ
          have he_in : e ∈ internalEdges A B := Finset.mem_powerset.mp (hφ B hB) heφ
          exact ⟨⟨B, hB, heφ⟩, (Finset.mem_filter.mp he_in).2⟩
      rw [hie_eq]
  rw [hfactor]
  symm
  refine Finset.prod_congr rfl fun B hB => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  have htree : B.card = (internalEdges F B).card + 1 :=
    (card_internalEdges_forest hF_acyc hF_dir B hB).symm
  have hbin : ∑ SB ∈ (internalEdges A B).powerset, (β5 c - 1) ^ SB.card =
      β5 c ^ (internalEdges A B).card := by
    have h1 : β5 c ^ (internalEdges A B).card =
        ∏ _e ∈ internalEdges A B, ((β5 c - 1) + 1) := by
      rw [sub_add_cancel, Finset.prod_const]
    rw [h1, Finset.prod_add]
    refine Finset.sum_congr rfl fun SB _ => ?_
    simp [Finset.prod_const]
  calc ∑ SB ∈ (internalEdges A B).powerset,
        α5 c ^ B.card * (β5 c - 1) ^ ((internalEdges F B).card + SB.card)
      = α5 c ^ B.card * (β5 c - 1) ^ (internalEdges F B).card *
          ∑ SB ∈ (internalEdges A B).powerset, (β5 c - 1) ^ SB.card := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun SB _ => ?_
          rw [pow_add]; ring
    _ = α5 c * (α5 c * (β5 c - 1)) ^ (internalEdges F B).card *
          β5 c ^ (internalEdges A B).card := by
          rw [hbin, htree, pow_succ, mul_pow]
          ring
    _ = α5 c * β5 c ^ ((internalEdges F B).card + (internalEdges A B).card) := by
          rw [α5_mul_β5_sub_one c, pow_add]
          ring

end LoopyEvaluation

/-! ## Section 6: Factored `ZMod 5` computation and final disproof -/

section ConcreteEval5

def sum3 (f : Fin 3 → ZMod 5) : ZMod 5 := f 0 + f 1 + f 2

lemma sum3_eq (f : Fin 3 → ZMod 5) : ∑ x : Fin 3, f x = sum3 f := by
  simp [Fin.sum_univ_three, sum3]

def eFac5 (x y : Fin 3) : ZMod 5 := if x = y then β5 x else 1

def armSum5 (a b : Fin 3) : ZMod 5 :=
  sum3 fun x => sum3 fun y =>
    α5 x * α5 y * eFac5 a x * eFac5 b x * eFac5 a y * eFac5 x y

def earSum5 (x y : Fin 3) : ZMod 5 :=
  sum3 fun z => α5 z * eFac5 x z * eFac5 y z

def gadgetSum5 (a b : Fin 3) : ZMod 5 :=
  sum3 fun x => sum3 fun y =>
    α5 x * α5 y * eFac5 a x * eFac5 b x * eFac5 a y * eFac5 b y *
      eFac5 x y * earSum5 a x * earSum5 a y

def factored5G : ZMod 5 :=
  sum3 fun a => sum3 fun b => sum3 fun c =>
    α5 a * α5 b * α5 c * armSum5 a b * armSum5 b c * armSum5 c a * gadgetSum5 a b

def factored5H : ZMod 5 :=
  sum3 fun a => sum3 fun b => sum3 fun c =>
    α5 a * α5 b * α5 c * armSum5 a b * armSum5 b c * armSum5 c a * gadgetSum5 b a

lemma eFac5_comm (x y : Fin 3) : eFac5 x y = eFac5 y x := by
  unfold eFac5
  by_cases h : x = y
  · subst h; rfl
  · simp [h, Ne.symm h]

lemma prod_edges_G13_5 (κ : Fin 13 → Fin 3) :
    ∏ e ∈ edges G13, (if κ e.1 = κ e.2 then β5 (κ e.1) else 1) =
      (eFac5 (κ 0) (κ 3) * eFac5 (κ 1) (κ 3) * eFac5 (κ 0) (κ 6) * eFac5 (κ 3) (κ 6)) *
      (eFac5 (κ 1) (κ 4) * eFac5 (κ 2) (κ 4) * eFac5 (κ 1) (κ 7) * eFac5 (κ 4) (κ 7)) *
      (eFac5 (κ 2) (κ 5) * eFac5 (κ 0) (κ 5) * eFac5 (κ 2) (κ 8) * eFac5 (κ 5) (κ 8)) *
      (eFac5 (κ 0) (κ 9) * eFac5 (κ 1) (κ 9) * eFac5 (κ 0) (κ 10) * eFac5 (κ 1) (κ 10) *
        eFac5 (κ 9) (κ 10) *
        (eFac5 (κ 0) (κ 11) * eFac5 (κ 9) (κ 11)) *
        (eFac5 (κ 0) (κ 12) * eFac5 (κ 10) (κ 12))) := by
  have hconv : ∀ e : Edge 13, (if κ e.1 = κ e.2 then β5 (κ e.1) else 1) = eFac5 (κ e.1) (κ e.2) :=
    fun _ => rfl
  simp_rw [hconv]
  rw [edges_G13_eq, List.prod_toFinset _ edgesG13List_nodup]
  simp only [edgesG13List, rotorEdges, gadgetGEdges, List.cons_append,
    List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [eFac5_comm (κ 0) (κ 5)]
  ring

lemma prod_edges_H13_5 (κ : Fin 13 → Fin 3) :
    ∏ e ∈ edges H13, (if κ e.1 = κ e.2 then β5 (κ e.1) else 1) =
      (eFac5 (κ 0) (κ 3) * eFac5 (κ 1) (κ 3) * eFac5 (κ 0) (κ 6) * eFac5 (κ 3) (κ 6)) *
      (eFac5 (κ 1) (κ 4) * eFac5 (κ 2) (κ 4) * eFac5 (κ 1) (κ 7) * eFac5 (κ 4) (κ 7)) *
      (eFac5 (κ 2) (κ 5) * eFac5 (κ 0) (κ 5) * eFac5 (κ 2) (κ 8) * eFac5 (κ 5) (κ 8)) *
      (eFac5 (κ 1) (κ 9) * eFac5 (κ 0) (κ 9) * eFac5 (κ 1) (κ 10) * eFac5 (κ 0) (κ 10) *
        eFac5 (κ 9) (κ 10) *
        (eFac5 (κ 1) (κ 11) * eFac5 (κ 9) (κ 11)) *
        (eFac5 (κ 1) (κ 12) * eFac5 (κ 10) (κ 12))) := by
  have hconv : ∀ e : Edge 13, (if κ e.1 = κ e.2 then β5 (κ e.1) else 1) = eFac5 (κ e.1) (κ e.2) :=
    fun _ => rfl
  simp_rw [hconv]
  rw [edges_H13_eq, List.prod_toFinset _ edgesH13List_nodup]
  simp only [edgesH13List, rotorEdges, gadgetHEdges, List.cons_append,
    List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [eFac5_comm (κ 0) (κ 5)]
  ring

lemma coloringSum5_G13_eq : coloringSum5 G13 = factored5G := by
  unfold coloringSum5 factored5G
  simp only [← sum3_eq, armSum5, gadgetSum5, earSum5]
  rw [sum_fin13Equiv]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  have hterm : ∀ c3 c6 c4 c7 c5 c8 c9 c10 c11 c12 : Fin 3,
      (∏ v : Fin 13, α5 ((fin13Equiv (Fin 3)).symm
          ((a, b, c), ((c3, c6), (c4, c7), (c5, c8)), ((c9, c10), (c11, c12))) v)) *
        ∏ e ∈ edges G13,
          (if (fin13Equiv (Fin 3)).symm ((a, b, c), ((c3, c6), (c4, c7), (c5, c8)), ((c9, c10), (c11, c12))) e.1 =
              (fin13Equiv (Fin 3)).symm ((a, b, c), ((c3, c6), (c4, c7), (c5, c8)), ((c9, c10), (c11, c12))) e.2
           then β5 ((fin13Equiv (Fin 3)).symm ((a, b, c), ((c3, c6), (c4, c7), (c5, c8)), ((c9, c10), (c11, c12))) e.1)
           else 1) =
      (α5 a * α5 b * α5 c) *
      (α5 c3 * α5 c6 * eFac5 a c3 * eFac5 b c3 * eFac5 a c6 * eFac5 c3 c6) *
      (α5 c4 * α5 c7 * eFac5 b c4 * eFac5 c c4 * eFac5 b c7 * eFac5 c4 c7) *
      (α5 c5 * α5 c8 * eFac5 c c5 * eFac5 a c5 * eFac5 c c8 * eFac5 c5 c8) *
      (α5 c9 * α5 c10 * eFac5 a c9 * eFac5 b c9 * eFac5 a c10 * eFac5 b c10 * eFac5 c9 c10) *
      (α5 c11 * eFac5 a c11 * eFac5 c9 c11) *
      (α5 c12 * eFac5 a c12 * eFac5 c10 c12) := by
    intro c3 c6 c4 c7 c5 c8 c9 c10 c11 c12
    rw [prod_fin13, prod_edges_G13_5]
    simp only [fin13Equiv, Equiv.coe_fn_symm_mk]
    ring
  calc _ = ∑ c3 : Fin 3, ∑ c6 : Fin 3, ∑ c4 : Fin 3, ∑ c7 : Fin 3, ∑ c5 : Fin 3, ∑ c8 : Fin 3,
            ∑ c9 : Fin 3, ∑ c10 : Fin 3, ∑ c11 : Fin 3, ∑ c12 : Fin 3,
            (α5 a * α5 b * α5 c) *
            (α5 c3 * α5 c6 * eFac5 a c3 * eFac5 b c3 * eFac5 a c6 * eFac5 c3 c6) *
            (α5 c4 * α5 c7 * eFac5 b c4 * eFac5 c c4 * eFac5 b c7 * eFac5 c4 c7) *
            (α5 c5 * α5 c8 * eFac5 c c5 * eFac5 a c5 * eFac5 c c8 * eFac5 c5 c8) *
            (α5 c9 * α5 c10 * eFac5 a c9 * eFac5 b c9 * eFac5 a c10 * eFac5 b c10 * eFac5 c9 c10) *
            (α5 c11 * eFac5 a c11 * eFac5 c9 c11) *
            (α5 c12 * eFac5 a c12 * eFac5 c10 c12) :=
          Finset.sum_congr rfl fun c3 _ => Finset.sum_congr rfl fun c6 _ =>
          Finset.sum_congr rfl fun c4 _ => Finset.sum_congr rfl fun c7 _ =>
          Finset.sum_congr rfl fun c5 _ => Finset.sum_congr rfl fun c8 _ =>
          Finset.sum_congr rfl fun c9 _ => Finset.sum_congr rfl fun c10 _ =>
          Finset.sum_congr rfl fun c11 _ => Finset.sum_congr rfl fun c12 _ =>
            hterm c3 c6 c4 c7 c5 c8 c9 c10 c11 c12
    _ = _ := nested_factor_helper (α5 a * α5 b * α5 c)
          (fun c3 c6 => α5 c3 * α5 c6 * eFac5 a c3 * eFac5 b c3 * eFac5 a c6 * eFac5 c3 c6)
          (fun c4 c7 => α5 c4 * α5 c7 * eFac5 b c4 * eFac5 c c4 * eFac5 b c7 * eFac5 c4 c7)
          (fun c5 c8 => α5 c5 * α5 c8 * eFac5 c c5 * eFac5 a c5 * eFac5 c c8 * eFac5 c5 c8)
          (fun c9 c10 => α5 c9 * α5 c10 * eFac5 a c9 * eFac5 b c9 * eFac5 a c10 * eFac5 b c10 * eFac5 c9 c10)
          (fun c9 c11 => α5 c11 * eFac5 a c11 * eFac5 c9 c11)
          (fun c10 c12 => α5 c12 * eFac5 a c12 * eFac5 c10 c12)

lemma coloringSum5_H13_eq : coloringSum5 H13 = factored5H := by
  unfold coloringSum5 factored5H
  simp only [← sum3_eq, armSum5, gadgetSum5, earSum5]
  rw [sum_fin13Equiv]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  have hterm : ∀ c3 c6 c4 c7 c5 c8 c9 c10 c11 c12 : Fin 3,
      (∏ v : Fin 13, α5 ((fin13Equiv (Fin 3)).symm
          ((a, b, c), ((c3, c6), (c4, c7), (c5, c8)), ((c9, c10), (c11, c12))) v)) *
        ∏ e ∈ edges H13,
          (if (fin13Equiv (Fin 3)).symm ((a, b, c), ((c3, c6), (c4, c7), (c5, c8)), ((c9, c10), (c11, c12))) e.1 =
              (fin13Equiv (Fin 3)).symm ((a, b, c), ((c3, c6), (c4, c7), (c5, c8)), ((c9, c10), (c11, c12))) e.2
           then β5 ((fin13Equiv (Fin 3)).symm ((a, b, c), ((c3, c6), (c4, c7), (c5, c8)), ((c9, c10), (c11, c12))) e.1)
           else 1) =
      (α5 a * α5 b * α5 c) *
      (α5 c3 * α5 c6 * eFac5 a c3 * eFac5 b c3 * eFac5 a c6 * eFac5 c3 c6) *
      (α5 c4 * α5 c7 * eFac5 b c4 * eFac5 c c4 * eFac5 b c7 * eFac5 c4 c7) *
      (α5 c5 * α5 c8 * eFac5 c c5 * eFac5 a c5 * eFac5 c c8 * eFac5 c5 c8) *
      (α5 c9 * α5 c10 * eFac5 b c9 * eFac5 a c9 * eFac5 b c10 * eFac5 a c10 * eFac5 c9 c10) *
      (α5 c11 * eFac5 b c11 * eFac5 c9 c11) *
      (α5 c12 * eFac5 b c12 * eFac5 c10 c12) := by
    intro c3 c6 c4 c7 c5 c8 c9 c10 c11 c12
    rw [prod_fin13, prod_edges_H13_5]
    simp only [fin13Equiv, Equiv.coe_fn_symm_mk]
    ring
  calc _ = ∑ c3 : Fin 3, ∑ c6 : Fin 3, ∑ c4 : Fin 3, ∑ c7 : Fin 3, ∑ c5 : Fin 3, ∑ c8 : Fin 3,
            ∑ c9 : Fin 3, ∑ c10 : Fin 3, ∑ c11 : Fin 3, ∑ c12 : Fin 3,
            (α5 a * α5 b * α5 c) *
            (α5 c3 * α5 c6 * eFac5 a c3 * eFac5 b c3 * eFac5 a c6 * eFac5 c3 c6) *
            (α5 c4 * α5 c7 * eFac5 b c4 * eFac5 c c4 * eFac5 b c7 * eFac5 c4 c7) *
            (α5 c5 * α5 c8 * eFac5 c c5 * eFac5 a c5 * eFac5 c c8 * eFac5 c5 c8) *
            (α5 c9 * α5 c10 * eFac5 b c9 * eFac5 a c9 * eFac5 b c10 * eFac5 a c10 * eFac5 c9 c10) *
            (α5 c11 * eFac5 b c11 * eFac5 c9 c11) *
            (α5 c12 * eFac5 b c12 * eFac5 c10 c12) :=
          Finset.sum_congr rfl fun c3 _ => Finset.sum_congr rfl fun c6 _ =>
          Finset.sum_congr rfl fun c4 _ => Finset.sum_congr rfl fun c7 _ =>
          Finset.sum_congr rfl fun c5 _ => Finset.sum_congr rfl fun c8 _ =>
          Finset.sum_congr rfl fun c9 _ => Finset.sum_congr rfl fun c10 _ =>
          Finset.sum_congr rfl fun c11 _ => Finset.sum_congr rfl fun c12 _ =>
            hterm c3 c6 c4 c7 c5 c8 c9 c10 c11 c12
    _ = _ := nested_factor_helper (α5 a * α5 b * α5 c)
          (fun c3 c6 => α5 c3 * α5 c6 * eFac5 a c3 * eFac5 b c3 * eFac5 a c6 * eFac5 c3 c6)
          (fun c4 c7 => α5 c4 * α5 c7 * eFac5 b c4 * eFac5 c c4 * eFac5 b c7 * eFac5 c4 c7)
          (fun c5 c8 => α5 c5 * α5 c8 * eFac5 c c5 * eFac5 a c5 * eFac5 c c8 * eFac5 c5 c8)
          (fun c9 c10 => α5 c9 * α5 c10 * eFac5 b c9 * eFac5 a c9 * eFac5 b c10 * eFac5 a c10 * eFac5 c9 c10)
          (fun c9 c11 => α5 c11 * eFac5 b c11 * eFac5 c9 c11)
          (fun c10 c12 => α5 c12 * eFac5 b c12 * eFac5 c10 c12)

lemma factored5G_ne_H : factored5G ≠ factored5H := by decide

lemma loopy_G13_ne_H13 : loopy G13 ≠ loopy H13 := by
  intro h
  have hev := congrArg loopyEval5 h
  rw [loopyEval5_loopy G13, loopyEval5_loopy H13, coloringSum5_G13_eq, coloringSum5_H13_eq] at hev
  exact factored5G_ne_H hev

end ConcreteEval5

end OMA.P_arxiv_2609_07728

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2609_07728.main) := by
  intro h
  have ⟨h1, h2, h3⟩ := h 13 13 OMA.P_arxiv_2609_07728.G13 OMA.P_arxiv_2609_07728.H13
  exact OMA.P_arxiv_2609_07728.loopy_G13_ne_H13
    (h1.mpr (h2.mpr (h3.mpr OMA.P_arxiv_2609_07728.tutteSymmetric_G13_eq_H13)))
