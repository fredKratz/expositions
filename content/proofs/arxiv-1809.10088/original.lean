import OMAStatements.S_arxiv_1809_10088

-- Problem: Non-monochromatic Triangles in a 2-Edge-Coloured Graph
-- Upstream: formal-conjectures statements/arxiv-1809.10088.lean:0 (declaration OMA.S_arxiv_1809_10088.main)
-- Credit: @LewisCrabtree

/-!
# Proof of Conjectures 1.4 and 1.5 of DeVos, McDonald, and Montejano (arXiv:1809.10088)

Let `G = (V, E)` be a finite simple `k`-edge-coloured graph on `n = |V|` vertices with no
non-monochromatic triangle. We prove the stronger inequality
`2 * ∑_a (2 * Δ - s_a) * |E_a| ≤ Δ * n^2`, where `v ∈ V` maximizes `d(v) = Δ` and `s_a = d_a(v)`
is the colour-`a` degree of `v`. Since `|E_a| ≤ M := max_i |E_i|` and `∑_a s_a = Δ`, this gives
`4 * |E| ≤ n^2 + 2 * M` (Conjecture 1.4), which in turn implies Conjecture 1.5.
-/

namespace OMAProof.NonMonoTriangles

open Finset SimpleGraph OMA.S_arxiv_1809_10088

/-- Pointwise integer algebraic bound at a single colour class `a` and vertex `w ∈ R`. -/
private lemma alg_bound (D r s i j : ℤ)
    (hD : 0 < D) (hr : 0 < r) (hs0 : 0 ≤ s) (hsD : s ≤ D)
    (hi0 : 0 ≤ i) (hj0 : 0 ≤ j) (hij : i + j ≤ s) :
    (2 * D - s) * (s ^ 2 - j ^ 2 - 2 * i * j) +
      2 * r * D * s + 2 * r * (D - s) * i + 2 * r * D * j ≤ (r + D) ^ 2 * s := by
  set H := (2 * D - s) * (s ^ 2 - j ^ 2 - 2 * i * j) +
      2 * r * D * s + 2 * r * (D - s) * i + 2 * r * D * j
  set H0 := (2 * D - s) * (s ^ 2 - j ^ 2) + 2 * r * D * s + 2 * r * D * j
  set H1 := (2 * D - s) * (s - j) ^ 2 + 2 * r * (2 * D - s) * s + 2 * r * s * j
  have h2Ds : 0 < 2 * D - s := by linarith
  have hH0 : H0 ≤ (r + D) ^ 2 * s := by
    by_cases hcase : s * (2 * D - s) ≤ r * D
    · have hid : (r + D) ^ 2 * s - H0 =
          s * (r - D) ^ 2 + 2 * (s - j) * (r * D - s * (2 * D - s)) +
            (2 * D - s) * (s - j) ^ 2 := by
        simp only [H0]; ring
      nlinarith [sq_nonneg (r - D), sq_nonneg (s - j)]
    · push Not at hcase
      have h1 : s * (2 * D - s) ≤ D ^ 2 := by nlinarith [sq_nonneg (D - s)]
      have h2 : 0 ≤ s * (2 * D - s) := by nlinarith
      have hrD_pos : 0 < r * D := mul_pos hr hD
      have h3 : (r * D) ^ 2 ≤ (s * (2 * D - s)) ^ 2 :=
        pow_le_pow_left₀ hrD_pos.le hcase.le 2
      have h4 : (s * (2 * D - s)) ^ 2 ≤ D ^ 2 * (s * (2 * D - s)) := by
        calc (s * (2 * D - s)) ^ 2
            = (s * (2 * D - s)) * (s * (2 * D - s)) := sq _
          _ ≤ D ^ 2 * (s * (2 * D - s)) := mul_le_mul_of_nonneg_right h1 h2
      have h5 : D ^ 2 * r ^ 2 ≤ D ^ 2 * (s * (2 * D - s)) := by
        have hmul : D ^ 2 * r ^ 2 = (r * D) ^ 2 := by ring
        rw [hmul]
        exact h3.trans h4
      have hr2 : r ^ 2 ≤ s * (2 * D - s) := le_of_mul_le_mul_left h5 (sq_pos_of_pos hD)
      have hid : (2 * D - s) * ((r + D) ^ 2 * s - H0) =
          ((2 * D - s) * j - r * D) ^ 2 + (s * (2 * D - s) - r ^ 2) * (D - s) ^ 2 := by
        simp only [H0]; ring
      have hprod : 0 ≤ (2 * D - s) * ((r + D) ^ 2 * s - H0) := by
        rw [hid]
        exact add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))
      have hdiff : 0 ≤ (r + D) ^ 2 * s - H0 := nonneg_of_mul_nonneg_right hprod h2Ds
      linarith
  have hH1 : H1 ≤ (r + D) ^ 2 * s := by
    have hid : (r + D) ^ 2 * s - H1 =
        (s - j) * (s + r - D) ^ 2 + j * (r - D) ^ 2 + (2 * D - s) * j * (s - j) := by
      simp only [H1]; ring
    have ht1 : 0 ≤ (s - j) * (s + r - D) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have ht2 : 0 ≤ j * (r - D) ^ 2 := mul_nonneg hj0 (sq_nonneg _)
    have ht3 : 0 ≤ (2 * D - s) * j * (s - j) := mul_nonneg (mul_nonneg h2Ds.le hj0) (by linarith)
    linarith
  by_cases hsj : s = j
  · have hi0' : i = 0 := by linarith
    have heq : H = H0 := by simp only [H, H0, hi0']; ring
    linarith
  · have hsj_pos : 0 < s - j := by omega
    have hid : (s - j) * ((r + D) ^ 2 * s - H) =
        (s - j - i) * ((r + D) ^ 2 * s - H0) + i * ((r + D) ^ 2 * s - H1) := by
      simp only [H, H0, H1]; ring
    have hprod : 0 ≤ (s - j) * ((r + D) ^ 2 * s - H) := by
      rw [hid]
      exact add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg hi0 (by linarith))
    have hdiff : 0 ≤ (r + D) ^ 2 * s - H := nonneg_of_mul_nonneg_right hprod hsj_pos
    linarith

/-- The monochromatic subgraph of edges of colour `a`. -/
private def colorGraph {V : Type} (G : SimpleGraph V) {k : ℕ}
    (c : Sym2 V → Fin k) (a : Fin k) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ c s(u, v) = a
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩

private lemma colorGraph_edgeFinset {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (c : Sym2 V → Fin k) (a : Fin k)
    [DecidableRel (colorGraph G c a).Adj] [DecidableEq V] :
    (colorGraph G c a).edgeFinset = G.edgeFinset.filter (fun e => c e = a) := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeFinset, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet, SimpleGraph.mem_edgeSet]
    rfl

private lemma twice_classSize {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (c : Sym2 V → Fin k) (a : Fin k) :
    2 * classSize G c a =
      ∑ u : V, ∑ x : V, if G.Adj u x ∧ c s(u, x) = a then 1 else 0 := by
  classical
  have h1 : (colorGraph G c a).edgeFinset = G.edgeFinset.filter (fun e => c e = a) :=
    colorGraph_edgeFinset G c a
  have h2 := (colorGraph G c a).sum_degrees_eq_twice_card_edges
  rw [h1] at h2
  change ∑ u : V, (colorGraph G c a).degree u = 2 * classSize G c a at h2
  rw [← h2]
  apply Finset.sum_congr rfl
  intro u _
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
  apply Finset.sum_congr
  · ext x
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
    simp [colorGraph]
  · intro _ _; rfl

private lemma sum_classSize {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (c : Sym2 V → Fin k) :
    ∑ a : Fin k, classSize G c a = G.edgeFinset.card := by
  unfold classSize
  rw [← Finset.card_biUnion]
  · congr 1
    ext e
    simp
  · intro a _ b _ hab
    exact Finset.disjoint_filter.mpr (fun _ _ h1 h2 => hab (h1.symm.trans h2))

/-- Part 1 (Conjecture 1.4): if `G` has no non-monochromatic triangle, then
`4 * |E| ≤ |V|^2 + 2 * max_i |E_i|`. -/
private theorem conj14_le (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (c : Sym2 V → Fin k) (hno : ¬ HasNonMonoTriangle G c) :
    4 * G.edgeFinset.card ≤ Fintype.card V ^ 2 + 2 * Finset.univ.sup (classSize G c) := by
  classical
  by_cases hE0 : G.edgeFinset.card = 0
  · omega
  have hEpos : 0 < G.edgeFinset.card := Nat.pos_of_ne_zero hE0
  obtain ⟨e0, he0⟩ := Finset.card_pos.mp hEpos
  have hex_adj : ∃ u0 w0 : V, G.Adj u0 w0 := by
    induction e0 using Sym2.ind with
    | _ u0 w0 =>
      exact ⟨u0, w0, (SimpleGraph.mem_edgeFinset.mp he0)⟩
  obtain ⟨u0, w0, huw0⟩ := hex_adj
  have huniv_ne : (Finset.univ : Finset V).Nonempty := ⟨u0, Finset.mem_univ u0⟩
  obtain ⟨v, _, hvmax⟩ := Finset.exists_max_image Finset.univ (fun u : V => G.degree u) huniv_ne
  set D : ℕ := G.degree v with hD_def
  have hDpos : 0 < D := by
    have hdeg_pos : 0 < G.degree u0 := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨w0, (G.mem_neighborFinset u0 w0).mpr huw0⟩
    exact lt_of_lt_of_le hdeg_pos (hvmax u0 (Finset.mem_univ u0))
  set N : Finset V := G.neighborFinset v with hN_def
  set R : Finset V := Finset.univ \ N with hR_def
  have hNcard : N.card = D := G.card_neighborFinset_eq_degree v
  have hNR_disj : Disjoint N R := disjoint_sdiff_self_right
  have hNR_union : N ∪ R = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ N)
  have hvR : v ∈ R := by
    simp [R, N, SimpleGraph.mem_neighborFinset]
  set r : ℕ := R.card with hr_def
  have hrpos : 0 < r := Finset.card_pos.mpr ⟨v, hvR⟩
  have hn_eq : Fintype.card V = r + D := by
    have h1 := Finset.card_union_of_disjoint hNR_disj
    rw [hNR_union, Finset.card_univ, hNcard, ← hr_def] at h1
    omega
  -- Colour partition of N
  let Na : Fin k → Finset V := fun a => N.filter (fun u => c s(v, u) = a)
  let sa : Fin k → ℕ := fun a => (Na a).card
  have hNa_disj : ∀ a b : Fin k, a ≠ b → Disjoint (Na a) (Na b) := by
    intro a b hab
    exact Finset.disjoint_filter.mpr (fun _ _ h1 h2 => hab (h1.symm.trans h2))
  have hNa_biUnion : Finset.univ.biUnion Na = N := by
    ext u
    simp [Na]
  have hsum_sa : ∑ a : Fin k, sa a = D := by
    calc ∑ a : Fin k, sa a
        = (Finset.univ.biUnion Na).card :=
          (Finset.card_biUnion (fun a _ b _ hab => hNa_disj a b hab)).symm
      _ = N.card := by rw [hNa_biUnion]
      _ = D := hNcard
  have hsa_le : ∀ a : Fin k, sa a ≤ D := by
    intro a
    rw [← hsum_sa]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  -- Helper: no non-monochromatic triangle
  have hmono : ∀ x y z : V, G.Adj x y → G.Adj y z → G.Adj x z →
      c s(x, y) = c s(y, z) ∧ c s(y, z) = c s(x, z) := by
    intro x y z h1 h2 h3
    by_contra h
    exact hno ⟨x, y, z, h1, h2, h3, h⟩
  -- Any edge inside N must lie inside a single Na a and have colour a
  have hedge_N : ∀ u x : V, u ∈ N → x ∈ N → G.Adj u x →
      c s(v, u) = c s(v, x) ∧ c s(u, x) = c s(v, u) := by
    intro u x hu hx hux
    have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp hu
    have hvx : G.Adj v x := (G.mem_neighborFinset v x).mp hx
    have hm := hmono v u x hvu hux hvx
    exact ⟨hm.1.trans hm.2, hm.1.symm⟩
  -- Definitions of NN, RN, RR ordered edge counts per colour
  let eNN : Fin k → ℕ := fun a => ∑ u ∈ Na a, ∑ x ∈ Na a, if G.Adj u x then 1 else 0
  let eRN : Fin k → ℕ := fun a => ∑ w ∈ R, ∑ u ∈ N, if G.Adj w u ∧ c s(w, u) = a then 1 else 0
  let eRR : Fin k → ℕ := fun a => ∑ w ∈ R, ∑ w' ∈ R, if G.Adj w w' ∧ c s(w, w') = a then 1 else 0
  -- Split 2 * classSize G c a = eNN a + 2 * eRN a + eRR a
  have hsplit : ∀ a : Fin k, 2 * classSize G c a = eNN a + 2 * eRN a + eRR a := by
    intro a
    rw [twice_classSize]
    have h1 : ∀ f : V → ℕ, ∑ u : V, f u = (∑ u ∈ N, f u) + ∑ u ∈ R, f u := by
      intro f
      rw [← Finset.sum_union hNR_disj, hNR_union]
    rw [h1]
    simp_rw [h1]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hNR_eq : (∑ u ∈ N, ∑ w ∈ R, if G.Adj u w ∧ c s(u, w) = a then 1 else 0) = eRN a := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro w _
      apply Finset.sum_congr rfl; intro u _
      have : (G.Adj u w ∧ c s(u, w) = a) ↔ (G.Adj w u ∧ c s(w, u) = a) := by
        rw [G.adj_comm, Sym2.eq_swap]
      simp [this]
    have hNN_eq : (∑ u ∈ N, ∑ x ∈ N, if G.Adj u x ∧ c s(u, x) = a then 1 else 0) = eNN a := by
      rw [← hNa_biUnion]
      rw [Finset.sum_biUnion (fun b _ d _ hbd => hNa_disj b d hbd)]
      rw [Finset.sum_eq_single a]
      · apply Finset.sum_congr rfl; intro u hu
        have huN : u ∈ N := (Finset.mem_filter.mp hu).1
        have hcu : c s(v, u) = a := (Finset.mem_filter.mp hu).2
        rw [Finset.sum_biUnion (fun b _ d _ hbd => hNa_disj b d hbd)]
        rw [Finset.sum_eq_single a]
        · apply Finset.sum_congr rfl; intro x hx
          have hxN : x ∈ N := (Finset.mem_filter.mp hx).1
          by_cases hux : G.Adj u x
          · have he := (hedge_N u x huN hxN hux).2
            simp [hux, he, hcu]
          · simp [hux]
        · intro b _ hba
          apply Finset.sum_eq_zero; intro x hx
          have hxN : x ∈ N := (Finset.mem_filter.mp hx).1
          have hcx : c s(v, x) = b := (Finset.mem_filter.mp hx).2
          by_cases hux : G.Adj u x
          · exfalso
            have he := (hedge_N u x huN hxN hux).1
            exact hba (hcx.symm.trans (he.symm.trans hcu))
          · simp [hux]
        · intro ha; exact (ha (Finset.mem_univ a)).elim
      · intro b _ hba
        apply Finset.sum_eq_zero; intro u hu
        have huN : u ∈ N := (Finset.mem_filter.mp hu).1
        have hcu : c s(v, u) = b := (Finset.mem_filter.mp hu).2
        rw [hNa_biUnion]
        apply Finset.sum_eq_zero; intro x hx
        by_cases hux : G.Adj u x
        · have he := (hedge_N u x huN hx hux).2
          have hne : c s(u, x) ≠ a := by rw [he, hcu]; exact hba
          simp [hux, hne]
        · simp [hux]
      · intro ha; exact (ha (Finset.mem_univ a)).elim
    rw [hNN_eq, hNR_eq]
    change eNN a + eRN a + (eRN a + eRR a) = eNN a + 2 * eRN a + eRR a
    omega
  -- For each w ∈ R and a : Fin k, define I(w, a) and J(w, a)
  let Iwa : V → Fin k → Finset V := fun w a => (Na a).filter (fun u => G.Adj w u ∧ c s(w, u) = a)
  let Jwa : V → Fin k → Finset V := fun w a => (Na a).filter (fun u => G.Adj w u ∧ c s(w, u) ≠ a)
  let iwa : V → Fin k → ℕ := fun w a => (Iwa w a).card
  let jwa : V → Fin k → ℕ := fun w a => (Jwa w a).card
  have hIJ_disj : ∀ w a, Disjoint (Iwa w a) (Jwa w a) := by
    intro w a
    exact Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2.2 h1.2)
  have hIJ_sub : ∀ w a, Iwa w a ∪ Jwa w a ⊆ Na a := by
    intro w a
    exact Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hij_le : ∀ w a, iwa w a + jwa w a ≤ sa a := by
    intro w a
    rw [← Finset.card_union_of_disjoint (hIJ_disj w a)]
    exact Finset.card_le_card (hIJ_sub w a)
  -- Fact 1: for every w ∈ R and a : Fin k, eNN a + jwa w a ^ 2 + 2 * iwa w a * jwa w a ≤ sa a ^ 2
  have hNN_bound : ∀ w ∈ R, ∀ a : Fin k,
      eNN a + jwa w a ^ 2 + 2 * iwa w a * jwa w a ≤ sa a ^ 2 := by
    intro w _ a
    let adjPairs : Finset (V × V) := (Na a ×ˢ Na a).filter (fun p => G.Adj p.1 p.2)
    let bad1 : Finset (V × V) := Jwa w a ×ˢ Jwa w a
    let bad2 : Finset (V × V) := Jwa w a ×ˢ Iwa w a
    let bad3 : Finset (V × V) := Iwa w a ×ˢ Jwa w a
    have hadj_card : adjPairs.card = eNN a := by
      simp only [adjPairs, eNN, Finset.card_filter, Finset.sum_product]
    have hno_edge : ∀ x ∈ Jwa w a, ∀ y ∈ Iwa w a ∪ Jwa w a, ¬ G.Adj x y := by
      intro x hx y hy hxy
      have hx_mem := Finset.mem_filter.mp hx
      have hxNa : x ∈ Na a := hx_mem.1
      have hwx : G.Adj w x := hx_mem.2.1
      have hcwx : c s(w, x) ≠ a := hx_mem.2.2
      have hyNa : y ∈ Na a := hIJ_sub w a hy
      have hwy : G.Adj w y := by
        rcases Finset.mem_union.mp hy with h | h
        · exact (Finset.mem_filter.mp h).2.1
        · exact (Finset.mem_filter.mp h).2.1
      have hxN : x ∈ N := (Finset.mem_filter.mp hxNa).1
      have hyN : y ∈ N := (Finset.mem_filter.mp hyNa).1
      have hcvx : c s(v, x) = a := (Finset.mem_filter.mp hxNa).2
      have hcxy : c s(x, y) = a := (hedge_N x y hxN hyN hxy).2.trans hcvx
      have hm := hmono w x y hwx hxy hwy
      exact hcwx (hm.1.trans hcxy)
    have hdisj_bad12 : Disjoint bad1 bad2 :=
      Finset.disjoint_product.mpr (Or.inr (hIJ_disj w a).symm)
    have hdisj_bad12_3 : Disjoint (bad1 ∪ bad2) bad3 := by
      apply Finset.disjoint_union_left.mpr
      exact ⟨Finset.disjoint_product.mpr (Or.inl (hIJ_disj w a).symm),
             Finset.disjoint_product.mpr (Or.inl (hIJ_disj w a).symm)⟩
    have hdisj_adj : Disjoint adjPairs (bad1 ∪ bad2 ∪ bad3) := by
      rw [Finset.disjoint_left]
      intro p hp hbad
      have hadj : G.Adj p.1 p.2 := (Finset.mem_filter.mp hp).2
      rcases Finset.mem_union.mp hbad with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · have hm := Finset.mem_product.mp h1
          exact hno_edge p.1 hm.1 p.2 (Finset.mem_union_right _ hm.2) hadj
        · have hm := Finset.mem_product.mp h2
          exact hno_edge p.1 hm.1 p.2 (Finset.mem_union_left _ hm.2) hadj
      · have hm := Finset.mem_product.mp h3
        exact hno_edge p.2 hm.2 p.1 (Finset.mem_union_left _ hm.1) hadj.symm
    have hsub_all : adjPairs ∪ (bad1 ∪ bad2 ∪ bad3) ⊆ Na a ×ˢ Na a := by
      refine Finset.union_subset (Finset.filter_subset _ _) ?_
      refine Finset.union_subset (Finset.union_subset ?_ ?_) ?_
      · exact Finset.product_subset_product (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      · exact Finset.product_subset_product (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      · exact Finset.product_subset_product (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hcard := Finset.card_le_card hsub_all
    rw [Finset.card_union_of_disjoint hdisj_adj,
        Finset.card_union_of_disjoint hdisj_bad12_3,
        Finset.card_union_of_disjoint hdisj_bad12,
        hadj_card] at hcard
    simp only [bad1, bad2, bad3, Finset.card_product] at hcard
    change eNN a + (jwa w a * jwa w a + jwa w a * iwa w a + iwa w a * jwa w a) ≤ sa a * sa a at hcard
    have hsq1 : jwa w a ^ 2 = jwa w a * jwa w a := sq _
    have hsq2 : sa a ^ 2 = sa a * sa a := sq _
    have h2ij : 2 * iwa w a * jwa w a = jwa w a * iwa w a + iwa w a * jwa w a := by ring
    omega
  -- Bound on ∑_a (2D - sa a) * eRN a
  have hRN_bound : ∑ a : Fin k, (2 * D - sa a) * eRN a ≤
      ∑ w ∈ R, ∑ a : Fin k, ((2 * D - sa a) * iwa w a + 2 * D * jwa w a) := by
    have h1 : ∑ a : Fin k, (2 * D - sa a) * eRN a =
        ∑ w ∈ R, ∑ b : Fin k, ∑ u ∈ Na b, if G.Adj w u then (2 * D - sa (c s(w, u))) else 0 := by
      simp_rw [eRN, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro w _
      rw [Finset.sum_comm]
      rw [← hNa_biUnion, Finset.sum_biUnion (fun b _ d _ hbd => hNa_disj b d hbd)]
      apply Finset.sum_congr rfl; intro b _
      apply Finset.sum_congr rfl; intro u _
      by_cases hwu : G.Adj w u
      · rw [Finset.sum_eq_single (c s(w, u))]
        · simp [hwu]
        · intro a _ ha; simp [hwu, ha.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp [hwu]
    rw [h1]
    apply Finset.sum_le_sum; intro w _
    apply Finset.sum_le_sum; intro b _
    have hstep : ∑ u ∈ Na b, (if G.Adj w u then 2 * D - sa (c s(w, u)) else 0) ≤
        ∑ u ∈ Na b, ((if G.Adj w u ∧ c s(w, u) = b then 2 * D - sa b else 0) +
                     (if G.Adj w u ∧ c s(w, u) ≠ b then 2 * D else 0)) := by
      apply Finset.sum_le_sum; intro u _
      by_cases hwu : G.Adj w u
      · by_cases hc : c s(w, u) = b
        · simp [hwu, hc]
        · simp [hwu, hc]
      · simp [hwu]
    refine hstep.trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    · rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
  -- Bound on ∑_a (2D - sa a) * eRR a
  let dR : V → ℕ := fun w => ∑ w' ∈ R, if G.Adj w w' then 1 else 0
  have hdR_le : ∀ w ∈ R, dR w + ∑ a : Fin k, (iwa w a + jwa w a) ≤ D := by
    intro w _
    have hdeg_split : G.degree w = dR w + ∑ a : Fin k, (iwa w a + jwa w a) := by
      rw [← G.card_neighborFinset_eq_degree]
      have hf : G.neighborFinset w = (Finset.univ : Finset V).filter (fun x => G.Adj w x) := by
        ext x; simp [SimpleGraph.mem_neighborFinset]
      rw [hf, Finset.card_filter]
      rw [← hNR_union, Finset.sum_union hNR_disj, add_comm]
      congr 1
      rw [← hNa_biUnion, Finset.sum_biUnion (fun a _ b _ hab => hNa_disj a b hab)]
      apply Finset.sum_congr rfl; intro a _
      have hcard_eq : (∑ x ∈ Na a, if G.Adj w x then 1 else 0) =
          (Iwa w a ∪ Jwa w a).card := by
        have hu : Iwa w a ∪ Jwa w a = (Na a).filter (fun x => G.Adj w x) := by
          ext x
          simp only [Iwa, Jwa, Finset.mem_union, Finset.mem_filter]
          tauto
        rw [hu, Finset.card_filter]
      rw [hcard_eq, Finset.card_union_of_disjoint (hIJ_disj w a)]
    rw [← hdeg_split]
    exact hvmax w (Finset.mem_univ w)
  have hRR_bound : ∑ a : Fin k, (2 * D - sa a) * eRR a ≤ 2 * D * ∑ w ∈ R, dR w := by
    calc ∑ a : Fin k, (2 * D - sa a) * eRR a
        ≤ ∑ a : Fin k, 2 * D * eRR a := by
          apply Finset.sum_le_sum; intro a _
          exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ = 2 * D * ∑ a : Fin k, eRR a := (Finset.mul_sum _ _ _).symm
      _ = 2 * D * ∑ w ∈ R, dR w := by
          congr 1
          simp only [eRR, dR]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro w _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro w' _
          by_cases hww' : G.Adj w w'
          · rw [Finset.sum_eq_single (c s(w, w'))]
            · simp [hww']
            · intro a _ ha; simp [hww', ha.symm]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · simp [hww']
  -- Combine everything over ℤ to avoid natural subtraction issues
  have hmain_int : (r : ℤ) * ∑ a : Fin k, (2 * (D : ℤ) - (sa a : ℤ)) * (2 * (classSize G c a : ℤ)) ≤
      (r : ℤ) * (D : ℤ) * ((r : ℤ) + (D : ℤ)) ^ 2 := by
    have hsplit_z : ∀ a : Fin k,
        (2 * (D : ℤ) - (sa a : ℤ)) * (2 * (classSize G c a : ℤ)) =
          (2 * (D : ℤ) - (sa a : ℤ)) * (eNN a : ℤ) +
          2 * ((2 * (D : ℤ) - (sa a : ℤ)) * (eRN a : ℤ)) +
          (2 * (D : ℤ) - (sa a : ℤ)) * (eRR a : ℤ) := by
      intro a
      have hs := hsplit a
      have hs' : (2 * (classSize G c a : ℤ)) = (eNN a : ℤ) + 2 * (eRN a : ℤ) + (eRR a : ℤ) := by
        exact_mod_cast hs
      rw [hs']; ring
    simp_rw [hsplit_z, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1_z : (r : ℤ) * ∑ a : Fin k, (2 * (D : ℤ) - (sa a : ℤ)) * (eNN a : ℤ) ≤
        ∑ w ∈ R, ∑ a : Fin k, (2 * (D : ℤ) - (sa a : ℤ)) *
          ((sa a : ℤ) ^ 2 - (jwa w a : ℤ) ^ 2 - 2 * (iwa w a : ℤ) * (jwa w a : ℤ)) := by
      have hr_sum : (r : ℤ) * ∑ a : Fin k, (2 * (D : ℤ) - (sa a : ℤ)) * (eNN a : ℤ) =
          ∑ w ∈ R, ∑ a : Fin k, (2 * (D : ℤ) - (sa a : ℤ)) * (eNN a : ℤ) := by
        rw [Finset.sum_const, nsmul_eq_mul, hr_def]
      rw [hr_sum]
      apply Finset.sum_le_sum; intro w hw
      apply Finset.sum_le_sum; intro a _
      have h2Dsa : (0 : ℤ) ≤ 2 * (D : ℤ) - (sa a : ℤ) := by
        have := hsa_le a; omega
      have hnb : (eNN a : ℤ) ≤ (sa a : ℤ) ^ 2 - (jwa w a : ℤ) ^ 2 - 2 * (iwa w a : ℤ) * (jwa w a : ℤ) := by
        have := hNN_bound w hw a
        have : (eNN a : ℤ) + (jwa w a : ℤ) ^ 2 + 2 * (iwa w a : ℤ) * (jwa w a : ℤ) ≤ (sa a : ℤ) ^ 2 := by
          exact_mod_cast this
        linarith
      exact mul_le_mul_of_nonneg_left hnb h2Dsa
    have h2_z : (r : ℤ) * (2 * ∑ a : Fin k, (2 * (D : ℤ) - (sa a : ℤ)) * (eRN a : ℤ)) ≤
        ∑ w ∈ R, ∑ a : Fin k,
          (2 * (r : ℤ) * (2 * (D : ℤ) - (sa a : ℤ)) * (iwa w a : ℤ) +
           4 * (r : ℤ) * (D : ℤ) * (jwa w a : ℤ)) := by
      have hRN_z : ∑ a : Fin k, (2 * (D : ℤ) - (sa a : ℤ)) * (eRN a : ℤ) ≤
          ∑ w ∈ R, ∑ a : Fin k, ((2 * (D : ℤ) - (sa a : ℤ)) * (iwa w a : ℤ) +
            2 * (D : ℤ) * (jwa w a : ℤ)) := by
        have hcast : ∀ a : Fin k, ((2 * D - sa a : ℕ) : ℤ) = 2 * (D : ℤ) - (sa a : ℤ) := by
          intro a
          have := hsa_le a
          omega
        have h := hRN_bound
        have h' : ((∑ a : Fin k, (2 * D - sa a) * eRN a : ℕ) : ℤ) ≤
            ((∑ w ∈ R, ∑ a : Fin k, ((2 * D - sa a) * iwa w a + 2 * D * jwa w a) : ℕ) : ℤ) := by
          exact_mod_cast h
        push_cast at h'
        simp_rw [hcast] at h'
        exact h'
      have hmul := mul_le_mul_of_nonneg_left hRN_z (by positivity : (0 : ℤ) ≤ 2 * (r : ℤ))
      calc (r : ℤ) * (2 * ∑ a : Fin k, (2 * (D : ℤ) - (sa a : ℤ)) * (eRN a : ℤ))
          = 2 * (r : ℤ) * ∑ a : Fin k, (2 * (D : ℤ) - (sa a : ℤ)) * (eRN a : ℤ) := by ring
        _ ≤ 2 * (r : ℤ) * ∑ w ∈ R, ∑ a : Fin k, ((2 * (D : ℤ) - (sa a : ℤ)) * (iwa w a : ℤ) +
              2 * (D : ℤ) * (jwa w a : ℤ)) := hmul
        _ = ∑ w ∈ R, ∑ a : Fin k,
              (2 * (r : ℤ) * (2 * (D : ℤ) - (sa a : ℤ)) * (iwa w a : ℤ) +
               4 * (r : ℤ) * (D : ℤ) * (jwa w a : ℤ)) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro w _
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
            ring
    have h3_z : (r : ℤ) * ∑ a : Fin k, (2 * (D : ℤ) - (sa a : ℤ)) * (eRR a : ℤ) ≤
        ∑ w ∈ R, ∑ a : Fin k,
          2 * (r : ℤ) * (D : ℤ) * ((sa a : ℤ) - (iwa w a : ℤ) - (jwa w a : ℤ)) := by
      have hRR_z : ∑ a : Fin k, (2 * (D : ℤ) - (sa a : ℤ)) * (eRR a : ℤ) ≤
          2 * (D : ℤ) * ∑ w ∈ R, (dR w : ℤ) := by
        have hcast : ∀ a : Fin k, ((2 * D - sa a : ℕ) : ℤ) = 2 * (D : ℤ) - (sa a : ℤ) := by
          intro a; have := hsa_le a; omega
        have h' : ((∑ a : Fin k, (2 * D - sa a) * eRR a : ℕ) : ℤ) ≤
            ((2 * D * ∑ w ∈ R, dR w : ℕ) : ℤ) := by exact_mod_cast hRR_bound
        push_cast at h'
        simp_rw [hcast] at h'
        exact h'
      have hmul := mul_le_mul_of_nonneg_left hRR_z (by positivity : (0 : ℤ) ≤ (r : ℤ))
      calc (r : ℤ) * ∑ a : Fin k, (2 * (D : ℤ) - (sa a : ℤ)) * (eRR a : ℤ)
          ≤ (r : ℤ) * (2 * (D : ℤ) * ∑ w ∈ R, (dR w : ℤ)) := hmul
        _ = ∑ w ∈ R, 2 * (r : ℤ) * (D : ℤ) * (dR w : ℤ) := by
            rw [← mul_assoc, Finset.mul_sum]; apply Finset.sum_congr rfl; intro w _; ring
        _ ≤ ∑ w ∈ R, ∑ a : Fin k,
              2 * (r : ℤ) * (D : ℤ) * ((sa a : ℤ) - (iwa w a : ℤ) - (jwa w a : ℤ)) := by
            apply Finset.sum_le_sum; intro w hw
            rw [← Finset.mul_sum]
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have hle := hdR_le w hw
            have hle' : (dR w : ℤ) + ∑ a : Fin k, ((iwa w a : ℤ) + (jwa w a : ℤ)) ≤ (D : ℤ) := by
              exact_mod_cast hle
            have hs_z : ∑ a : Fin k, (sa a : ℤ) = (D : ℤ) := by exact_mod_cast hsum_sa
            have hsub : ∑ a : Fin k, ((sa a : ℤ) - (iwa w a : ℤ) - (jwa w a : ℤ)) =
                (∑ a : Fin k, (sa a : ℤ)) - ∑ a : Fin k, ((iwa w a : ℤ) + (jwa w a : ℤ)) := by
              rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro a _; ring
            rw [hsub, hs_z]; linarith
    have hsum_step : (r : ℤ) * (∑ a : Fin k, (2 * (D : ℤ) - (sa a : ℤ)) * (eNN a : ℤ) +
          2 * ∑ a : Fin k, (2 * (D : ℤ) - (sa a : ℤ)) * (eRN a : ℤ) +
          ∑ a : Fin k, (2 * (D : ℤ) - (sa a : ℤ)) * (eRR a : ℤ)) ≤
        ∑ w ∈ R, ∑ a : Fin k, (((r : ℤ) + (D : ℤ)) ^ 2 * (sa a : ℤ)) := by
      have hcomb : (r : ℤ) * (∑ a : Fin k, (2 * (D : ℤ) - (sa a : ℤ)) * (eNN a : ℤ) +
          2 * ∑ a : Fin k, (2 * (D : ℤ) - (sa a : ℤ)) * (eRN a : ℤ) +
          ∑ a : Fin k, (2 * (D : ℤ) - (sa a : ℤ)) * (eRR a : ℤ)) =
          (r : ℤ) * ∑ a : Fin k, (2 * (D : ℤ) - (sa a : ℤ)) * (eNN a : ℤ) +
          (r : ℤ) * (2 * ∑ a : Fin k, (2 * (D : ℤ) - (sa a : ℤ)) * (eRN a : ℤ)) +
          (r : ℤ) * ∑ a : Fin k, (2 * (D : ℤ) - (sa a : ℤ)) * (eRR a : ℤ) := by ring
      rw [hcomb]
      refine (add_le_add (add_le_add h1_z h2_z) h3_z).trans ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro w _
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro a _
      have hrew : (2 * (D : ℤ) - (sa a : ℤ)) *
            ((sa a : ℤ) ^ 2 - (jwa w a : ℤ) ^ 2 - 2 * (iwa w a : ℤ) * (jwa w a : ℤ)) +
          (2 * (r : ℤ) * (2 * (D : ℤ) - (sa a : ℤ)) * (iwa w a : ℤ) +
            4 * (r : ℤ) * (D : ℤ) * (jwa w a : ℤ)) +
          2 * (r : ℤ) * (D : ℤ) * ((sa a : ℤ) - (iwa w a : ℤ) - (jwa w a : ℤ)) =
          (2 * (D : ℤ) - (sa a : ℤ)) *
            ((sa a : ℤ) ^ 2 - (jwa w a : ℤ) ^ 2 - 2 * (iwa w a : ℤ) * (jwa w a : ℤ)) +
          2 * (r : ℤ) * (D : ℤ) * (sa a : ℤ) +
          2 * (r : ℤ) * ((D : ℤ) - (sa a : ℤ)) * (iwa w a : ℤ) +
          2 * (r : ℤ) * (D : ℤ) * (jwa w a : ℤ) := by ring
      rw [hrew]
      exact alg_bound (D : ℤ) (r : ℤ) (sa a : ℤ) (iwa w a : ℤ) (jwa w a : ℤ)
        (by exact_mod_cast hDpos) (by exact_mod_cast hrpos)
        (Int.natCast_nonneg _) (by exact_mod_cast hsa_le a)
        (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        (by exact_mod_cast hij_le w a)
    refine hsum_step.trans (le_of_eq ?_)
    have hs_z : ∑ a : Fin k, (sa a : ℤ) = (D : ℤ) := by exact_mod_cast hsum_sa
    simp_rw [← Finset.mul_sum, hs_z]
    rw [Finset.sum_const, nsmul_eq_mul, hr_def]
    ring
  -- Divide by r > 0 and bound by M = sup classSize
  set M : ℕ := Finset.univ.sup (classSize G c) with hM_def
  have hle_M : ∀ a : Fin k, (classSize G c a : ℤ) ≤ (M : ℤ) := fun a =>
    by exact_mod_cast Finset.le_sup (f := classSize G c) (Finset.mem_univ a)
  have hdiv_r : ∑ a : Fin k, (2 * (D : ℤ) - (sa a : ℤ)) * (2 * (classSize G c a : ℤ)) ≤
      (D : ℤ) * ((r : ℤ) + (D : ℤ)) ^ 2 := by
    have hr_pos_z : (0 : ℤ) < (r : ℤ) := by exact_mod_cast hrpos
    rw [mul_assoc] at hmain_int
    exact le_of_mul_le_mul_left hmain_int hr_pos_z
  have hlower : (D : ℤ) * (4 * (G.edgeFinset.card : ℤ) - 2 * (M : ℤ)) ≤
      ∑ a : Fin k, (2 * (D : ℤ) - (sa a : ℤ)) * (2 * (classSize G c a : ℤ)) := by
    have hsumE : ∑ a : Fin k, (classSize G c a : ℤ) = (G.edgeFinset.card : ℤ) := by
      exact_mod_cast sum_classSize G c
    have hsumS : ∑ a : Fin k, (sa a : ℤ) = (D : ℤ) := by exact_mod_cast hsum_sa
    have hrew : ∑ a : Fin k, (2 * (D : ℤ) - (sa a : ℤ)) * (2 * (classSize G c a : ℤ)) =
        4 * (D : ℤ) * (∑ a : Fin k, (classSize G c a : ℤ)) -
        2 * ∑ a : Fin k, (sa a : ℤ) * (classSize G c a : ℤ) := by
      have : ∀ a : Fin k, (2 * (D : ℤ) - (sa a : ℤ)) * (2 * (classSize G c a : ℤ)) =
          4 * (D : ℤ) * (classSize G c a : ℤ) - 2 * ((sa a : ℤ) * (classSize G c a : ℤ)) := by
        intro a; ring
      simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hrew, hsumE]
    have hMsum : ∑ a : Fin k, (sa a : ℤ) * (classSize G c a : ℤ) ≤ (D : ℤ) * (M : ℤ) := by
      calc ∑ a : Fin k, (sa a : ℤ) * (classSize G c a : ℤ)
          ≤ ∑ a : Fin k, (sa a : ℤ) * (M : ℤ) := by
            apply Finset.sum_le_sum; intro a _
            exact mul_le_mul_of_nonneg_left (hle_M a) (Int.natCast_nonneg _)
        _ = (∑ a : Fin k, (sa a : ℤ)) * (M : ℤ) := (Finset.sum_mul _ _ _).symm
        _ = (D : ℤ) * (M : ℤ) := by rw [hsumS]
    linarith
  have hD_pos_z : (0 : ℤ) < (D : ℤ) := by exact_mod_cast hDpos
  have hn_z : (Fintype.card V : ℤ) = (r : ℤ) + (D : ℤ) := by exact_mod_cast hn_eq
  have hfin_z : 4 * (G.edgeFinset.card : ℤ) ≤ (Fintype.card V : ℤ) ^ 2 + 2 * (M : ℤ) := by
    have hstep : (D : ℤ) * (4 * (G.edgeFinset.card : ℤ) - 2 * (M : ℤ)) ≤
        (D : ℤ) * ((r : ℤ) + (D : ℤ)) ^ 2 := hlower.trans hdiv_r
    have hcancel := le_of_mul_le_mul_left hstep hD_pos_z
    rw [hn_z]
    linarith
  exact_mod_cast hfin_z

/-- Part 1 (Conjecture 1.4). -/
private theorem part1 (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (c : Sym2 V → Fin k)
    (h : Fintype.card V ^ 2 + 2 * Finset.univ.sup (classSize G c) < 4 * G.edgeFinset.card) :
    HasNonMonoTriangle G c := by
  by_contra hno
  have hle := conj14_le V G k c hno
  omega

/-- Part 2 (Conjecture 1.5), deduced directly from Part 1. -/
private theorem part2 (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (c : Sym2 V → Fin k) (hk : 1 ≤ k)
    (h : ∀ i : Fin k, Fintype.card V ^ 2 < (4 * k - 2) * classSize G c i) :
    HasNonMonoTriangle G c := by
  classical
  apply part1 V G k c
  have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i0, _, hi0⟩ := Finset.exists_max_image Finset.univ (classSize G c) hne
  have hsup : Finset.univ.sup (classSize G c) = classSize G c i0 := by
    apply le_antisymm
    · exact Finset.sup_le (fun i hi => hi0 i hi)
    · exact Finset.le_sup (f := classSize G c) (Finset.mem_univ i0)
  rw [hsup]
  set M := classSize G c i0
  set N2 := Fintype.card V ^ 2
  have hsumE : ∑ i : Fin k, classSize G c i = G.edgeFinset.card := sum_classSize G c
  have hsplit : G.edgeFinset.card = M + ∑ i ∈ Finset.univ.erase i0, classSize G c i := by
    rw [← hsumE, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
  have hcard_erase : (Finset.univ.erase i0).card = k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
  have h4k : 4 * k - 2 = 2 * (2 * k - 1) := by omega
  have hrest : (k - 1) * N2 ≤ ∑ i ∈ Finset.univ.erase i0, (4 * k - 2) * classSize G c i := by
    calc (k - 1) * N2
        = ∑ _ ∈ Finset.univ.erase i0, N2 := by
          rw [Finset.sum_const, smul_eq_mul, hcard_erase]
      _ ≤ ∑ i ∈ Finset.univ.erase i0, (4 * k - 2) * classSize G c i := by
          apply Finset.sum_le_sum; intro i _
          exact Nat.le_of_lt (h i)
  have hM : N2 < (4 * k - 2) * M := h i0
  have htot : (2 * k - 1) * (N2 + 2 * M) < (2 * k - 1) * (4 * G.edgeFinset.card) := by
    have hL : (2 * k - 1) * (N2 + 2 * M) = N2 + 2 * ((k - 1) * N2) + (4 * k - 2) * M := by
      have h2k : 1 ≤ 2 * k := by omega
      have h4k' : 2 ≤ 4 * k := by omega
      zify [hk, h2k, h4k']
      ring
    have hR : (2 * k - 1) * (4 * G.edgeFinset.card) =
        2 * ((4 * k - 2) * M) + 2 * ∑ i ∈ Finset.univ.erase i0, (4 * k - 2) * classSize G c i := by
      rw [hsplit, ← Finset.mul_sum]
      have h2k : 1 ≤ 2 * k := by omega
      have h4k' : 2 ≤ 4 * k := by omega
      zify [h2k, h4k']
      ring
    rw [hL, hR]
    omega
  have h2k1 : 0 < 2 * k - 1 := by omega
  exact Nat.lt_of_mul_lt_mul_left htot

end OMAProof.NonMonoTriangles

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_10088.main :=
  ⟨OMAProof.NonMonoTriangles.part1, OMAProof.NonMonoTriangles.part2⟩
