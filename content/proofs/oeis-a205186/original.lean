import OMAStatements.S_oeis_a205186

namespace OMA.P_oeis_a205186

open PowerSeries Finset
open OMA.S_oeis_a205186

private def cw4 (x y z w : Fin 2) : ℕ :=
  (if (x : ℕ) < y then 1 else 0) +
  (if (y : ℕ) < z then 1 else 0) +
  (if (z : ℕ) < w then 1 else 0) +
  (if (w : ℕ) < x then 1 else 0)

private lemma cw_eq_cw4 {n : ℕ} (M : Fin (n + 1) → Fin (n + 1) → Fin 2)
    {i j : ℕ} (hi : i < n) (hj : j < n) :
    cw M i j = cw4 (M ⟨i, by omega⟩ ⟨j, by omega⟩)
                   (M ⟨i, by omega⟩ ⟨j + 1, by omega⟩)
                   (M ⟨i + 1, by omega⟩ ⟨j + 1, by omega⟩)
                   (M ⟨i + 1, by omega⟩ ⟨j, by omega⟩) := by
  unfold cw cw4 v
  simp [show i < n + 1 by omega, show j < n + 1 by omega,
        show i + 1 < n + 1 by omega, show j + 1 < n + 1 by omega]

private lemma cw4_eq_one_iff (x y z w : Fin 2) :
    cw4 x y z w = 1 ↔ x ≠ z ∨ y ≠ w := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> fin_cases w <;> decide

private lemma cw4_ne_one_iff (x y z w : Fin 2) :
    cw4 x y z w ≠ 1 ↔ x = z ∧ y = w := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> fin_cases w <;> decide

private lemma cw4_adj_horiz (a b c d e f : Fin 2) :
    cw4 a b d c ≠ 1 → cw4 b e f d ≠ 1 → cw4 a b d c = cw4 b e f d := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    fin_cases e <;> fin_cases f <;> decide

private lemma cw4_adj_vert (a b c d e f : Fin 2) :
    cw4 a b d c ≠ 1 → cw4 c d f e ≠ 1 → cw4 a b d c = cw4 c d f e := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    fin_cases e <;> fin_cases f <;> decide

private def Valid (n : ℕ) (M : Fin (n + 1) → Fin (n + 1) → Fin 2) : Prop :=
  (∀ i j, i < n → j + 1 < n → cw M i j ≠ cw M i (j + 1)) ∧
  (∀ i j, i + 1 < n → j < n → cw M i j ≠ cw M (i + 1) j)

private def IsP (q n : ℕ) (M : Fin (n + 1) → Fin (n + 1) → Fin 2) : Prop :=
  ∀ i j, i < n → j < n → (cw M i j = 1 ↔ (i + j) % 2 ≠ q % 2)

private lemma valid_iff_isP {n : ℕ} (hn : 1 ≤ n) (M : Fin (n + 1) → Fin (n + 1) → Fin 2) :
    Valid n M ↔ IsP 0 n M ∨ IsP 1 n M := by
  constructor
  · intro ⟨hh, hv⟩
    have hstepH : ∀ i j, i < n → j + 1 < n →
        (cw M i (j + 1) = 1 ↔ cw M i j ≠ 1) := by
      intro i j hi hj
      have hne := hh i j hi hj
      constructor
      · intro h1 h2; exact hne (h2.trans h1.symm)
      · intro hne1
        by_contra hne2
        rw [cw_eq_cw4 M hi (by omega)] at hne hne1
        rw [cw_eq_cw4 M hi hj] at hne hne2
        exact hne (cw4_adj_horiz _ _ _ _ _ _ hne1 hne2)
    have hstepV : ∀ i j, i + 1 < n → j < n →
        (cw M (i + 1) j = 1 ↔ cw M i j ≠ 1) := by
      intro i j hi hj
      have hne := hv i j hi hj
      constructor
      · intro h1 h2; exact hne (h2.trans h1.symm)
      · intro hne1
        by_contra hne2
        rw [cw_eq_cw4 M (by omega) hj] at hne hne1
        rw [cw_eq_cw4 M hi hj] at hne hne2
        exact hne (cw4_adj_vert _ _ _ _ _ _ hne1 hne2)
    have hwalk : ∀ i j, i < n → j < n →
        (cw M i j = 1 ↔ if (i + j) % 2 = 0 then cw M 0 0 = 1 else cw M 0 0 ≠ 1) := by
      intro i
      induction i with
      | zero =>
        intro j _ hj
        induction j with
        | zero => simp
        | succ j' ih =>
          have h1 := hstepH 0 j' (by omega) hj
          have h0 := ih (by omega)
          rw [h1, ne_eq, h0]
          by_cases hpar : j' % 2 = 0
          · have hpar' : (j' + 1) % 2 ≠ 0 := by omega
            simp only [hpar, hpar', zero_add, ↓reduceIte, ne_eq]
          · have hpar' : (j' + 1) % 2 = 0 := by omega
            simp only [hpar, hpar', zero_add, ↓reduceIte, ne_eq, not_not]
      | succ i' ih =>
        intro j hi hj
        have h1 := hstepV i' j hi hj
        have h0 := ih j (by omega) hj
        rw [h1, ne_eq, h0]
        by_cases hpar : (i' + j) % 2 = 0
        · have hpar' : (i' + 1 + j) % 2 ≠ 0 := by omega
          simp [hpar, hpar']
        · have hpar' : (i' + 1 + j) % 2 = 0 := by omega
          simp [hpar, hpar']
    by_cases h00 : cw M 0 0 = 1
    · right
      intro i j hi hj
      rw [hwalk i j hi hj]
      by_cases hp : (i + j) % 2 = 0
      · simp [hp, h00]
      · have hp1 : (i + j) % 2 = 1 := by omega
        simp [hp, hp1, h00]
    · left
      intro i j hi hj
      rw [hwalk i j hi hj]
      by_cases hp : (i + j) % 2 = 0
      · simp [hp, h00]
      · simp [hp, h00]
  · rintro (h | h)
    · refine ⟨fun i j hi hj => ?_, fun i j hi hj => ?_⟩
      · intro heq
        have h1 := h i j hi (by omega)
        have h2 := h i (j + 1) hi hj
        rw [heq] at h1
        have := h1.symm.trans h2
        omega
      · intro heq
        have h1 := h i j (by omega) hj
        have h2 := h (i + 1) j hi hj
        rw [heq] at h1
        have := h1.symm.trans h2
        omega
    · refine ⟨fun i j hi hj => ?_, fun i j hi hj => ?_⟩
      · intro heq
        have h1 := h i j hi (by omega)
        have h2 := h i (j + 1) hi hj
        rw [heq] at h1
        have := h1.symm.trans h2
        omega
      · intro heq
        have h1 := h i j (by omega) hj
        have h2 := h (i + 1) j hi hj
        rw [heq] at h1
        have := h1.symm.trans h2
        omega

private lemma isP_disjoint {n : ℕ} (hn : 1 ≤ n) (M : Fin (n + 1) → Fin (n + 1) → Fin 2) :
    ¬ (IsP 0 n M ∧ IsP 1 n M) := by
  intro ⟨h0, h1⟩
  have a0 := h0 0 0 hn hn
  have a1 := h1 0 0 hn hn
  simp at a0 a1
  exact a0 a1

-- Number of diagonals (same parity q) and anti-diagonals (opposite parity 1-q)
private def numD (q n : ℕ) : ℕ := n + 1 - (n + q) % 2
private def numS (q n : ℕ) : ℕ := n + q

-- Distance-to-center function for the diamond of size A
private def distCenter (A : ℕ) (k : Fin A) : ℕ :=
  if A % 2 = 0 then
    let r := A / 2
    if k.val < r then r - 1 - k.val else k.val - r
  else
    let r := A / 2
    if k.val ≤ r then r - k.val else k.val - r

-- Nested-diamond good pairs (u : Fin A → Bool, v : Fin B → Bool)
private def DiamondGood (A B : ℕ) : Finset ((Fin A → Bool) × (Fin B → Bool)) :=
  univ.filter fun p =>
    ∀ (k : Fin A) (m : Fin B),
      p.1 k = true → distCenter A k ≤ m.val → m.val + distCenter A k < B → p.2 m = false

private lemma card_fin_bool_subset {N : ℕ} (P : Fin N → Prop) [DecidablePred P] :
    (univ.filter (fun f : Fin N → Bool => ∀ i, P i → f i = false)).card =
      2 ^ (univ.filter (fun i : Fin N => ¬ P i)).card := by
  let S := univ.filter (fun i : Fin N => ¬ P i)
  have hbij :
      (univ.filter (fun f : Fin N → Bool => ∀ i, P i → f i = false)).card =
        (univ : Finset (S → Bool)).card := by
    refine Finset.card_bij (fun f _ => fun i => f i.1) ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro f1 hf1 f2 hf2 heq
      simp only [mem_filter, mem_univ, true_and] at hf1 hf2
      funext i
      by_cases hi : P i
      · rw [hf1 i hi, hf2 i hi]
      · exact congrFun heq ⟨i, by simp [S, hi]⟩
    · intro g _
      refine ⟨fun i => if hi : P i then false else g ⟨i, by simp [S, hi]⟩, ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]
        intro i hi; simp [hi]
      · funext ⟨i, hi⟩
        have hnp : ¬ P i := (mem_filter.mp hi).2
        simp [hnp]
  rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]

private lemma card_interval_complement (B t : ℕ) (ht : 2 * t ≤ B) :
    (univ.filter (fun m : Fin B => ¬ (t ≤ m.val ∧ m.val + t < B))).card = 2 * t := by
  have heq : univ.filter (fun m : Fin B => ¬ (t ≤ m.val ∧ m.val + t < B)) =
      (univ.filter (fun m : Fin B => m.val < t)) ∪
      (univ.filter (fun m : Fin B => B ≤ m.val + t)) := by
    ext m; simp only [mem_filter, mem_union, mem_univ, true_and]; omega
  rw [heq, Finset.card_union_of_disjoint]
  · have hc1 : (univ.filter (fun m : Fin B => m.val < t)).card = t := by
      have : (univ.filter (fun m : Fin B => m.val < t)).card = (Finset.range t).card := by
        refine Finset.card_bij (fun m _ => m.val) ?_ ?_ ?_
        · intro m hm; simp only [mem_filter, mem_univ, true_and] at hm; simp [hm]
        · intro m1 _ m2 _ h; exact Fin.ext h
        · intro x hx; simp only [mem_range] at hx
          exact ⟨⟨x, by omega⟩, by simp [hx], rfl⟩
      rw [this, Finset.card_range]
    have hc2 : (univ.filter (fun m : Fin B => B ≤ m.val + t)).card = t := by
      have : (univ.filter (fun m : Fin B => B ≤ m.val + t)).card = (Finset.range t).card := by
        refine Finset.card_bij (fun m _ => m.val + t - B) ?_ ?_ ?_
        · intro m hm; simp only [mem_filter, mem_univ, true_and] at hm; simp; omega
        · intro m1 hm1 m2 hm2 h
          simp only [mem_filter, mem_univ, true_and] at hm1 hm2
          exact Fin.ext (by omega)
        · intro x hx; simp only [mem_range] at hx
          exact ⟨⟨B - t + x, by omega⟩, by simp; omega, by dsimp only; omega⟩
      rw [this, Finset.card_range]
    rw [hc1, hc2]; omega
  · rw [Finset.disjoint_left]
    intro m h1 h2
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    omega

private lemma card_u_min_dist {A : ℕ} (t : ℕ) :
    (univ.filter (fun u : Fin A → Bool =>
      (∀ k, distCenter A k < t → u k = false) ∧ (∃ k, distCenter A k = t ∧ u k = true))).card =
      (2 ^ (univ.filter (fun k : Fin A => distCenter A k = t)).card - 1) *
        2 ^ (univ.filter (fun k : Fin A => t < distCenter A k)).card := by
  let S1 := univ.filter (fun u : Fin A → Bool => ∀ k, distCenter A k < t → u k = false)
  let S2 := univ.filter (fun u : Fin A → Bool => ∀ k, distCenter A k ≤ t → u k = false)
  have hsub : S2 ⊆ S1 := by
    intro u hu
    simp only [S1, S2, mem_filter, mem_univ, true_and] at hu ⊢
    intro k hk; exact hu k (by omega)
  have hdiff : univ.filter (fun u : Fin A → Bool =>
      (∀ k, distCenter A k < t → u k = false) ∧ (∃ k, distCenter A k = t ∧ u k = true)) =
      S1 \ S2 := by
    ext u
    simp only [S1, S2, mem_sdiff, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h1, k, hdk, huk⟩
      refine ⟨h1, fun h2 => ?_⟩
      have := h2 k (by omega)
      rw [huk] at this; cases this
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      by_contra hall
      push Not at hall
      apply h2
      intro k hk
      by_cases hlt : distCenter A k < t
      · exact h1 k hlt
      · have heq : distCenter A k = t := by omega
        have := hall k heq
        cases h : u k <;> simp_all
  rw [hdiff, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
  have hc1 := card_fin_bool_subset (fun k : Fin A => distCenter A k < t)
  have hc2 := card_fin_bool_subset (fun k : Fin A => distCenter A k ≤ t)
  change S1.card - S2.card = _
  rw [hc1, hc2]
  have hsplit : (univ.filter (fun k : Fin A => ¬ distCenter A k < t)).card =
      (univ.filter (fun k : Fin A => distCenter A k = t)).card +
      (univ.filter (fun k : Fin A => t < distCenter A k)).card := by
    have hunion : univ.filter (fun k : Fin A => ¬ distCenter A k < t) =
        univ.filter (fun k : Fin A => distCenter A k = t) ∪
        univ.filter (fun k : Fin A => t < distCenter A k) := by
      ext k; simp only [mem_filter, mem_union, mem_univ, true_and]; omega
    rw [hunion, Finset.card_union_of_disjoint]
    rw [Finset.disjoint_left]; intro k h1 h2
    simp only [mem_filter, mem_univ, true_and] at h1 h2; omega
  have hgt : univ.filter (fun k : Fin A => ¬ distCenter A k ≤ t) =
      univ.filter (fun k : Fin A => t < distCenter A k) := by
    ext k; simp only [mem_filter, mem_univ, true_and]; omega
  rw [hsplit, hgt, pow_add, Nat.sub_mul, one_mul]

private lemma card_diamondGood_general (A B R : ℕ)
    (hR : ∀ k : Fin A, distCenter A k < R)
    (hB : ∀ t < R, 2 * t ≤ B) :
    (DiamondGood A B).card =
      2 ^ B + ∑ t ∈ Finset.range R,
        (2 ^ (univ.filter (fun k : Fin A => distCenter A k = t)).card - 1) *
          2 ^ ((univ.filter (fun k : Fin A => t < distCenter A k)).card + 2 * t) := by
  let S0 := (DiamondGood A B).filter (fun p => ∀ k, p.1 k = false)
  let St (t : ℕ) := (DiamondGood A B).filter (fun p =>
    (∀ k, distCenter A k < t → p.1 k = false) ∧ (∃ k, distCenter A k = t ∧ p.1 k = true))
  have hpart : DiamondGood A B = S0 ∪ (Finset.range R).biUnion St := by
    ext p
    simp only [S0, St, mem_union, mem_filter, mem_biUnion, mem_range]
    constructor
    · intro hp
      by_cases hall : ∀ k, p.1 k = false
      · left; exact ⟨hp, hall⟩
      · right
        push Not at hall
        let T := (univ.filter (fun k : Fin A => p.1 k = true)).image (distCenter A)
        have hTne : T.Nonempty := by
          obtain ⟨k, hk⟩ := hall
          have hkt : p.1 k = true := by cases h : p.1 k <;> simp_all
          exact ⟨distCenter A k, mem_image.mpr ⟨k, by simp [hkt], rfl⟩⟩
        let t := T.min' hTne
        have htmem : t ∈ T := Finset.min'_mem T hTne
        obtain ⟨k0, hk0, hdk0⟩ := mem_image.mp htmem
        simp only [mem_filter, mem_univ, true_and] at hk0
        refine ⟨t, hdk0 ▸ hR k0, hp, ?_, k0, hdk0, hk0⟩
        intro k hdk
        by_contra hne
        have hkt : p.1 k = true := by cases h : p.1 k <;> simp_all
        have hle : t ≤ distCenter A k := Finset.min'_le T _ (mem_image.mpr ⟨k, by simp [hkt], rfl⟩)
        omega
    · rintro (⟨hp, _⟩ | ⟨_, _, hp, _⟩) <;> exact hp
  rw [hpart, Finset.card_union_of_disjoint, Finset.card_biUnion]
  · have hc0 : S0.card = 2 ^ B := by
      have hbij : S0.card = (univ : Finset (Fin B → Bool)).card := by
        refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro p1 hp1 p2 hp2 heq
          simp only [S0, mem_filter] at hp1 hp2
          ext k
          · rw [hp1.2 k, hp2.2 k]
          · exact congrFun heq k
        · intro v _
          refine ⟨(fun _ => false, v), ?_, rfl⟩
          simp [S0, DiamondGood]
      rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [hc0]
    congr 1
    apply Finset.sum_congr rfl
    intro t ht
    simp only [mem_range] at ht
    let U := univ.filter (fun u : Fin A → Bool =>
      (∀ k, distCenter A k < t → u k = false) ∧ (∃ k, distCenter A k = t ∧ u k = true))
    let V := univ.filter (fun v : Fin B → Bool =>
      ∀ m : Fin B, t ≤ m.val → m.val + t < B → v m = false)
    have hprod : St t = U ×ˢ V := by
      ext ⟨u, v⟩
      simp only [St, U, V, DiamondGood, mem_filter, mem_product, mem_univ, true_and]
      constructor
      · rintro ⟨hgood, hlt, k0, hdk0, huk0⟩
        refine ⟨⟨hlt, k0, hdk0, huk0⟩, fun m hm1 hm2 => ?_⟩
        exact hgood k0 m huk0 (hdk0.symm ▸ hm1) (hdk0.symm ▸ hm2)
      · rintro ⟨⟨hlt, k0, hdk0, huk0⟩, hv⟩
        refine ⟨?_, hlt, k0, hdk0, huk0⟩
        intro k m huk hm1 hm2
        have htk : t ≤ distCenter A k := by
          by_contra hlt'
          have := hlt k (by omega)
          rw [huk] at this; cases this
        exact hv m (by omega) (by omega)
    rw [hprod, Finset.card_product, card_u_min_dist t]
    have hV : V.card = 2 ^ (2 * t) := by
      have h1 : V = univ.filter (fun v : Fin B → Bool =>
          ∀ m : Fin B, (t ≤ m.val ∧ m.val + t < B) → v m = false) := by
        ext v; simp [V]
      rw [h1, card_fin_bool_subset, card_interval_complement B t (hB t ht)]
    rw [hV, mul_assoc, ← pow_add]
  · intro t1 _ t2 _ hne
    change Disjoint (St t1) (St t2)
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [St, mem_filter] at h1 h2
    obtain ⟨k1, hdk1, huk1⟩ := h1.2.2
    obtain ⟨k2, hdk2, huk2⟩ := h2.2.2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := h2.2.1 k1 (by omega); rw [huk1] at this; cases this
    · have := h1.2.1 k2 (by omega); rw [huk2] at this; cases this
  · rw [Finset.disjoint_left]
    intro p h0 hu
    simp only [S0, St, mem_filter, mem_biUnion, mem_range] at h0 hu
    obtain ⟨_, _, _, _, k, _, huk⟩ := hu
    have := h0.2 k; rw [huk] at this; cases this

private lemma card_diamondGood_even (r B : ℕ) (hB : 2 * r ≤ B + 2) :
    (DiamondGood (2 * r) B).card =
      if r = 0 then 2 ^ B else 2 ^ B + 3 * r * 2 ^ (2 * r - 2) := by
  by_cases hr : r = 0
  · subst hr
    simp only [mul_zero, ↓reduceIte]
    have := card_diamondGood_general 0 B 0 (fun k => k.elim0) (fun t ht => by omega)
    simpa using this
  · simp only [hr, ↓reduceIte]
    have hcard := card_diamondGood_general (2 * r) B r
      (fun k => by
        unfold distCenter
        simp only [Nat.mul_mod_right, ↓reduceIte, show 2 * r / 2 = r by omega]
        split_ifs <;> omega)
      (fun t ht => by omega)
    rw [hcard]
    congr 1
    have hterm : ∀ t ∈ Finset.range r,
        (2 ^ (univ.filter (fun k : Fin (2 * r) => distCenter (2 * r) k = t)).card - 1) *
          2 ^ ((univ.filter (fun k : Fin (2 * r) => t < distCenter (2 * r) k)).card + 2 * t) =
          3 * 2 ^ (2 * r - 2) := by
      intro t ht
      simp only [mem_range] at ht
      have heq2 : (univ.filter (fun k : Fin (2 * r) => distCenter (2 * r) k = t)).card = 2 := by
        have hset : univ.filter (fun k : Fin (2 * r) => distCenter (2 * r) k = t) =
            {⟨r - 1 - t, by omega⟩, ⟨r + t, by omega⟩} := by
          ext k
          simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff,
            distCenter, Nat.mul_mod_right, ↓reduceIte, show 2 * r / 2 = r by omega]
          split_ifs <;> omega
        rw [hset, Finset.card_pair]
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      have hgt : (univ.filter (fun k : Fin (2 * r) => t < distCenter (2 * r) k)).card =
          2 * (r - 1 - t) := by
        have hset : univ.filter (fun k : Fin (2 * r) => t < distCenter (2 * r) k) =
            univ.filter (fun k : Fin (2 * r) => k.val < r - 1 - t) ∪
            univ.filter (fun k : Fin (2 * r) => r + t < k.val) := by
          ext k
          simp only [mem_filter, mem_union, mem_univ, true_and,
            distCenter, Nat.mul_mod_right, ↓reduceIte, show 2 * r / 2 = r by omega]
          split_ifs <;> omega
        rw [hset, Finset.card_union_of_disjoint]
        · have hc1 : (univ.filter (fun k : Fin (2 * r) => k.val < r - 1 - t)).card = r - 1 - t := by
            have : (univ.filter (fun k : Fin (2 * r) => k.val < r - 1 - t)).card =
                (Finset.range (r - 1 - t)).card := by
              refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
              · intro k hk; simp only [mem_filter, mem_univ, true_and] at hk; simp [hk]
              · intro k1 _ k2 _ h; exact Fin.ext h
              · intro x hx; simp only [mem_range] at hx
                exact ⟨⟨x, by omega⟩, by simp [hx], rfl⟩
            rw [this, Finset.card_range]
          have hc2 : (univ.filter (fun k : Fin (2 * r) => r + t < k.val)).card = r - 1 - t := by
            have : (univ.filter (fun k : Fin (2 * r) => r + t < k.val)).card =
                (Finset.range (r - 1 - t)).card := by
              refine Finset.card_bij (fun k _ => k.val - (r + t + 1)) ?_ ?_ ?_
              · intro k hk; simp only [mem_filter, mem_univ, true_and] at hk; simp; omega
              · intro k1 hk1 k2 hk2 h
                simp only [mem_filter, mem_univ, true_and] at hk1 hk2
                exact Fin.ext (by omega)
              · intro x hx; simp only [mem_range] at hx
                exact ⟨⟨r + t + 1 + x, by omega⟩, by simp; omega, by dsimp only; omega⟩
            rw [this, Finset.card_range]
          rw [hc1, hc2]; omega
        · rw [Finset.disjoint_left]; intro k h1 h2
          simp only [mem_filter, mem_univ, true_and] at h1 h2; omega
      rw [heq2, hgt]
      have hexp : 2 * (r - 1 - t) + 2 * t = 2 * r - 2 := by omega
      rw [hexp]
      norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]
    ring

private lemma card_diamondGood_odd (r B : ℕ) (hB : 2 * r ≤ B) :
    (DiamondGood (2 * r + 1) B).card = 2 ^ B + (3 * r + 1) * 2 ^ (2 * r) := by
  have hcard := card_diamondGood_general (2 * r + 1) B (r + 1)
    (fun k => by
      unfold distCenter
      simp only [show (2 * r + 1) % 2 ≠ 0 by omega, ↓reduceIte, show (2 * r + 1) / 2 = r by omega]
      split_ifs <;> omega)
    (fun t ht => by omega)
  rw [hcard]
  congr 1
  rw [Finset.sum_range_succ']
  have h0 : (2 ^ (univ.filter (fun k : Fin (2 * r + 1) => distCenter (2 * r + 1) k = 0)).card - 1) *
      2 ^ ((univ.filter (fun k : Fin (2 * r + 1) => 0 < distCenter (2 * r + 1) k)).card + 2 * 0) =
      2 ^ (2 * r) := by
    have heq1 : (univ.filter (fun k : Fin (2 * r + 1) => distCenter (2 * r + 1) k = 0)).card = 1 := by
      have hset : univ.filter (fun k : Fin (2 * r + 1) => distCenter (2 * r + 1) k = 0) =
          {⟨r, by omega⟩} := by
        ext k
        simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff,
          distCenter, show (2 * r + 1) % 2 ≠ 0 by omega, ↓reduceIte,
          show (2 * r + 1) / 2 = r by omega]
        split_ifs <;> omega
      rw [hset, Finset.card_singleton]
    have hgt0 : (univ.filter (fun k : Fin (2 * r + 1) => 0 < distCenter (2 * r + 1) k)).card = 2 * r := by
      have hset : univ.filter (fun k : Fin (2 * r + 1) => 0 < distCenter (2 * r + 1) k) =
          univ.erase ⟨r, by omega⟩ := by
        ext k
        simp only [mem_filter, mem_univ, true_and, mem_erase, ne_eq, Fin.ext_iff, Fin.val_mk,
          distCenter, show (2 * r + 1) % 2 ≠ 0 by omega, ↓reduceIte,
          show (2 * r + 1) / 2 = r by omega]
        by_cases hk : k.val = r
        · simp [hk]
        · constructor
          · intro _; exact ⟨hk, trivial⟩
          · intro _; split_ifs <;> omega
      rw [hset, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    rw [heq1, hgt0]
    simp
  rw [h0]
  have hterm : ∀ t ∈ Finset.range r,
      (2 ^ (univ.filter (fun k : Fin (2 * r + 1) => distCenter (2 * r + 1) k = t + 1)).card - 1) *
        2 ^ ((univ.filter (fun k : Fin (2 * r + 1) => t + 1 < distCenter (2 * r + 1) k)).card + 2 * (t + 1)) =
        3 * 2 ^ (2 * r) := by
    intro t ht
    simp only [mem_range] at ht
    have heq2 : (univ.filter (fun k : Fin (2 * r + 1) => distCenter (2 * r + 1) k = t + 1)).card = 2 := by
      have hset : univ.filter (fun k : Fin (2 * r + 1) => distCenter (2 * r + 1) k = t + 1) =
          {⟨r - (t + 1), by omega⟩, ⟨r + (t + 1), by omega⟩} := by
        ext k
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff,
          distCenter, show (2 * r + 1) % 2 ≠ 0 by omega, ↓reduceIte,
          show (2 * r + 1) / 2 = r by omega]
        split_ifs <;> omega
      rw [hset, Finset.card_pair]
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
    have hgt : (univ.filter (fun k : Fin (2 * r + 1) => t + 1 < distCenter (2 * r + 1) k)).card =
        2 * (r - 1 - t) := by
      have hset : univ.filter (fun k : Fin (2 * r + 1) => t + 1 < distCenter (2 * r + 1) k) =
          univ.filter (fun k : Fin (2 * r + 1) => k.val < r - 1 - t) ∪
          univ.filter (fun k : Fin (2 * r + 1) => r + t + 1 < k.val) := by
        ext k
        simp only [mem_filter, mem_union, mem_univ, true_and,
          distCenter, show (2 * r + 1) % 2 ≠ 0 by omega, ↓reduceIte,
          show (2 * r + 1) / 2 = r by omega]
        split_ifs <;> omega
      rw [hset, Finset.card_union_of_disjoint]
      · have hc1 : (univ.filter (fun k : Fin (2 * r + 1) => k.val < r - 1 - t)).card = r - 1 - t := by
          have : (univ.filter (fun k : Fin (2 * r + 1) => k.val < r - 1 - t)).card =
              (Finset.range (r - 1 - t)).card := by
            refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
            · intro k hk; simp only [mem_filter, mem_univ, true_and] at hk; simp [hk]
            · intro k1 _ k2 _ h; exact Fin.ext h
            · intro x hx; simp only [mem_range] at hx
              exact ⟨⟨x, by omega⟩, by simp [hx], rfl⟩
          rw [this, Finset.card_range]
        have hc2 : (univ.filter (fun k : Fin (2 * r + 1) => r + t + 1 < k.val)).card = r - 1 - t := by
          have : (univ.filter (fun k : Fin (2 * r + 1) => r + t + 1 < k.val)).card =
              (Finset.range (r - 1 - t)).card := by
            refine Finset.card_bij (fun k _ => k.val - (r + t + 2)) ?_ ?_ ?_
            · intro k hk; simp only [mem_filter, mem_univ, true_and] at hk; simp; omega
            · intro k1 hk1 k2 hk2 h
              simp only [mem_filter, mem_univ, true_and] at hk1 hk2
              exact Fin.ext (by omega)
            · intro x hx; simp only [mem_range] at hx
              exact ⟨⟨r + t + 2 + x, by omega⟩, by simp; omega, by dsimp only; omega⟩
          rw [this, Finset.card_range]
        rw [hc1, hc2]; omega
      · rw [Finset.disjoint_left]; intro k h1 h2
        simp only [mem_filter, mem_univ, true_and] at h1 h2; omega
    rw [heq2, hgt]
    have hexp : 2 * (r - 1 - t) + 2 * (t + 1) = 2 * r := by omega
    rw [hexp]
    norm_num
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

-- Reconstruct bit sequence from initial bit and adjacent-equality bits
private def reconBits : ∀ (L : ℕ), Fin 2 → (Fin (L - 1) → Bool) → (Fin L → Fin 2)
  | 0, _, _, i => i.elim0
  | 1, x0, _, _ => x0
  | L + 2, x0, u, i =>
    if h : i.val = 0 then x0
    else
      let prev := reconBits (L + 1) x0 (fun j => u ⟨j.val, by omega⟩) ⟨i.val - 1, by omega⟩
      if u ⟨i.val - 1, by omega⟩ then prev else 1 - prev

private lemma reconBits_zero {L : ℕ} (hL : 1 ≤ L) (x0 : Fin 2) (u : Fin (L - 1) → Bool) :
    reconBits L x0 u ⟨0, by omega⟩ = x0 := by
  rcases L with _ | _ | L'
  · omega
  · rfl
  · simp [reconBits]

private lemma reconBits_succ {L : ℕ} (x0 : Fin 2) (u : Fin (L - 1) → Bool)
    (i : ℕ) (hi : i + 1 < L) :
    reconBits L x0 u ⟨i + 1, hi⟩ =
      if u ⟨i, by omega⟩ then reconBits L x0 u ⟨i, by omega⟩
      else 1 - reconBits L x0 u ⟨i, by omega⟩ := by
  induction L generalizing i with
  | zero => omega
  | succ L' ih =>
    rcases L' with _ | L''
    · omega
    · simp only [reconBits, show i + 1 ≠ 0 by omega, ↓reduceDIte, Nat.add_sub_cancel]
      by_cases hi0 : i = 0
      · subst hi0
        rw [reconBits_zero (by omega)]
        simp only [reconBits, ↓reduceDIte]
      · have h1 := ih (fun j => u ⟨j.val, by omega⟩) (i - 1) (by omega)
        have hidx : (⟨i - 1 + 1, by omega⟩ : Fin (L'' + 1)) = ⟨i, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hidx] at h1
        simp only [hi0, ↓reduceDIte]
        rw [h1]

private lemma fin2_ne_one_sub (x : Fin 2) : x ≠ 1 - x := by
  fin_cases x <;> decide

private lemma fin2_eq_or_one_sub (x y : Fin 2) : y = x ∨ y = 1 - x := by
  fin_cases x <;> fin_cases y <;> decide

private lemma reconBits_adj_eq {L : ℕ} (x0 : Fin 2) (u : Fin (L - 1) → Bool)
    (i : ℕ) (hi : i + 1 < L) :
    (reconBits L x0 u ⟨i, by omega⟩ = reconBits L x0 u ⟨i + 1, hi⟩) ↔ u ⟨i, by omega⟩ = true := by
  rw [reconBits_succ x0 u i hi]
  cases hu : u ⟨i, by omega⟩
  · simp [fin2_ne_one_sub]
  · simp

private lemma reconBits_eq_of_eq {L : ℕ} (hL : 1 ≤ L) (f : Fin L → Fin 2) :
    reconBits L (f ⟨0, by omega⟩)
      (fun j => decide (f ⟨j.val, by omega⟩ = f ⟨j.val + 1, by omega⟩)) = f := by
  funext ⟨i, hi⟩
  induction i with
  | zero => exact reconBits_zero hL _ _
  | succ i' ih =>
    rw [reconBits_succ _ _ i' hi, ih (by omega)]
    by_cases heq : f ⟨i', by omega⟩ = f ⟨i' + 1, hi⟩
    · simp [heq]
    · simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte]
      rcases fin2_eq_or_one_sub (f ⟨i', by omega⟩) (f ⟨i' + 1, hi⟩) with h | h
      · exact (heq h.symm).elim
      · exact h.symm

-- Helper: clean coordinate reconstruction for any q ∈ {0, 1}
private lemma diamond_coord_exists (q n : ℕ) (hq : q = 0 ∨ q = 1) (hn : 1 ≤ n)
    (k : Fin (numD q n - 1)) (m : Fin (numS q n - 1))
    (h1 : distCenter (numD q n - 1) k ≤ m.val)
    (h2 : m.val + distCenter (numD q n - 1) k < numS q n - 1) :
    ∃ i j : ℕ, i < n ∧ j < n ∧ (i + j) % 2 ≠ q % 2 ∧
      i + n - j - 1 = 2 * k.val + (n + q) % 2 ∧
      i + j = 2 * m.val + (1 - q) := by
  have hk := k.isLt
  have hm := m.isLt
  unfold distCenter at h1 h2
  unfold numD at h1 h2 hk
  unfold numS at h2 hm
  rcases hq with rfl | rfl
  · rcases Nat.even_or_odd n with ⟨r, hr⟩ | ⟨r, hr⟩
    · subst hr
      have hdiv : (r + r) / 2 = r := by omega
      have hmod1 : (r + r + 0) % 2 = 0 := by omega
      have hmod2 : (r + r) % 2 = 0 := by omega
      simp only [hmod1, Nat.sub_zero, Nat.add_sub_cancel, hmod2, ↓reduceIte, hdiv] at h1 h2 hk hm
      refine ⟨m.val + k.val + 1 - r, m.val + r - k.val, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (split_ifs at h1 h2 <;> omega)
    · subst hr
      have hdiv : (2 * r) / 2 = r := by omega
      have hmod1 : (2 * r + 1 + 0) % 2 = 1 := by omega
      have hmod2 : (2 * r) % 2 = 0 := by omega
      simp only [hmod1, Nat.add_sub_cancel, hmod2, ↓reduceIte, hdiv] at h1 h2 hk hm
      refine ⟨m.val + k.val + 1 - r, m.val + r - k.val, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (split_ifs at h1 h2 <;> omega)
  · rcases Nat.even_or_odd n with ⟨r, hr⟩ | ⟨r, hr⟩
    · subst hr
      have hdiv : (r + r - 1) / 2 = r - 1 := by omega
      have hmod1 : (r + r + 1) % 2 = 1 := by omega
      have hmod2 : (r + r - 1) % 2 = 1 := by omega
      simp only [hmod1, Nat.add_sub_cancel, hmod2, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte,
        hdiv] at h1 h2 hk hm
      refine ⟨m.val + k.val + 1 - r, m.val + r - 1 - k.val, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (split_ifs at h1 h2 <;> omega)
    · subst hr
      have hdiv : (2 * r + 1) / 2 = r := by omega
      have hmod1 : (2 * r + 1 + 1) % 2 = 0 := by omega
      have hmod2 : (2 * r + 1) % 2 = 1 := by omega
      simp only [hmod1, Nat.sub_zero, Nat.add_sub_cancel, hmod2, show (1 : ℕ) ≠ 0 by decide,
        ↓reduceIte, hdiv] at h1 h2 hk hm
      refine ⟨m.val + k.val - r, m.val + r - k.val, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (split_ifs at h1 h2 <;> omega)

private lemma diamond_coord_only_if (q n : ℕ) (hq : q = 0 ∨ q = 1) (hn : 1 ≤ n)
    (k : Fin (numD q n - 1)) (m : Fin (numS q n - 1))
    (i j : ℕ) (hi : i < n) (hj : j < n) (hpar : (i + j) % 2 ≠ q % 2)
    (hdk : i + n - j - 1 = 2 * k.val + (n + q) % 2)
    (hsm : i + j = 2 * m.val + (1 - q)) :
    distCenter (numD q n - 1) k ≤ m.val ∧
      m.val + distCenter (numD q n - 1) k < numS q n - 1 := by
  have hk := k.isLt
  have hm := m.isLt
  unfold distCenter numD numS at *
  rcases hq with rfl | rfl
  · rcases Nat.even_or_odd n with ⟨r, hr⟩ | ⟨r, hr⟩
    · subst hr
      have hdiv : (r + r) / 2 = r := by omega
      have hmod1 : (r + r + 0) % 2 = 0 := by omega
      have hmod2 : (r + r) % 2 = 0 := by omega
      simp only [hmod1, Nat.sub_zero, Nat.add_sub_cancel, hmod2, ↓reduceIte, hdiv] at *
      split_ifs <;> omega
    · subst hr
      have hdiv : (2 * r) / 2 = r := by omega
      have hmod1 : (2 * r + 1 + 0) % 2 = 1 := by omega
      have hmod2 : (2 * r) % 2 = 0 := by omega
      simp only [hmod1, Nat.add_sub_cancel, hmod2, ↓reduceIte, hdiv] at *
      split_ifs <;> omega
  · rcases Nat.even_or_odd n with ⟨r, hr⟩ | ⟨r, hr⟩
    · subst hr
      have hdiv : (r + r - 1) / 2 = r - 1 := by omega
      have hmod1 : (r + r + 1) % 2 = 1 := by omega
      have hmod2 : (r + r - 1) % 2 = 1 := by omega
      simp only [hmod1, Nat.add_sub_cancel, hmod2, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte,
        hdiv] at *
      split_ifs <;> omega
    · subst hr
      have hdiv : (2 * r + 1) / 2 = r := by omega
      have hmod1 : (2 * r + 1 + 1) % 2 = 0 := by omega
      have hmod2 : (2 * r + 1) % 2 = 1 := by omega
      simp only [hmod1, Nat.sub_zero, Nat.add_sub_cancel, hmod2, show (1 : ℕ) ≠ 0 by decide,
        ↓reduceIte, hdiv] at *
      split_ifs <;> omega

private lemma isP_const_diag {q n : ℕ} (M : Fin (n + 1) → Fin (n + 1) → Fin 2)
    (hM : IsP q n M) :
    (∀ (i j : ℕ) (hi : i < n) (hj : j < n), (i + j) % 2 = q % 2 →
      M ⟨i, by omega⟩ ⟨j, by omega⟩ = M ⟨i + 1, by omega⟩ ⟨j + 1, by omega⟩ ∧
      M ⟨i, by omega⟩ ⟨j + 1, by omega⟩ = M ⟨i + 1, by omega⟩ ⟨j, by omega⟩) := by
  intro i j hi hj hpar
  have hne1 : cw M i j ≠ 1 := by
    intro h1; exact (hM i j hi hj).mp h1 hpar
  rw [cw_eq_cw4 M hi hj, cw4_ne_one_iff] at hne1
  exact hne1

open Classical in
private lemma card_isP (q n : ℕ) (hq : q = 0 ∨ q = 1) (hn : 1 ≤ n) :
    (univ.filter (fun M : Fin (n + 1) → Fin (n + 1) → Fin 2 => IsP q n M)).card =
      4 * (DiamondGood (numD q n - 1) (numS q n - 1)).card := by
  have hnumD : 1 ≤ numD q n := by unfold numD; omega
  have hnumS : 1 ≤ numS q n := by unfold numS; omega
  -- Biject IsP q n M with (Fin 2 × Fin 2) × DiamondGood (numD q n - 1) (numS q n - 1)
  let T := (univ : Finset (Fin 2 × Fin 2)) ×ˢ DiamondGood (numD q n - 1) (numS q n - 1)
  have hTcard : T.card = 4 * (DiamondGood (numD q n - 1) (numS q n - 1)).card := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  rw [← hTcard]
  -- Map T → IsP q n M directly via reconBits!
  let buildM (x : (Fin 2 × Fin 2) × ((Fin (numD q n - 1) → Bool) × (Fin (numS q n - 1) → Bool))) :
      Fin (n + 1) → Fin (n + 1) → Fin 2 :=
    let fa := reconBits (numD q n) x.1.1 x.2.1
    let fb := reconBits (numS q n) x.1.2 x.2.2
    fun i j =>
      if h : (i.val + j.val) % 2 = q % 2 then
        fa ⟨(i.val + n - j.val - (n + q) % 2) / 2, by unfold numD; omega⟩
      else
        fb ⟨(i.val + j.val - (1 - q)) / 2, by unfold numS; omega⟩
  symm
  refine Finset.card_bij (fun x _ => buildM x) ?_ ?_ ?_
  · -- Maps into IsP q n M
    intro x hx
    simp only [T, mem_product, mem_univ, true_and, DiamondGood, mem_filter] at hx
    simp only [mem_filter, mem_univ, true_and]
    intro i j hi hj
    rw [cw_eq_cw4 _ hi hj]
    by_cases hpar : (i + j) % 2 = q % 2
    · -- Even-type square: cw ≠ 1
      have hpar_op : (i + (j + 1)) % 2 ≠ q % 2 := by omega
      have hpar_op2 : (i + 1 + j) % 2 ≠ q % 2 := by omega
      have hpar_same : (i + 1 + (j + 1)) % 2 = q % 2 := by omega
      suffices hne : cw4 (buildM x ⟨i, by omega⟩ ⟨j, by omega⟩)
                         (buildM x ⟨i, by omega⟩ ⟨j + 1, by omega⟩)
                         (buildM x ⟨i + 1, by omega⟩ ⟨j + 1, by omega⟩)
                         (buildM x ⟨i + 1, by omega⟩ ⟨j, by omega⟩) ≠ 1 by
        constructor
        · intro h1; exact (hne h1).elim
        · intro h2; exact (h2 hpar).elim
      rw [cw4_ne_one_iff]
      simp only [buildM, hpar, hpar_op, hpar_op2, hpar_same, ↓reduceDIte]
      constructor
      · congr 1; apply Fin.ext; dsimp only; omega
      · congr 1; apply Fin.ext; dsimp only; omega
    · -- Odd-type square: cw = 1
      have hpar_same : (i + 1 + (j + 1)) % 2 ≠ q % 2 := by omega
      have hpar_op : (i + (j + 1)) % 2 = q % 2 := by omega
      have hpar_op2 : (i + 1 + j) % 2 = q % 2 := by omega
      suffices heq1 : cw4 (buildM x ⟨i, by omega⟩ ⟨j, by omega⟩)
                          (buildM x ⟨i, by omega⟩ ⟨j + 1, by omega⟩)
                          (buildM x ⟨i + 1, by omega⟩ ⟨j + 1, by omega⟩)
                          (buildM x ⟨i + 1, by omega⟩ ⟨j, by omega⟩) = 1 by
        exact ⟨fun _ => hpar, fun _ => heq1⟩
      rw [cw4_eq_one_iff]
      simp only [buildM, hpar, hpar_op, hpar_op2, hpar_same, ↓reduceDIte]
      let kIdx : Fin (numD q n - 1) := ⟨(i + n - j - 1 - (n + q) % 2) / 2, by unfold numD; omega⟩
      let mIdx : Fin (numS q n - 1) := ⟨(i + j - (1 - q)) / 2, by unfold numS; omega⟩
      have hdk : i + n - j - 1 = 2 * kIdx.val + (n + q) % 2 := by
        dsimp only [kIdx]; rcases hq with rfl | rfl <;> omega
      have hsm : i + j = 2 * mIdx.val + (1 - q) := by
        dsimp only [mIdx]; rcases hq with rfl | rfl <;> omega
      have hcond := diamond_coord_only_if q n hq hn kIdx mIdx i j hi hj hpar hdk hsm
      have hm_eq1 : (⟨(i + j - (1 - q)) / 2, by unfold numS; omega⟩ : Fin (numS q n)) =
          ⟨mIdx.val, by omega⟩ := Fin.ext (by dsimp only [mIdx])
      have hm_eq2 : (⟨(i + 1 + (j + 1) - (1 - q)) / 2, by unfold numS; omega⟩ : Fin (numS q n)) =
          ⟨mIdx.val + 1, by omega⟩ := Fin.ext (by dsimp only [mIdx]; omega)
      have hk_eq1 : (⟨(i + n - (j + 1) - (n + q) % 2) / 2, by unfold numD; omega⟩ : Fin (numD q n)) =
          ⟨kIdx.val, by omega⟩ := Fin.ext (by dsimp only [kIdx]; omega)
      have hk_eq2 : (⟨(i + 1 + n - j - (n + q) % 2) / 2, by unfold numD; omega⟩ : Fin (numD q n)) =
          ⟨kIdx.val + 1, by omega⟩ := Fin.ext (by dsimp only [kIdx]; omega)
      rw [hm_eq1, hm_eq2, hk_eq1, hk_eq2]
      by_contra hboth
      push Not at hboth
      have hv : x.2.2 mIdx = true := (reconBits_adj_eq x.1.2 x.2.2 mIdx.val (by omega)).mp hboth.1
      have hu : x.2.1 kIdx = true := (reconBits_adj_eq x.1.1 x.2.1 kIdx.val (by omega)).mp hboth.2
      have hbad := hx kIdx mIdx hu hcond.1 hcond.2
      rw [hv] at hbad; cases hbad
  · -- Injectivity of buildM
    intro x1 hx1 x2 hx2 hEq
    have hfa : reconBits (numD q n) x1.1.1 x1.2.1 = reconBits (numD q n) x2.1.1 x2.2.1 := by
      funext ⟨k, hk⟩
      -- Find a cell (i, j) with (i+j)%2 = q%2 and i + n - j = 2*k + (n + q)%2
      let d := 2 * k + (n + q) % 2
      have hd : d ≤ 2 * n := by unfold numD at hk; omega
      let i : ℕ := if d ≤ n then 0 else d - n
      let j : ℕ := if d ≤ n then n - d else 0
      have hi : i < n + 1 := by dsimp only [i]; split_ifs <;> omega
      have hj : j < n + 1 := by dsimp only [j]; split_ifs <;> omega
      have hpar : (i + j) % 2 = q % 2 := by
        dsimp only [i, j, d]; rcases hq with rfl | rfl <;> (split_ifs <;> omega)
      have hval := congrFun (congrFun hEq ⟨i, hi⟩) ⟨j, hj⟩
      simp only [buildM, hpar, ↓reduceDIte] at hval
      have hidx : (⟨(i + n - j - (n + q) % 2) / 2, by unfold numD; omega⟩ : Fin (numD q n)) =
          ⟨k, hk⟩ := Fin.ext (by dsimp only [i, j, d]; split_ifs <;> omega)
      rwa [hidx] at hval
    have hfb : reconBits (numS q n) x1.1.2 x1.2.2 = reconBits (numS q n) x2.1.2 x2.2.2 := by
      funext ⟨m, hm⟩
      let s := 2 * m + (1 - q)
      have hs : s ≤ 2 * n := by unfold numS at hm; rcases hq with rfl | rfl <;> omega
      let i : ℕ := if s ≤ n then s else n
      let j : ℕ := if s ≤ n then 0 else s - n
      have hi : i < n + 1 := by dsimp only [i]; split_ifs <;> omega
      have hj : j < n + 1 := by dsimp only [j]; split_ifs <;> omega
      have hpar : (i + j) % 2 ≠ q % 2 := by
        dsimp only [i, j, s]; rcases hq with rfl | rfl <;> (split_ifs <;> omega)
      have hval := congrFun (congrFun hEq ⟨i, hi⟩) ⟨j, hj⟩
      simp only [buildM, hpar, ↓reduceDIte] at hval
      have hidx : (⟨(i + j - (1 - q)) / 2, by unfold numS; omega⟩ : Fin (numS q n)) =
          ⟨m, hm⟩ := Fin.ext (by dsimp only [i, j, s]; split_ifs <;> omega)
      rwa [hidx] at hval
    have ha0 : x1.1.1 = x2.1.1 := by
      have := congrFun hfa ⟨0, by omega⟩
      rwa [reconBits_zero hnumD, reconBits_zero hnumD] at this
    have hb0 : x1.1.2 = x2.1.2 := by
      have := congrFun hfb ⟨0, by omega⟩
      rwa [reconBits_zero hnumS, reconBits_zero hnumS] at this
    have hu : x1.2.1 = x2.2.1 := by
      funext k
      have h1 := reconBits_adj_eq x1.1.1 x1.2.1 k.val (by omega)
      have h2 := reconBits_adj_eq x2.1.1 x2.2.1 k.val (by omega)
      rw [hfa] at h1
      have hiff := h1.symm.trans h2
      cases a1 : x1.2.1 k <;> cases a2 : x2.2.1 k <;> simp_all
    have hv : x1.2.2 = x2.2.2 := by
      funext m
      have h1 := reconBits_adj_eq x1.1.2 x1.2.2 m.val (by omega)
      have h2 := reconBits_adj_eq x2.1.2 x2.2.2 m.val (by omega)
      rw [hfb] at h1
      have hiff := h1.symm.trans h2
      cases b1 : x1.2.2 m <;> cases b2 : x2.2.2 m <;> simp_all
    ext <;> simp [ha0, hb0, hu, hv]
  · -- Surjectivity of buildM onto IsP q n M
    intro M hM
    simp only [mem_filter, mem_univ, true_and] at hM
    have hdiag := isP_const_diag M hM
    -- Define fa on Fin (numD q n) and fb on Fin (numS q n) from boundary representatives
    let fa : Fin (numD q n) → Fin 2 := fun k =>
      let d := 2 * k.val + (n + q) % 2
      if h : d ≤ n then M ⟨0, by omega⟩ ⟨n - d, by omega⟩
      else M ⟨d - n, by have hk := k.isLt; unfold numD at hk; omega⟩ ⟨0, by omega⟩
    let fb : Fin (numS q n) → Fin 2 := fun m =>
      let s := 2 * m.val + (1 - q)
      if h : s ≤ n then M ⟨s, by omega⟩ ⟨0, by omega⟩
      else M ⟨n, by omega⟩ ⟨s - n, by have hm := m.isLt; unfold numS at hm; rcases hq with rfl | rfl <;> omega⟩
    -- Prove M i j = fa / fb everywhere by induction on min i j (for diag) and j (for anti-diag)
    have hM_fa : ∀ (i j : ℕ) (hi : i < n + 1) (hj : j < n + 1) (hpar : (i + j) % 2 = q % 2),
        M ⟨i, hi⟩ ⟨j, hj⟩ = fa ⟨(i + n - j - (n + q) % 2) / 2, by unfold numD; omega⟩ := by
      intro i
      induction i with
      | zero =>
        intro j _ hj hpar
        simp only [fa]
        have hd : 2 * ((0 + n - j - (n + q) % 2) / 2) + (n + q) % 2 = n - j := by
          rcases hq with rfl | rfl <;> omega
        simp only [hd, show n - j ≤ n by omega, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp only; omega
      | succ i' ih =>
        intro j hi hj hpar
        rcases j with _ | j'
        · simp only [fa]
          have hd : 2 * ((i' + 1 + n - 0 - (n + q) % 2) / 2) + (n + q) % 2 = i' + 1 + n := by
            rcases hq with rfl | rfl <;> omega
          simp only [hd, show ¬ i' + 1 + n ≤ n by omega, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only; omega
        · have hstep := (hdiag i' j' (by omega) (by omega) (by omega)).1
          rw [← hstep, ih j' (by omega) (by omega) (by omega)]
          congr 1; apply Fin.ext; dsimp only; omega
    have hM_fb : ∀ (i j : ℕ) (hi : i < n + 1) (hj : j < n + 1) (hpar : (i + j) % 2 ≠ q % 2),
        M ⟨i, hi⟩ ⟨j, hj⟩ = fb ⟨(i + j - (1 - q)) / 2, by unfold numS; omega⟩ := by
      intro i j
      suffices h : ∀ (t i j : ℕ) (hi : i < n + 1) (hj : j < n + 1),
          (i + j) % 2 ≠ q % 2 → min (n - i) j = t →
          M ⟨i, hi⟩ ⟨j, hj⟩ = fb ⟨(i + j - (1 - q)) / 2, by unfold numS; omega⟩ by
        intro hi hj hpar; exact h (min (n - i) j) i j hi hj hpar rfl
      intro t
      induction t with
      | zero =>
        intro i j hi hj hpar hmin
        have hcase : i = n ∨ j = 0 := by omega
        rcases hcase with hi_eq | hj_eq
        · simp only [fb, hi_eq]
          have hs : 2 * ((n + j - (1 - q)) / 2) + (1 - q) = n + j := by
            rcases hq with rfl | rfl <;> omega
          simp only [hs]
          by_cases hj0 : j = 0
          · simp only [hj0, add_zero, le_refl, ↓reduceDIte]
          · simp only [show ¬ n + j ≤ n by omega, ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp only; omega
        · simp only [fb, hj_eq]
          have hs : 2 * ((i + 0 - (1 - q)) / 2) + (1 - q) = i := by
            rcases hq with rfl | rfl <;> omega
          simp only [hs, show i ≤ n by omega, ↓reduceDIte]
      | succ t' ih =>
        intro i j hi hj hpar hmin
        have hi' : i < n := by omega
        have hj' : 1 ≤ j := by omega
        have hstep := (hdiag i (j - 1) hi' (by omega) (by omega)).2
        have hj_eq : (⟨j - 1 + 1, by omega⟩ : Fin (n + 1)) = ⟨j, hj⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hj_eq] at hstep
        rw [hstep, ih (i + 1) (j - 1) (by omega) (by omega) (by omega) (by omega)]
        congr 1; apply Fin.ext; dsimp only; omega
    let u : Fin (numD q n - 1) → Bool := fun k =>
      decide (fa ⟨k.val, by omega⟩ = fa ⟨k.val + 1, by omega⟩)
    let v : Fin (numS q n - 1) → Bool := fun m =>
      decide (fb ⟨m.val, by omega⟩ = fb ⟨m.val + 1, by omega⟩)
    refine ⟨((fa ⟨0, by omega⟩, fb ⟨0, by omega⟩), (u, v)), ?_, ?_⟩
    · simp only [T, mem_product, mem_univ, true_and, DiamondGood, mem_filter]
      intro k m huk h1 h2
      obtain ⟨i, j, hi, hj, hpar, hdk, hsm⟩ := diamond_coord_exists q n hq hn k m h1 h2
      have hcw1 : cw M i j = 1 := (hM i j hi hj).mpr hpar
      rw [cw_eq_cw4 M hi hj, cw4_eq_one_iff] at hcw1
      have ha_eq : fa ⟨k.val, by omega⟩ = fa ⟨k.val + 1, by omega⟩ := of_decide_eq_true huk
      have hne_m : fb ⟨m.val, by omega⟩ ≠ fb ⟨m.val + 1, by omega⟩ := by
        rcases hcw1 with hne_s | hne_d
        · rw [hM_fb i j (by omega) (by omega) hpar,
              hM_fb (i + 1) (j + 1) (by omega) (by omega) (by omega)] at hne_s
          have hm1 : (⟨(i + j - (1 - q)) / 2, by unfold numS; omega⟩ : Fin (numS q n)) =
              ⟨m.val, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hm2 : (⟨(i + 1 + (j + 1) - (1 - q)) / 2, by unfold numS; omega⟩ : Fin (numS q n)) =
              ⟨m.val + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rwa [hm1, hm2] at hne_s
        · exfalso
          apply hne_d
          rw [hM_fa i (j + 1) (by omega) (by omega) (by omega),
              hM_fa (i + 1) j (by omega) (by omega) (by omega)]
          have hk1 : (⟨(i + n - (j + 1) - (n + q) % 2) / 2, by unfold numD; omega⟩ : Fin (numD q n)) =
              ⟨k.val, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hk2 : (⟨(i + 1 + n - j - (n + q) % 2) / 2, by unfold numD; omega⟩ : Fin (numD q n)) =
              ⟨k.val + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hk1, hk2]; exact ha_eq
      simp [v, hne_m]
    · funext i j
      simp only [buildM]
      rw [reconBits_eq_of_eq hnumD fa, reconBits_eq_of_eq hnumS fb]
      by_cases hpar : (i.val + j.val) % 2 = q % 2
      · simp only [hpar, ↓reduceDIte]
        exact (hM_fa i.val j.val i.isLt j.isLt hpar).symm
      · simp only [hpar, ↓reduceDIte]
        exact (hM_fb i.val j.val i.isLt j.isLt hpar).symm

open Classical in
private lemma a_eq_even (r : ℕ) (hr : 1 ≤ r) :
    a (2 * r) = (6 * r + 4) * 4 ^ r := by
  have hn : 1 ≤ 2 * r := by omega
  unfold a
  rw [Set.ncard_eq_toFinset_card']
  have hset : {M : Fin (2 * r + 1) → Fin (2 * r + 1) → Fin 2 |
      (∀ i j, i < 2 * r → j + 1 < 2 * r → cw M i j ≠ cw M i (j + 1)) ∧
        (∀ i j, i + 1 < 2 * r → j < 2 * r → cw M i j ≠ cw M (i + 1) j)}.toFinset =
      univ.filter (fun M => IsP 0 (2 * r) M) ∪ univ.filter (fun M => IsP 1 (2 * r) M) := by
    ext M
    simp only [Set.mem_toFinset, Set.mem_setOf_eq, mem_union, mem_filter, mem_univ, true_and]
    exact valid_iff_isP hn M
  rw [hset, Finset.card_union_of_disjoint]
  · rw [card_isP 0 (2 * r) (Or.inl rfl) hn, card_isP 1 (2 * r) (Or.inr rfl) hn]
    have hD0 : numD 0 (2 * r) - 1 = 2 * r := by unfold numD; omega
    have hS0 : numS 0 (2 * r) - 1 = 2 * r - 1 := by unfold numS; omega
    have hD1 : numD 1 (2 * r) - 1 = 2 * (r - 1) + 1 := by unfold numD; omega
    have hS1 : numS 1 (2 * r) - 1 = 2 * r := by unfold numS; omega
    rw [hD0, hS0, hD1, hS1, card_diamondGood_even r (2 * r - 1) (by omega),
        card_diamondGood_odd (r - 1) (2 * r) (by omega)]
    simp only [show r ≠ 0 by omega, ↓reduceIte]
    have hpow1 : 4 * (2 ^ (2 * r - 1) + 3 * r * 2 ^ (2 * r - 2)) = (3 * r + 2) * 4 ^ r := by
      have h1 : 4 ^ r = 2 ^ (2 * r) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      have h2 : 2 ^ (2 * r) = 4 * 2 ^ (2 * r - 2) := by
        have : 2 * r = 2 + (2 * r - 2) := by omega
        conv_lhs => rw [this, pow_add]; norm_num
      have h3 : 4 * 2 ^ (2 * r - 1) = 2 * 2 ^ (2 * r) := by
        have : 2 * r = 1 + (2 * r - 1) := by omega
        conv_rhs => rw [this, pow_add]; norm_num
        ring
      rw [h1, mul_add, h3]
      calc
        2 * 2 ^ (2 * r) + 4 * (3 * r * 2 ^ (2 * r - 2))
            = 2 * 2 ^ (2 * r) + 3 * r * (4 * 2 ^ (2 * r - 2)) := by ring
        _ = 2 * 2 ^ (2 * r) + 3 * r * 2 ^ (2 * r) := by rw [← h2]
        _ = (3 * r + 2) * 2 ^ (2 * r) := by ring
    have hpow2 : 4 * (2 ^ (2 * r) + (3 * (r - 1) + 1) * 2 ^ (2 * (r - 1))) = (3 * r + 2) * 4 ^ r := by
      have h1 : 4 ^ r = 2 ^ (2 * r) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      have h2 : 2 ^ (2 * r) = 4 * 2 ^ (2 * (r - 1)) := by
        have : 2 * r = 2 + 2 * (r - 1) := by omega
        conv_lhs => rw [this, pow_add]; norm_num
      have h3 : 3 * (r - 1) + 1 + 4 = 3 * r + 2 := by omega
      rw [h1, mul_add]
      calc
        4 * 2 ^ (2 * r) + 4 * ((3 * (r - 1) + 1) * 2 ^ (2 * (r - 1)))
            = 4 * 2 ^ (2 * r) + (3 * (r - 1) + 1) * (4 * 2 ^ (2 * (r - 1))) := by ring
        _ = 4 * 2 ^ (2 * r) + (3 * (r - 1) + 1) * 2 ^ (2 * r) := by rw [← h2]
        _ = (3 * (r - 1) + 1 + 4) * 2 ^ (2 * r) := by ring
        _ = (3 * r + 2) * 2 ^ (2 * r) := by rw [h3]
    rw [hpow1, hpow2]; ring
  · rw [Finset.disjoint_left]; intro M h0 h1
    simp only [mem_filter, mem_univ, true_and] at h0 h1
    exact isP_disjoint hn M ⟨h0, h1⟩

open Classical in
private lemma a_eq_odd (r : ℕ) :
    a (2 * r + 1) = (15 * r + 16) * 4 ^ r := by
  have hn : 1 ≤ 2 * r + 1 := by omega
  unfold a
  rw [Set.ncard_eq_toFinset_card']
  have hset : {M : Fin (2 * r + 1 + 1) → Fin (2 * r + 1 + 1) → Fin 2 |
      (∀ i j, i < 2 * r + 1 → j + 1 < 2 * r + 1 → cw M i j ≠ cw M i (j + 1)) ∧
        (∀ i j, i + 1 < 2 * r + 1 → j < 2 * r + 1 → cw M i j ≠ cw M (i + 1) j)}.toFinset =
      univ.filter (fun M => IsP 0 (2 * r + 1) M) ∪ univ.filter (fun M => IsP 1 (2 * r + 1) M) := by
    ext M
    simp only [Set.mem_toFinset, Set.mem_setOf_eq, mem_union, mem_filter, mem_univ, true_and]
    exact valid_iff_isP hn M
  rw [hset, Finset.card_union_of_disjoint]
  · rw [card_isP 0 (2 * r + 1) (Or.inl rfl) hn, card_isP 1 (2 * r + 1) (Or.inr rfl) hn]
    have hD0 : numD 0 (2 * r + 1) - 1 = 2 * r := by unfold numD; omega
    have hS0 : numS 0 (2 * r + 1) - 1 = 2 * r := by unfold numS; omega
    have hD1 : numD 1 (2 * r + 1) - 1 = 2 * r + 1 := by unfold numD; omega
    have hS1 : numS 1 (2 * r + 1) - 1 = 2 * r + 1 := by unfold numS; omega
    rw [hD0, hS0, hD1, hS1, card_diamondGood_even r (2 * r) (by omega),
        card_diamondGood_odd r (2 * r + 1) (by omega)]
    have h1 : 4 ^ r = 2 ^ (2 * r) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    have hpow2 : 4 * (2 ^ (2 * r + 1) + (3 * r + 1) * 2 ^ (2 * r)) = (12 * r + 12) * 4 ^ r := by
      rw [h1, pow_succ]; ring
    by_cases hr : r = 0
    · subst hr; norm_num
    · simp only [hr, ↓reduceIte]
      have hpow1 : 4 * (2 ^ (2 * r) + 3 * r * 2 ^ (2 * r - 2)) = (3 * r + 4) * 4 ^ r := by
        have h2 : 2 ^ (2 * r) = 4 * 2 ^ (2 * r - 2) := by
          have : 2 * r = 2 + (2 * r - 2) := by omega
          conv_lhs => rw [this, pow_add]; norm_num
        rw [h1, mul_add]
        calc
          4 * 2 ^ (2 * r) + 4 * (3 * r * 2 ^ (2 * r - 2))
              = 4 * 2 ^ (2 * r) + 3 * r * (4 * 2 ^ (2 * r - 2)) := by ring
          _ = 4 * 2 ^ (2 * r) + 3 * r * 2 ^ (2 * r) := by rw [← h2]
          _ = (3 * r + 4) * 2 ^ (2 * r) := by ring
      rw [hpow1, hpow2]; ring
  · rw [Finset.disjoint_left]; intro M h0 h1
    simp only [mem_filter, mem_univ, true_and] at h0 h1
    exact isP_disjoint hn M ⟨h0, h1⟩

private lemma a_rec (n : ℕ) (hn : 5 ≤ n) :
    (a n : ℤ) = 8 * a (n - 2) - 16 * a (n - 4) := by
  rcases Nat.even_or_odd n with ⟨r, hr⟩ | ⟨r, hr⟩
  · have h2r : n = 2 * r := by omega
    subst h2r
    have hr3 : 3 ≤ r := by omega
    have h1 : 2 * r - 2 = 2 * (r - 1) := by omega
    have h2 : 2 * r - 4 = 2 * (r - 2) := by omega
    rw [h1, h2, a_eq_even r (by omega), a_eq_even (r - 1) (by omega),
        a_eq_even (r - 2) (by omega)]
    have he2 : r - 1 = (r - 2) + 1 := by omega
    have he1 : r = (r - 2) + 2 := by omega
    rw [he2, he1]
    push_cast
    ring
  · subst hr
    have hr2 : 2 ≤ r := by omega
    have h1 : 2 * r + 1 - 2 = 2 * (r - 1) + 1 := by omega
    have h2 : 2 * r + 1 - 4 = 2 * (r - 2) + 1 := by omega
    rw [h1, h2, a_eq_odd r, a_eq_odd (r - 1), a_eq_odd (r - 2)]
    have he2 : r - 1 = (r - 2) + 1 := by omega
    have he1 : r = (r - 2) + 2 := by omega
    rw [he2, he1]
    push_cast
    ring

private lemma gf_eq :
    (PowerSeries.mk fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) *
        ((1 - 2 * X) ^ 2 * (1 + 2 * X) ^ 2) =
      4 * X * (4 + 10 * X - X ^ 2 - 16 * X ^ 3) := by
  have hden : ((1 - 2 * X : PowerSeries ℤ) ^ 2 * (1 + 2 * X) ^ 2) =
      1 - C 8 * X ^ 2 + C 16 * X ^ 4 := by
    simp only [map_ofNat]; ring
  have hrhs : (4 * X * (4 + 10 * X - X ^ 2 - 16 * X ^ 3) : PowerSeries ℤ) =
      C 16 * X + C 40 * X ^ 2 - C 4 * X ^ 3 - C 64 * X ^ 4 := by
    simp only [map_ofNat]; ring
  rw [hden, hrhs]
  set F : PowerSeries ℤ := PowerSeries.mk fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)
  have hFmul : F * (1 - C 8 * X ^ 2 + C 16 * X ^ 4) =
      F - C 8 * (X ^ 2 * F) + C 16 * (X ^ 4 * F) := by ring
  rw [hFmul]
  have ha1 : a 1 = 16 := by simpa using a_eq_odd 0
  have ha2 : a 2 = 40 := by simpa using a_eq_even 1 le_rfl
  have ha3 : a 3 = 124 := by simpa using a_eq_odd 1
  have ha4 : a 4 = 256 := by simpa using a_eq_even 2 (by omega)
  ext n
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
  rcases n with _ | _ | _ | _ | _ | m
  · simp [F]
  · simp [F, ha1]
  · simp [F, ha2]
  · simp [F, ha1, ha3]
  · simp [F, ha2, ha4]
  · have hge5 : 5 ≤ m + 5 := by omega
    have hrec := a_rec (m + 5) hge5
    simp only [F, PowerSeries.coeff_mk,
      show m + 5 ≠ 0 by omega, show m + 5 ≠ 1 by omega, show m + 5 ≠ 2 by omega,
      show m + 5 ≠ 3 by omega, show m + 5 ≠ 4 by omega,
      show 2 ≤ m + 5 by omega, show 4 ≤ m + 5 by omega,
      show m + 5 - 2 ≠ 0 by omega, show m + 5 - 4 ≠ 0 by omega,
      ↓reduceIte, mul_zero, add_zero, sub_zero]
    linarith

end OMA.P_oeis_a205186

theorem OMA.solution : type_of% @OMA.S_oeis_a205186.main :=
  ⟨OMA.P_oeis_a205186.gf_eq, OMA.P_oeis_a205186.a_rec⟩
