import OMAStatements.S_oeis_a261952

namespace OMA.P_oeis_a261952

open PowerSeries OMA.S_oeis_a261952

private def overlapsB (t₁ t₂ : Tri) : Bool :=
  if t₁.up == t₂.up then
    let dx := t₂.x - t₁.x
    let dy := t₂.y - t₁.y
    (-1 ≤ dx && dx ≤ 1) && (-1 ≤ dy && dy ≤ 1) && (-1 ≤ dx + dy && dx + dy ≤ 1)
  else if t₁.up then
    let dx := t₂.x - t₁.x
    let dy := t₂.y - t₁.y
    0 < dx && 0 < dy && dx + dy < 4
  else
    let dx := t₁.x - t₂.x
    let dy := t₁.y - t₂.y
    0 < dx && 0 < dy && dx + dy < 4

private lemma overlaps_iff_overlapsB (t₁ t₂ : Tri) : overlaps t₁ t₂ ↔ overlapsB t₁ t₂ = true := by
  rcases t₁ with ⟨u₁, x₁, y₁⟩
  rcases t₂ with ⟨u₂, x₂, y₂⟩
  cases u₁ <;> cases u₂ <;> simp only [overlaps, inOpen, overlapsB, beq_self_eq_true,
    Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
    show (false == true) = false from rfl, show (true == false) = false from rfl]
  · constructor
    · rintro ⟨u, v, ⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩⟩
      have hx1 : x₂ - x₁ < 2 := by exact_mod_cast (show (x₂ : ℝ) - x₁ < 2 by linarith)
      have hx2 : x₁ - x₂ < 2 := by exact_mod_cast (show (x₁ : ℝ) - x₂ < 2 by linarith)
      have hy1 : y₂ - y₁ < 2 := by exact_mod_cast (show (y₂ : ℝ) - y₁ < 2 by linarith)
      have hy2 : y₁ - y₂ < 2 := by exact_mod_cast (show (y₁ : ℝ) - y₂ < 2 by linarith)
      have hs1 : (x₂ - x₁) + (y₂ - y₁) < 2 := by
        exact_mod_cast (show (x₂ : ℝ) - x₁ + (y₂ - y₁) < 2 by linarith)
      have hs2 : (x₁ - x₂) + (y₁ - y₂) < 2 := by
        exact_mod_cast (show (x₁ : ℝ) - x₂ + (y₁ - y₂) < 2 by linarith)
      omega
    · rintro ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, ⟨h5, h6⟩⟩
      refine ⟨((min x₁ x₂ : ℤ) : ℝ) - 1 / 3, ((min y₁ y₂ : ℤ) : ℝ) - 1 / 3, ?_, ?_⟩
      all_goals
        have hmx1 : ((min x₁ x₂ : ℤ) : ℝ) ≤ x₁ := by exact_mod_cast min_le_left x₁ x₂
        have hmx2 : ((min x₁ x₂ : ℤ) : ℝ) ≤ x₂ := by exact_mod_cast min_le_right x₁ x₂
        have hmy1 : ((min y₁ y₂ : ℤ) : ℝ) ≤ y₁ := by exact_mod_cast min_le_left y₁ y₂
        have hmy2 : ((min y₁ y₂ : ℤ) : ℝ) ≤ y₂ := by exact_mod_cast min_le_right y₁ y₂
        have hm1 : (x₁ : ℝ) + y₁ - 1 ≤ ((min x₁ x₂ : ℤ) : ℝ) + ((min y₁ y₂ : ℤ) : ℝ) := by
          exact_mod_cast (show x₁ + y₁ - 1 ≤ min x₁ x₂ + min y₁ y₂ by omega)
        have hm2 : (x₂ : ℝ) + y₂ - 1 ≤ ((min x₁ x₂ : ℤ) : ℝ) + ((min y₁ y₂ : ℤ) : ℝ) := by
          exact_mod_cast (show x₂ + y₂ - 1 ≤ min x₁ x₂ + min y₁ y₂ by omega)
        refine ⟨by linarith, by linarith, by linarith⟩
  · constructor
    · rintro ⟨u, v, ⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩⟩
      have hx : x₂ < x₁ := by exact_mod_cast (show (x₂ : ℝ) < x₁ by linarith)
      have hy : y₂ < y₁ := by exact_mod_cast (show (y₂ : ℝ) < y₁ by linarith)
      have hs : (x₁ - x₂) + (y₁ - y₂) < 4 := by
        exact_mod_cast (show (x₁ : ℝ) - x₂ + (y₁ - y₂) < 4 by linarith)
      omega
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨((x₁ + x₂ : ℤ) : ℝ) / 2, ((y₁ + y₂ : ℤ) : ℝ) / 2, ?_, ?_⟩
      all_goals
        have h1' : (0 : ℝ) < (x₁ : ℝ) - x₂ := by exact_mod_cast h1
        have h2' : (0 : ℝ) < (y₁ : ℝ) - y₂ := by exact_mod_cast h2
        have h3' : ((x₁ : ℝ) - x₂) + ((y₁ : ℝ) - y₂) < 4 := by exact_mod_cast h3
        push_cast
        refine ⟨by linarith, by linarith, by linarith⟩
  · constructor
    · rintro ⟨u, v, ⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩⟩
      have hx : x₁ < x₂ := by exact_mod_cast (show (x₁ : ℝ) < x₂ by linarith)
      have hy : y₁ < y₂ := by exact_mod_cast (show (y₁ : ℝ) < y₂ by linarith)
      have hs : (x₂ - x₁) + (y₂ - y₁) < 4 := by
        exact_mod_cast (show (x₂ : ℝ) - x₁ + (y₂ - y₁) < 4 by linarith)
      omega
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨((x₁ + x₂ : ℤ) : ℝ) / 2, ((y₁ + y₂ : ℤ) : ℝ) / 2, ?_, ?_⟩
      all_goals
        have h1' : (0 : ℝ) < (x₂ : ℝ) - x₁ := by exact_mod_cast h1
        have h2' : (0 : ℝ) < (y₂ : ℝ) - y₁ := by exact_mod_cast h2
        have h3' : ((x₂ : ℝ) - x₁) + ((y₂ : ℝ) - y₁) < 4 := by exact_mod_cast h3
        push_cast
        refine ⟨by linarith, by linarith, by linarith⟩
  · constructor
    · rintro ⟨u, v, ⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩⟩
      have hx1 : x₂ - x₁ < 2 := by exact_mod_cast (show (x₂ : ℝ) - x₁ < 2 by linarith)
      have hx2 : x₁ - x₂ < 2 := by exact_mod_cast (show (x₁ : ℝ) - x₂ < 2 by linarith)
      have hy1 : y₂ - y₁ < 2 := by exact_mod_cast (show (y₂ : ℝ) - y₁ < 2 by linarith)
      have hy2 : y₁ - y₂ < 2 := by exact_mod_cast (show (y₁ : ℝ) - y₂ < 2 by linarith)
      have hs1 : (x₂ - x₁) + (y₂ - y₁) < 2 := by
        exact_mod_cast (show (x₂ : ℝ) - x₁ + (y₂ - y₁) < 2 by linarith)
      have hs2 : (x₁ - x₂) + (y₁ - y₂) < 2 := by
        exact_mod_cast (show (x₁ : ℝ) - x₂ + (y₁ - y₂) < 2 by linarith)
      omega
    · rintro ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, ⟨h5, h6⟩⟩
      refine ⟨((max x₁ x₂ : ℤ) : ℝ) + 1 / 3, ((max y₁ y₂ : ℤ) : ℝ) + 1 / 3, ?_, ?_⟩
      all_goals
        have hmx1 : (x₁ : ℝ) ≤ ((max x₁ x₂ : ℤ) : ℝ) := by exact_mod_cast le_max_left x₁ x₂
        have hmx2 : (x₂ : ℝ) ≤ ((max x₁ x₂ : ℤ) : ℝ) := by exact_mod_cast le_max_right x₁ x₂
        have hmy1 : (y₁ : ℝ) ≤ ((max y₁ y₂ : ℤ) : ℝ) := by exact_mod_cast le_max_left y₁ y₂
        have hmy2 : (y₂ : ℝ) ≤ ((max y₁ y₂ : ℤ) : ℝ) := by exact_mod_cast le_max_right y₁ y₂
        have hm1 : ((max x₁ x₂ : ℤ) : ℝ) + ((max y₁ y₂ : ℤ) : ℝ) ≤ (x₁ : ℝ) + y₁ + 1 := by
          exact_mod_cast (show max x₁ x₂ + max y₁ y₂ ≤ x₁ + y₁ + 1 by omega)
        have hm2 : ((max x₁ x₂ : ℤ) : ℝ) + ((max y₁ y₂ : ℤ) : ℝ) ≤ (x₂ : ℝ) + y₂ + 1 := by
          exact_mod_cast (show max x₁ x₂ + max y₁ y₂ ≤ x₂ + y₂ + 1 by omega)
        refine ⟨by linarith, by linarith, by linarith⟩

/-- For even-coordinate triangles, `overlaps` reduces to equality. -/
private lemma overlaps_even_iff (t₁ t₂ : Tri)
    (h1x : t₁.x % 2 = 0) (h1y : t₁.y % 2 = 0) (h2x : t₂.x % 2 = 0) (h2y : t₂.y % 2 = 0) :
    overlaps t₁ t₂ ↔ t₁ = t₂ := by
  rw [overlaps_iff_overlapsB]
  rcases t₁ with ⟨u₁, x₁, y₁⟩
  rcases t₂ with ⟨u₂, x₂, y₂⟩
  simp only at h1x h1y h2x h2y
  cases u₁ <;> cases u₂ <;> simp only [overlapsB, beq_self_eq_true, Bool.false_eq_true,
    ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
    show (false == true) = false from rfl, show (true == false) = false from rfl,
    Tri.mk.injEq, true_and, false_and, iff_false]
  · constructor <;> intro h <;> omega
  · intro h; omega
  · constructor
    · intro h; omega
    · rintro ⟨h, _⟩; exact Bool.noConfusion h
  · constructor <;> intro h <;> omega

private def filterFree (cands occ : Finset Tri) : Finset Tri :=
  cands.filter (fun t => ∀ s ∈ occ, overlapsB t s = false)

private def stepB (n : ℕ) (p : Finset Tri × Finset Tri) : Finset Tri × Finset Tri :=
  let step := if n % 2 = 0 then expandVV else expandSS
  let next := filterFree (p.1.biUnion step) p.2
  (next, p.2 ∪ next)

private def stateB : ℕ → Finset Tri × Finset Tri
  | 0 => ({⟨true, 0, 0⟩}, {⟨true, 0, 0⟩})
  | n + 1 => stepB n (stateB n)

private lemma state_eq_stateB (n : ℕ) : state n = stateB n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [state, stateB, stepB, filterFree]
    rw [ih]
    refine Prod.ext ?_ (congrArg ((stateB n).2 ∪ ·) ?_) <;>
    · ext t
      simp only [Finset.mem_filter, overlaps_iff_overlapsB, Bool.not_eq_true]

/-- Triangular index set `{(a, b) : ℕ × ℕ | a + b ≤ m}`. -/
private def triGrid (m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter (fun p => p.1 + p.2 ≤ m)

private lemma mem_triGrid {m : ℕ} {p : ℕ × ℕ} : p ∈ triGrid m ↔ p.1 + p.2 ≤ m := by
  simp only [triGrid, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

private lemma card_triGrid (m : ℕ) : 2 * (triGrid m).card = (m + 1) * (m + 2) := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hsplit : triGrid (m + 1) = triGrid m ∪
        (Finset.range (m + 2)).image (fun a => (a, m + 1 - a)) := by
      ext ⟨a, b⟩
      simp only [mem_triGrid, Finset.mem_union, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
      constructor
      · intro h
        by_cases hle : a + b ≤ m
        · exact Or.inl hle
        · right
          refine ⟨a, by omega, rfl, by omega⟩
      · rintro (h | ⟨a', ha', rfl, rfl⟩) <;> omega
    have hdisj : Disjoint (triGrid m) ((Finset.range (m + 2)).image (fun a => (a, m + 1 - a))) := by
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ h1 h2
      rw [mem_triGrid] at h1
      simp only [Finset.mem_image, Finset.mem_range, Prod.mk.injEq] at h2
      rcases h2 with ⟨a', ha', rfl, rfl⟩
      omega
    have hinj : Set.InjOn (fun a => (a, m + 1 - a)) (Finset.range (m + 2)) := by
      intro x _ y _ h
      exact (Prod.mk.inj h).1
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj,
      Finset.card_range]
    linarith

/-- Solid upward equilateral triangle `U k` of side `3k + 1`. -/
private def U (k : ℕ) : Finset Tri :=
  (triGrid (3 * k)).image (fun p => ⟨true, 2 * ((p.1 : ℤ) - k), 2 * ((p.2 : ℤ) - k)⟩)

/-- Solid downward equilateral triangle `D k` of side `3k + 3`. -/
private def D (k : ℕ) : Finset Tri :=
  (triGrid (3 * k + 2)).image (fun p => ⟨false, 2 * ((p.1 : ℤ) - k), 2 * ((p.2 : ℤ) - k)⟩)

private lemma mem_U {k : ℕ} {t : Tri} :
    t ∈ U k ↔ t.up = true ∧ t.x % 2 = 0 ∧ t.y % 2 = 0 ∧
      -(2 * (k : ℤ)) ≤ t.x ∧ -(2 * (k : ℤ)) ≤ t.y ∧ t.x + t.y ≤ 2 * (k : ℤ) := by
  rcases t with ⟨u, x, y⟩
  simp only [U, Finset.mem_image, mem_triGrid, Tri.mk.injEq]
  constructor
  · rintro ⟨⟨a, b⟩, hab, rfl, rfl, rfl⟩
    refine ⟨rfl, by omega, by omega, by omega, by omega, by omega⟩
  · rintro ⟨rfl, hx, hy, h1, h2, h3⟩
    refine ⟨((x / 2 + k).toNat, (y / 2 + k).toNat), ?_, rfl, ?_, ?_⟩ <;> omega

private lemma mem_D {k : ℕ} {t : Tri} :
    t ∈ D k ↔ t.up = false ∧ t.x % 2 = 0 ∧ t.y % 2 = 0 ∧
      -(2 * (k : ℤ)) ≤ t.x ∧ -(2 * (k : ℤ)) ≤ t.y ∧ t.x + t.y ≤ 2 * (k : ℤ) + 4 := by
  rcases t with ⟨u, x, y⟩
  simp only [D, Finset.mem_image, mem_triGrid, Tri.mk.injEq]
  constructor
  · rintro ⟨⟨a, b⟩, hab, rfl, rfl, rfl⟩
    refine ⟨rfl, by omega, by omega, by omega, by omega, by omega⟩
  · rintro ⟨rfl, hx, hy, h1, h2, h3⟩
    refine ⟨((x / 2 + k).toNat, (y / 2 + k).toNat), ?_, rfl, ?_, ?_⟩ <;> omega

private lemma card_U (k : ℕ) : 2 * (U k).card = (3 * k + 1) * (3 * k + 2) := by
  have hinj : Function.Injective
      (fun p : ℕ × ℕ => Tri.mk true (2 * ((p.1 : ℤ) - k)) (2 * ((p.2 : ℤ) - k))) := by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    simp only [Tri.mk.injEq] at h
    ext <;> omega
  rw [U, Finset.card_image_of_injective _ hinj, card_triGrid]

private lemma card_D (k : ℕ) : 2 * (D k).card = (3 * k + 3) * (3 * k + 4) := by
  have hinj : Function.Injective
      (fun p : ℕ × ℕ => Tri.mk false (2 * ((p.1 : ℤ) - k)) (2 * ((p.2 : ℤ) - k))) := by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    simp only [Tri.mk.injEq] at h
    ext <;> omega
  rw [D, Finset.card_image_of_injective _ hinj, card_triGrid]

private lemma U_subset_U_succ (k : ℕ) : U k ⊆ U (k + 1) := by
  intro t ht
  rw [mem_U] at ht ⊢
  rcases ht with ⟨h0, h1, h2, h3, h4, h5⟩
  exact ⟨h0, h1, h2, by omega, by omega, by omega⟩

private lemma D_subset_D_succ (k : ℕ) : D k ⊆ D (k + 1) := by
  intro t ht
  rw [mem_D] at ht ⊢
  rcases ht with ⟨h0, h1, h2, h3, h4, h5⟩
  exact ⟨h0, h1, h2, by omega, by omega, by omega⟩

private lemma card_U_sdiff (k : ℕ) (hk : 1 ≤ k) : (U k \ U (k - 1)).card = 9 * k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  have hsub : U m ⊆ U (m + 1) := U_subset_U_succ m
  have hcard := Finset.card_sdiff_of_subset hsub
  have hle : (U m).card ≤ (U (m + 1)).card := Finset.card_le_card hsub
  have h1 := card_U (m + 1)
  have h2 := card_U m
  have hadd : (U (m + 1) \ U m).card + (U m).card = (U (m + 1)).card := by omega
  nlinarith

private lemma card_D_sdiff (k : ℕ) (hk : 1 ≤ k) : (D k \ D (k - 1)).card = 9 * k + 6 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  have hsub : D m ⊆ D (m + 1) := D_subset_D_succ m
  have hcard := Finset.card_sdiff_of_subset hsub
  have hle : (D m).card ≤ (D (m + 1)).card := Finset.card_le_card hsub
  have h1 := card_D (m + 1)
  have h2 := card_D m
  have hadd : (D (m + 1) \ D m).card + (D m).card = (D (m + 1)).card := by omega
  nlinarith

/-- Key V-V step from `gen (2k)` to `gen (2k+1)` for `k ≥ 2`. -/
private lemma step_even_to_odd (k : ℕ) (hk : 2 ≤ k) :
    filterFree ((U k \ U (k - 1)).biUnion expandVV) (U k ∪ D (k - 1)) = D k \ D (k - 1) := by
  ext t
  simp only [filterFree, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_union,
    ← Bool.not_eq_true, ← overlaps_iff_overlapsB]
  constructor
  · rintro ⟨⟨s, ⟨hsU, hsU'⟩, hts⟩, hno⟩
    rw [mem_U] at hsU
    have ht_even : t.up = false ∧ t.x % 2 = 0 ∧ t.y % 2 = 0 ∧
        -(2 * (k : ℤ)) ≤ t.x ∧ -(2 * (k : ℤ)) ≤ t.y ∧ t.x + t.y ≤ 2 * (k : ℤ) + 4 := by
      rcases s with ⟨us, xs, ys⟩
      simp only at hsU
      rcases hsU with ⟨rfl, hxs, hys, h1, h2, h3⟩
      simp only [expandVV, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hts
      rcases hts with rfl | rfl | rfl <;> (dsimp only; refine ⟨rfl, by omega, by omega, by omega, by omega, by omega⟩)
    refine ⟨mem_D.mpr ht_even, ?_⟩
    intro htD'
    have hnot := hno t (Or.inr htD')
    exact hnot ((overlaps_even_iff t t ht_even.2.1 ht_even.2.2.1 ht_even.2.1 ht_even.2.2.1).mpr rfl)
  · rintro ⟨htD, htD'⟩
    rw [mem_D] at htD htD'
    rcases t with ⟨u, x, y⟩
    simp only at htD htD'
    rcases htD with ⟨rfl, hx, hy, h1, h2, h3⟩
    have hbound : x = -(2 * (k : ℤ)) ∨ y = -(2 * (k : ℤ)) ∨ x + y = 2 * (k : ℤ) + 4 := by
      by_contra hnot
      apply htD'
      refine ⟨rfl, hx, hy, ?_, ?_, ?_⟩ <;> omega
    refine ⟨?_, ?_⟩
    · rcases hbound with rfl | rfl | hsum
      · by_cases hy' : y ≤ 4 * (k : ℤ)
        · refine ⟨⟨true, -(2 * (k : ℤ)), y⟩, ⟨?_, ?_⟩, ?_⟩
          · rw [mem_U]; dsimp only; refine ⟨rfl, by omega, hy, by omega, by omega, by omega⟩
          · rw [mem_U]; dsimp only; intro h; omega
          · simp [expandVV]
        · refine ⟨⟨true, -(2 * (k : ℤ)), y - 4⟩, ⟨?_, ?_⟩, ?_⟩
          · rw [mem_U]; dsimp only; refine ⟨rfl, by omega, by omega, by omega, by omega, by omega⟩
          · rw [mem_U]; dsimp only; intro h; omega
          · simp [expandVV]
      · by_cases hx' : x ≤ 4 * (k : ℤ)
        · refine ⟨⟨true, x, -(2 * (k : ℤ))⟩, ⟨?_, ?_⟩, ?_⟩
          · rw [mem_U]; dsimp only; refine ⟨rfl, hx, by omega, by omega, by omega, by omega⟩
          · rw [mem_U]; dsimp only; intro h; omega
          · simp [expandVV]
        · refine ⟨⟨true, x - 4, -(2 * (k : ℤ))⟩, ⟨?_, ?_⟩, ?_⟩
          · rw [mem_U]; dsimp only; refine ⟨rfl, by omega, by omega, by omega, by omega, by omega⟩
          · rw [mem_U]; dsimp only; intro h; omega
          · simp [expandVV]
      · by_cases hx' : -(2 * (k : ℤ)) + 4 ≤ x
        · refine ⟨⟨true, x - 4, y⟩, ⟨?_, ?_⟩, ?_⟩
          · rw [mem_U]; dsimp only; refine ⟨rfl, by omega, hy, by omega, by omega, by omega⟩
          · rw [mem_U]; dsimp only; intro h; omega
          · simp [expandVV]
        · refine ⟨⟨true, x, y - 4⟩, ⟨?_, ?_⟩, ?_⟩
          · rw [mem_U]; dsimp only; refine ⟨rfl, hx, by omega, by omega, by omega, by omega⟩
          · rw [mem_U]; dsimp only; intro h; omega
          · simp [expandVV]
    · intro s hs hov
      rcases hs with hsU | hsD'
      · rw [mem_U] at hsU
        rw [overlaps_even_iff _ _ hx hy hsU.2.1 hsU.2.2.1] at hov
        subst hov
        exact Bool.noConfusion hsU.1
      · rw [mem_D] at hsD'
        rw [overlaps_even_iff _ _ hx hy hsD'.2.1 hsD'.2.2.1] at hov
        subst hov
        exact htD' hsD'

/-- Key S-S step from `gen (2k+1)` to `gen (2k+2)` for `k ≥ 2`. -/
private lemma step_odd_to_even (k : ℕ) (hk : 2 ≤ k) :
    filterFree ((D k \ D (k - 1)).biUnion expandSS) (U k ∪ D k) = U (k + 1) \ U k := by
  ext t
  simp only [filterFree, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_union,
    ← Bool.not_eq_true, ← overlaps_iff_overlapsB]
  constructor
  · rintro ⟨⟨s, ⟨hsD, hsD'⟩, hts⟩, hno⟩
    rw [mem_D] at hsD
    have ht_even : t.up = true ∧ t.x % 2 = 0 ∧ t.y % 2 = 0 ∧
        -(2 * ((k + 1 : ℕ) : ℤ)) ≤ t.x ∧ -(2 * ((k + 1 : ℕ) : ℤ)) ≤ t.y ∧
        t.x + t.y ≤ 2 * ((k + 1 : ℕ) : ℤ) := by
      rcases s with ⟨us, xs, ys⟩
      simp only at hsD
      rcases hsD with ⟨rfl, hxs, hys, h1, h2, h3⟩
      simp only [expandSS, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert,
        Finset.mem_singleton] at hts
      rcases hts with rfl | rfl | rfl <;> (dsimp only; refine ⟨rfl, by omega, by omega, by omega, by omega, by omega⟩)
    refine ⟨mem_U.mpr ht_even, ?_⟩
    intro htU
    have hnot := hno t (Or.inl htU)
    exact hnot ((overlaps_even_iff t t ht_even.2.1 ht_even.2.2.1 ht_even.2.1 ht_even.2.2.1).mpr rfl)
  · rintro ⟨htU1, htU⟩
    rw [mem_U] at htU1 htU
    rcases t with ⟨u, x, y⟩
    simp only at htU1 htU
    rcases htU1 with ⟨rfl, hx, hy, h1, h2, h3⟩
    have hbound : x = -(2 * (k : ℤ)) - 2 ∨ y = -(2 * (k : ℤ)) - 2 ∨ x + y = 2 * (k : ℤ) + 2 := by
      by_contra hnot
      apply htU
      refine ⟨rfl, hx, hy, ?_, ?_, ?_⟩ <;> omega
    refine ⟨?_, ?_⟩
    · rcases hbound with rfl | rfl | hsum
      · by_cases hy' : y = -(2 * (k : ℤ)) - 2
        · subst hy'
          refine ⟨⟨false, -(2 * (k : ℤ)), -(2 * (k : ℤ))⟩, ⟨?_, ?_⟩, ?_⟩
          · rw [mem_D]; dsimp only; refine ⟨rfl, by omega, by omega, by omega, by omega, by omega⟩
          · rw [mem_D]; dsimp only; intro h; omega
          · simp [expandSS]
        · refine ⟨⟨false, -(2 * (k : ℤ)), y⟩, ⟨?_, ?_⟩, ?_⟩
          · rw [mem_D]; dsimp only; refine ⟨rfl, by omega, hy, by omega, by omega, by omega⟩
          · rw [mem_D]; dsimp only; intro h; omega
          · simp [expandSS]
      · by_cases hx' : x = -(2 * (k : ℤ)) - 2
        · subst hx'
          refine ⟨⟨false, -(2 * (k : ℤ)), -(2 * (k : ℤ))⟩, ⟨?_, ?_⟩, ?_⟩
          · rw [mem_D]; dsimp only; refine ⟨rfl, by omega, by omega, by omega, by omega, by omega⟩
          · rw [mem_D]; dsimp only; intro h; omega
          · simp [expandSS]
        · refine ⟨⟨false, x, -(2 * (k : ℤ))⟩, ⟨?_, ?_⟩, ?_⟩
          · rw [mem_D]; dsimp only; refine ⟨rfl, hx, by omega, by omega, by omega, by omega⟩
          · rw [mem_D]; dsimp only; intro h; omega
          · simp [expandSS]
      · by_cases hx' : x = -(2 * (k : ℤ)) - 2
        · subst hx'
          refine ⟨⟨false, -(2 * (k : ℤ)), y⟩, ⟨?_, ?_⟩, ?_⟩
          · rw [mem_D]; dsimp only; refine ⟨rfl, by omega, hy, by omega, by omega, by omega⟩
          · rw [mem_D]; dsimp only; intro h; omega
          · simp [expandSS]
        · refine ⟨⟨false, x, y + 2⟩, ⟨?_, ?_⟩, ?_⟩
          · rw [mem_D]; dsimp only; refine ⟨rfl, hx, by omega, by omega, by omega, by omega⟩
          · rw [mem_D]; dsimp only; intro h; omega
          · simp [expandSS]
    · intro s hs hov
      rcases hs with hsU | hsD
      · rw [mem_U] at hsU
        rw [overlaps_even_iff _ _ hx hy hsU.2.1 hsU.2.2.1] at hov
        subst hov
        exact htU hsU
      · rw [mem_D] at hsD
        rw [overlaps_even_iff _ _ hx hy hsD.2.1 hsD.2.2.1] at hov
        subst hov
        exact Bool.noConfusion hsD.1

/-- Base case at `n = 4` (`k = 2`), verified by finite computation. -/
private lemma stateB_four : stateB 4 = (U 2 \ U 1, U 2 ∪ D 1) := by
  decide

/-- Control lemmas matching the first listed OEIS terms of A261952. -/
private lemma a_small :
    a 0 = 1 ∧ a 1 = 3 ∧ a 2 = 9 ∧ a 3 = 18 ∧ a 4 = 18 := by
  simp only [a, state_eq_stateB]
  decide

/-- Complete characterization of `stateB (2*k)` for all `k ≥ 2`. -/
private lemma stateB_even (k : ℕ) (hk : 2 ≤ k) :
    stateB (2 * k) = (U k \ U (k - 1), U k ∪ D (k - 1)) := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [show 2 * 2 = 4 from rfl, stateB_four]
  | succ k hk ih =>
    have hstep1 : stateB (2 * k + 1) = (D k \ D (k - 1), U k ∪ D k) := by
      show stepB (2 * k) (stateB (2 * k)) = _
      rw [ih]
      have hpar : (2 * k) % 2 = 0 := by omega
      have hnext :
          filterFree ((U k \ U (k - 1)).biUnion (if (2 * k) % 2 = 0 then expandVV else expandSS))
            (U k ∪ D (k - 1)) = D k \ D (k - 1) := by
        simp only [hpar, ↓reduceIte]
        exact step_even_to_odd k hk
      refine Prod.ext hnext ?_
      show (U k ∪ D (k - 1)) ∪ _ = U k ∪ D k
      rw [hnext]
      ext t
      simp only [Finset.mem_union, Finset.mem_sdiff]
      have hsub := D_subset_D_succ (k - 1)
      rw [Nat.sub_add_cancel (by omega)] at hsub
      exact ⟨fun h => by rcases h with (h | h) | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr (hsub h); exact Or.inr h],
        fun h => by rcases h with h | h; exact Or.inl (Or.inl h); by_cases h' : t ∈ D (k - 1); exact Or.inl (Or.inr h'); exact Or.inr ⟨h, h'⟩⟩
    have hstep2 : stateB (2 * (k + 1)) = (U (k + 1) \ U k, U (k + 1) ∪ D k) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 from by omega]
      show stepB (2 * k + 1) (stateB (2 * k + 1)) = _
      rw [hstep1]
      have hpar : (2 * k + 1) % 2 ≠ 0 := by omega
      have hnext :
          filterFree ((D k \ D (k - 1)).biUnion (if (2 * k + 1) % 2 = 0 then expandVV else expandSS))
            (U k ∪ D k) = U (k + 1) \ U k := by
        simp only [hpar, ↓reduceIte]
        exact step_odd_to_even k hk
      refine Prod.ext hnext ?_
      show (U k ∪ D k) ∪ _ = U (k + 1) ∪ D k
      rw [hnext]
      ext t
      simp only [Finset.mem_union, Finset.mem_sdiff]
      have hsub := U_subset_U_succ k
      exact ⟨fun h => by rcases h with (h | h) | ⟨h, _⟩ <;> [exact Or.inl (hsub h); exact Or.inr h; exact Or.inl h],
        fun h => by rcases h with h | h; by_cases h' : t ∈ U k; exact Or.inl (Or.inl h'); exact Or.inr ⟨h, h'⟩; exact Or.inl (Or.inr h)⟩
    simpa [Nat.add_sub_cancel] using hstep2

private lemma stateB_odd (k : ℕ) (hk : 2 ≤ k) :
    stateB (2 * k + 1) = (D k \ D (k - 1), U k ∪ D k) := by
  show stepB (2 * k) (stateB (2 * k)) = _
  rw [stateB_even k hk]
  have hpar : (2 * k) % 2 = 0 := by omega
  have hnext :
      filterFree ((U k \ U (k - 1)).biUnion (if (2 * k) % 2 = 0 then expandVV else expandSS))
        (U k ∪ D (k - 1)) = D k \ D (k - 1) := by
    simp only [hpar, ↓reduceIte]
    exact step_even_to_odd k hk
  refine Prod.ext hnext ?_
  show (U k ∪ D (k - 1)) ∪ _ = U k ∪ D k
  rw [hnext]
  ext t
  simp only [Finset.mem_union, Finset.mem_sdiff]
  have hsub := D_subset_D_succ (k - 1)
  rw [Nat.sub_add_cancel (by omega)] at hsub
  exact ⟨fun h => by rcases h with (h | h) | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr (hsub h); exact Or.inr h],
    fun h => by rcases h with h | h; exact Or.inl (Or.inl h); by_cases h' : t ∈ D (k - 1); exact Or.inl (Or.inr h'); exact Or.inr ⟨h, h'⟩⟩

private lemma a_even (k : ℕ) (hk : 2 ≤ k) : a (2 * k) = 9 * k := by
  rw [a, state_eq_stateB, stateB_even k hk]
  exact card_U_sdiff k (by omega)

private lemma a_odd (k : ℕ) (hk : 2 ≤ k) : a (2 * k + 1) = 9 * k + 6 := by
  rw [a, state_eq_stateB, stateB_odd k hk]
  exact card_D_sdiff k (by omega)

private lemma a_closed_form (n : ℕ) (hn : 3 < n) :
    (a n : ℚ) = 3 * (1 - (-1 : ℚ) ^ n + 6 * (n : ℚ)) / 4 := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hk : 2 ≤ k := by omega
    rw [a_even k hk, Even.neg_one_pow (even_two_mul k)]
    push_cast
    ring
  · have hk : 2 ≤ k := by omega
    rw [a_odd k hk, Odd.neg_one_pow ⟨k, rfl⟩]
    push_cast
    ring

private lemma a_recurrence (n : ℕ) (hn : 6 < n) :
    (a n : ℤ) = (a (n - 1) : ℤ) + (a (n - 2) : ℤ) - (a (n - 3) : ℤ) := by
  have h1 := a_closed_form n (by omega)
  have h2 := a_closed_form (n - 1) (by omega)
  have h3 := a_closed_form (n - 2) (by omega)
  have h4 := a_closed_form (n - 3) (by omega)
  have hq : (a n : ℚ) = (a (n - 1) : ℚ) + (a (n - 2) : ℚ) - (a (n - 3) : ℚ) := by
    rw [h1, h2, h3, h4]
    have hn1 : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ n)
    have hn2 : ((n - 2 : ℕ) : ℚ) = (n : ℚ) - 2 := by exact_mod_cast Nat.cast_sub (by omega : 2 ≤ n)
    have hn3 : ((n - 3 : ℕ) : ℚ) = (n : ℚ) - 3 := by exact_mod_cast Nat.cast_sub (by omega : 3 ≤ n)
    rw [hn1, hn2, hn3]
    rcases Nat.even_or_odd n with hev | hodd
    · have h0 : (-1 : ℚ) ^ n = 1 := hev.neg_one_pow
      have h1' : (-1 : ℚ) ^ (n - 1) = -1 := by
        rcases hev with ⟨m, hm⟩
        have : n - 1 = 2 * (m - 1) + 1 := by omega
        rw [this]; exact Odd.neg_one_pow ⟨m - 1, rfl⟩
      have h2' : (-1 : ℚ) ^ (n - 2) = 1 := by
        rcases hev with ⟨m, hm⟩
        have : n - 2 = 2 * (m - 1) := by omega
        rw [this]; exact Even.neg_one_pow (even_two_mul _)
      have h3' : (-1 : ℚ) ^ (n - 3) = -1 := by
        rcases hev with ⟨m, hm⟩
        have : n - 3 = 2 * (m - 2) + 1 := by omega
        rw [this]; exact Odd.neg_one_pow ⟨m - 2, rfl⟩
      rw [h0, h1', h2', h3']; ring
    · have h0 : (-1 : ℚ) ^ n = -1 := hodd.neg_one_pow
      have h1' : (-1 : ℚ) ^ (n - 1) = 1 := by
        rcases hodd with ⟨m, hm⟩
        have : n - 1 = 2 * m := by omega
        rw [this]; exact Even.neg_one_pow (even_two_mul _)
      have h2' : (-1 : ℚ) ^ (n - 2) = -1 := by
        rcases hodd with ⟨m, hm⟩
        have : n - 2 = 2 * (m - 1) + 1 := by omega
        rw [this]; exact Odd.neg_one_pow ⟨m - 1, rfl⟩
      have h3' : (-1 : ℚ) ^ (n - 3) = 1 := by
        rcases hodd with ⟨m, hm⟩
        have : n - 3 = 2 * (m - 1) := by omega
        rw [this]; exact Even.neg_one_pow (even_two_mul _)
      rw [h0, h1', h2', h3']; ring
  exact_mod_cast hq

private lemma coeff_mul_X_pow_if (p : PowerSeries ℤ) (k n : ℕ) :
    PowerSeries.coeff n (p * X ^ k) = if k ≤ n then PowerSeries.coeff (n - k) p else 0 := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc]
    cases n with
    | zero =>
      simp
    | succ n =>
      rw [PowerSeries.coeff_succ_mul_X, ih]
      simp only [Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub]

private lemma coeff_ofNat_mul_X_pow (c : ℤ) (k n : ℕ) :
    PowerSeries.coeff n ((c : PowerSeries ℤ) * X ^ k) = if n = k then c else 0 := by
  have hc : (c : PowerSeries ℤ) = PowerSeries.C c := by simp
  rw [hc, PowerSeries.coeff_C_mul_X_pow]

private lemma a_gf :
    mk (fun n => (a n : ℤ)) * ((X - 1) ^ 2 * (X + 1)) =
      (3 * X ^ 6 - 3 * X ^ 5 - 6 * X ^ 4 + 7 * X ^ 3 + 5 * X ^ 2 + 2 * X + 1 : PowerSeries ℤ) := by
  have hden : ((X - 1) ^ 2 * (X + 1) : PowerSeries ℤ) = 1 - X - X ^ 2 + X ^ 3 := by ring
  rw [hden]
  ext n
  have hmul :
      PowerSeries.coeff n (mk (fun k => (a k : ℤ)) * (1 - X - X ^ 2 + X ^ 3 : PowerSeries ℤ)) =
      (a n : ℤ) - (if 1 ≤ n then (a (n - 1) : ℤ) else 0) -
        (if 2 ≤ n then (a (n - 2) : ℤ) else 0) +
        (if 3 ≤ n then (a (n - 3) : ℤ) else 0) := by
    have hexp : mk (fun k => (a k : ℤ)) * (1 - X - X ^ 2 + X ^ 3 : PowerSeries ℤ) =
        mk (fun k => (a k : ℤ)) - mk (fun k => (a k : ℤ)) * X ^ 1 -
        mk (fun k => (a k : ℤ)) * X ^ 2 + mk (fun k => (a k : ℤ)) * X ^ 3 := by ring
    rw [hexp, map_add, map_sub, map_sub, PowerSeries.coeff_mk,
      coeff_mul_X_pow_if, coeff_mul_X_pow_if, coeff_mul_X_pow_if]
    simp only [PowerSeries.coeff_mk]
  have hrhs_eq :
      PowerSeries.coeff n
        (3 * X ^ 6 - 3 * X ^ 5 - 6 * X ^ 4 + 7 * X ^ 3 + 5 * X ^ 2 + 2 * X + 1 : PowerSeries ℤ) =
      (if n = 6 then (3 : ℤ) else 0) - (if n = 5 then 3 else 0) -
        (if n = 4 then 6 else 0) + (if n = 3 then 7 else 0) +
        (if n = 2 then 5 else 0) + (if n = 1 then 2 else 0) +
        (if n = 0 then 1 else 0) := by
    have hr :
        (3 * X ^ 6 - 3 * X ^ 5 - 6 * X ^ 4 + 7 * X ^ 3 + 5 * X ^ 2 + 2 * X + 1 : PowerSeries ℤ) =
        ((3 : ℤ) : PowerSeries ℤ) * X ^ 6 - ((3 : ℤ) : PowerSeries ℤ) * X ^ 5 -
        ((6 : ℤ) : PowerSeries ℤ) * X ^ 4 + ((7 : ℤ) : PowerSeries ℤ) * X ^ 3 +
        ((5 : ℤ) : PowerSeries ℤ) * X ^ 2 + ((2 : ℤ) : PowerSeries ℤ) * X ^ 1 +
        ((1 : ℤ) : PowerSeries ℤ) * X ^ 0 := by simp [pow_one, pow_zero]
    rw [hr, map_add, map_add, map_add, map_add, map_sub, map_sub,
      coeff_ofNat_mul_X_pow, coeff_ofNat_mul_X_pow, coeff_ofNat_mul_X_pow,
      coeff_ofNat_mul_X_pow, coeff_ofNat_mul_X_pow, coeff_ofNat_mul_X_pow,
      coeff_ofNat_mul_X_pow]
  rw [hmul, hrhs_eq]
  have hsmall := a_small
  have ha5 : a 5 = 24 := by simpa using a_odd 2 (by omega)
  have ha6 : a 6 = 27 := by simpa using a_even 3 (by omega)
  match n with
  | 0 => simp [hsmall.1]
  | 1 => simp [hsmall.1, hsmall.2.1]
  | 2 => simp [hsmall.1, hsmall.2.1, hsmall.2.2.1]
  | 3 => simp [hsmall.1, hsmall.2.1, hsmall.2.2.1, hsmall.2.2.2.1]
  | 4 => simp [hsmall.2.1, hsmall.2.2.1, hsmall.2.2.2.1, hsmall.2.2.2.2]
  | 5 => simp [hsmall.2.2.1, hsmall.2.2.2.1, hsmall.2.2.2.2, ha5]
  | 6 => simp [hsmall.2.2.2.1, hsmall.2.2.2.2, ha5, ha6]
  | n + 7 =>
    have hrec := a_recurrence (n + 7) (by omega)
    simp only [show 1 ≤ n + 7 by omega, show 2 ≤ n + 7 by omega, show 3 ≤ n + 7 by omega,
      show ¬(n + 7 = 6) by omega, show ¬(n + 7 = 5) by omega, show ¬(n + 7 = 4) by omega,
      show ¬(n + 7 = 3) by omega, show ¬(n + 7 = 2) by omega, show ¬(n + 7 = 1) by omega,
      show ¬(n + 7 = 0) by omega, ↓reduceIte]
    linarith

end OMA.P_oeis_a261952

theorem OMA.solution : type_of% @OMA.S_oeis_a261952.main :=
  ⟨OMA.P_oeis_a261952.a_closed_form, OMA.P_oeis_a261952.a_recurrence, OMA.P_oeis_a261952.a_gf⟩
