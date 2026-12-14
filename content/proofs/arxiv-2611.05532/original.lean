import OMAStatements.S_arxiv_2611_05532

/-!
# Disproof of the conjectured entropy threshold in arXiv:2611.05532

We refute the conjectured `H(π)` threshold statement in `OMA.S_arxiv_2611_05532.main`
using a non-degenerate counterexample with `d = 2`, `r = 2`, `ε = 1 / 2`,
`p = (1 - α, α)` where `α = 2⁻¹ ^ 120`, and `k n = max 1 ⌈√(2 log(n²) / H(p))⌉₊ → ∞`.

Mathematically, `H(p) > 36 * (-log(1 - α))` so for large `n`, disjoint `(2k - 1) × (2k - 1)`
blocks of all `0`s and of center `1` surrounded by `0`s both appear with high probability
(`(n / (2k - 1))² · α · (1 - α)^((2k - 1)² - 1) → ∞`). Swapping the centers of one all-`0`
block and one isolated-`1` block produces a distinct coloring with the exact same `k`-deck,
bounding the identifiable probability below `1 / 2` for all sufficiently large `n`.
-/

open Filter
open scoped BigOperators Topology

namespace Disproof261105532

private abbrev Grid (d n : ℕ) := Fin d → Fin n
private abbrev Coloring (d n r : ℕ) := Grid d n → Fin r

private def card {d n k r : ℕ} (color : Coloring d n r)
    (start : Grid d (n + 1 - k)) : Coloring d k r :=
  fun offset => color fun i =>
    ⟨(start i).val + (offset i).val, by
      have hstart := (start i).isLt
      have hoffset := (offset i).isLt
      omega⟩

private noncomputable def multiplicity {d n k r : ℕ} (color : Coloring d n r)
    (pattern : Coloring d k r) : ℕ :=
  Nat.card {start : Grid d (n + 1 - k) // card color start = pattern}

private def Identifiable {d n k r : ℕ} (color : Coloring d n r) : Prop :=
  ∀ other : Coloring d n r,
    (∀ pattern : Coloring d k r, multiplicity color pattern = multiplicity other pattern) →
    other = color

private noncomputable def probability (d n k r : ℕ) (p : Fin r → ℝ) : ℝ := by
  classical
  exact ∑ color : Coloring d n r,
    if Identifiable (k := k) color then ∏ vertex : Grid d n, p (color vertex) else 0

private noncomputable def entropy {r : ℕ} (p : Fin r → ℝ) : ℝ :=
  -∑ c : Fin r, p c * Real.log (p c)

/-! ## Section 1: Deterministic swap lemma for disjoint boxes -/

private lemma not_identifiable_of_boxes {n k : ℕ} (hk : 1 ≤ k) (_hkn : 2 * k - 1 ≤ n)
    (color : Coloring 2 n 2)
    (a b : Fin 2 → ℕ)
    (ha : ∀ i : Fin 2, a i + (2 * k - 1) ≤ n)
    (hb : ∀ i : Fin 2, b i + (2 * k - 1) ≤ n)
    (hdisj : ∃ i : Fin 2, a i + (2 * k - 1) ≤ b i ∨ b i + (2 * k - 1) ≤ a i)
    (hA : ∀ v : Grid 2 n, (∀ i : Fin 2, a i ≤ (v i).val ∧ (v i).val < a i + (2 * k - 1)) →
      color v = if (∀ i : Fin 2, (v i).val = a i + (k - 1)) then 1 else 0)
    (hB : ∀ v : Grid 2 n, (∀ i : Fin 2, b i ≤ (v i).val ∧ (v i).val < b i + (2 * k - 1)) →
      color v = 0) :
    ¬ Identifiable (k := k) color := by
  classical
  intro hId
  let cA : Grid 2 n := fun i => ⟨a i + (k - 1), by have := ha i; omega⟩
  let cB : Grid 2 n := fun i => ⟨b i + (k - 1), by have := hb i; omega⟩
  let other : Coloring 2 n 2 := fun v =>
    if v = cA then 0 else if v = cB then 1 else color v
  have hcA_box : ∀ i : Fin 2, a i ≤ (cA i).val ∧ (cA i).val < a i + (2 * k - 1) := by
    intro i; dsimp [cA]; omega
  have hcolor_cA : color cA = 1 := by
    rw [hA cA hcA_box]
    exact if_pos (fun i => rfl)
  have hother_cA : other cA = 0 := if_pos rfl
  have hne : other ≠ color := by
    intro heq
    have hval : other cA = color cA := congrArg (fun f => f cA) heq
    rw [hother_cA, hcolor_cA] at hval
    exact absurd hval (by decide)
  let inA : Grid 2 (n + 1 - k) → Prop := fun s =>
    ∀ i : Fin 2, a i ≤ (s i).val ∧ (s i).val ≤ a i + (k - 1)
  let inB : Grid 2 (n + 1 - k) → Prop := fun s =>
    ∀ i : Fin 2, b i ≤ (s i).val ∧ (s i).val ≤ b i + (k - 1)
  have h_excl : ∀ s, ¬ (inA s ∧ inB s) := by
    intro s ⟨hsA, hsB⟩
    rcases hdisj with ⟨i, hle | hle⟩
    · have := (hsA i).2; have := (hsB i).1; omega
    · have := (hsA i).1; have := (hsB i).2; omega
  let τ : Grid 2 (n + 1 - k) → Grid 2 (n + 1 - k) := fun s =>
    if hA' : inA s then
      fun i => ⟨(s i).val - a i + b i, by
        have := (hA' i).1; have := (hA' i).2; have := hb i; omega⟩
    else if hB' : inB s then
      fun i => ⟨(s i).val - b i + a i, by
        have := (hB' i).1; have := (hB' i).2; have := ha i; omega⟩
    else s
  have hτ_inB : ∀ {s}, inA s → inB (τ s) := by
    intro s hsA i
    simp only [τ, dif_pos hsA]
    have := (hsA i).1; have := (hsA i).2
    omega
  have hτ_inA : ∀ {s}, ¬ inA s → inB s → inA (τ s) := by
    intro s hnotA hsB i
    simp only [τ, dif_neg hnotA, dif_pos hsB]
    have := (hsB i).1; have := (hsB i).2
    omega
  have hτ_inv : ∀ s, τ (τ s) = s := by
    intro s
    by_cases hA' : inA s
    · have hB1 : inB (τ s) := hτ_inB hA'
      have hnotA1 : ¬ inA (τ s) := fun h => h_excl (τ s) ⟨h, hB1⟩
      have h1 : ∀ i, (τ s i).val = (s i).val - a i + b i := fun i => by
        simp only [τ, dif_pos hA']
      have h2 : ∀ i, (τ (τ s) i).val = (τ s i).val - b i + a i := fun i => by
        simp only [τ, dif_neg hnotA1, dif_pos hB1]
      funext i
      apply Fin.ext
      have hi1 := (hA' i).1
      have hi2 := (hA' i).2
      rw [h2 i, h1 i]
      omega
    · by_cases hB' : inB s
      · have hA1 : inA (τ s) := hτ_inA hA' hB'
        have h1 : ∀ i, (τ s i).val = (s i).val - b i + a i := fun i => by
          simp only [τ, dif_neg hA', dif_pos hB']
        have h2 : ∀ i, (τ (τ s) i).val = (τ s i).val - a i + b i := fun i => by
          simp only [τ, dif_pos hA1]
        funext i
        apply Fin.ext
        have hi1 := (hB' i).1
        have hi2 := (hB' i).2
        rw [h2 i, h1 i]
        omega
      · simp only [τ, dif_neg hA', dif_neg hB']
  let shift (u : Grid 2 (n + 1 - k)) (o : Grid 2 k) : Grid 2 n :=
    fun i => ⟨(u i).val + (o i).val, by
      have hu := (u i).isLt; have ho := (o i).isLt; omega⟩
  have hshift_A : ∀ u o, shift u o = cA → inA u := by
    intro u o heq i
    have hi : (u i).val + (o i).val = a i + (k - 1) :=
      congrArg (fun f => (f i).val) heq
    have ho := (o i).isLt
    omega
  have hshift_B : ∀ u o, shift u o = cB → inB u := by
    intro u o heq i
    have hi : (u i).val + (o i).val = b i + (k - 1) :=
      congrArg (fun f => (f i).val) heq
    have ho := (o i).isLt
    omega
  have hτ_card : ∀ s, card other (τ s) = card color s := by
    intro s
    funext offset
    change other (shift (τ s) offset) = color (shift s offset)
    by_cases hA' : inA s
    · have hB1 : inB (τ s) := hτ_inB hA'
      have hv'_ne_cA : shift (τ s) offset ≠ cA := by
        intro heq
        exact h_excl (τ s) ⟨hshift_A (τ s) offset heq, hB1⟩
      have hv_boxA : ∀ i : Fin 2,
          a i ≤ (shift s offset i).val ∧ (shift s offset i).val < a i + (2 * k - 1) := by
        intro i
        have := (hA' i).1; have := (hA' i).2; have := (offset i).isLt
        dsimp [shift]
        omega
      have hv'_boxB : ∀ i : Fin 2,
          b i ≤ (shift (τ s) offset i).val ∧ (shift (τ s) offset i).val < b i + (2 * k - 1) := by
        intro i
        have := (hB1 i).1; have := (hB1 i).2; have := (offset i).isLt
        dsimp [shift]
        omega
      have hc_iff : shift (τ s) offset = cB ↔ shift s offset = cA := by
        constructor
        · intro h
          funext i; apply Fin.ext
          have hi := congrArg (fun f => (f i).val) h
          have h1 := (hA' i).1
          simp only [shift, τ, dif_pos hA', cB, cA] at hi ⊢
          omega
        · intro h
          funext i; apply Fin.ext
          have hi := congrArg (fun f => (f i).val) h
          have h1 := (hA' i).1
          simp only [shift, τ, dif_pos hA', cB, cA] at hi ⊢
          omega
      have hcolor_v' : color (shift (τ s) offset) = 0 := hB _ hv'_boxB
      have hother_v' : other (shift (τ s) offset) =
          if shift s offset = cA then 1 else 0 := by
        dsimp [other]
        rw [if_neg hv'_ne_cA, hcolor_v']
        simp only [hc_iff]
      have hA_cond : (∀ i : Fin 2, (shift s offset i).val = a i + (k - 1)) ↔
          shift s offset = cA := by
        constructor
        · intro h; funext i; apply Fin.ext; exact h i
        · intro h i; exact congrArg (fun f => (f i).val) h
      rw [hother_v', hA _ hv_boxA]
      by_cases hca : shift s offset = cA
      · rw [if_pos hca, if_pos (hA_cond.mpr hca)]
      · rw [if_neg hca, if_neg (fun h => hca (hA_cond.mp h))]
    · by_cases hB' : inB s
      · have hA1 : inA (τ s) := hτ_inA hA' hB'
        have hv_boxB : ∀ i : Fin 2,
            b i ≤ (shift s offset i).val ∧ (shift s offset i).val < b i + (2 * k - 1) := by
          intro i
          have := (hB' i).1; have := (hB' i).2; have := (offset i).isLt
          dsimp [shift]; omega
        have hv'_boxA : ∀ i : Fin 2,
            a i ≤ (shift (τ s) offset i).val ∧ (shift (τ s) offset i).val < a i + (2 * k - 1) := by
          intro i
          have := (hA1 i).1; have := (hA1 i).2; have := (offset i).isLt
          dsimp [shift]; omega
        have hv'_ne_cB : shift (τ s) offset ≠ cB := by
          intro heq
          exact h_excl (τ s) ⟨hA1, hshift_B (τ s) offset heq⟩
        have hcolor_v : color (shift s offset) = 0 := hB _ hv_boxB
        rw [hcolor_v]
        dsimp [other]
        rw [if_neg hv'_ne_cB]
        by_cases hca : shift (τ s) offset = cA
        · exact if_pos hca
        · rw [if_neg hca, hA _ hv'_boxA]
          have hnot_all : ¬ (∀ i : Fin 2, (shift (τ s) offset i).val = a i + (k - 1)) := by
            intro h; exact hca (funext fun i => Fin.ext (h i))
          exact if_neg hnot_all
      · have hτ_id : τ s = s := by simp only [τ, dif_neg hA', dif_neg hB']
        rw [hτ_id]
        have hne_cA : shift s offset ≠ cA := fun h => hA' (hshift_A s offset h)
        have hne_cB : shift s offset ≠ cB := fun h => hB' (hshift_B s offset h)
        dsimp [other]
        rw [if_neg hne_cA, if_neg hne_cB]
  have hmult : ∀ pattern : Coloring 2 k 2,
      multiplicity color pattern = multiplicity other pattern := by
    intro pattern
    apply Nat.card_congr
    refine
      { toFun := fun ⟨s, hs⟩ => ⟨τ s, (hτ_card s).trans hs⟩
        invFun := fun ⟨s, hs⟩ => ⟨τ s, by
          have := hτ_card (τ s)
          rw [hτ_inv s] at this
          exact this.symm.trans hs⟩
        left_inv := fun ⟨s, _⟩ => Subtype.ext (hτ_inv s)
        right_inv := fun ⟨s, _⟩ => Subtype.ext (hτ_inv s) }
  exact hne (hId other hmult)

/-! ## Section 2: Block decomposition and probability bound -/

private lemma eq_of_mul_add_eq {s a₁ a₂ b₁ b₂ : ℕ} (hb₁ : b₁ < s) (hb₂ : b₂ < s)
    (h : a₁ * s + b₁ = a₂ * s + b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have ha : a₁ = a₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : a₁ * s + b₁ < a₂ * s + b₂ := by nlinarith
      omega
    · have : a₂ * s + b₂ < a₁ * s + b₁ := by nlinarith
      omega
  subst ha
  exact ⟨rfl, by omega⟩

private def embed {s m n : ℕ} (hms : m * s ≤ n)
    (x : (Fin m × Fin m) × (Fin s × Fin s)) : Grid 2 n :=
  fun coord =>
    if coord = 0 then
      ⟨x.1.1.val * s + x.2.1.val, by
        have h1 := x.1.1.isLt; have h2 := x.2.1.isLt; nlinarith⟩
    else
      ⟨x.1.2.val * s + x.2.2.val, by
        have h1 := x.1.2.isLt; have h2 := x.2.2.isLt; nlinarith⟩

private lemma embed_injective {s m n : ℕ} (hms : m * s ≤ n) :
    Function.Injective (embed hms) := by
  intro x y hxy
  have h0 : x.1.1.val * s + x.2.1.val = y.1.1.val * s + y.2.1.val := by
    have := congrArg (fun f => (f 0).val) hxy
    simpa [embed] using this
  have h1 : x.1.2.val * s + x.2.2.val = y.1.2.val * s + y.2.2.val := by
    have := congrArg (fun f => (f 1).val) hxy
    simpa [embed] using this
  obtain ⟨ha0, hb0⟩ := eq_of_mul_add_eq x.2.1.isLt y.2.1.isLt h0
  obtain ⟨ha1, hb1⟩ := eq_of_mul_add_eq x.2.2.isLt y.2.2.isLt h1
  ext <;> simp [ha0, hb0, ha1, hb1]

private noncomputable def gridEquiv {s m n : ℕ} (hms : m * s ≤ n) :
    ((Fin m × Fin m) × (Fin s × Fin s)) ⊕
      {v : Grid 2 n // v ∉ Set.range (embed hms)} ≃ Grid 2 n := by
  classical
  refine
    { toFun := fun x => match x with
        | Sum.inl y => embed hms y
        | Sum.inr v => v.1
      invFun := fun v =>
        if hv : v ∈ Set.range (embed hms) then Sum.inl (Classical.choose hv)
        else Sum.inr ⟨v, hv⟩
      left_inv := fun x => by
        cases x with
        | inl y =>
          have hv : embed hms y ∈ Set.range (embed hms) := ⟨y, rfl⟩
          dsimp only
          rw [dif_pos hv]
          congr 1
          exact embed_injective hms (Classical.choose_spec hv)
        | inr v =>
          dsimp only
          rw [dif_neg v.2]
      right_inv := fun v => by
        dsimp only
        by_cases hv : v ∈ Set.range (embed hms)
        · rw [dif_pos hv]
          exact Classical.choose_spec hv
        · rw [dif_neg hv] }

private noncomputable def coloringEquiv {s m n : ℕ} (hms : m * s ≤ n) :
    ((Fin m × Fin m → (Fin s × Fin s → Fin 2)) ×
      ({v : Grid 2 n // v ∉ Set.range (embed hms)} → Fin 2)) ≃
      Coloring 2 n 2 where
  toFun fg v := match (gridEquiv hms).symm v with
    | Sum.inl (idx, loc) => fg.1 idx loc
    | Sum.inr r => fg.2 r
  invFun color :=
    (fun idx loc => color (embed hms (idx, loc)),
     fun r => color r.1)
  left_inv fg := by
    apply Prod.ext
    · funext idx loc
      dsimp only
      have h1 : (gridEquiv hms).symm (embed hms (idx, loc)) = Sum.inl (idx, loc) :=
        (gridEquiv hms).symm_apply_apply (Sum.inl (idx, loc))
      rw [h1]
    · funext r
      dsimp only
      have h2 : (gridEquiv hms).symm r.1 = Sum.inr r :=
        (gridEquiv hms).symm_apply_apply (Sum.inr r)
      rw [h2]
  right_inv color := by
    funext v
    dsimp only
    cases h : (gridEquiv hms).symm v with
    | inl y =>
      rcases y with ⟨idx, loc⟩
      dsimp only
      have hv : embed hms (idx, loc) = v := by
        have := (gridEquiv hms).apply_symm_apply v
        rw [h] at this
        exact this
      rw [hv]
    | inr r =>
      dsimp only
      have hv : r.1 = v := by
        have := (gridEquiv hms).apply_symm_apply v
        rw [h] at this
        exact this
      rw [hv]

private lemma coloringEquiv_apply_inl {s m n : ℕ} (hms : m * s ≤ n)
    (f : Fin m × Fin m → (Fin s × Fin s → Fin 2))
    (g : {v : Grid 2 n // v ∉ Set.range (embed hms)} → Fin 2)
    (idx : Fin m × Fin m) (loc : Fin s × Fin s) :
    coloringEquiv hms (f, g) (embed hms (idx, loc)) = f idx loc := by
  show (match (gridEquiv hms).symm (embed hms (idx, loc)) with
    | Sum.inl (idx', loc') => f idx' loc'
    | Sum.inr r => g r) = f idx loc
  have h1 : (gridEquiv hms).symm (embed hms (idx, loc)) = Sum.inl (idx, loc) :=
    (gridEquiv hms).symm_apply_apply (Sum.inl (idx, loc))
  rw [h1]

private lemma coloringEquiv_apply_inr {s m n : ℕ} (hms : m * s ≤ n)
    (f : Fin m × Fin m → (Fin s × Fin s → Fin 2))
    (g : {v : Grid 2 n // v ∉ Set.range (embed hms)} → Fin 2)
    (r : {v : Grid 2 n // v ∉ Set.range (embed hms)}) :
    coloringEquiv hms (f, g) r.1 = g r := by
  show (match (gridEquiv hms).symm r.1 with
    | Sum.inl (idx', loc') => f idx' loc'
    | Sum.inr r' => g r') = g r
  have h2 : (gridEquiv hms).symm r.1 = Sum.inr r :=
    (gridEquiv hms).symm_apply_apply (Sum.inr r)
  rw [h2]

private lemma probability_block_bound {n k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k - 1 ≤ n)
    (p : Fin 2 → ℝ) (hp_nonneg : ∀ c, 0 ≤ p c) (hp_sum : (∑ c : Fin 2, p c) = 1) :
    let s := 2 * k - 1
    let m := n / s
    let qZ := p 0 ^ (s * s)
    let qO := p 1 * p 0 ^ (s * s - 1)
    probability 2 n k 2 p ≤ (1 - qZ) ^ (m * m) + (1 - qO) ^ (m * m) := by
  classical
  intro s m qZ qO
  have hms : m * s ≤ n := Nat.div_mul_le_self n s
  have hks : k - 1 < s := by dsimp [s]; omega
  let cLoc : Fin s × Fin s := (⟨k - 1, hks⟩, ⟨k - 1, hks⟩)
  let patZ : Fin s × Fin s → Fin 2 := fun _ => 0
  let patO : Fin s × Fin s → Fin 2 := fun loc => if loc = cLoc then 1 else 0
  let φ := coloringEquiv hms
  let Good : Coloring 2 n 2 → Prop := fun color =>
    (∃ idxZ, (φ.symm color).1 idxZ = patZ) ∧ (∃ idxO, (φ.symm color).1 idxO = patO)
  have hGood_notId : ∀ color, Good color → ¬ Identifiable (k := k) color := by
    intro color ⟨⟨idxZ, hZ⟩, ⟨idxO, hO⟩⟩
    let a : Fin 2 → ℕ := fun i => (if i = 0 then idxO.1.val else idxO.2.val) * s
    let b : Fin 2 → ℕ := fun i => (if i = 0 then idxZ.1.val else idxZ.2.val) * s
    have ha : ∀ i : Fin 2, a i + s ≤ n := by
      intro i
      fin_cases i
      · have := idxO.1.isLt; dsimp [a]; nlinarith
      · have := idxO.2.isLt; dsimp [a]; nlinarith
    have hb : ∀ i : Fin 2, b i + s ≤ n := by
      intro i
      fin_cases i
      · have := idxZ.1.isLt; dsimp [b]; nlinarith
      · have := idxZ.2.isLt; dsimp [b]; nlinarith
    have hidx_ne : idxO ≠ idxZ := by
      intro heq
      have h1 : patO cLoc = patZ cLoc := by
        calc patO cLoc = (φ.symm color).1 idxO cLoc := by rw [hO]
          _ = (φ.symm color).1 idxZ cLoc := by rw [heq]
          _ = patZ cLoc := by rw [hZ]
      simp [patO, patZ] at h1
    have hdisj : ∃ i : Fin 2, a i + s ≤ b i ∨ b i + s ≤ a i := by
      by_cases h0 : idxO.1 = idxZ.1
      · have h1 : idxO.2 ≠ idxZ.2 := fun h => hidx_ne (Prod.ext h0 h)
        refine ⟨1, ?_⟩
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h1) with hlt | hgt
        · left; dsimp [a, b]; nlinarith
        · right; dsimp [a, b]; nlinarith
      · refine ⟨0, ?_⟩
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h0) with hlt | hgt
        · left; dsimp [a, b]; nlinarith
        · right; dsimp [a, b]; nlinarith
    have hA : ∀ v : Grid 2 n, (∀ i : Fin 2, a i ≤ (v i).val ∧ (v i).val < a i + s) →
        color v = if (∀ i : Fin 2, (v i).val = a i + (k - 1)) then 1 else 0 := by
      intro v hv
      have hv0 := hv 0; have hv1 := hv 1
      dsimp [a] at hv0 hv1
      let u : Fin s := ⟨(v 0).val - idxO.1.val * s, by omega⟩
      let w : Fin s := ⟨(v 1).val - idxO.2.val * s, by omega⟩
      have hemb : embed hms (idxO, (u, w)) = v := by
        funext i; apply Fin.ext
        fin_cases i <;> simp [embed, u, w] <;> omega
      have hcol : color v = patO (u, w) := by
        calc color v = color (embed hms (idxO, (u, w))) := by rw [hemb]
          _ = (φ.symm color).1 idxO (u, w) := rfl
          _ = patO (u, w) := by rw [hO]
      rw [hcol]
      have hiff : (u, w) = cLoc ↔ (∀ i : Fin 2, (v i).val = a i + (k - 1)) := by
        constructor
        · intro heq i
          have hfst := congrArg (fun x => x.1.val) heq
          have hsnd := congrArg (fun x => x.2.val) heq
          fin_cases i <;> simp [u, w, cLoc, a] at hfst hsnd ⊢ <;> omega
        · intro hall
          have h0 := hall 0; have h1 := hall 1
          dsimp [a] at h0 h1
          ext <;> simp [u, w, cLoc] <;> omega
      by_cases hc : (u, w) = cLoc
      · simp [patO, hc, hiff.mp hc]
      · have hnot : ¬ (∀ i : Fin 2, (v i).val = a i + (k - 1)) := fun h => hc (hiff.mpr h)
        simp [patO, hc, hnot]
    have hB : ∀ v : Grid 2 n, (∀ i : Fin 2, b i ≤ (v i).val ∧ (v i).val < b i + s) →
        color v = 0 := by
      intro v hv
      have hv0 := hv 0; have hv1 := hv 1
      dsimp [b] at hv0 hv1
      let u : Fin s := ⟨(v 0).val - idxZ.1.val * s, by omega⟩
      let w : Fin s := ⟨(v 1).val - idxZ.2.val * s, by omega⟩
      have hemb : embed hms (idxZ, (u, w)) = v := by
        funext i; apply Fin.ext
        fin_cases i <;> simp [embed, u, w] <;> omega
      calc color v = color (embed hms (idxZ, (u, w))) := by rw [hemb]
        _ = (φ.symm color).1 idxZ (u, w) := rfl
        _ = patZ (u, w) := by rw [hZ]
        _ = 0 := rfl
    exact not_identifiable_of_boxes hk hkn color a b ha hb hdisj hA hB
  let ind : Prop → ℝ → ℝ := fun P x => @ite ℝ P (Classical.propDecidable P) x 0
  have ind_pos : ∀ {P : Prop} {x : ℝ}, P → ind P x = x := fun h => if_pos h
  have ind_neg : ∀ {P : Prop} {x : ℝ}, ¬ P → ind P x = 0 := fun h => if_neg h
  have ind_nonneg : ∀ {P : Prop} {x : ℝ}, 0 ≤ x → 0 ≤ ind P x := by
    intro P x hx
    by_cases h : P
    · rw [ind_pos h]; exact hx
    · rw [ind_neg h]
  have hw_nonneg : ∀ color : Coloring 2 n 2, 0 ≤ ∏ v : Grid 2 n, p (color v) := fun color =>
    Finset.prod_nonneg fun v _ => hp_nonneg (color v)
  have hprob_le : probability 2 n k 2 p ≤
      (∑ color : Coloring 2 n 2,
        ind (∀ idx : Fin m × Fin m, (φ.symm color).1 idx ≠ patZ) (∏ v : Grid 2 n, p (color v))) +
      (∑ color : Coloring 2 n 2,
        ind (∀ idx : Fin m × Fin m, (φ.symm color).1 idx ≠ patO) (∏ v : Grid 2 n, p (color v))) := by
    rw [← Finset.sum_add_distrib]
    dsimp only [probability]
    refine Finset.sum_le_sum fun color _ => ?_
    change ind (Identifiable (k := k) color) (∏ v : Grid 2 n, p (color v)) ≤ _
    by_cases hId : Identifiable (k := k) color
    · have hnotG : ¬ Good color := fun hg => hGood_notId color hg hId
      have hdisj_neg : (∀ idx, (φ.symm color).1 idx ≠ patZ) ∨
          (∀ idx, (φ.symm color).1 idx ≠ patO) := by
        by_contra hcon
        push Not at hcon
        exact hnotG hcon
      rw [ind_pos hId]
      rcases hdisj_neg with h1 | h2
      · rw [ind_pos h1]
        exact le_add_of_nonneg_right (ind_nonneg (hw_nonneg color))
      · rw [ind_pos h2]
        exact le_add_of_nonneg_left (ind_nonneg (hw_nonneg color))
    · rw [ind_neg hId]
      exact add_nonneg (ind_nonneg (hw_nonneg color)) (ind_nonneg (hw_nonneg color))
  let W_block : (Fin s × Fin s → Fin 2) → ℝ := fun b => ∏ loc : Fin s × Fin s, p (b loc)
  have hprod_split : ∀ (f : Fin m × Fin m → (Fin s × Fin s → Fin 2))
      (g : {v : Grid 2 n // v ∉ Set.range (embed hms)} → Fin 2),
      (∏ v : Grid 2 n, p (φ (f, g) v)) =
        (∏ idx : Fin m × Fin m, W_block (f idx)) *
          (∏ r : {v : Grid 2 n // v ∉ Set.range (embed hms)}, p (g r)) := by
    intro f g
    rw [← Equiv.prod_comp (gridEquiv hms)]
    rw [Fintype.prod_sum_type, Fintype.prod_prod_type]
    congr 1
    · refine Finset.prod_congr rfl fun idx _ => Finset.prod_congr rfl fun loc _ => ?_
      change p (coloringEquiv hms (f, g) (embed hms (idx, loc))) = p (f idx loc)
      rw [coloringEquiv_apply_inl]
    · refine Finset.prod_congr rfl fun r _ => ?_
      change p (coloringEquiv hms (f, g) r.1) = p (g r)
      rw [coloringEquiv_apply_inr]
  have hsum_Q : ∀ Q : (Fin s × Fin s → Fin 2) → Prop,
      (∑ color : Coloring 2 n 2,
        ind (∀ idx : Fin m × Fin m, Q ((φ.symm color).1 idx)) (∏ v : Grid 2 n, p (color v))) =
      (∑ b : Fin s × Fin s → Fin 2, ind (Q b) (W_block b)) ^ (m * m) := by
    intro Q
    rw [← Equiv.sum_comp φ]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ f : Fin m × Fin m → (Fin s × Fin s → Fin 2),
        (∑ g : {v : Grid 2 n // v ∉ Set.range (embed hms)} → Fin 2,
          ind (∀ idx, Q (f idx)) (∏ v : Grid 2 n, p (φ (f, g) v))) =
        ind (∀ idx, Q (f idx)) (∏ idx : Fin m × Fin m, W_block (f idx)) := by
      intro f
      have hsum_rest :
          (∑ g : {v : Grid 2 n // v ∉ Set.range (embed hms)} → Fin 2,
            ∏ r : {v : Grid 2 n // v ∉ Set.range (embed hms)}, p (g r)) = 1 := by
        rw [← Fintype.prod_sum]
        simp [hp_sum]
      by_cases hf : ∀ idx, Q (f idx)
      · rw [ind_pos hf]
        calc (∑ g : {v : Grid 2 n // v ∉ Set.range (embed hms)} → Fin 2,
              ind (∀ idx, Q (f idx)) (∏ v : Grid 2 n, p (φ (f, g) v)))
            = ∑ g : {v : Grid 2 n // v ∉ Set.range (embed hms)} → Fin 2,
                ((∏ idx : Fin m × Fin m, W_block (f idx)) *
                  ∏ r : {v : Grid 2 n // v ∉ Set.range (embed hms)}, p (g r)) := by
                refine Finset.sum_congr rfl fun g _ => ?_
                rw [ind_pos hf, hprod_split]
          _ = (∏ idx : Fin m × Fin m, W_block (f idx)) *
                ∑ g : {v : Grid 2 n // v ∉ Set.range (embed hms)} → Fin 2,
                  ∏ r : {v : Grid 2 n // v ∉ Set.range (embed hms)}, p (g r) := by
                rw [← Finset.mul_sum]
          _ = ∏ idx : Fin m × Fin m, W_block (f idx) := by rw [hsum_rest, mul_one]
      · rw [ind_neg hf]
        trans ∑ _g : {v : Grid 2 n // v ∉ Set.range (embed hms)} → Fin 2, (0 : ℝ)
        · refine Finset.sum_congr rfl fun _g _ => ind_neg hf
        · exact Finset.sum_const_zero
    simp_rw [hinner]
    have hprod_ite : ∀ f : Fin m × Fin m → (Fin s × Fin s → Fin 2),
        ind (∀ idx, Q (f idx)) (∏ idx : Fin m × Fin m, W_block (f idx)) =
          ∏ idx : Fin m × Fin m, ind (Q (f idx)) (W_block (f idx)) := by
      intro f
      by_cases hf : ∀ idx, Q (f idx)
      · rw [ind_pos hf]
        exact Finset.prod_congr rfl fun idx _ => (ind_pos (hf idx)).symm
      · rw [ind_neg hf]
        push Not at hf
        rcases hf with ⟨idx₀, hidx₀⟩
        exact (Finset.prod_eq_zero (Finset.mem_univ idx₀) (ind_neg hidx₀)).symm
    simp_rw [hprod_ite]
    rw [← Fintype.prod_sum (fun (_ : Fin m × Fin m) b => ind (Q b) (W_block b))]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have hsum_ne : ∀ b₀ : Fin s × Fin s → Fin 2,
      (∑ b : Fin s × Fin s → Fin 2, ind (b ≠ b₀) (W_block b)) = 1 - W_block b₀ := by
    intro b₀
    have htot : (∑ b : Fin s × Fin s → Fin 2, W_block b) = 1 := by
      dsimp [W_block]
      rw [← Fintype.prod_sum]
      simp [hp_sum]
    have hite : (∑ b : Fin s × Fin s → Fin 2, ind (b ≠ b₀) (W_block b)) =
        ∑ b ∈ Finset.univ.erase b₀, W_block b := by
      calc (∑ b : Fin s × Fin s → Fin 2, ind (b ≠ b₀) (W_block b))
          = ∑ b ∈ Finset.univ.erase b₀, ind (b ≠ b₀) (W_block b) +
              ind (b₀ ≠ b₀) (W_block b₀) := by
              rw [← Finset.sum_erase_add Finset.univ (fun b => ind (b ≠ b₀) (W_block b))
                (Finset.mem_univ b₀)]
        _ = ∑ b ∈ Finset.univ.erase b₀, W_block b + 0 := by
              congr 1
              · refine Finset.sum_congr rfl fun b hb => ind_pos (Finset.mem_erase.mp hb).1
              · exact ind_neg (fun h => h rfl)
        _ = ∑ b ∈ Finset.univ.erase b₀, W_block b := add_zero _
    have hsplit : (∑ b ∈ Finset.univ.erase b₀, W_block b) + W_block b₀ =
        ∑ b : Fin s × Fin s → Fin 2, W_block b :=
      Finset.sum_erase_add Finset.univ W_block (Finset.mem_univ b₀)
    rw [hite]
    exact eq_sub_of_add_eq (hsplit.trans htot)
  have hWZ : W_block patZ = qZ := by
    dsimp [W_block, patZ, qZ]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have hWO : W_block patO = qO := by
    dsimp [W_block, patO, qO]
    rw [← Finset.mul_prod_erase Finset.univ (fun loc => p (if loc = cLoc then 1 else 0))
      (Finset.mem_univ cLoc)]
    simp only [↓reduceIte]
    congr 1
    calc ∏ loc ∈ Finset.univ.erase cLoc, p (if loc = cLoc then 1 else 0)
        = ∏ _loc ∈ Finset.univ.erase cLoc, p 0 := by
          refine Finset.prod_congr rfl fun loc hloc => ?_
          rw [if_neg (Finset.mem_erase.mp hloc).1]
      _ = p 0 ^ (Finset.univ.erase cLoc).card := Finset.prod_const _
      _ = p 0 ^ (s * s - 1) := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ cLoc), Finset.card_univ,
            Fintype.card_prod, Fintype.card_fin]
  have hZ_term : (∑ color : Coloring 2 n 2,
      ind (∀ idx : Fin m × Fin m, (φ.symm color).1 idx ≠ patZ) (∏ v : Grid 2 n, p (color v))) =
      (1 - qZ) ^ (m * m) := by
    calc (∑ color : Coloring 2 n 2,
          ind (∀ idx : Fin m × Fin m, (φ.symm color).1 idx ≠ patZ) (∏ v : Grid 2 n, p (color v)))
        = (∑ b : Fin s × Fin s → Fin 2, ind (b ≠ patZ) (W_block b)) ^ (m * m) :=
            hsum_Q (fun b => b ≠ patZ)
      _ = (1 - qZ) ^ (m * m) := by rw [hsum_ne patZ, hWZ]
  have hO_term : (∑ color : Coloring 2 n 2,
      ind (∀ idx : Fin m × Fin m, (φ.symm color).1 idx ≠ patO) (∏ v : Grid 2 n, p (color v))) =
      (1 - qO) ^ (m * m) := by
    calc (∑ color : Coloring 2 n 2,
          ind (∀ idx : Fin m × Fin m, (φ.symm color).1 idx ≠ patO) (∏ v : Grid 2 n, p (color v)))
        = (∑ b : Fin s × Fin s → Fin 2, ind (b ≠ patO) (W_block b)) ^ (m * m) :=
            hsum_Q (fun b => b ≠ patO)
      _ = (1 - qO) ^ (m * m) := by rw [hsum_ne patO, hWO]
  rw [hZ_term, hO_term] at hprob_le
  exact hprob_le

/-! ## Section 3: Explicit counterexample parameters and asymptotic bound -/

private noncomputable def alpha : ℝ := 2⁻¹ ^ 120

private noncomputable def pCounter : Fin 2 → ℝ := fun i => if i = 0 then 1 - alpha else alpha

private lemma alpha_pos : 0 < alpha := by unfold alpha; norm_num

private lemma alpha_le_half : alpha ≤ 1 / 2 := by unfold alpha; norm_num

private lemma pCounter_pos : ∀ c : Fin 2, 0 < pCounter c := by
  intro c
  fin_cases c <;> (simp [pCounter, alpha]; try norm_num)

private lemma pCounter_sum : (∑ c : Fin 2, pCounter c) = 1 := by
  simp [Fin.sum_univ_two, pCounter]

private lemma entropy_pCounter_gt : 72 * alpha < entropy pCounter := by
  have hent : entropy pCounter = -(1 - alpha) * Real.log (1 - alpha) + alpha * (-Real.log alpha) := by
    simp [entropy, Fin.sum_univ_two, pCounter]
    ring
  have h1m_pos : 0 < 1 - alpha := by unfold alpha; norm_num
  have h1m_le : 1 - alpha ≤ 1 := by unfold alpha; norm_num
  have hlog1m_nonpos : Real.log (1 - alpha) ≤ 0 := Real.log_nonpos h1m_pos.le h1m_le
  have hterm1 : 0 ≤ -(1 - alpha) * Real.log (1 - alpha) := by nlinarith
  have hlog_alpha : -Real.log alpha = 120 * Real.log 2 := by
    have ha : alpha = ((2 : ℝ) ^ 120)⁻¹ := by unfold alpha; norm_num
    rw [ha, Real.log_inv, neg_neg, Real.log_pow]
    norm_num
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have h72 : 72 < -Real.log alpha := by linarith
  have hterm2 : 72 * alpha < alpha * (-Real.log alpha) := by
    nlinarith [alpha_pos]
  linarith

private lemma neg_log_one_sub_alpha_le : -Real.log (1 - alpha) ≤ 2 * alpha := by
  have hpos : 0 < (1 - alpha)⁻¹ := by unfold alpha; norm_num
  have hle := Real.log_le_sub_one_of_pos hpos
  rw [Real.log_inv] at hle
  have halg : (1 - alpha)⁻¹ - 1 ≤ 2 * alpha := by unfold alpha; norm_num
  linarith

private lemma neg_log_one_sub_alpha_bound : 36 * (-Real.log (1 - alpha)) ≤ entropy pCounter := by
  have h1 := entropy_pCounter_gt
  have h2 := neg_log_one_sub_alpha_le
  linarith

private lemma entropy_pCounter_pos : 0 < entropy pCounter := by
  have h1 := entropy_pCounter_gt
  have h2 := alpha_pos
  linarith

private noncomputable def L (n : ℕ) : ℝ :=
  2 * Real.log ((n : ℝ) ^ 2) / entropy pCounter

private noncomputable def kCounter (n : ℕ) : ℕ :=
  max 1 (Nat.ceil (Real.sqrt (L n)))

private lemma L_eq (n : ℕ) : L n = 4 * Real.log (n : ℝ) / entropy pCounter := by
  dsimp [L]
  rw [Real.log_pow]
  ring

private lemma L_nonneg {n : ℕ} (hn : 1 ≤ n) : 0 ≤ L n := by
  rw [L_eq]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  exact div_nonneg (mul_nonneg (by norm_num) hlog) entropy_pCounter_pos.le

private lemma kCounter_bounds : ∀ᶠ n in atTop, 1 ≤ kCounter n ∧ kCounter n ≤ n := by
  let N := max 1 (Nat.ceil (4 / entropy pCounter))
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hnR_pos : 0 < (n : ℝ) := by exact_mod_cast hn1
  have h4e_le : 4 / entropy pCounter ≤ (n : ℝ) := by
    have hceil : Nat.ceil (4 / entropy pCounter) ≤ n := le_trans (le_max_right _ _) hn
    exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) := by
    have := Real.log_le_sub_one_of_pos hnR_pos
    linarith
  have hL_le : L n ≤ (n : ℝ) ^ 2 := by
    rw [L_eq]
    have h1 : 4 * Real.log (n : ℝ) / entropy pCounter = (4 / entropy pCounter) * Real.log (n : ℝ) := by ring
    rw [h1]
    have h2 : (4 / entropy pCounter) * Real.log (n : ℝ) ≤ (n : ℝ) * (n : ℝ) := by
      have h4e_pos : 0 ≤ 4 / entropy pCounter := div_nonneg (by norm_num) entropy_pCounter_pos.le
      nlinarith
    linarith [sq (n : ℝ)]
  have hsqrt_le : Real.sqrt (L n) ≤ (n : ℝ) := by
    rw [Real.sqrt_le_iff]
    exact ⟨hnR_pos.le, hL_le⟩
  have hceil_le : Nat.ceil (Real.sqrt (L n)) ≤ n := Nat.ceil_le.mpr hsqrt_le
  exact ⟨le_max_left _ _, max_le hn1 hceil_le⟩

private lemma kCounter_above_threshold :
    ∀ᶠ (n : ℕ) in atTop,
      (1 + (1 / 2 : ℝ)) * Real.log ((n : ℝ) ^ 2) / entropy pCounter ≤ (kCounter n : ℝ) ^ 2 := by
  refine Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
  have hL_nonneg := L_nonneg hn
  have hsqrt_le : Real.sqrt (L n) ≤ (kCounter n : ℝ) := by
    have h1 : Real.sqrt (L n) ≤ (Nat.ceil (Real.sqrt (L n)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (Real.sqrt (L n)) : ℝ) ≤ (kCounter n : ℝ) := by
      exact_mod_cast le_max_right 1 (Nat.ceil (Real.sqrt (L n)))
    exact h1.trans h2
  have hL_le_k2 : L n ≤ (kCounter n : ℝ) ^ 2 := by
    calc L n = Real.sqrt (L n) ^ 2 := (Real.sq_sqrt hL_nonneg).symm
      _ ≤ (kCounter n : ℝ) ^ 2 := by nlinarith [Real.sqrt_nonneg (L n)]
  have hlog_nonneg : 0 ≤ Real.log ((n : ℝ) ^ 2) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact Real.log_nonneg (by nlinarith)
  have h32 : (1 + (1 / 2 : ℝ)) * Real.log ((n : ℝ) ^ 2) / entropy pCounter ≤ L n := by
    dsimp [L]
    have h1 : (1 + (1 / 2 : ℝ)) * Real.log ((n : ℝ) ^ 2) ≤ 2 * Real.log ((n : ℝ) ^ 2) := by linarith
    exact div_le_div_of_nonneg_right h1 entropy_pCounter_pos.le
  exact h32.trans hL_le_k2

private lemma exp_neg_two_lt : Real.exp (-2 : ℝ) < 1 / 4 := by
  have hexp1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hexp2 : 4 < Real.exp 2 := by
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith only [hexp1, h2]
  rw [Real.exp_neg, ← one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) hexp2

private lemma probability_eventually_le_half :
    ∀ᶠ n in atTop, probability 2 n (kCounter n) 2 pCounter ≤ 1 / 2 := by
  let N₁ := Nat.ceil (Real.exp (entropy pCounter)) + 1
  let N₂ := Nat.ceil (16 * (72 / entropy pCounter)) + 1
  let N₃ := Nat.ceil ((576 / (alpha * entropy pCounter)) ^ 2) + 1
  let N := max N₁ (max N₂ N₃)
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hn3 : N₃ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  have hn_pos_nat : 1 ≤ n := by omega
  have hnR_pos : 0 < (n : ℝ) := by exact_mod_cast hn_pos_nat
  -- Step 1: L n ≥ 4
  have hL_ge_4 : 4 ≤ L n := by
    have hexp_le : Real.exp (entropy pCounter) ≤ (n : ℝ) := by
      have h1 : Nat.ceil (Real.exp (entropy pCounter)) ≤ n := by omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hlog_ge : entropy pCounter ≤ Real.log (n : ℝ) := by
      calc entropy pCounter = Real.log (Real.exp (entropy pCounter)) := (Real.log_exp _).symm
        _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos _) hexp_le
    rw [L_eq]
    rw [le_div_iff₀ entropy_pCounter_pos]
    linarith
  have hsqrt_ge_2 : 2 ≤ Real.sqrt (L n) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  have hk_ge_2 : 2 ≤ kCounter n := by
    have h1_lt : (1 : ℝ) < Real.sqrt (L n) := by linarith
    have h2_le_ceil : 2 ≤ Nat.ceil (Real.sqrt (L n)) := Nat.lt_ceil.mpr (by simpa using h1_lt)
    exact le_trans h2_le_ceil (le_max_right _ _)
  have hk_eq_ceil : kCounter n = Nat.ceil (Real.sqrt (L n)) := by
    dsimp [kCounter]
    have h0_lt : (0 : ℝ) < Real.sqrt (L n) := by linarith
    have h1_le : 1 ≤ Nat.ceil (Real.sqrt (L n)) := Nat.lt_ceil.mpr (by simpa using h0_lt)
    exact max_eq_right h1_le
  -- Step 2: bound s = 2 * kCounter n - 1
  set k := kCounter n
  set s := 2 * k - 1
  have hs_ge_3 : 3 ≤ s := by dsimp [s]; omega
  have hs_pos_nat : 0 < s := by omega
  have hk_lt : (k : ℝ) < 3 / 2 * Real.sqrt (L n) := by
    have hceil_lt : (Nat.ceil (Real.sqrt (L n)) : ℝ) < Real.sqrt (L n) + 1 :=
      Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
    rw [← hk_eq_ceil] at hceil_lt
    linarith
  have hs_le_real : (s : ℝ) ≤ 3 * Real.sqrt (L n) := by
    have hs_le_2k : (s : ℝ) ≤ 2 * (k : ℝ) := by
      have : s ≤ 2 * k := Nat.sub_le _ _
      exact_mod_cast this
    linarith
  have hsqL : Real.sqrt (L n) ^ 2 = L n := Real.sq_sqrt (by linarith)
  have hs2_le_L : (s : ℝ) ^ 2 ≤ 9 * L n := by
    have hs_nonneg : 0 ≤ (s : ℝ) := by exact_mod_cast Nat.zero_le s
    have hsq : (s : ℝ) ^ 2 ≤ (3 * Real.sqrt (L n)) ^ 2 := by nlinarith
    calc (s : ℝ) ^ 2 ≤ 9 * Real.sqrt (L n) ^ 2 := by linarith
      _ = 9 * L n := by rw [hsqL]
  have hs2_le_log : (s : ℝ) ^ 2 ≤ 36 * Real.log (n : ℝ) / entropy pCounter := by
    rw [L_eq] at hs2_le_L
    calc (s : ℝ) ^ 2 ≤ 9 * (4 * Real.log (n : ℝ) / entropy pCounter) := hs2_le_L
      _ = 36 * Real.log (n : ℝ) / entropy pCounter := by ring
  -- Step 3: (1 - alpha) ^ (s * s) ≥ (n : ℝ)⁻¹
  have hs2_log1m : (s : ℝ) ^ 2 * (-Real.log (1 - alpha)) ≤ Real.log (n : ℝ) := by
    have h_neg : 0 ≤ -Real.log (1 - alpha) := by
      have h1m_pos : 0 < 1 - alpha := by unfold alpha; norm_num
      have h1m_le : 1 - alpha ≤ 1 := by unfold alpha; norm_num
      linarith [Real.log_nonpos h1m_pos.le h1m_le]
    calc (s : ℝ) ^ 2 * (-Real.log (1 - alpha))
        ≤ (36 * Real.log (n : ℝ) / entropy pCounter) * (-Real.log (1 - alpha)) :=
          mul_le_mul_of_nonneg_right hs2_le_log h_neg
      _ = Real.log (n : ℝ) * (36 * (-Real.log (1 - alpha)) / entropy pCounter) := by ring
      _ ≤ Real.log (n : ℝ) * 1 := by
          have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn_pos_nat)
          have hratio : 36 * (-Real.log (1 - alpha)) / entropy pCounter ≤ 1 :=
            (div_le_one entropy_pCounter_pos).mpr neg_log_one_sub_alpha_bound
          exact mul_le_mul_of_nonneg_left hratio hlog_nonneg
      _ = Real.log (n : ℝ) := mul_one _
  have h1m_pos : 0 < 1 - alpha := by unfold alpha; norm_num
  have h1m_le_1 : 1 - alpha ≤ 1 := by unfold alpha; norm_num
  have hpow_ge_inv : (n : ℝ)⁻¹ ≤ (1 - alpha) ^ (s * s) := by
    have hpow_eq : (1 - alpha) ^ (s * s) = Real.exp (((s : ℝ) ^ 2) * Real.log (1 - alpha)) := by
      rw [← Real.rpow_natCast (1 - alpha) (s * s), Real.rpow_def_of_pos h1m_pos]
      congr 1
      push_cast
      ring
    rw [hpow_eq]
    have hinv_eq : (n : ℝ)⁻¹ = Real.exp (-Real.log (n : ℝ)) := by
      rw [Real.exp_neg, Real.exp_log hnR_pos]
    rw [hinv_eq]
    exact Real.exp_le_exp.mpr (by linarith)
  -- Step 4: bound log n ≤ 2 * √n and show 2 * s ≤ n
  have hlog_sqrt : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    have hsq : (n : ℝ) = Real.sqrt (n : ℝ) ^ 2 := (Real.sq_sqrt hnR_pos.le).symm
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnR_pos
    have h1 : Real.log (Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
    calc Real.log (n : ℝ) = Real.log (Real.sqrt (n : ℝ) ^ 2) := by rw [← hsq]
      _ = 2 * Real.log (Real.sqrt (n : ℝ)) := by rw [Real.log_pow]; norm_num
      _ ≤ 2 * Real.sqrt (n : ℝ) := by linarith
  have hs2_le_sqrt : (s : ℝ) ^ 2 ≤ (72 / entropy pCounter) * Real.sqrt (n : ℝ) := by
    have h1 : 36 * Real.log (n : ℝ) / entropy pCounter ≤
        (72 / entropy pCounter) * Real.sqrt (n : ℝ) := by
      have hdiv : 0 ≤ 36 / entropy pCounter := div_nonneg (by norm_num) entropy_pCounter_pos.le
      calc 36 * Real.log (n : ℝ) / entropy pCounter
          = (36 / entropy pCounter) * Real.log (n : ℝ) := by ring
        _ ≤ (36 / entropy pCounter) * (2 * Real.sqrt (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_sqrt hdiv
        _ = (72 / entropy pCounter) * Real.sqrt (n : ℝ) := by ring
    exact hs2_le_log.trans h1
  have hs2_le_n2_div16 : (s : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 / 16 := by
    have hC_le : 16 * (72 / entropy pCounter) ≤ (n : ℝ) := by
      have h1 : Nat.ceil (16 * (72 / entropy pCounter)) ≤ n := by omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hsqrt_le_n : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      rw [Real.sqrt_le_iff]
      refine ⟨hnR_pos.le, ?_⟩
      have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos_nat
      nlinarith
    have h72_pos : 0 ≤ 72 / entropy pCounter := div_nonneg (by norm_num) entropy_pCounter_pos.le
    calc (s : ℝ) ^ 2 ≤ (72 / entropy pCounter) * Real.sqrt (n : ℝ) := hs2_le_sqrt
      _ ≤ (72 / entropy pCounter) * (n : ℝ) := mul_le_mul_of_nonneg_left hsqrt_le_n h72_pos
      _ ≤ ((n : ℝ) / 16) * (n : ℝ) := by nlinarith
      _ = (n : ℝ) ^ 2 / 16 := by ring
  have hs_le_n_div4 : (s : ℝ) ≤ (n : ℝ) / 4 := by
    have hs_nonneg : 0 ≤ (s : ℝ) := by exact_mod_cast Nat.zero_le s
    nlinarith
  have h2s_le_n : 2 * s ≤ n := by
    have h2sR : (2 * s : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast h2sR
  have hs_le_n : s ≤ n := by omega
  -- Step 5: M * qO ≥ 2
  set m := n / s
  have hm_ge_1 : 1 ≤ m := Nat.div_pos hs_le_n hs_pos_nat
  have hm_ge_real : (n : ℝ) / (2 * (s : ℝ)) ≤ (m : ℝ) := by
    have hmod_lt : n % s < s := Nat.mod_lt n hs_pos_nat
    have hdiv_eq : m * s + n % s = n := Nat.div_add_mod' n s
    have hn_lt : n < (m + 1) * s := by nlinarith
    have hm1_le_2m : m + 1 ≤ 2 * m := by omega
    have hn_lt2 : n < 2 * m * s := lt_of_lt_of_le hn_lt (Nat.mul_le_mul_right s hm1_le_2m)
    have hn_lt2R : (n : ℝ) < 2 * (m : ℝ) * (s : ℝ) := by exact_mod_cast hn_lt2
    have hsR_pos : 0 < (s : ℝ) := by exact_mod_cast hs_pos_nat
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hm2_ge : (n : ℝ) ^ 2 / (4 * (s : ℝ) ^ 2) ≤ (m : ℝ) ^ 2 := by
    have h1 : ((n : ℝ) / (2 * (s : ℝ))) ^ 2 ≤ (m : ℝ) ^ 2 := by
      have hsR_pos : 0 ≤ (s : ℝ) := by exact_mod_cast Nat.zero_le s
      have hdiv_nonneg : 0 ≤ (n : ℝ) / (2 * (s : ℝ)) := by positivity
      nlinarith
    calc (n : ℝ) ^ 2 / (4 * (s : ℝ) ^ 2) = ((n : ℝ) / (2 * (s : ℝ))) ^ 2 := by ring
      _ ≤ (m : ℝ) ^ 2 := h1
  set qZ := pCounter 0 ^ (s * s)
  set qO := pCounter 1 * pCounter 0 ^ (s * s - 1)
  have hqO_ge : alpha * (n : ℝ)⁻¹ ≤ qO := by
    have hqO_val : qO = alpha * (1 - alpha) ^ (s * s - 1) := by simp [qO, pCounter]
    rw [hqO_val]
    have hpow_le : (1 - alpha) ^ (s * s) ≤ (1 - alpha) ^ (s * s - 1) :=
      pow_le_pow_of_le_one h1m_pos.le h1m_le_1 (Nat.sub_le _ _)
    exact mul_le_mul_of_nonneg_left (hpow_ge_inv.trans hpow_le) alpha_pos.le
  have hqO_le_qZ : qO ≤ qZ := by
    have hqO_val : qO = alpha * (1 - alpha) ^ (s * s - 1) := by simp [qO, pCounter]
    have hqZ_val : qZ = (1 - alpha) ^ (s * s) := by simp [qZ, pCounter]
    rw [hqO_val, hqZ_val]
    have hss : 1 ≤ s * s := by nlinarith
    have hpow : (1 - alpha) ^ (s * s) = (1 - alpha) * (1 - alpha) ^ (s * s - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hss, pow_succ']
    rw [hpow]
    have hal : alpha ≤ 1 - alpha := by unfold alpha; norm_num
    exact mul_le_mul_of_nonneg_right hal (pow_nonneg h1m_pos.le _)
  have hMqO_ge_2 : 2 ≤ ((m * m : ℕ) : ℝ) * qO := by
    have hsqrt_ge : 576 / (alpha * entropy pCounter) ≤ Real.sqrt (n : ℝ) := by
      have hN3_le : (576 / (alpha * entropy pCounter)) ^ 2 ≤ (n : ℝ) := by
        have h1 : Nat.ceil ((576 / (alpha * entropy pCounter)) ^ 2) ≤ n := by omega
        exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
      have hpos : 0 ≤ 576 / (alpha * entropy pCounter) :=
        div_nonneg (by norm_num) (mul_pos alpha_pos entropy_pCounter_pos).le
      exact (Real.le_sqrt hpos hnR_pos.le).mpr hN3_le
    have hcast : ((m * m : ℕ) : ℝ) = (m : ℝ) ^ 2 := by
      rw [Nat.cast_mul, sq]
    have hstep1 : ((n : ℝ) ^ 2 / (4 * (s : ℝ) ^ 2)) * (alpha * (n : ℝ)⁻¹) ≤
        ((m * m : ℕ) : ℝ) * qO := by
      rw [hcast]
      have hright_nonneg : 0 ≤ alpha * (n : ℝ)⁻¹ :=
        mul_nonneg alpha_pos.le (inv_nonneg.mpr hnR_pos.le)
      exact mul_le_mul hm2_ge hqO_ge hright_nonneg (sq_nonneg _)
    have hstep2 : (alpha * entropy pCounter / 288) * Real.sqrt (n : ℝ) ≤
        ((n : ℝ) ^ 2 / (4 * (s : ℝ) ^ 2)) * (alpha * (n : ℝ)⁻¹) := by
      have hsR_pos : 0 < (s : ℝ) := by exact_mod_cast hs_pos_nat
      have h4s2_le : 4 * (s : ℝ) ^ 2 ≤ (288 / entropy pCounter) * Real.sqrt (n : ℝ) := by
        calc 4 * (s : ℝ) ^ 2 ≤ 4 * ((72 / entropy pCounter) * Real.sqrt (n : ℝ)) := by
              linarith [hs2_le_sqrt]
          _ = (288 / entropy pCounter) * Real.sqrt (n : ℝ) := by ring
      have h4s2_pos : 0 < 4 * (s : ℝ) ^ 2 := by positivity
      have hinv_ge : 1 / ((288 / entropy pCounter) * Real.sqrt (n : ℝ)) ≤ 1 / (4 * (s : ℝ) ^ 2) :=
        one_div_le_one_div_of_le h4s2_pos h4s2_le
      have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnR_pos
      calc (alpha * entropy pCounter / 288) * Real.sqrt (n : ℝ)
          = (alpha * (n : ℝ)) * (1 / ((288 / entropy pCounter) * Real.sqrt (n : ℝ))) := by
              have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hnR_pos.le
              field_simp [hsqrt_pos.ne', entropy_pCounter_pos.ne']
              rw [hsq]
        _ ≤ (alpha * (n : ℝ)) * (1 / (4 * (s : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hinv_ge (mul_nonneg alpha_pos.le hnR_pos.le)
        _ = ((n : ℝ) ^ 2 / (4 * (s : ℝ) ^ 2)) * (alpha * (n : ℝ)⁻¹) := by
            field_simp [hnR_pos.ne', hsR_pos.ne']
    have hstep3 : 2 ≤ (alpha * entropy pCounter / 288) * Real.sqrt (n : ℝ) := by
      have hae_pos : 0 < alpha * entropy pCounter / 288 :=
        div_pos (mul_pos alpha_pos entropy_pCounter_pos) (by norm_num)
      calc 2 = (alpha * entropy pCounter / 288) * (576 / (alpha * entropy pCounter)) := by
            field_simp [alpha_pos.ne', entropy_pCounter_pos.ne']
            norm_num
        _ ≤ (alpha * entropy pCounter / 288) * Real.sqrt (n : ℝ) :=
            mul_le_mul_of_nonneg_left hsqrt_ge hae_pos.le
    exact hstep3.trans (hstep2.trans hstep1)
  -- Step 6: bound (1 - qZ)^(m*m) + (1 - qO)^(m*m) ≤ 1/2
  have hprob_main := probability_block_bound (by omega : 1 ≤ k) hs_le_n pCounter
    (fun c => (pCounter_pos c).le) pCounter_sum
  have hqZ_le_1 : qZ ≤ 1 := by
    have hqZ_val : qZ = (1 - alpha) ^ (s * s) := by simp [qZ, pCounter]
    rw [hqZ_val]
    exact pow_le_one₀ h1m_pos.le h1m_le_1
  have hqO_le_1 : qO ≤ 1 := hqO_le_qZ.trans hqZ_le_1
  have h1qO_nonneg : 0 ≤ 1 - qO := sub_nonneg.mpr hqO_le_1
  have h1qZ_nonneg : 0 ≤ 1 - qZ := sub_nonneg.mpr hqZ_le_1
  have h1qZ_le_1qO : (1 - qZ) ^ (m * m) ≤ (1 - qO) ^ (m * m) :=
    pow_le_pow_left₀ h1qZ_nonneg (sub_le_sub_left hqO_le_qZ 1) (m * m)
  have h1qO_exp : (1 - qO) ^ (m * m) ≤ Real.exp (-(((m * m : ℕ) : ℝ) * qO)) := by
    have hbase : 1 - qO ≤ Real.exp (-qO) := by
      linarith only [Real.add_one_le_exp (-qO)]
    calc (1 - qO) ^ (m * m) ≤ (Real.exp (-qO)) ^ (m * m) :=
          pow_le_pow_left₀ h1qO_nonneg hbase (m * m)
      _ = Real.exp (-(((m * m : ℕ) : ℝ) * qO)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
  have hexp_le_2 : Real.exp (-(((m * m : ℕ) : ℝ) * qO)) ≤ Real.exp (-2 : ℝ) :=
    Real.exp_le_exp.mpr (neg_le_neg hMqO_ge_2)
  calc probability 2 n k 2 pCounter
      ≤ (1 - qZ) ^ (m * m) + (1 - qO) ^ (m * m) := hprob_main
    _ ≤ (1 - qO) ^ (m * m) + (1 - qO) ^ (m * m) := add_le_add h1qZ_le_1qO le_rfl
    _ ≤ Real.exp (-2 : ℝ) + Real.exp (-2 : ℝ) :=
        add_le_add (h1qO_exp.trans hexp_le_2) (h1qO_exp.trans hexp_le_2)
    _ ≤ (1 / 4 : ℝ) + (1 / 4 : ℝ) :=
        add_le_add exp_neg_two_lt.le exp_neg_two_lt.le
    _ = 1 / 2 := by norm_num

end Disproof261105532

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2611_05532.main) := by
  intro h
  have hspec := h 2 2 le_rfl le_rfl Disproof261105532.pCounter
  change
    (∀ c : Fin 2, 0 < Disproof261105532.pCounter c) →
    (∑ c : Fin 2, Disproof261105532.pCounter c) = 1 →
    ∀ ε : ℝ, 0 < ε →
    ∀ k : ℕ → ℕ, (∀ᶠ n in atTop, 1 ≤ k n ∧ k n ≤ n) →
      ((∀ᶠ (n : ℕ) in atTop,
          (k n : ℝ) ^ 2 ≤ (1 - ε) * Real.log ((n : ℝ) ^ 2) /
            Disproof261105532.entropy Disproof261105532.pCounter) →
        Tendsto (fun n => Disproof261105532.probability 2 n (k n) 2 Disproof261105532.pCounter)
          atTop (𝓝 0)) ∧
      ((∀ᶠ (n : ℕ) in atTop,
          (1 + ε) * Real.log ((n : ℝ) ^ 2) /
            Disproof261105532.entropy Disproof261105532.pCounter ≤ (k n : ℝ) ^ 2) →
        Tendsto (fun n => Disproof261105532.probability 2 n (k n) 2 Disproof261105532.pCounter)
          atTop (𝓝 1)) at hspec
  have htend : Tendsto (fun n => Disproof261105532.probability 2 n (Disproof261105532.kCounter n) 2
      Disproof261105532.pCounter) atTop (𝓝 1) :=
    (hspec Disproof261105532.pCounter_pos Disproof261105532.pCounter_sum (1 / 2) (by norm_num)
      Disproof261105532.kCounter Disproof261105532.kCounter_bounds).2
      Disproof261105532.kCounter_above_threshold
  have hgt : ∀ᶠ n in atTop, (1 / 2 : ℝ) <
      Disproof261105532.probability 2 n (Disproof261105532.kCounter n) 2 Disproof261105532.pCounter :=
    htend (Ioi_mem_nhds (by norm_num))
  have hboth := Disproof261105532.probability_eventually_le_half.and hgt
  obtain ⟨n, hle, hgt'⟩ := hboth.exists
  linarith
