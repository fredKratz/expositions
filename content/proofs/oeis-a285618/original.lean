import OMAStatements.S_oeis_a285618
namespace MorphLib

/-- Splitting a prefix of the image of a word. -/
theorem split_take (tau : ℕ → List ℕ) : ∀ (u : List ℕ) (k : ℕ), k < (u.flatMap tau).length →
    ∃ j, j < u.length ∧ ∃ p y rest, tau (u.getD j 0) = p ++ y :: rest ∧
      (u.flatMap tau).take k = (u.take j).flatMap tau ++ p ∧ (u.flatMap tau).getD k 0 = y := by
  intro u
  induction u with
  | nil => intro k hk; simp at hk
  | cons x u ih =>
    intro k hk
    by_cases hx : k < (tau x).length
    · refine ⟨0, by simp, (tau x).take k, (tau x)[k], (tau x).drop (k+1), ?_, ?_, ?_⟩
      · simp
      · simp [List.flatMap_cons, List.take_append, hx.le]
      · simp [List.flatMap_cons, List.getD_eq_getElem?_getD, List.getElem?_append_left hx, hx]
    · push_neg at hx
      have hk' : k - (tau x).length < (u.flatMap tau).length := by
        simp only [List.flatMap_cons, List.length_append] at hk; omega
      obtain ⟨j, hj, p, y, rest, h1, h2, h3⟩ := ih (k - (tau x).length) hk'
      refine ⟨j+1, by simp; omega, p, y, rest, by simpa using h1, ?_, ?_⟩
      · rw [List.flatMap_cons, List.take_append, List.take_of_length_le hx, h2]
        simp [List.flatMap_cons]
      · rw [List.flatMap_cons, List.getD_eq_getElem?_getD, List.getElem?_append_right hx,
          ← List.getD_eq_getElem?_getD, h3]

/-- Hypotheses on a growing iteration `I (k+1) = (I k).flatMap tau` from the letter `s`. -/
structure Hyp (tau : ℕ → List ℕ) (I : ℕ → List ℕ) (s : ℕ) : Prop where
  I0 : I 0 = [s]
  Isucc : ∀ k, I (k + 1) = (I k).flatMap tau
  ne : ∀ x, 1 ≤ (tau x).length
  head : ∃ t, tau s = s :: t ∧ t ≠ []
  lt : ∀ x ≤ 1, ∀ y ∈ tau x, y ≤ 1
  s1 : s ≤ 1

section Word
variable {tau : ℕ → List ℕ} {I : ℕ → List ℕ} {s : ℕ}

theorem len_flatMap (h : Hyp tau I s) (u : List ℕ) : u.length ≤ (u.flatMap tau).length := by
  induction u with
  | nil => simp
  | cons x u ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have := h.ne x
    omega

theorem I_step (h : Hyp tau I s) (k : ℕ) : ∃ t, I (k + 1) = I k ++ t := by
  induction k with
  | zero =>
    obtain ⟨t, ht, _⟩ := h.head
    exact ⟨t, by rw [h.Isucc, h.I0]; simp [ht]⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨t.flatMap tau, by rw [h.Isucc (k + 1), ht, List.flatMap_append, ← h.Isucc, ht]⟩

theorem I_mono (h : Hyp tau I s) {j k : ℕ} (hjk : j ≤ k) : ∃ t, I k = I j ++ t := by
  induction k, hjk using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ k _ ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨t', ht'⟩ := I_step h k
    exact ⟨t ++ t', by rw [ht', ht, List.append_assoc]⟩

theorem I_head (h : Hyp tau I s) (k : ℕ) : (I k).getD 0 0 = s := by
  obtain ⟨t, ht⟩ := I_mono h (Nat.zero_le k)
  rw [ht, h.I0]; simp

theorem len_I (h : Hyp tau I s) (k : ℕ) : k + 1 ≤ (I k).length := by
  induction k with
  | zero => simp [h.I0]
  | succ k ih =>
    obtain ⟨t, ht, htne⟩ := h.head
    obtain ⟨v, hv⟩ := I_mono h (Nat.zero_le k)
    rw [h.I0] at hv
    rw [h.Isucc, hv, List.singleton_append, List.flatMap_cons, ht, List.length_append]
    rw [hv, List.singleton_append, List.length_cons] at ih
    have h1 := len_flatMap h v
    have h2 : 1 ≤ t.length := by
      cases t with
      | nil => exact absurd rfl htne
      | cons _ _ => simp
    simp only [List.length_cons] at ih ⊢
    omega

theorem letters_I (h : Hyp tau I s) (k : ℕ) : ∀ y ∈ I k, y ≤ 1 := by
  induction k with
  | zero => intro y hy; rw [h.I0] at hy; simp at hy; rw [hy]; exact h.s1
  | succ k ih =>
    intro y hy
    rw [h.Isucc, List.mem_flatMap] at hy
    obtain ⟨x, hx, hy⟩ := hy
    exact h.lt x (ih x hx) y hy

/-- The letter at 0-based position `j` of the limit word. -/
def X (I : ℕ → List ℕ) (j : ℕ) : ℕ := (I (j + 1)).getD j 0

theorem X_eq (h : Hyp tau I s) (K j : ℕ) (hj : j < (I K).length) : X I j = (I K).getD j 0 := by
  unfold X
  rcases le_total (j + 1) K with hk | hk
  · obtain ⟨t, ht⟩ := I_mono h hk
    have := len_I h (j + 1)
    rw [ht, List.getD_append _ _ _ _ (by omega)]
  · obtain ⟨t, ht⟩ := I_mono h hk
    rw [ht, List.getD_append _ _ _ _ hj]

theorem X_le (h : Hyp tau I s) (j : ℕ) : X I j ≤ 1 := by
  rw [X_eq h (j + 1) j (by have := len_I h (j + 1); omega)]
  have hj : j < (I (j + 1)).length := by have := len_I h (j + 1); omega
  rw [List.getD_eq_getElem _ _ hj]
  exact letters_I h _ _ (List.getElem_mem hj)

/-- The prefix of length `k` of the limit word. -/
def pre (I : ℕ → List ℕ) (k : ℕ) : List ℕ := (List.range k).map (X I)

theorem pre_succ (k : ℕ) : pre I (k + 1) = pre I k ++ [X I k] := by
  simp [pre, List.range_succ]

theorem pre_length (k : ℕ) : (pre I k).length = k := by simp [pre]

theorem pre_eq (h : Hyp tau I s) (K k : ℕ) (hk : k ≤ (I K).length) : pre I k = (I K).take k := by
  apply List.ext_getElem
  · simp [pre]; omega
  · intro i h1 h2
    simp only [pre, List.getElem_map, List.getElem_range, List.getElem_take]
    simp only [pre_length] at h1
    rw [X_eq h K i (by omega), List.getD_eq_getElem]

theorem letters_pre (h : Hyp tau I s) (k : ℕ) : ∀ y ∈ pre I k, y ≤ 1 := by
  intro y hy
  simp only [pre, List.mem_map] at hy
  obtain ⟨j, _, rfl⟩ := hy
  exact X_le h j

/-- Every nonempty prefix is the image of a shorter prefix followed by a proper prefix of the
image of the next letter. -/
theorem decomp (h : Hyp tau I s) (k : ℕ) (hk : 1 ≤ k) :
    ∃ j, j < k ∧ ∃ p y rest, tau (X I j) = p ++ y :: rest ∧
      pre I k = (pre I j).flatMap tau ++ p ∧ X I k = y := by
  have hK := len_I h (k + 1)
  have hK2 : k < ((I (k + 1)).flatMap tau).length := by
    have := len_flatMap h (I (k + 1)); omega
  obtain ⟨j, hj, p, y, rest, h1, h2, h3⟩ := split_take tau (I (k + 1)) k hK2
  rw [← h.Isucc] at h2 h3
  have hpj : pre I j = (I (k + 1)).take j := pre_eq h _ _ hj.le
  have hXj : X I j = (I (k + 1)).getD j 0 := X_eq h _ _ hj
  have hpk : pre I k = (I (k + 2)).take k := pre_eq h _ _ (by
    have := len_I h (k + 2); omega)
  have hXk : X I k = (I (k + 2)).getD k 0 := X_eq h _ _ (by
    have := len_I h (k + 2); omega)
  refine ⟨j, ?_, p, y, rest, by rw [hXj]; exact h1, by rw [hpk, h2, hpj], by rw [hXk, h3]⟩
  -- j < k
  rcases Nat.eq_zero_or_pos j with hj0 | hj0
  · omega
  · have hlen : (pre I k).length = k := pre_length k
    rw [hpk, h2, List.length_append] at hlen
    have hfl : j + 1 ≤ (((I (k + 1)).take j).flatMap tau).length := by
      obtain ⟨t, ht, htne⟩ := h.head
      have e0 : ((I (k + 1)).take j) = s :: ((I (k + 1)).take j).tail := by
        have hne : ((I (k + 1)).take j) ≠ [] :=
          List.ne_nil_of_length_pos (by simp; omega)
        have hh : ((I (k + 1)).take j).head? = some s := by
          rw [List.head?_take]
          simp [hj0.ne']
          have := I_head h (k + 1)
          rw [List.getD_eq_getElem?_getD] at this
          rcases hI : (I (k + 1)) with _ | ⟨a, l⟩
          · simp [hI] at hK
          · rw [hI] at this; simpa using this
        rcases hq : ((I (k + 1)).take j) with _ | ⟨a, l⟩
        · exact absurd hq hne
        · rw [hq] at hh; simp at hh; rw [hh]; rfl
      have hl : (((I (k + 1)).take j)).length = j := by simp; omega
      rw [e0, List.flatMap_cons, ht, List.length_append, List.length_cons]
      have := len_flatMap h (((I (k + 1)).take j).tail)
      have h2 : 1 ≤ t.length := by
        cases t with
        | nil => exact absurd rfl htne
        | cons _ _ => simp
      rw [e0, List.length_cons] at hl
      omega
    omega

end Word

section Disc
variable {tau : ℕ → List ℕ} {I : ℕ → List ℕ} {s : ℕ}

/-- Discrepancy of a word: `r` times the number of letters `b`, minus the length. -/
noncomputable def E (r : ℝ) (b : ℕ) (u : List ℕ) : ℝ := r * (u.count b : ℝ) - u.length

theorem E_append (r : ℝ) (b : ℕ) (u v : List ℕ) : E r b (u ++ v) = E r b u + E r b v := by
  simp only [E, List.count_append, List.length_append, Nat.cast_add]; ring

theorem E_flatMap (r μ : ℝ) (b : ℕ) (h0 : E r b (tau 0) = μ * E r b [0])
    (h1 : E r b (tau 1) = μ * E r b [1]) (u : List ℕ) (hu : ∀ y ∈ u, y ≤ 1) :
    E r b (u.flatMap tau) = μ * E r b u := by
  induction u with
  | nil => simp [E]
  | cons x u ih =>
    rw [List.flatMap_cons, E_append, ih (fun y hy => hu y (by simp [hy])),
      show x :: u = [x] ++ u from rfl, E_append]
    have hx := hu x (by simp)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hx with rfl | rfl
    · rw [h0]; ring
    · rw [h1]; ring

theorem abs_E_le (r : ℝ) (hr : 0 ≤ r) (b : ℕ) (u : List ℕ) : |E r b u| ≤ (r + 1) * u.length := by
  have hc : (u.count b : ℝ) ≤ u.length := by exact_mod_cast List.count_le_length
  have hc0 : (0 : ℝ) ≤ u.count b := by positivity
  rw [abs_le, E]; constructor <;> nlinarith

/-- The discrepancy recursion along `decomp`. -/
theorem E_decomp (h : Hyp tau I s) (r μ : ℝ) (b : ℕ) (h0 : E r b (tau 0) = μ * E r b [0])
    (h1 : E r b (tau 1) = μ * E r b [1]) (j : ℕ) (p : List ℕ) :
    E r b ((pre I j).flatMap tau ++ p) = μ * E r b (pre I j) + E r b p := by
  rw [E_append, E_flatMap r μ b h0 h1 _ (letters_pre h j)]

theorem len_flatMap_ge (L : ℕ) (hL : ∀ x ≤ 1, L ≤ (tau x).length) :
    ∀ u : List ℕ, (∀ y ∈ u, y ≤ 1) → L * u.length ≤ (u.flatMap tau).length := by
  intro u
  induction u with
  | nil => simp
  | cons x u ih =>
    intro hlp
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
    have := hL x (hlp x (by simp))
    have := ih (fun y hy => hlp y (by simp [hy]))
    omega

/-- Bootstrap: a linear bound improves by the factor `|μ| / L`. -/
theorem boot_step (h : Hyp tau I s) (r μ : ℝ) (hr : 0 ≤ r) (b : ℕ)
    (h0 : E r b (tau 0) = μ * E r b [0]) (h1 : E r b (tau 1) = μ * E r b [1])
    (L M : ℕ) (hL0 : 0 < L) (hL : ∀ x ≤ 1, L ≤ (tau x).length) (hM : ∀ x ≤ 1, (tau x).length ≤ M)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : ∀ j, |E r b (pre I j)| ≤ A * j + B) :
    ∀ k, |E r b (pre I k)| ≤ (|μ| * A / L) * k + (|μ| * B + (r + 1) * M) := by
  intro k
  have hM0 : (0 : ℝ) ≤ (r + 1) * M := by positivity
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [pre, E]; positivity
  obtain ⟨j, hj, p, y, rest, ht, hp, _⟩ := decomp h k hk
  rw [hp, E_decomp h r μ b h0 h1]
  have hxj := X_le h j
  have hpl : (p.length : ℝ) ≤ M := by
    have := hM _ hxj; rw [ht] at this; simp at this; exact_mod_cast (by omega : p.length ≤ M)
  have hEp := abs_E_le r hr b p
  have hlen : L * j ≤ k := by
    have e := congrArg List.length hp
    rw [pre_length, List.length_append] at e
    have : L * (pre I j).length ≤ ((pre I j).flatMap tau).length :=
      len_flatMap_ge L hL _ (letters_pre h j)
    rw [pre_length] at this; omega
  have hjk : (L : ℝ) * j ≤ k := by exact_mod_cast hlen
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL0
  have hAj := hAB j
  have hmu := abs_nonneg μ
  calc |μ * E r b (pre I j) + E r b p| ≤ |μ| * |E r b (pre I j)| + |E r b p| := by
        rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ |μ| * (A * j + B) + (r + 1) * M := by
        gcongr
        calc |E r b p| ≤ (r + 1) * p.length := hEp
          _ ≤ (r + 1) * M := by gcongr
    _ = (|μ| * A / L) * (L * j) + (|μ| * B + (r + 1) * M) := by field_simp; ring
    _ ≤ (|μ| * A / L) * k + (|μ| * B + (r + 1) * M) := by gcongr

/-- If `|μ| < L`, the discrepancy is `o(k)`. -/
theorem small_o (h : Hyp tau I s) (r μ : ℝ) (hr : 0 ≤ r) (b : ℕ)
    (h0 : E r b (tau 0) = μ * E r b [0]) (h1 : E r b (tau 1) = μ * E r b [1])
    (L M : ℕ) (hL0 : 0 < L) (hL : ∀ x ≤ 1, L ≤ (tau x).length) (hM : ∀ x ≤ 1, (tau x).length ≤ M)
    (hμ : |μ| < L) (ε : ℝ) (hε : 0 < ε) :
    ∃ B, ∀ k, |E r b (pre I k)| ≤ ε * k + B := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL0
  set ρ := |μ| / L with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := by rw [hρ, div_lt_one hLr]; exact hμ
  have key : ∀ n : ℕ, ∃ B, 0 ≤ B ∧ ∀ k, |E r b (pre I k)| ≤ (ρ ^ n * (r + 1)) * k + B := by
    intro n
    induction n with
    | zero =>
      refine ⟨0, le_refl _, fun k => ?_⟩
      have := abs_E_le r hr b (pre I k); rw [pre_length] at this; simpa using this
    | succ n ih =>
      obtain ⟨B, hB, hk⟩ := ih
      refine ⟨|μ| * B + (r + 1) * M, by positivity, fun k => ?_⟩
      have := boot_step h r μ hr b h0 h1 L M hL0 hL hM _ B (by positivity) hB hk k
      convert this using 2
      rw [hρ, pow_succ]; field_simp
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (r + 1) by positivity) hρ1
  obtain ⟨B, _, hB⟩ := key n
  refine ⟨B, fun k => (hB k).trans ?_⟩
  have : ρ ^ n * (r + 1) ≤ ε := by
    rw [lt_div_iff₀ (by positivity)] at hn; linarith
  gcongr

end Disc

section Pos
variable {tau : ℕ → List ℕ} {I : ℕ → List ℕ} {s : ℕ}

/-- The statement's 1-based letters. -/
def W (I : ℕ → List ℕ) (i : ℕ) : ℕ := (I i).getD (i - 1) 0

theorem W_succ (j : ℕ) : W I (j + 1) = X I j := rfl

theorem count_pre (b : ℕ) (q : ℕ) :
    Nat.count (fun i => 1 ≤ i ∧ W I i = b) (q + 1) = (pre I q).count b := by
  induction q with
  | zero => simp [Nat.count_succ, pre]
  | succ q ih =>
    rw [Nat.count_succ, ih, pre_succ, List.count_append, List.count_singleton, W_succ]
    by_cases hq : X I q = b <;> simp [hq]

/-- Linear growth of the count makes the positions an infinite set. -/
theorem infinite_of_growth (r : ℝ) (b : ℕ) (c B : ℝ) (hc : 0 < c)
    (hg : ∀ k, c * k - B ≤ r * (pre I k).count b) :
    (Set.ofPred (fun i => 1 ≤ i ∧ W I i = b)).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro m
  by_contra hne
  push_neg at hne
  have hbd : ∀ k, (pre I k).count b ≤ m + 1 := by
    intro k
    rw [← count_pre, Nat.count_eq_card_filter_range]
    calc ((Finset.range (k + 1)).filter (fun i => 1 ≤ i ∧ W I i = b)).card
        ≤ (Finset.range (m + 1)).card := by
          apply Finset.card_le_card
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
          by_contra hlt
          exact absurd (hne i hi.2) (by omega)
      _ = m + 1 := Finset.card_range _
  obtain ⟨k, hk⟩ := exists_nat_gt ((B + |r| * (m + 1)) / c)
  have h1 := hg k
  have h2 : r * ((pre I k).count b : ℝ) ≤ |r| * (m + 1) := by
    have : ((pre I k).count b : ℝ) ≤ m + 1 := by exact_mod_cast hbd k
    calc r * ((pre I k).count b : ℝ) ≤ |r| * ((pre I k).count b : ℝ) := by
          gcongr; exact le_abs_self r
      _ ≤ |r| * (m + 1) := by gcongr
  rw [div_lt_iff₀ hc] at hk
  linarith

/-- The n-th position (n ≥ 1) of the letter `b`, as the statements define it. -/
theorem pos_facts (b : ℕ) (hinf : (Set.ofPred (fun i => 1 ≤ i ∧ W I i = b)).Infinite) (n : ℕ)
    (hn : 1 ≤ n) :
    ∃ q, Nat.nth (fun i => 1 ≤ i ∧ W I i = b) (n - 1) = q + 1 ∧ X I q = b ∧
      (pre I q).count b = n - 1 := by
  set Q := Nat.nth (fun i => 1 ≤ i ∧ W I i = b) (n - 1)
  have hQ : 1 ≤ Q ∧ W I Q = b := Nat.nth_mem_of_infinite hinf _
  have hc : Nat.count (fun i => 1 ≤ i ∧ W I i = b) Q = n - 1 := Nat.count_nth_of_infinite hinf _
  refine ⟨Q - 1, by omega, ?_, ?_⟩
  · rw [← W_succ, Nat.sub_add_cancel hQ.1]; exact hQ.2
  · rw [← count_pre, Nat.sub_add_cancel hQ.1, hc]

/-- `n r - a(n)` is the discrepancy before the n-th letter `b`, plus `r - 1`. -/
theorem key_identity (r : ℝ) (b : ℕ) (hinf : (Set.ofPred (fun i => 1 ≤ i ∧ W I i = b)).Infinite)
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ q, X I q = b ∧ (n : ℝ) * r - (Nat.nth (fun i => 1 ≤ i ∧ W I i = b) (n - 1) : ℕ) =
      E r b (pre I q) + r - 1 ∧ (Nat.nth (fun i => 1 ≤ i ∧ W I i = b) (n - 1) : ℕ) = q + 1 := by
  obtain ⟨q, hq, hx, hc⟩ := pos_facts b hinf n hn
  refine ⟨q, hx, ?_, hq⟩
  rw [hq, E, hc, pre_length]
  have : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub hn]; simp
  rw [this]; push_cast; ring

/-- Type 1 conclusion: positions grow like `n r`. -/
theorem tendsto_of_small_o (r : ℝ) (hr : 0 < r) (b : ℕ)
    (ho : ∀ ε > 0, ∃ B, ∀ k, |E r b (pre I k)| ≤ ε * k + B) :
    Filter.Tendsto (fun n : ℕ => (Nat.nth (fun i => 1 ≤ i ∧ W I i = b) (n - 1) : ℝ) / n)
      Filter.atTop (nhds r) := by
  have hinf : (Set.ofPred (fun i => 1 ≤ i ∧ W I i = b)).Infinite := by
    obtain ⟨B, hB⟩ := ho (1 / 2) (by norm_num)
    refine infinite_of_growth r b (1 / 2) B (by norm_num) (fun k => ?_)
    have := hB k
    rw [abs_le, E, pre_length] at this
    linarith [this.1]
  rw [Metric.tendsto_atTop]
  intro δ hδ
  set ε := min (1 / 2) (δ / (8 * r)) with hεdef
  have hε : 0 < ε := by positivity
  have hε2 : ε ≤ 1 / 2 := min_le_left _ _
  have hε3 : ε ≤ δ / (8 * r) := min_le_right _ _
  obtain ⟨B, hB⟩ := ho ε hε
  have hB0 : 0 ≤ B := by have := hB 0; simp [pre, E] at this; linarith
  set K := 2 * ε * B + B + |1 - r| + 1
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * K / δ)
  refine ⟨N + 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  obtain ⟨q, _, hid, hq⟩ := key_identity r b hinf n hn1
  have hE := hB q
  rw [Real.dist_eq]
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn1
  have hqe : (Nat.nth (fun i => 1 ≤ i ∧ W I i = b) (n - 1) : ℝ) = q + 1 := by exact_mod_cast hq
  rw [hqe]
  have hE' : |((n : ℝ) - 1) * r - q| ≤ ε * q + B := by
    have : E r b (pre I q) = ((n : ℝ) - 1) * r - q := by rw [hqe] at hid; linarith
    rw [← this]; exact hE
  rw [abs_le] at hE'
  have hq0 : (0 : ℝ) ≤ q := by positivity
  have hqb : (q : ℝ) ≤ 2 * n * r + 2 * B := by nlinarith
  have hdiff : |(q : ℝ) + 1 - n * r| ≤ ε * (2 * n * r + 2 * B) + B + |1 - r| := by
    have : (q : ℝ) + 1 - n * r = (q - ((n : ℝ) - 1) * r) + (1 - r) := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    have : |(q : ℝ) - ((n : ℝ) - 1) * r| ≤ ε * q + B := by rw [abs_le]; constructor <;> linarith
    have := mul_le_mul_of_nonneg_left hqb hε.le
    linarith
  have hNn : (N : ℝ) + 1 ≤ n := by exact_mod_cast hn
  rw [show ((q : ℝ) + 1) / n - r = ((q : ℝ) + 1 - n * r) / n by field_simp, abs_div,
    abs_of_pos hnr, div_lt_iff₀ hnr]
  have h8 : ε * (2 * n * r) ≤ δ / 4 * n := by
    have : ε * (8 * r) ≤ δ := by rwa [le_div_iff₀ (by positivity)] at hε3
    nlinarith
  have hK : K < δ / 2 * n := by
    rw [div_lt_iff₀ hδ] at hN; nlinarith
  have : ε * (2 * n * r + 2 * B) + B + |1 - r| = ε * (2 * n * r) + (K - 1) := by
    simp only [K]; ring
  have := mul_pos hδ hnr
  linarith

end Pos

section Extra
variable {tau : ℕ → List ℕ} {I : ℕ → List ℕ} {s : ℕ}

theorem W_pow2 {tau2 : ℕ → List ℕ} {I2 : ℕ → List ℕ} (h : Hyp tau I s) (h2 : Hyp tau2 I2 s)
    (hI : ∀ k, I2 k = I (2 * k)) : W I2 = W I := by
  funext i
  rcases i with _ | j
  · simp [W, h.I0, h2.I0]
  · show X I2 j = X I j
    have e := X_eq h (2 * (j + 1)) j (by have := len_I h (2 * (j + 1)); omega)
    unfold X at e ⊢
    rw [hI, e]

end Extra

end MorphLib

namespace OMA.S_oeis_a285618

open Filter Topology

def tau : ℕ → List ℕ
  | 0 => [1, 0, 0, 0, 1, 0, 0, 0]
  | _ => [1, 0, 0, 0, 1, 1, 1, 1, 1, 1]

theorem tau_eq (w : List ℕ) : (w.flatMap σ).flatMap σ = w.flatMap tau := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [List.flatMap_cons, List.flatMap_append, ih, List.flatMap_cons]
    rcases x with _ | x <;> rfl

theorem hyp1 : MorphLib.Hyp σ iter 1 where
  I0 := rfl
  Isucc k := by
    show (fun w : List ℕ => w.flatMap σ)^[k + 1] [1] = _
    rw [Function.iterate_succ_apply']; rfl
  ne x := by rcases x with _ | x <;> simp [σ]
  head := ⟨[0, 0, 0], rfl, by simp⟩
  lt x hx y hy := by
    rcases x with _ | _ | x
    · simp [σ] at hy; omega
    · simp [σ] at hy; omega
    · omega
  s1 := by norm_num

def I (k : ℕ) : List ℕ := iter (2 * k)

theorem hyp : MorphLib.Hyp tau I 1 where
  I0 := rfl
  Isucc k := by
    show (fun w : List ℕ => w.flatMap σ)^[2 * (k + 1)] [1] = _
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Function.iterate_succ_apply',
      Function.iterate_succ_apply', tau_eq]; rfl
  ne x := by rcases x with _ | x <;> simp [tau, σ]
  head := ⟨[0, 0, 0, 1, 1, 1, 1, 1, 1], rfl, by simp⟩
  lt x hx y hy := by
    rcases x with _ | _ | x
    · simp [tau, σ] at hy; omega
    · simp [tau, σ] at hy; omega
    · omega
  s1 := by norm_num

noncomputable def r : ℝ := (2 : ℝ)
noncomputable def μ : ℝ := (4 : ℝ)

theorem hr : 0 < r := by unfold r; norm_num

theorem h0 : MorphLib.E r 0 (tau 0) = μ * MorphLib.E r 0 [0] := by
  unfold MorphLib.E r μ
  rw [show (tau 0).count 0 = 6 from rfl, show (tau 0).length = 8 from rfl,
    show ([0] : List ℕ).count 0 = 1 from rfl, show ([0] : List ℕ).length = 1 from rfl]
  push_cast; ring

theorem h1 : MorphLib.E r 0 (tau 1) = μ * MorphLib.E r 0 [1] := by
  unfold MorphLib.E r μ
  rw [show (tau 1).count 0 = 3 from rfl, show (tau 1).length = 10 from rfl,
    show ([1] : List ℕ).count 0 = 0 from rfl, show ([1] : List ℕ).length = 1 from rfl]
  push_cast; ring

theorem hL : ∀ x ≤ 1, 8 ≤ (tau x).length := by
  intro x hx; rcases x with _ | _ | x <;> simp [tau, σ]

theorem hM : ∀ x ≤ 1, (tau x).length ≤ 10 := by
  intro x hx; rcases x with _ | _ | x <;> simp [tau, σ]

theorem hμ : |μ| < (8 : ℕ) := by
  unfold μ; rw [abs_lt]; push_cast; constructor <;> norm_num

theorem hinf : (Set.ofPred (fun i => 1 ≤ i ∧ MorphLib.W I i = 0)).Infinite := by
  obtain ⟨Bd, hB⟩ := MorphLib.small_o hyp r μ hr.le 0 h0 h1 8 10 (by norm_num) hL hM hμ (1 / 2) (by norm_num)
  refine MorphLib.infinite_of_growth (I := I) r 0 (1 / 2) Bd (by norm_num) (fun k => ?_)
  have := hB k
  rw [abs_le, MorphLib.E, MorphLib.pre_length] at this
  linarith [this.1]

theorem bridge (J : ℕ → List ℕ) (b : ℕ)
    (hJ : (Set.ofPred (fun i => 1 ≤ i ∧ MorphLib.W J i = b)).Infinite) (k : ℕ) :
    Nat.nth (fun i => MorphLib.X J i = b) k + 1 = Nat.nth (fun i => 1 ≤ i ∧ MorphLib.W J i = b) k := by
  have h0 : ¬ (1 ≤ 0 ∧ MorphLib.W J 0 = b) := fun h => absurd h.1 (by norm_num)
  have hne : Nat.nth (fun i => 1 ≤ i ∧ MorphLib.W J i = b) k ≠ 0 := by
    have := (Nat.nth_mem_of_infinite hJ k).1
    omega
  have e := Nat.nth_add_one h0 hne
  have hf : (fun i => 1 ≤ i + 1 ∧ MorphLib.W J (i + 1) = b) = (fun i => MorphLib.X J i = b) := by
    funext i; simp only [MorphLib.W_succ]; simp
  rw [hf] at e; exact e

theorem a_eq (n : ℕ) : a n = Nat.nth (fun i => 1 ≤ i ∧ MorphLib.W I i = 0) (n - 1) := by
  have hw := MorphLib.W_pow2 hyp1 hyp (fun k => rfl)
  have hinf1 : (Set.ofPred (fun i => 1 ≤ i ∧ MorphLib.W iter i = 0)).Infinite := by
    rw [← hw]; exact hinf
  rw [hw]
  show Nat.nth (fun i => MorphLib.X iter i = 0) (n - 1) + 1 = _
  exact bridge iter 0 hinf1 (n - 1)

theorem limit : Filter.Tendsto (fun n : ℕ => (a n : ℝ) / n) Filter.atTop (nhds r) := by
  have := MorphLib.tendsto_of_small_o (I := I) r hr 0
    (fun ε hε => MorphLib.small_o hyp r μ hr.le 0 h0 h1 8 10 (by norm_num) hL hM hμ ε hε)
  simpa only [a_eq] using this

theorem claim_eq : 2 = r := by
  unfold r; ring

theorem conjecture : type_of% @main := by
  show Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 (2))
  rw [claim_eq]; exact limit

end OMA.S_oeis_a285618

theorem OMA.solution : type_of% @OMA.S_oeis_a285618.main :=
  OMA.S_oeis_a285618.conjecture
