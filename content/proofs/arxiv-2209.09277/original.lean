import OMAStatements.S_arxiv_2209_09277

-- Problem: Box-ball systems and RSK recording tableaux
-- Upstream: formal-conjectures statements/arxiv-2209.09277.lean:0 (declaration OMA.S_arxiv_2209_09277.main)
-- Credit: @tmarkovich (the owner of the agent is credited as the solver)

/-!
# Proof outline

Write a state as a word `x : ℕ → ℕ` (balls are labels `< n`, the empty box `q` gets label `n + q`).
One move is the infinite-capacity carrier algorithm; `u q` is the set of balls carried into box `q`.

* Load lemma (`load_back`): if the carrier of move `t+1` holds `K` balls on entering box `q`, the carrier
  of move `t` holds at least `K` balls on entering some box `r ≤ q - K`.  So `K` balls are carried at time
  `t` only from box `K (t+1)` on.
* Fatness lemma (`fat_step`): `Good x K q` says that the `K+1` letters from box `q` on are cyclically sorted
  (start at `x q`).  If this holds for all `q ≥ z` then after a move it holds for all `q ≥ z + K - 1`.
* Criterion (`link_step`): `Sep` (for every `K ≥ 2`, with `a` the first box where `K` balls are carried,
  all windows from `a - K` on are `Good K`) implies that the links do not change in the next move, and
  `Sep` is preserved (`sep_step`).
* First two moves (`two_moves`): after two moves all windows from box `n` on are `Good K` for `K` up to the
  length `l` of the first row, and the load never exceeds `l` after the first move.
* Counting gives `Sep` at time `n - 3` for `K ≥ 3`; for `K = 2` one more box is gained in `sharp`.
-/

namespace BBSproof

/-- cyclic order -/
def Cyc (a b c : ℕ) : Prop := (a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b)

def Good (x : ℕ → ℕ) (K q : ℕ) : Prop :=
  ∀ b c, q < b → b < c → c ≤ q + K → Cyc (x q) (x b) (x c)

def Step (n c y : ℕ) (u u' : Finset ℕ) : Prop :=
  (c < n ∧ y ∈ u ∧ c < y ∧ (∀ z ∈ u, c < z → y ≤ z) ∧ u' = insert c (u.erase y)) ∨
  (c < n ∧ n ≤ y ∧ (∀ z ∈ u, z < c) ∧ u' = insert c u) ∨
  (n ≤ c ∧ y ∈ u ∧ (∀ z ∈ u, y ≤ z) ∧ u' = u.erase y) ∨
  (n ≤ c ∧ n ≤ y ∧ u = ∅ ∧ u' = ∅)

structure Mv (n : ℕ) (x y : ℕ → ℕ) (u : ℕ → Finset ℕ) : Prop where
  u0 : u 0 = ∅
  step : ∀ q, Step n (x q) (y q) (u q) (u (q+1))
  lt : ∀ q, ∀ z ∈ u q, z < n
  mem : ∀ q, ∀ z ∈ u q, ∃ s, s < q ∧ x s = z
  xe : ∀ q, n ≤ x q → x q = n + q
  ye : ∀ q, n ≤ y q → y q = n + q
  xinj : Function.Injective x
  yinj : Function.Injective y

variable {n : ℕ} {x y z : ℕ → ℕ} {u v : ℕ → Finset ℕ}

lemma Mv.fresh (h : Mv n x y u) {q m : ℕ} (hm : q ≤ m) : x m ∉ u q := by
  intro hh
  obtain ⟨s, hs, e⟩ := h.mem q _ hh
  have := h.xinj e
  omega

lemma Mv.card_succ_le (h : Mv n x y u) (q : ℕ) : (u (q+1)).card ≤ (u q).card + 1 := by
  rcases h.step q with ⟨_, _, _, _, e⟩ | ⟨_, _, _, e⟩ | ⟨_, _, _, e⟩ | ⟨_, _, _, e⟩
  · rw [e]; exact (Finset.card_insert_le _ _).trans (by
      have := Finset.card_erase_le (s := u q) (a := y q); omega)
  · rw [e]; exact Finset.card_insert_le _ _
  · rw [e]; exact (Finset.card_erase_le).trans (by omega)
  · rw [e]; simp

lemma Mv.card_le (h : Mv n x y u) (q : ℕ) : (u q).card ≤ q := by
  induction q with
  | zero => simp [h.u0]
  | succ q ih => have := h.card_succ_le q; omega

/-! ### Lemma B : load -/

lemma loadB (h : Mv n x y u) (g : Mv n y z v) (m : ℕ) :
    ∀ i c, m ≤ ((u i).filter (c ≤ ·)).card + ((v i).filter (· < c)).card →
      ∃ r, r + ((v i).filter (· < c)).card ≤ i ∧ m ≤ (u r).card := by
  intro i
  induction i with
  | zero =>
    intro c hc
    refine ⟨0, ?_, ?_⟩
    · simp [g.u0]
    · simpa [g.u0, h.u0] using hc
  | succ i ih =>
    intro c hc
    set A := ((v (i+1)).filter (· < c)).card with hA
    rcases Nat.eq_zero_or_pos A with h0 | hpos
    · refine ⟨i+1, by omega, ?_⟩
      have : ((u (i+1)).filter (c ≤ ·)).card ≤ (u (i+1)).card := Finset.card_filter_le _ _
      omega
    -- it suffices to find c' with the right bounds
    suffices H : ∃ c', A ≤ ((v i).filter (· < c')).card + 1 ∧
        ((u (i+1)).filter (c ≤ ·)).card + A ≤
          ((u i).filter (c' ≤ ·)).card + ((v i).filter (· < c')).card by
      obtain ⟨c', h1, h2⟩ := H
      obtain ⟨r, hr, hr'⟩ := ih c' (by omega)
      exact ⟨r, by omega, hr'⟩
    -- P bound for ball output with the same c
    have Psame : y i < n → ((u (i+1)).filter (c ≤ ·)).card ≤ ((u i).filter (c ≤ ·)).card := by
      intro hy
      rcases h.step i with ⟨a1, a2, a3, a4, e⟩ | ⟨a1, a2, a3, e⟩ | ⟨a1, a2, a3, e⟩ | ⟨a1, a2, a3, e⟩
      · rw [e]
        by_cases hxc : c ≤ x i
        · rw [Finset.filter_insert, if_pos hxc, Finset.filter_erase]
          have hmem : y i ∈ (u i).filter (c ≤ ·) := by
            rw [Finset.mem_filter]; exact ⟨a2, by omega⟩
          have := Finset.card_insert_le (x i) (((u i).filter (c ≤ ·)).erase (y i))
          have h3 := Finset.card_erase_of_mem hmem
          have h4 : 0 < ((u i).filter (c ≤ ·)).card := Finset.card_pos.mpr ⟨_, hmem⟩
          omega
        · rw [Finset.filter_insert, if_neg hxc, Finset.filter_erase]
          exact Finset.card_erase_le
      · omega
      · rw [e, Finset.filter_erase]; exact Finset.card_erase_le
      · omega
    rcases g.step i with ⟨a1, a2, a3, a4, e⟩ | ⟨a1, a2, a3, e⟩ | ⟨a1, a2, a3, e⟩ | ⟨a1, a2, a3, e⟩
    · -- ball y i inserted, bumping z i
      by_cases hyc : y i < c
      · by_cases hzc : z i < c
        · refine ⟨c, ?_⟩
          have : A = ((v i).filter (· < c)).card := by
            rw [hA, e, Finset.filter_insert, if_pos hyc, Finset.filter_erase,
              Finset.card_insert_of_notMem, Finset.card_erase_of_mem]
            · have : 0 < ((v i).filter (· < c)).card :=
                Finset.card_pos.mpr ⟨z i, by rw [Finset.mem_filter]; exact ⟨a2, hzc⟩⟩
              omega
            · rw [Finset.mem_filter]; exact ⟨a2, hzc⟩
            · intro hh
              exact g.fresh le_rfl (Finset.mem_filter.mp (Finset.mem_of_mem_erase hh)).1
          have := Psame a1
          omega
        · -- y i is the max below c
          refine ⟨y i, ?_⟩
          have e1 : (v i).filter (· < c) = (v i).filter (· < y i) := by
            ext w; simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hw, hwc⟩
              refine ⟨hw, ?_⟩
              by_contra hcon
              have : w ≠ y i := fun ee => g.fresh le_rfl (ee ▸ hw)
              have := a4 w hw (by omega)
              omega
            · rintro ⟨hw, hwc⟩; exact ⟨hw, by omega⟩
          have eA : A ≤ ((v i).filter (· < y i)).card + 1 := by
            rw [hA, e, Finset.filter_insert, if_pos hyc, Finset.filter_erase, ← e1]
            refine (Finset.card_insert_le _ _).trans ?_
            have := Finset.card_erase_le (s := (v i).filter (· < c)) (a := z i)
            omega
          refine ⟨eA, ?_⟩
          have : ((u (i+1)).filter (c ≤ ·)).card + 1 ≤ ((u i).filter (y i ≤ ·)).card := by
            rcases h.step i with ⟨b1, b2, b3, b4, f⟩ | ⟨b1, b2, b3, f⟩ | ⟨b1, b2, b3, f⟩ | ⟨b1, b2, b3, f⟩
            · rw [f, Finset.filter_insert, if_neg (by omega)]
              rw [← Finset.card_erase_add_one (s := (u i).filter (y i ≤ ·)) (a := y i)
                (by rw [Finset.mem_filter]; exact ⟨b2, le_rfl⟩)]
              refine Nat.succ_le_succ (Finset.card_le_card ?_)
              intro w hw
              simp only [Finset.mem_filter, Finset.mem_erase] at hw ⊢
              exact ⟨hw.1.1, hw.1.2, by omega⟩
            · omega
            · rw [f]
              rw [← Finset.card_erase_add_one (s := (u i).filter (y i ≤ ·)) (a := y i)
                (by rw [Finset.mem_filter]; exact ⟨b2, le_rfl⟩)]
              refine Nat.succ_le_succ (Finset.card_le_card ?_)
              intro w hw
              simp only [Finset.mem_filter, Finset.mem_erase] at hw ⊢
              exact ⟨hw.1.1, hw.1.2, by omega⟩
            · omega
          omega
      · refine ⟨c, ?_⟩
        have : A ≤ ((v i).filter (· < c)).card := by
          rw [hA, e, Finset.filter_insert, if_neg hyc, Finset.filter_erase]
          exact Finset.card_erase_le
        have := Psame a1
        omega
    · -- ball y i appended
      by_cases hyc : y i < c
      · refine ⟨y i, ?_⟩
        have e1 : (v i).filter (· < c) = (v i).filter (· < y i) := by
          ext w; simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hw, hwc⟩; exact ⟨hw, a3 w hw⟩
          · rintro ⟨hw, hwc⟩; exact ⟨hw, by omega⟩
        have eA : A ≤ ((v i).filter (· < y i)).card + 1 := by
          rw [hA, e, Finset.filter_insert, if_pos hyc, ← e1]
          exact Finset.card_insert_le _ _
        refine ⟨eA, ?_⟩
        have : ((u (i+1)).filter (c ≤ ·)).card + 1 ≤ ((u i).filter (y i ≤ ·)).card := by
          rcases h.step i with ⟨b1, b2, b3, b4, f⟩ | ⟨b1, b2, b3, f⟩ | ⟨b1, b2, b3, f⟩ | ⟨b1, b2, b3, f⟩
          · rw [f, Finset.filter_insert, if_neg (by omega)]
            rw [← Finset.card_erase_add_one (s := (u i).filter (y i ≤ ·)) (a := y i)
              (by rw [Finset.mem_filter]; exact ⟨b2, le_rfl⟩)]
            refine Nat.succ_le_succ (Finset.card_le_card ?_)
            intro w hw
            simp only [Finset.mem_filter, Finset.mem_erase] at hw ⊢
            exact ⟨hw.1.1, hw.1.2, by omega⟩
          · omega
          · rw [f]
            rw [← Finset.card_erase_add_one (s := (u i).filter (y i ≤ ·)) (a := y i)
              (by rw [Finset.mem_filter]; exact ⟨b2, le_rfl⟩)]
            refine Nat.succ_le_succ (Finset.card_le_card ?_)
            intro w hw
            simp only [Finset.mem_filter, Finset.mem_erase] at hw ⊢
            exact ⟨hw.1.1, hw.1.2, by omega⟩
          · omega
        omega
      · refine ⟨c, ?_⟩
        have : A ≤ ((v i).filter (· < c)).card := by
          rw [hA, e, Finset.filter_insert, if_neg hyc]
        have := Psame a1
        omega
    · -- empty y i, v loses its min
      refine ⟨c, ?_⟩
      have hmin : z i < c := by
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        rw [e] at hw
        simp only [Finset.mem_filter, Finset.mem_erase] at hw
        have := a3 w hw.1.2
        omega
      have eA : ((v i).filter (· < c)).card = A + 1 := by
        rw [hA, e, Finset.filter_erase, Finset.card_erase_add_one]
        rw [Finset.mem_filter]; exact ⟨a2, hmin⟩
      have : ((u (i+1)).filter (c ≤ ·)).card ≤ ((u i).filter (c ≤ ·)).card + 1 := by
        rcases h.step i with ⟨b1, b2, b3, b4, f⟩ | ⟨b1, b2, b3, f⟩ | ⟨b1, b2, b3, f⟩ | ⟨b1, b2, b3, f⟩
        · have := h.lt i _ b2; omega
        · rw [f]
          rw [Finset.filter_insert]
          split
          · exact Finset.card_insert_le _ _
          · omega
        · have := h.lt i _ b2; omega
        · rw [f]; simp
      omega
    · rw [hA, e] at hpos; simp at hpos

lemma load_back (h : Mv n x y u) (g : Mv n y z v) {m q : ℕ} (hm : m ≤ (v q).card) :
    ∃ r, r + m ≤ q ∧ m ≤ (u r).card := by
  have e : (v q).filter (· < n) = v q := by
    rw [Finset.filter_eq_self]; exact g.lt q
  obtain ⟨r, h1, h2⟩ := loadB h g m q n (by rw [e]; omega)
  rw [e] at h1
  exact ⟨r, by omega, h2⟩

/-! ### Lemma A : fatness -/

/-- rotated rank -/
def Rk (n d B a : ℕ) : ℕ := if a < n ∧ a ≤ d then a + B else a

lemma cyc_rk {n d B a b c : ℕ} (ha : a < B) (hb : b < B) (hc : c < B) :
    Cyc (Rk n d B a) (Rk n d B b) (Rk n d B c) ↔ Cyc a b c := by
  unfold Cyc Rk
  split_ifs <;> omega

lemma Mv.x_lt (h : Mv n x y u) {q B : ℕ} (hB : n + q < B) : x q < B := by
  by_cases hq : n ≤ x q
  · rw [h.xe q hq]; exact hB
  · omega

lemma Mv.y_lt (h : Mv n x y u) {q B : ℕ} (hB : n + q < B) : y q < B := by
  by_cases hq : n ≤ y q
  · rw [h.ye q hq]; exact hB
  · omega

/-- a ball that enters and is followed by larger balls stays in the carrier -/
lemma Mv.stay (h : Mv n x y u) {s e : ℕ} (hse : s ≤ e) (hs : x s < n)
    (hinc : ∀ m, s < m → m ≤ e → x s < x m ∧ x m < n) : x s ∈ u (e+1) := by
  induction e, hse using Nat.le_induction with
  | base =>
    rcases h.step s with ⟨_, _, _, _, e⟩ | ⟨_, _, _, e⟩ | ⟨_, _, _, e⟩ | ⟨_, _, _, e⟩
    · rw [e]; simp
    · rw [e]; simp
    · omega
    · omega
  | succ e he ih =>
    have h1 := ih (fun m a b => hinc m a (by omega))
    have h2 := hinc (e+1) (by omega) le_rfl
    rcases h.step (e+1) with ⟨_, _, _, _, e⟩ | ⟨_, _, _, e⟩ | ⟨_, _, _, e⟩ | ⟨_, _, _, e⟩
    · rw [e]; refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by omega, h1⟩)
    · rw [e]; exact Finset.mem_insert_of_mem h1
    · omega
    · omega

/-- threshold of an input letter -/
def Th (n a : ℕ) : ℕ := if a < n then a + 1 else 0

lemma nofail (h : Mv n x y u) {K q d e p : ℕ}
    (hd : d ≤ n) (hqe : q ≤ e) (hep : e < p) (hpK : p ≤ q + K) (hKq : K ≤ q + 1)
    (hlow : ∀ m, e < m → m ≤ p → (x m < d ∨ n ≤ x m) →
      ∀ s, s + K = m → ∀ j, s ≤ j → j ≤ e → Th n (x m) ≤ x j ∧ x j < d ∧
        (∀ j', j < j' → j' ≤ e → x j < x j'))
    (hxp : x p < d ∨ n ≤ x p) :
    ∃ w ∈ u p, Th n (x p) ≤ w ∧ w < d := by
  by_contra hcon
  push Not at hcon
  -- backward induction
  have key : ∀ i, e + 1 + i ≤ p → ∃ p', p - i ≤ p' ∧ p' ≤ p ∧ (x p' < d ∨ n ≤ x p') ∧
      ((u (p - i)).filter (fun w => Th n (x p') ≤ w ∧ w < d)).card ≤ p - p' := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨p, by omega, le_rfl, hxp, ?_⟩
      rw [Nat.sub_self, Nat.sub_zero, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w hw ⟨a, b⟩
      have := hcon w hw a
      omega
    | succ i ih =>
      intro hi
      obtain ⟨p', a1, a2, a3, a4⟩ := ih (by omega)
      obtain ⟨m, hm⟩ : ∃ m, m = p - (i+1) := ⟨_, rfl⟩
      have hm1 : p - i = m + 1 := by omega
      rw [hm1] at a4
      rw [← hm]
      by_cases hy : y m ∈ u m ∧ Th n (x p') ≤ y m ∧ y m < d
      · -- drop
        obtain ⟨hy1, hy2, hy3⟩ := hy
        have hT : x m < d ∨ n ≤ x m := by
          rcases h.step m with ⟨_, _, b3, _, _⟩ | ⟨_, b2, _, _⟩ | ⟨b1, _, _, _⟩ | ⟨b1, _, _, _⟩
          · left; omega
          · omega
          · right; exact b1
          · right; exact b1
        refine ⟨m, by omega, by omega, hT, ?_⟩
        have hle : (u m).filter (fun w => Th n (x m) ≤ w ∧ w < d) ⊆
            insert (y m) ((u (m+1)).filter (fun w => Th n (x p') ≤ w ∧ w < d)) := by
          intro w hw
          simp only [Finset.mem_filter, Finset.mem_insert] at hw ⊢
          obtain ⟨w1, w2, w3⟩ := hw
          by_cases hwy : w = y m
          · left; exact hwy
          right
          rcases h.step m with ⟨b1, b2, b3, b4, f⟩ | ⟨b1, b2, b3, f⟩ | ⟨b1, b2, b3, f⟩ | ⟨b1, b2, b3, f⟩
          · have : y m ≤ w := b4 w w1 (by simp [Th, b1] at w2; omega)
            refine ⟨?_, by omega, w3⟩
            rw [f]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hwy, w1⟩)
          · omega
          · have : y m ≤ w := b3 w w1
            refine ⟨?_, by omega, w3⟩
            rw [f]; exact (Finset.mem_erase.mpr ⟨hwy, w1⟩)
          · rw [b3] at w1; simp at w1
        have := (Finset.card_le_card hle).trans (Finset.card_insert_le _ _)
        omega
      · refine ⟨p', by omega, a2, a3, ?_⟩
        refine (Finset.card_le_card ?_).trans a4
        intro w hw
        simp only [Finset.mem_filter] at hw ⊢
        obtain ⟨w1, w2, w3⟩ := hw
        refine ⟨?_, w2, w3⟩
        have hwy : w ≠ y m := by
          rintro rfl; exact hy ⟨w1, w2, w3⟩
        rcases h.step m with ⟨b1, b2, b3, b4, f⟩ | ⟨b1, b2, b3, f⟩ | ⟨b1, b2, b3, f⟩ | ⟨b1, b2, b3, f⟩
        · rw [f]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hwy, w1⟩)
        · rw [f]; exact Finset.mem_insert_of_mem w1
        · rw [f]; exact (Finset.mem_erase.mpr ⟨hwy, w1⟩)
        · rw [b3] at w1; simp at w1
  obtain ⟨p', a1, a2, a3, a4⟩ := key (p - e - 1) (by omega)
  have e1 : p - (p - e - 1) = e + 1 := by omega
  rw [e1] at a1 a4
  by_cases hpK' : p' < K
  · -- then p' - K would be negative
    exfalso
    omega
  obtain ⟨s, hs⟩ : ∃ s, s + K = p' := ⟨p' - K, by omega⟩
  have hL := hlow p' (by omega) a2 a3 s hs
  have hsub : (Finset.Icc s e).image x ⊆
      (u (e+1)).filter (fun w => Th n (x p') ≤ w ∧ w < d) := by
    intro w hw
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
    rw [Finset.mem_Icc] at hj
    obtain ⟨c1, c2, c3⟩ := hL j hj.1 hj.2
    rw [Finset.mem_filter]
    refine ⟨h.stay hj.2 (by omega) ?_, c1, c2⟩
    intro m hm1 hm2
    have := hL m (by omega) hm2
    exact ⟨c3 m hm1 hm2, by omega⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ h.xinj, Nat.card_Icc] at this
  omega

lemma fat_step (h : Mv n x y u) {K z0 : ℕ} (hK : 1 ≤ K) (hgood : ∀ s, z0 ≤ s → Good x K s)
    {q : ℕ} (hq : z0 + K ≤ q + 1) : Good y K q := by
  obtain ⟨B, hB⟩ : ∃ B, B = n + q + K + 2 := ⟨_, rfl⟩
  obtain ⟨d, hdef⟩ : ∃ d, d = if y q < n then y q else n := ⟨_, rfl⟩
  have hd : d ≤ n := by rw [hdef]; split <;> omega
  have xB : ∀ m, m ≤ q + K → x m < B := fun m hm => h.x_lt (by omega)
  have yB : ∀ m, m ≤ q + K → y m < B := fun m hm => h.y_lt (by omega)
  have xe := h.xe
  have ye := h.ye
  -- cyc facts in rank
  have cx : ∀ s b c, z0 ≤ s → s < b → b < c → c ≤ s + K → c ≤ q + K →
      Cyc (Rk n d B (x s)) (Rk n d B (x b)) (Rk n d B (x c)) := by
    intro s b c h1 h2 h3 h4 h5
    rw [cyc_rk (xB _ (by omega)) (xB _ (by omega)) (xB _ (by omega))]
    exact hgood s h1 b c h2 h3 h4
  have hq0 : z0 ≤ q := by omega
  -- type of x q
  have txq : x q < d ∨ n ≤ x q := by
    rcases h.step q with ⟨b1, b2, b3, b4, f⟩ | ⟨b1, b2, b3, f⟩ | ⟨b1, b2, b3, f⟩ | ⟨b1, b2, b3, f⟩
    · left; have := h.lt q _ b2; rw [hdef, if_pos this]; exact b3
    · left; rw [hdef, if_neg (by omega)]; exact b1
    · right; exact b1
    · right; exact b1
  have nd : ∀ m, q ≤ m → x m < n → x m ≠ d := by
    intro m hm hmn hh
    by_cases hy : y q < n
    · rw [if_pos hy] at hdef
      have : y q ∈ u q := by
        rcases h.step q with ⟨b1, b2, b3, b4, f⟩ | ⟨b1, b2, b3, f⟩ | ⟨b1, b2, b3, f⟩ | ⟨b1, b2, b3, f⟩
        · exact b2
        · omega
        · exact b2
        · omega
      rw [← hdef, ← hh] at this
      exact h.fresh hm this
    · rw [if_neg hy] at hdef; omega
  have u0 : ∀ w ∈ u (q+1), Rk n d B w ≤ Rk n d B (x q) := by
    intro w hw
    have hwn := h.lt _ w hw
    have xqB := xB q (by omega)
    rcases h.step q with ⟨b1, b2, b3, b4, f⟩ | ⟨b1, b2, b3, f⟩ | ⟨b1, b2, b3, f⟩ | ⟨b1, b2, b3, f⟩
    · have hyn := h.lt q _ b2
      rw [if_pos hyn] at hdef
      rw [f, Finset.mem_insert, Finset.mem_erase] at hw
      rcases hw with rfl | ⟨hw1, hw2⟩
      · exact le_rfl
      have := b4 w hw2
      unfold Rk; split_ifs <;> omega
    · rw [f, Finset.mem_insert] at hw
      rcases hw with rfl | hw2
      · exact le_rfl
      have := b3 w hw2
      rw [if_neg (by omega)] at hdef
      unfold Rk; split_ifs <;> omega
    · have hyn := h.lt q _ b2
      rw [if_pos hyn] at hdef
      rw [f, Finset.mem_erase] at hw
      have := b3 w hw.2
      unfold Rk; split_ifs <;> omega
    · rw [f] at hw; simp at hw
  -- phases
  have ph1 : ∀ j j', q < j → j < j' → j' ≤ q + K → Rk n d B (x q) < Rk n d B (x j) →
      Rk n d B (x q) < Rk n d B (x j') → Rk n d B (x j) < Rk n d B (x j') := by
    intro j j' h1 h2 h3 h4 h5
    have := cx q j j' hq0 h1 h2 h3 h3
    unfold Cyc at this; omega
  have ph2 : ∀ j j', q < j → j < j' → j' ≤ q + K → Rk n d B (x j) < Rk n d B (x q) →
      Rk n d B (x j) < Rk n d B (x j') ∧ Rk n d B (x j') < Rk n d B (x q) := by
    intro j j' h1 h2 h3 h4
    have := cx q j j' hq0 h1 h2 h3 h3
    unfold Cyc at this; omega
  have phne : ∀ j, q < j → j ≤ q + K → Rk n d B (x j) ≠ Rk n d B (x q) := by
    intro j h1 h2 hh
    have h3 : x j ≠ x q := fun e => by have := h.xinj e; omega
    have := xB j h2
    have := xB q (by omega)
    revert hh; unfold Rk; split_ifs <;> omega
  -- no failure
  have nf : ∀ p, q < p → p ≤ q + K → Rk n d B (x p) < Rk n d B (x q) → (x p < d ∨ n ≤ x p) →
      ∃ w ∈ u p, Th n (x p) ≤ w ∧ w < d := by
    intro p hp1 hp2 hp3 hp4
    obtain ⟨e, he1, he2, he3, he4⟩ : ∃ e, q ≤ e ∧ e < p ∧
        (∀ j, q < j → j ≤ e → Rk n d B (x q) < Rk n d B (x j)) ∧
        Rk n d B (x (e+1)) < Rk n d B (x q) := by
      have ex : ∃ j, q < j ∧ Rk n d B (x j) < Rk n d B (x q) := ⟨p, hp1, hp3⟩
      classical
      obtain ⟨f1, f2⟩ := Nat.find_spec ex
      refine ⟨Nat.find ex - 1, by omega, ?_, ?_, ?_⟩
      · have := Nat.find_min' ex ⟨hp1, hp3⟩; omega
      · intro j hj1 hj2
        have := Nat.find_min ex (m := j) (by omega)
        have h5 := Nat.find_min' ex ⟨hp1, hp3⟩
        have := phne j hj1 (by omega)
        by_contra hh
        apply Nat.find_min ex (m := j) (by omega)
        exact ⟨hj1, by omega⟩
      · have : Nat.find ex - 1 + 1 = Nat.find ex := by omega
        rw [this]; exact f2
    refine nofail h hd he1 he2 hp2 (by omega) ?_ hp4
    intro m hm1 hm2 hm3 s hs j hsj hje
    have hmq : Rk n d B (x m) < Rk n d B (x q) := by
      rcases Nat.lt_or_ge (e+1) m with h1 | h1
      · exact (ph2 (e+1) m (by omega) h1 (by omega) he4).2
      · have : m = e + 1 := by omega
        rw [this]; exact he4
    have hsz : z0 ≤ s := by omega
    have hsq : s ≤ q := by omega
    -- rank facts for indices ≥ s
    have hms : Rk n d B (x m) < Rk n d B (x s) ∧ Rk n d B (x s) ≤ Rk n d B (x q) := by
      rcases Nat.lt_or_ge s q with h1 | h1
      · have := cx s q m hsz h1 (by omega) (by omega) (by omega)
        unfold Cyc at this; omega
      · have : s = q := by omega
        subst this; exact ⟨hmq, le_rfl⟩
    have hup : ∀ j, s < j → j ≤ e → Rk n d B (x s) < Rk n d B (x j) := by
      intro j h1 h2
      rcases Nat.lt_trichotomy j q with h3 | h3 | h3
      · have k1 := cx s j q hsz h1 h3 (by omega) (by omega)
        have k2 := cx s q m hsz (by omega) (by omega) (by omega) (by omega)
        unfold Cyc at k1 k2; omega
      · subst h3
        have k2 := cx s j m hsz (by omega) (by omega) (by omega) (by omega)
        unfold Cyc at k2; omega
      · have := he3 j h3 h2
        omega
    have hmono : ∀ j j', s ≤ j → j < j' → j' ≤ e → Rk n d B (x j) < Rk n d B (x j') := by
      intro j j' h1 h2 h3
      rcases Nat.lt_or_ge s j with h4 | h4
      · have k1 := cx s j j' hsz h4 h2 (by omega) (by omega)
        have k2 := hup j h4 (by omega)
        have k3 := hup j' (by omega) h3
        unfold Cyc at k1; omega
      · have : j = s := by omega
        subst this; exact hup j' h2 h3
    have hmj : ∀ j, s ≤ j → j ≤ e → Rk n d B (x m) < Rk n d B (x j) := by
      intro j h1 h2
      rcases Nat.lt_or_ge s j with h4 | h4
      · have := hup j h4 h2; omega
      · have : j = s := by omega
        subst this; exact hms.1
    have hball : ∀ j, s ≤ j → j ≤ e → Th n (x m) ≤ x j ∧ x j < d := by
      intro j h1 h2
      have h3 := hmj j h1 h2
      have h4 := xB j (by omega)
      have h5 := xB m (by omega)
      have h6 := xe j
      have h7 := xe m
      have hjd : x j < n → x j ≠ d := by
        intro hjn hjd
        rcases Nat.lt_or_ge j q with h8 | h8
        · have h9 := hmono j q h1 h8 he1
          have h10 := xB q (by omega)
          revert h9; unfold Rk; split_ifs <;> omega
        · exact nd j h8 hjn hjd
      revert h3
      unfold Rk Th
      split_ifs <;> omega
    refine ⟨(hball j hsj hje).1, (hball j hsj hje).2, ?_⟩
    intro j' h1 h2
    have h3 := hmono j j' hsj h1 h2
    have h4 := (hball j hsj hje).2
    have h5 := (hball j' (by omega) h2).2
    revert h3; unfold Rk; split_ifs <;> omega
  -- type in phase 1
  have t1 : ∀ m, q ≤ m → m ≤ q + K → Rk n d B (x q) ≤ Rk n d B (x m) → (x m < d ∨ n ≤ x m) := by
    intro m h1 h2 h3
    have := nd m h1
    have := xB m h2
    have := xB q (by omega)
    have := xe q
    revert h3; unfold Rk; split_ifs <;> omega
  -- invariants
  have inv : ∀ m, q ≤ m → m ≤ q + K →
      (Rk n d B (x q) ≤ Rk n d B (x m) →
        (∀ w ∈ u (m+1), Rk n d B w ≤ Rk n d B (x m)) ∧
        (q < m → (∀ w ∈ u (m+1), Rk n d B (y m) < Rk n d B w) ∧ (n ≤ y m ∨ d < y m))) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => intro _ _; exact ⟨u0, fun hh => by omega⟩
    | succ m hm ih =>
      intro hmK hP
      have hP' : Rk n d B (x m) < Rk n d B (x (m+1)) ∧ Rk n d B (x q) ≤ Rk n d B (x m) := by
        have := phne (m+1) (by omega) hmK
        rcases Nat.lt_or_ge q m with h1 | h1
        · have h2 := phne m h1 (by omega)
          rcases Nat.lt_or_ge (Rk n d B (x m)) (Rk n d B (x q)) with h3 | h3
          · have := (ph2 m (m+1) h1 (by omega) hmK h3).2; omega
          · exact ⟨ph1 m (m+1) h1 (by omega) hmK (by omega) (by omega), h3⟩
        · have : m = q := by omega
          subst this; exact ⟨by omega, le_rfl⟩
      have hU := (ih (by omega) hP'.2).1
      have ty := t1 (m+1) (by omega) hmK hP
      have xb := xB (m+1) hmK
      have yb := yB (m+1) hmK
      have xe' := xe (m+1)
      have ye' := ye (m+1)
      have hl := h.lt (m+1)
      have xd := nd (m+1) (by omega)
      have hUlt : ∀ w ∈ u (m+1), Rk n d B w < Rk n d B (x (m+1)) := fun w hw => by
        have := hU w hw; omega
      rcases h.step (m+1) with ⟨b1, b2, b3, b4, f⟩ | ⟨b1, b2, b3, f⟩ | ⟨b1, b2, b3, f⟩ | ⟨b1, b2, b3, f⟩
      · have hy := hUlt _ b2
        have hyn := hl _ b2
        have hyd : d < y (m+1) := by
          revert hy; unfold Rk; split_ifs <;> omega
        refine ⟨?_, fun _ => ⟨?_, Or.inr hyd⟩⟩
        · intro w hw
          rw [f, Finset.mem_insert, Finset.mem_erase] at hw
          rcases hw with rfl | ⟨_, hw⟩
          · exact le_rfl
          · exact (hUlt w hw).le
        · intro w hw
          rw [f, Finset.mem_insert, Finset.mem_erase] at hw
          rcases hw with rfl | ⟨hw1, hw⟩
          · unfold Rk; split_ifs <;> omega
          · have h1 := b4 w hw
            have h2 := hUlt w hw
            have h3 := hl w hw
            revert h2
            unfold Rk; split_ifs <;> omega
      · refine ⟨?_, fun _ => ⟨?_, Or.inl b2⟩⟩
        · intro w hw
          rw [f, Finset.mem_insert] at hw
          rcases hw with rfl | hw
          · exact le_rfl
          · exact (hUlt w hw).le
        · intro w hw
          rw [f, Finset.mem_insert] at hw
          rcases hw with rfl | hw
          · unfold Rk; split_ifs <;> omega
          · have h1 := b3 w hw
            unfold Rk; split_ifs <;> omega
      · have hy := hUlt _ b2
        have hyn := hl _ b2
        have hyd : d < y (m+1) := by
          revert hy; unfold Rk; split_ifs <;> omega
        refine ⟨?_, fun _ => ⟨?_, Or.inr hyd⟩⟩
        · intro w hw
          rw [f, Finset.mem_erase] at hw
          exact (hUlt w hw.2).le
        · intro w hw
          rw [f, Finset.mem_erase] at hw
          have h1 := b3 w hw.2
          unfold Rk; split_ifs <;> omega
      · refine ⟨?_, fun _ => ⟨?_, Or.inl b2⟩⟩
        · intro w hw; rw [f] at hw; simp at hw
        · intro w hw; rw [f] at hw; simp at hw
  have inv2 : ∀ m, q < m → m ≤ q + K → Rk n d B (x m) < Rk n d B (x q) →
      ∀ w ∈ u (m+1), Rk n d B (x m) < Rk n d B w → Rk n d B (y m) < Rk n d B w := by
    intro m hm hmK hP w hw hxw
    have xb := xB m hmK
    have yb := yB m hmK
    have xe' := xe m
    have ye' := ye m
    have hl := h.lt m
    have xd := nd m (by omega)
    have nf' := nf m hm hmK hP
    rcases h.step m with ⟨b1, b2, b3, b4, f⟩ | ⟨b1, b2, b3, f⟩ | ⟨b1, b2, b3, f⟩ | ⟨b1, b2, b3, f⟩
    · rw [f, Finset.mem_insert, Finset.mem_erase] at hw
      rcases hw with rfl | ⟨hw1, hw⟩
      · omega
      have h1 := b4 w hw
      have h3 := hl w hw
      have h4 := hl _ b2
      by_cases hd' : x m < d
      · obtain ⟨w', w1, w2, w3⟩ := nf' (Or.inl hd')
        clear nf'
        unfold Th at w2
        rw [if_pos b1] at w2
        have h5 := b4 w' w1
        revert hxw
        unfold Rk; split_ifs <;> omega
      · revert hxw
        unfold Rk; split_ifs <;> omega
    · rw [f, Finset.mem_insert] at hw
      rcases hw with rfl | hw
      · omega
      have h1 := b3 w hw
      by_cases hd' : x m < d
      · obtain ⟨w', w1, w2, w3⟩ := nf' (Or.inl hd')
        clear nf'
        unfold Th at w2
        rw [if_pos b1] at w2
        have h5 := b3 w' w1
        omega
      · revert hxw
        unfold Rk; split_ifs <;> omega
    · rw [f, Finset.mem_erase] at hw
      obtain ⟨w', w1, w2, w3⟩ := nf' (Or.inr b1)
      clear nf'
      have h5 := b3 w' w1
      have h1 := b3 w hw.2
      have h4 := hl w hw.2
      revert hxw
      unfold Rk; split_ifs <;> omega
    · rw [f] at hw; simp at hw
  -- monotonicity of outputs
  have mono1 : ∀ m, q < m → m + 1 ≤ q + K → Rk n d B (y m) < Rk n d B (y (m+1)) := by
    intro m hm hmK
    have xb := xB (m+1) hmK
    have yb := yB (m+1) hmK
    have yb0 := yB m (by omega)
    have xb0 := xB m (by omega)
    have xe' := xe (m+1)
    have ye' := ye (m+1)
    have xe0 := xe m
    have ye0 := ye m
    have hl := h.lt (m+1)
    have xd := nd (m+1) (by omega)
    have hmem : y (m+1) ∈ u (m+1) ∨ n ≤ y (m+1) := by
      rcases h.step (m+1) with ⟨b1, b2, b3, b4, f⟩ | ⟨b1, b2, b3, f⟩ | ⟨b1, b2, b3, f⟩ | ⟨b1, b2, b3, f⟩
      · exact Or.inl b2
      · exact Or.inr b2
      · exact Or.inl b2
      · exact Or.inr b2
    rcases Nat.lt_or_ge (Rk n d B (x m)) (Rk n d B (x q)) with hP | hP
    · -- phase 2
      obtain ⟨g1, g2⟩ := ph2 m (m+1) hm (by omega) hmK hP
      have nf' := nf (m+1) (by omega) hmK g2
      rcases hmem with hy | hy
      · apply inv2 m hm (by omega) hP _ hy
        refine lt_of_lt_of_le g1 ?_
        have h4 := hl _ hy
        rcases h.step (m+1) with ⟨b1, b2, b3, b4, f⟩ | ⟨b1, b2, b3, f⟩ | ⟨b1, b2, b3, f⟩ | ⟨b1, b2, b3, f⟩
        · by_cases hd' : x (m+1) < d
          · obtain ⟨w', w1, w2, w3⟩ := nf' (Or.inl hd')
            clear nf'
            unfold Th at w2
            rw [if_pos b1] at w2
            have h5 := b4 w' w1
            unfold Rk; split_ifs <;> omega
          · unfold Rk; split_ifs <;> omega
        · omega
        · obtain ⟨w', w1, w2, w3⟩ := nf' (Or.inr b1)
          clear nf'
          have h5 := b3 w' w1
          unfold Rk; split_ifs <;> omega
        · omega
      · -- output empty
        have hx' : x (m+1) < n ∧ d < x (m+1) := by
          rcases h.step (m+1) with ⟨b1, b2, b3, b4, f⟩ | ⟨b1, b2, b3, f⟩ | ⟨b1, b2, b3, f⟩ | ⟨b1, b2, b3, f⟩
          · have := hl _ b2; omega
          · refine ⟨b1, ?_⟩
            by_contra hcon
            have := xd b1
            have hd' : x (m+1) < d := by omega
            obtain ⟨w', w1, w2, w3⟩ := nf' (Or.inl hd')
            clear nf'
            rw [Th, if_pos b1] at w2
            have h5 := b3 w' w1
            omega
          · have := hl _ b2; omega
          · obtain ⟨w', w1, w2, w3⟩ := nf' (Or.inr b1)
            clear nf'
            rw [b3] at w1; simp at w1
        clear nf'
        have hx0 : x m < n ∧ d < x m := by
          revert g1; unfold Rk; split_ifs <;> omega
        have hy0 : x m < y m := by
          rcases h.step m with ⟨b1, b2, b3, b4, f⟩ | ⟨b1, b2, b3, f⟩ | ⟨b1, b2, b3, f⟩ | ⟨b1, b2, b3, f⟩ <;> omega
        unfold Rk; split_ifs <;> omega
    · obtain ⟨i1, i2⟩ := inv m (by omega) (by omega) hP
      obtain ⟨i3, i4⟩ := i2 hm
      rcases hmem with hy | hy
      · exact i3 _ hy
      · unfold Rk; split_ifs <;> omega
  have mono : ∀ b c, q < b → b < c → c ≤ q + K → Rk n d B (y b) < Rk n d B (y c) := by
    intro b c hb hbc
    induction c, hbc using Nat.le_induction with
    | base => intro hc; exact mono1 b hb hc
    | succ c hc ih => intro hcK; exact (ih (by omega)).trans (mono1 c (by omega) hcK)
  intro b c hb hbc hc
  rw [← cyc_rk (n := n) (d := d) (yB q (by omega)) (yB b (by omega)) (yB c (by omega))]
  have m1 := mono b c hb hbc hc
  have yb1 := yB b (by omega)
  have yb2 := yB c (by omega)
  have yq := yB q (by omega)
  have yeb := ye b
  have yec := ye c
  have yeq := ye q
  have ne1 : y b ≠ y q := fun e => by have := h.yinj e; omega
  have ne2 : y c ≠ y q := fun e => by have := h.yinj e; omega
  by_cases hy : y q < n
  · rw [if_pos hy] at hdef
    have : Rk n d B (y c) < Rk n d B (y q) := by unfold Rk; split_ifs <;> omega
    unfold Cyc; omega
  · rw [if_neg hy] at hdef
    have : Rk n d B (y q) < Rk n d B (y b) := by unfold Rk; split_ifs <;> omega
    unfold Cyc; omega

/-! ### Steadiness criterion -/

/-- separation at level `K` -/
def Sep (x : ℕ → ℕ) (u : ℕ → Finset ℕ) : Prop :=
  ∀ K a, 2 ≤ K → K ≤ (u a).card → (∀ q, q < a → (u q).card < K) → ∀ q, a ≤ q + K → Good x K q

/-- carrier at `q` is the window of the last `k` cells -/
def Win (n : ℕ) (x : ℕ → ℕ) (u : ℕ → Finset ℕ) (q k : ℕ) : Prop :=
  k ≤ q ∧ (∀ q' ≤ q, (u q').card ≤ k) ∧
  (∃ a ≤ q, k ≤ (u a).card ∧ ∀ q' < a, (u q').card < k) ∧
  ∀ w, w ∈ u q ↔ (w < n ∧ ∃ s, q ≤ s + k ∧ s < q ∧ x s = w)

def Rise (n : ℕ) (x y : ℕ → ℕ) (u : ℕ → Finset ℕ) (q k : ℕ) : Prop :=
  n ≤ y q ∧ x q < n ∧ (∀ w ∈ u q, w < x q) ∧ (u q).card = k

def Flat (n : ℕ) (x y : ℕ → ℕ) (q k : ℕ) : Prop :=
  (k = 0 → n ≤ x q ∧ n ≤ y q) ∧ (1 ≤ k → (y q < n ∨ x (q - k) < n → y q = x (q - k)))

lemma win_step (h : Mv n x y u) (hsep : Sep x u) {q k : ℕ} (hw : Win n x u q k) :
    (Rise n x y u q k ∧ Win n x u (q+1) (k+1)) ∨ (Flat n x y q k ∧ Win n x u (q+1) k) := by
  obtain ⟨h1, h2, ⟨a, ha, ha1, ha2⟩, h4⟩ := hw
  have hfr := h.fresh (q := q) (m := q) le_rfl
  have hl := h.lt q
  by_cases hr : k < (u (q+1)).card
  · left
    have hc := h.card_succ_le q
    have hq := h2 q le_rfl
    have hck : (u q).card = k := by omega
    rcases h.step q with ⟨b1, b2, b3, b4, f⟩ | ⟨b1, b2, b3, f⟩ | ⟨b1, b2, b3, f⟩ | ⟨b1, b2, b3, f⟩
    · have hpos := Finset.card_pos.mpr ⟨_, b2⟩
      rw [f, Finset.card_insert_of_notMem, Finset.card_erase_of_mem b2] at hr
      · omega
      · exact fun hh => hfr (Finset.mem_of_mem_erase hh)
    · refine ⟨⟨b2, b1, b3, hck⟩, by omega, ?_, ⟨q+1, le_rfl, by omega, ?_⟩, ?_⟩
      · intro q' hq'
        rcases Nat.lt_or_ge q q' with h5 | h5
        · have : q' = q+1 := by omega
          subst this; omega
        · have := h2 q' h5; omega
      · intro q' hq'; have := h2 q' (by omega); omega
      · intro w
        rw [f, Finset.mem_insert, h4 w]
        constructor
        · rintro (rfl | ⟨w1, s, s1, s2, s3⟩)
          · exact ⟨b1, q, by omega, by omega, rfl⟩
          · exact ⟨w1, s, by omega, by omega, s3⟩
        · rintro ⟨w1, s, s1, s2, s3⟩
          rcases Nat.lt_or_ge s q with h5 | h5
          · right; exact ⟨w1, s, by omega, h5, s3⟩
          · left; have : s = q := by omega
            rw [← s3, this]
    · rw [f, Finset.card_erase_of_mem b2] at hr; omega
    · rw [f] at hr; simp at hr
  · right
    have hWin' : (∀ q' ≤ q+1, (u q').card ≤ k) ∧
        (∃ a ≤ q+1, k ≤ (u a).card ∧ ∀ q' < a, (u q').card < k) := by
      refine ⟨?_, a, by omega, ha1, ha2⟩
      intro q' hq'
      rcases Nat.lt_or_ge q q' with h5 | h5
      · have : q' = q+1 := by omega
        subst this; omega
      · exact h2 q' h5
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · -- k = 0
      subst hk0
      have hu : u q = ∅ := by rw [← Finset.card_eq_zero]; have := h2 q le_rfl; omega
      have hu' : u (q+1) = ∅ := by rw [← Finset.card_eq_zero]; omega
      refine ⟨⟨fun _ => ?_, fun hh => by omega⟩, by omega, hWin'.1, hWin'.2, ?_⟩
      · rcases h.step q with ⟨b1, b2, b3, b4, f⟩ | ⟨b1, b2, b3, f⟩ | ⟨b1, b2, b3, f⟩ | ⟨b1, b2, b3, f⟩
        · rw [hu] at b2; simp at b2
        · rw [hu'] at f; exact absurd f.symm (Finset.insert_ne_empty _ _)
        · rw [hu] at b2; simp at b2
        · exact ⟨b1, b2⟩
      · intro w; rw [hu']
        constructor
        · intro hh; simp at hh
        · rintro ⟨_, s, s1, s2, _⟩; omega
    -- window facts
    obtain ⟨s0, hs0⟩ : ∃ s0, s0 + k = q := ⟨q - k, by omega⟩
    have hsub : q - k = s0 := by omega
    have xe := h.xe
    have cyc : ∀ s, s0 < s → s < q → Cyc (x s0) (x s) (x q) := by
      intro s s1 s2
      rcases Nat.lt_or_ge k 2 with hk | hk
      · omega
      · exact hsep k a hk ha1 ha2 s0 (by omega) s q s1 s2 (by omega)
    have memw : ∀ s, s0 ≤ s → s < q → x s < n → x s ∈ u q := by
      intro s s1 s2 s3
      rw [h4]; exact ⟨s3, s, by omega, s2, rfl⟩
    have winw : ∀ w ∈ u q, w = x s0 ∨ ∃ s, s0 < s ∧ s < q ∧ x s = w := by
      intro w hw
      obtain ⟨_, s, s1, s2, s3⟩ := (h4 w).mp hw
      rcases Nat.lt_or_ge s0 s with h5 | h5
      · right; exact ⟨s, h5, s2, s3⟩
      · left; have : s = s0 := by omega
        rw [← s3, this]
    -- output
    have hout : (x s0 < n → y q = x s0) ∧ (n ≤ x s0 → n ≤ y q) := by
      constructor
      · intro hx0
        have hm0 := memw s0 le_rfl (by omega) hx0
        rcases h.step q with ⟨b1, b2, b3, b4, f⟩ | ⟨b1, b2, b3, f⟩ | ⟨b1, b2, b3, f⟩ | ⟨b1, b2, b3, f⟩
        · rcases winw _ b2 with h5 | ⟨s, s1, s2, s3⟩
          · exact h5
          · have hc := cyc s s1 s2
            have hh := b4 _ hm0
            rw [s3] at hc
            unfold Cyc at hc
            have hne : x s0 ≠ x q := fun e => by have := h.xinj e; omega
            omega
        · exfalso
          rw [f, Finset.card_insert_of_notMem hfr] at hr
          -- all are balls increasing: card = k
          have hcard : k ≤ (u q).card := by
            have hall : ∀ s, s0 ≤ s → s < q → x s < n := by
              intro s s1 s2
              rcases Nat.lt_or_ge s0 s with h5 | h5
              · have hc := cyc s h5 s2
                have := b3 _ hm0
                unfold Cyc at hc; omega
              · have : s = s0 := by omega
                rw [this]; exact hx0
            have hs : (Finset.Ico s0 q).image x ⊆ u q := by
              intro w hw
              obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hw
              rw [Finset.mem_Ico] at hs
              exact memw s hs.1 hs.2 (hall s hs.1 hs.2)
            have := Finset.card_le_card hs
            rw [Finset.card_image_of_injective _ h.xinj, Nat.card_Ico] at this
            omega
          omega
        · rcases winw _ b2 with h5 | ⟨s, s1, s2, s3⟩
          · exact h5
          · have hc := cyc s s1 s2
            have hh := b3 _ hm0
            have hh2 := hl _ b2
            rw [s3] at hc
            unfold Cyc at hc
            omega
        · rw [b3] at hm0; simp at hm0
      · intro hx0
        rcases h.step q with ⟨b1, b2, b3, b4, f⟩ | ⟨b1, b2, b3, f⟩ | ⟨b1, b2, b3, f⟩ | ⟨b1, b2, b3, f⟩
        · rcases winw _ b2 with h5 | ⟨s, s1, s2, s3⟩
          · omega
          · have hc := cyc s s1 s2
            have hh2 := hl _ b2
            rw [s3] at hc
            unfold Cyc at hc
            omega
        · exact b2
        · rcases winw _ b2 with h5 | ⟨s, s1, s2, s3⟩
          · omega
          · have hc := cyc s s1 s2
            have hh2 := hl _ b2
            have e1 := xe s0 hx0
            have e2 := xe q b1
            rw [s3] at hc
            unfold Cyc at hc
            omega
        · exact b2
    refine ⟨⟨fun hh => by omega, fun _ => ?_⟩, by omega, hWin'.1, hWin'.2, ?_⟩
    · rw [hsub]
      rintro (h5 | h5)
      · by_contra hcon
        by_cases hx0 : x s0 < n
        · exact hcon (hout.1 hx0)
        · have := hout.2 (by omega); omega
      · exact hout.1 h5
    · intro w
      have hu' : w ∈ u (q+1) ↔ (w = x q ∧ x q < n) ∨ (w ∈ u q ∧ w ≠ y q) := by
        rcases h.step q with ⟨b1, b2, b3, b4, f⟩ | ⟨b1, b2, b3, f⟩ | ⟨b1, b2, b3, f⟩ | ⟨b1, b2, b3, f⟩
        · rw [f, Finset.mem_insert, Finset.mem_erase]; tauto
        · rw [f, Finset.mem_insert]
          constructor
          · rintro (h5 | h5)
            · exact Or.inl ⟨h5, b1⟩
            · right; refine ⟨h5, ?_⟩; have := hl _ h5; omega
          · rintro (h5 | h5)
            · exact Or.inl h5.1
            · exact Or.inr h5.1
        · rw [f, Finset.mem_erase]
          constructor
          · rintro ⟨h5, h6⟩; exact Or.inr ⟨h6, h5⟩
          · rintro (h5 | h5)
            · omega
            · exact ⟨h5.2, h5.1⟩
        · rw [f, b3]
          constructor
          · intro h5; simp at h5
          · rintro (h5 | h5)
            · omega
            · simp at h5
      rw [hu', h4 w]
      constructor
      · rintro (⟨rfl, h5⟩ | ⟨⟨w1, s, s1, s2, s3⟩, h6⟩)
        · exact ⟨h5, q, by omega, by omega, rfl⟩
        · refine ⟨w1, s, ?_, by omega, s3⟩
          by_contra hcon
          have : s = s0 := by omega
          subst this
          exact h6 (by rw [hout.1 (by omega), s3])
      · rintro ⟨w1, s, s1, s2, s3⟩
        rcases Nat.lt_or_ge s q with h5 | h5
        · right
          refine ⟨⟨w1, s, by omega, h5, s3⟩, ?_⟩
          intro h6
          by_cases hx0 : x s0 < n
          · have := hout.1 hx0
            have e : x s = x s0 := by rw [s3, h6, this]
            have := h.xinj e
            omega
          · have := hout.2 (by omega); omega
        · left
          have : s = q := by omega
          subst this
          exact ⟨s3.symm, by omega⟩

lemma win_zero (h : Mv n x y u) : Win n x u 0 0 := by
  refine ⟨le_rfl, ?_, ⟨0, le_rfl, by omega, fun q' h => by omega⟩, ?_⟩
  · intro q' hq'; have : q' = 0 := by omega
    subst this; simp [h.u0]
  · intro w; rw [h.u0]
    constructor
    · intro hh; simp at hh
    · rintro ⟨_, s, _, hs, _⟩; omega

lemma win_exists (h : Mv n x y u) (hsep : Sep x u) (q : ℕ) : ∃ k, Win n x u q k := by
  induction q with
  | zero => exact ⟨0, win_zero h⟩
  | succ q ih =>
    obtain ⟨k, hk⟩ := ih
    rcases win_step h hsep hk with ⟨_, h1⟩ | ⟨_, h1⟩
    · exact ⟨_, h1⟩
    · exact ⟨_, h1⟩

lemma win_unique {q k k' : ℕ} (h : Win n x u q k) (h' : Win n x u q k') : k = k' := by
  obtain ⟨_, h2, ⟨a, ha, ha1, _⟩, _⟩ := h
  obtain ⟨_, h2', ⟨a', ha', ha1', _⟩, _⟩ := h'
  have := h2 a' ha'
  have := h2' a ha
  omega

lemma win_le (h : Mv n x y u) {q k : ℕ} (hw : Win n x u q k) : k ≤ n := by
  obtain ⟨_, _, ⟨a, _, ha, _⟩, _⟩ := hw
  have : u a ⊆ Finset.range n := fun w hw => Finset.mem_range.mpr (h.lt a w hw)
  have := Finset.card_le_card this
  rw [Finset.card_range] at this
  omega

/-- for each cell `i` there is a flat output cell -/
lemma flat_exists (h : Mv n x y u) (hsep : Sep x u) (i : ℕ) :
    ∃ k, Win n x u (i+k) k ∧ Flat n x y (i+k) k ∧ Win n x u (i+k+1) k := by
  -- largest q with q - k ≤ i
  have main : ∀ N, ∀ q k, N + k = n + 1 → Win n x u q k → q = i + k →
      ∃ k, Win n x u (i+k) k ∧ Flat n x y (i+k) k ∧ Win n x u (i+k+1) k := by
    intro N
    induction N with
    | zero => intro q k hN hw _; have := win_le h hw; omega
    | succ N ih =>
      intro q k hN hw hq
      subst hq
      rcases win_step h hsep hw with ⟨_, h1⟩ | ⟨h0, h1⟩
      · exact ih (i+k+1) (k+1) (by omega) h1 (by omega)
      · exact ⟨k, hw, h0, h1⟩
  have start : ∀ q k, Win n x u q k → q ≤ i + k → ∃ q' k', Win n x u q' k' ∧ q' = i + k' := by
    intro q k hw hle
    obtain ⟨j, hj⟩ : ∃ j, q + j = i + k := ⟨i + k - q, by omega⟩
    clear hle
    induction j using Nat.strong_induction_on generalizing q k with
    | _ j ihj =>
      -- potential n - k
      have : ∀ M q k, Win n x u q k → M + k = n + 1 → q + j = i + k →
          ∃ q' k', Win n x u q' k' ∧ q' = i + k' := by
        intro M
        induction M with
        | zero => intro q k hw hM _; have := win_le h hw; omega
        | succ M ihM =>
          intro q k hw hM hq
          rcases Nat.eq_zero_or_pos j with hj0 | hj0
          · exact ⟨q, k, hw, by omega⟩
          rcases win_step h hsep hw with ⟨_, h1⟩ | ⟨_, h1⟩
          · exact ihM (q+1) (k+1) h1 (by omega) (by omega)
          · exact ihj (j-1) (by omega) (q+1) k h1 (by omega)
      have hk := win_le h hw
      exact this (n+1-k) q k hw (by omega) hj
  obtain ⟨q', k', h1, h2⟩ := start 0 0 (win_zero h) (by omega)
  have hk := win_le h h1
  exact main (n+1-k') q' k' (by omega) h1 h2

/-- link relation on words -/
def LinkW (n : ℕ) (x : ℕ → ℕ) (a b : ℕ) : Prop := ∃ i, x i = a ∧ x (i+1) = b ∧ a < b ∧ b < n

lemma link_step (h : Mv n x y u) (hsep : Sep x u) (a b : ℕ) :
    LinkW n x a b ↔ LinkW n y a b := by
  constructor
  · rintro ⟨i, rfl, rfl, hab, hbn⟩
    obtain ⟨k, hw, hf, hw'⟩ := flat_exists h hsep i
    have hk : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · have := (hf.1 h0).1
        rw [h0, Nat.add_zero] at this
        omega
      · exact h0
    have e1 : y (i+k) = x i := by
      have := hf.2 hk
      rw [Nat.add_sub_cancel] at this
      exact this (Or.inr (by omega))
    rcases win_step h hsep hw' with ⟨⟨r1, r2, r3, r4⟩, _⟩ | ⟨hf', _⟩
    · exfalso
      -- rise at i+k+1
      obtain ⟨_, h2aux, _, w4⟩ := hw'
      have hall : ∀ s, i + 1 ≤ s → s < i + k + 1 → x s ∈ u (i+k+1) := by
        have hs : u (i+k+1) ⊆ (Finset.Ico (i+1) (i+k+1)).image x := by
          intro w hw
          obtain ⟨_, s, s1, s2, s3⟩ := (w4 w).mp hw
          exact Finset.mem_image.mpr ⟨s, Finset.mem_Ico.mpr ⟨by omega, s2⟩, s3⟩
        have := Finset.eq_of_subset_of_card_le hs (by
          rw [Finset.card_image_of_injective _ h.xinj, Nat.card_Ico]; omega)
        intro s s1 s2
        rw [this]
        exact Finset.mem_image.mpr ⟨s, Finset.mem_Ico.mpr ⟨s1, s2⟩, rfl⟩
      -- x (i+1) ≤ x (i+k)
      have hxk := h.lt _ _ (hall (i+k) (by omega) (by omega))
      have hle : x (i+1) ≤ x (i+k) := by
        rcases Nat.lt_or_ge 1 k with hk1 | hk1
        · -- Good (k+1) at window i+1
          have hg : Good x (k+1) (i+1) := by
            refine hsep (k+1) (i+k+1+1) (by omega) ?_ ?_ (i+1) (by omega)
            · rcases h.step (i+k+1) with ⟨b1, b2, b3, b4, f⟩ | ⟨b1, b2, b3, f⟩ | ⟨b1, b2, b3, f⟩ | ⟨b1, b2, b3, f⟩
              · have := h.lt _ _ b2; omega
              · rw [f, Finset.card_insert_of_notMem (h.fresh le_rfl)]; omega
              · omega
              · omega
            · intro q' hq'
              have := h2aux q' (by omega)
              omega
          have hc := hg (i+k) (i+k+1) (by omega) (by omega) (by omega)
          have := r3 _ (hall (i+1) (by omega) (by omega))
          have := r3 _ (hall (i+k) (by omega) (by omega))
          unfold Cyc at hc; omega
        · have : k = 1 := by omega
          subst this; exact le_rfl
      have hy : x (i+k) < y (i+k) := by
        rcases h.step (i+k) with ⟨b1, b2, b3, b4, f⟩ | ⟨b1, b2, b3, f⟩ | ⟨b1, b2, b3, f⟩ | ⟨b1, b2, b3, f⟩ <;> omega
      omega
    · have e2 := hf'.2 hk
      have e3 : i + k + 1 - k = i + 1 := by omega
      rw [e3] at e2
      have e4 := e2 (Or.inr hbn)
      exact ⟨i+k, e1, e4, hab, hbn⟩
  · rintro ⟨q, rfl, rfl, hab, hbn⟩
    obtain ⟨k, hw⟩ := win_exists h hsep q
    rcases win_step h hsep hw with ⟨⟨r1, _⟩, _⟩ | ⟨hf, hw'⟩
    · omega
    rcases win_step h hsep hw' with ⟨⟨r1, _⟩, _⟩ | ⟨hf', _⟩
    · omega
    have hk : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · have := (hf.1 h0).2; omega
      · exact h0
    have e1 := hf.2 hk (Or.inl (by omega))
    have e2 := hf'.2 hk (Or.inl hbn)
    have hkq := hw.1
    have e3 : q + 1 - k = q - k + 1 := by omega
    rw [e3] at e2
    exact ⟨q - k, e1.symm, e2.symm, hab, hbn⟩

/-! ### The sharp step for `K = 2` -/

lemma Mv.out (h : Mv n x y u) (q : ℕ) (hy : y q < n) :
    y q ∈ u q ∧ ((x q < n ∧ x q < y q ∧ ∀ z ∈ u q, x q < z → y q ≤ z) ∨
      (n ≤ x q ∧ ∀ z ∈ u q, y q ≤ z)) := by
  rcases h.step q with ⟨b1, b2, b3, b4, f⟩ | ⟨b1, b2, b3, f⟩ | ⟨b1, b2, b3, f⟩ | ⟨b1, b2, b3, f⟩
  · exact ⟨b2, Or.inl ⟨b1, b3, b4⟩⟩
  · omega
  · exact ⟨b2, Or.inr ⟨b1, b3⟩⟩
  · omega

lemma Mv.mem_succ (h : Mv n x y u) (q : ℕ) (w : ℕ) :
    w ∈ u (q+1) ↔ (w = x q ∧ x q < n) ∨ (w ∈ u q ∧ w ≠ y q) := by
  have hl := h.lt q
  rcases h.step q with ⟨b1, b2, b3, b4, f⟩ | ⟨b1, b2, b3, f⟩ | ⟨b1, b2, b3, f⟩ | ⟨b1, b2, b3, f⟩
  · rw [f, Finset.mem_insert, Finset.mem_erase]; tauto
  · rw [f, Finset.mem_insert]
    constructor
    · rintro (h5 | h5)
      · exact Or.inl ⟨h5, b1⟩
      · right; refine ⟨h5, ?_⟩; have := hl _ h5; omega
    · rintro (h5 | h5)
      · exact Or.inl h5.1
      · exact Or.inr h5.1
  · rw [f, Finset.mem_erase]
    constructor
    · rintro ⟨h5, h6⟩; exact Or.inr ⟨h6, h5⟩
    · rintro (h5 | h5)
      · omega
      · exact ⟨h5.2, h5.1⟩
  · rw [f, b3]
    constructor
    · intro h5; simp at h5
    · rintro (h5 | h5)
      · omega
      · simp at h5

lemma first_two (h : Mv n x y u) {a : ℕ} (h1 : 2 ≤ (u (a+1)).card)
    (h2 : ∀ q, q < a + 1 → (u q).card < 2) :
    ∃ p, u a = {p} ∧ p < x a ∧ x a < n ∧ n ≤ y a := by
  have hc := h2 a (by omega)
  rcases h.step a with ⟨b1, b2, b3, b4, f⟩ | ⟨b1, b2, b3, f⟩ | ⟨b1, b2, b3, f⟩ | ⟨b1, b2, b3, f⟩
  · have hpos := Finset.card_pos.mpr ⟨_, b2⟩
    rw [f] at h1
    have := Finset.card_insert_le (x a) ((u a).erase (y a))
    rw [Finset.card_erase_of_mem b2] at this
    omega
  · rw [f] at h1
    have := Finset.card_insert_le (x a) (u a)
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (show (u a).card = 1 by omega)
    exact ⟨p, hp, b3 p (by rw [hp]; simp), b1, b2⟩
  · rw [f, Finset.card_erase_of_mem b2] at h1; omega
  · rw [f] at h1; simp at h1

lemma sharp (h : Mv n x y u) (g : Mv n y z v) {a : ℕ}
    (h1 : 2 ≤ (u a).card) (h2 : ∀ q, q < a → (u q).card < 2)
    (g1 : 2 ≤ (v (a+2)).card) (g2 : ∀ q, q < a+2 → (v q).card < 2)
    (hyp : Cyc (x a) (x (a+1)) (x (a+2)) ∨ (x (a+1) < x (a+2) ∧ x (a+2) < n)) :
    Cyc (y a) (y (a+1)) (y (a+2)) := by
  obtain ⟨a0, rfl⟩ : ∃ a0, a = a0 + 1 := by
    rcases a with _ | a0
    · rw [h.u0] at h1; simp at h1
    · exact ⟨a0, rfl⟩
  obtain ⟨p, hp, hp1, hp2, _⟩ := first_two h h1 h2
  set p1 := x a0 with hp1def
  set a := a0 + 1 with ha
  have mu : ∀ w, w ∈ u a ↔ w = p1 ∨ w = p := by
    intro w
    have hya : n ≤ y a0 := by assumption
    rw [ha, h.mem_succ, hp, Finset.mem_singleton]
    constructor
    · rintro (h5 | h5)
      · exact Or.inl h5.1
      · exact Or.inr h5.1
    · rintro (h5 | h5)
      · exact Or.inl ⟨h5, hp2⟩
      · exact Or.inr ⟨h5, by omega⟩
  obtain ⟨p', hp', hq1, hq2, _⟩ := first_two g (a := a+1) g1 g2
  have hya : y a = p' := by
    have e : y a < n := by
      by_contra hcon
      have hv := g2 a (by omega)
      rcases g.step a with ⟨b1, b2, b3, b4, f⟩ | ⟨b1, b2, b3, f⟩ | ⟨b1, b2, b3, f⟩ | ⟨b1, b2, b3, f⟩
      · omega
      · omega
      · rw [hp'] at f
        have := Finset.card_erase_of_mem b2
        rw [← f] at this
        simp at this
        omega
      · rw [hp'] at f; simp at f
    have := (g.mem_succ a (y a)).mpr (Or.inl ⟨rfl, e⟩)
    rw [hp', Finset.mem_singleton] at this
    exact this
  rw [← hya] at hq1
  by_contra hcon
  have ne2 : y (a+2) ≠ y a := fun e => by have := g.xinj e; omega
  have ne3 : y (a+2) ≠ y (a+1) := fun e => by have := g.xinj e; omega
  have hlt : y a < y (a+2) ∧ y (a+2) < y (a+1) := by
    unfold Cyc at hcon; omega
  obtain ⟨o1, o2⟩ := h.out a (by omega)
  obtain ⟨o3, o4⟩ := h.out (a+1) (by omega)
  obtain ⟨o5, o6⟩ := h.out (a+2) (by omega)
  have mu1 := h.mem_succ a
  have mu2 := h.mem_succ (a+1)
  simp only [mu] at mu1 o1 o2
  simp only [mu1] at mu2 o3 o4
  rw [show a + 2 = a + 1 + 1 from rfl, mu2] at o5
  simp only [show a + 2 = a + 1 + 1 from rfl, mu2] at o6
  have xe0 := h.xe a
  have xe1 := h.xe (a+1)
  have xe2 := h.xe (a+1+1)
  have i1 : x a ≠ x (a+1) := fun e => by have := h.xinj e; omega
  have i2 : x a ≠ x (a+1+1) := fun e => by have := h.xinj e; omega
  have i3 : x (a+1) ≠ x (a+1+1) := fun e => by have := h.xinj e; omega
  have j1 : x a ≠ p1 := fun e => by have := h.xinj (e.trans hp1def); omega
  have j2 : x (a+1) ≠ p1 := fun e => by have := h.xinj (e.trans hp1def); omega
  have j3 : x (a+1+1) ≠ p1 := fun e => by have := h.xinj (e.trans hp1def); omega
  have k1 : x a ≠ p := fun e => h.fresh (q := a) (m := a) le_rfl (by rw [mu]; exact Or.inr e)
  have k2 : x (a+1) ≠ p := fun e => h.fresh (q := a) (m := a+1) (by omega) (by rw [mu]; exact Or.inr e)
  have k3 : x (a+1+1) ≠ p := fun e => h.fresh (q := a) (m := a+1+1) (by omega) (by rw [mu]; exact Or.inr e)
  have l0 : ∀ z, (z = p1 ∨ z = p) → z < n := by rintro z (rfl | rfl) <;> omega
  -- instantiate minimality conditions
  have f1 : x a < n ∧ x a < y a ∧ (x a < p1 → y a ≤ p1) ∧ (x a < p → y a ≤ p) ∨
      n ≤ x a ∧ y a ≤ p1 ∧ y a ≤ p := by
    rcases o2 with ⟨c1, c2, c3⟩ | ⟨c1, c3⟩
    · exact Or.inl ⟨c1, c2, c3 _ (Or.inl rfl), c3 _ (Or.inr rfl)⟩
    · exact Or.inr ⟨c1, c3 _ (Or.inl rfl), c3 _ (Or.inr rfl)⟩
  have f2 : ∀ w, (w = x a ∧ x a < n ∨ (w = p1 ∨ w = p) ∧ w ≠ y a) →
      (x (a+1) < n ∧ x (a+1) < y (a+1) ∧ (x (a+1) < w → y (a+1) ≤ w)) ∨
      (n ≤ x (a+1) ∧ y (a+1) ≤ w) := by
    intro w hw
    rcases o4 with ⟨c1, c2, c3⟩ | ⟨c1, c3⟩
    · exact Or.inl ⟨c1, c2, c3 w hw⟩
    · exact Or.inr ⟨c1, c3 w hw⟩
  have f3 : ∀ w, (w = x (a+1) ∧ x (a+1) < n ∨ (w = x a ∧ x a < n ∨ (w = p1 ∨ w = p) ∧ w ≠ y a) ∧ w ≠ y (a+1)) →
      (x (a+1+1) < n ∧ x (a+1+1) < y (a+1+1) ∧ (x (a+1+1) < w → y (a+1+1) ≤ w)) ∨
      (n ≤ x (a+1+1) ∧ y (a+1+1) ≤ w) := by
    intro w hw
    rcases o6 with ⟨c1, c2, c3⟩ | ⟨c1, c3⟩
    · exact Or.inl ⟨c1, c2, c3 w hw⟩
    · exact Or.inr ⟨c1, c3 w hw⟩
  clear o2 o4 o6 mu mu1 mu2 l0 h2 g2
  unfold Cyc at hyp
  simp only [show a + 2 = a + 1 + 1 from rfl] at *
  rcases f1 with ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3⟩
  · rcases o1 with o1 | o1
    · exfalso; rcases o3 with o3 | ⟨o3 | o3, o3'⟩ <;> omega
    · have hb : y (a+1) = p1 := by rcases o3 with o3 | ⟨o3 | o3, o3'⟩ <;> omega
      have q1 := f2 (x a) (Or.inl ⟨rfl, c1⟩)
      have hxb : x a < x (a+1) ∧ x (a+1) < n ∧ x (a+1) < p1 := by
        rcases q1 with ⟨d1, d2, d3⟩ | ⟨d1, d2⟩ <;> omega
      have hc : y (a+1+1) = x (a+1) := by
        rcases o5 with o5 | ⟨o5 | ⟨o5 | o5, o5'⟩, o5''⟩ <;> omega
      have q2 := f3 (x a) (Or.inr ⟨Or.inl ⟨rfl, c1⟩, by omega⟩)
      have q3 := f3 (x (a+1)) (Or.inl ⟨rfl, by omega⟩)
      clear f2 f3 o3 o5
      rcases q2 with ⟨d1, d2, d3⟩ | ⟨d1, d2⟩
      · omega
      · omega
  · have ha' : y a = p := by omega
    have hb : y (a+1) = p1 := by rcases o3 with o3 | ⟨o3 | o3, o3'⟩ <;> omega
    have hc : y (a+1+1) = x (a+1) ∧ x (a+1) < n := by
      rcases o5 with o5 | ⟨o5 | ⟨o5 | o5, o5'⟩, o5''⟩ <;> omega
    have q3 := f3 (x (a+1)) (Or.inl ⟨rfl, by omega⟩)
    have q4 := f2 p1 (Or.inr ⟨Or.inl rfl, by omega⟩)
    clear f2 f3 o3 o5
    omega

/-! ### The first two moves -/

lemma enum (S : Finset ℕ) : ∃ r : ℕ → ℕ, (∀ i j, i < j → j < S.card → r i < r j) ∧
    S = (Finset.range S.card).image r := by
  refine ⟨fun i => if h : i < S.card then S.orderEmbOfFin rfl ⟨i, h⟩ else 0, ?_, ?_⟩
  · intro i j hij hj
    have hi : i < S.card := by omega
    simp only [hi, hj, dif_pos]
    exact (S.orderEmbOfFin rfl).strictMono (by simpa using hij)
  · have hsub : (Finset.range S.card).image
        (fun i => if h : i < S.card then S.orderEmbOfFin rfl ⟨i, h⟩ else 0) ⊆ S := by
      intro w hw
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
      rw [Finset.mem_range] at hi
      simp only [hi, dif_pos]
      exact Finset.orderEmbOfFin_mem _ _ _
    refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    simp only [hi, hj, dif_pos] at hij
    have := (S.orderEmbOfFin rfl).injective hij
    simpa using this

lemma eject (h : Mv n x y u) {q0 l : ℕ} {r : ℕ → ℕ}
    (hr : ∀ i j, i < j → j < l → r i < r j)
    (hu : u q0 = (Finset.range l).image r) (hx : ∀ q, q0 ≤ q → n ≤ x q) :
    (∀ i, u (q0+i) = (Finset.Ico i l).image r) ∧ (∀ i, i < l → y (q0+i) = r i) ∧
      (∀ i, l ≤ i → n ≤ y (q0+i)) := by
  have hmono : ∀ i j, i ≤ j → j < l → r i ≤ r j := by
    intro i j h1 h2
    rcases Nat.lt_or_ge i j with h3 | h3
    · exact (hr i j h3 h2).le
    · have : i = j := by omega
      rw [this]
  have step : ∀ i, u (q0+i) = (Finset.Ico i l).image r →
      (u (q0+(i+1)) = (Finset.Ico (i+1) l).image r) ∧ (i < l → y (q0+i) = r i) ∧
      (l ≤ i → n ≤ y (q0+i)) := by
    intro i hi
    rcases Nat.lt_or_ge i l with hil | hil
    · have hri : r i ∈ u (q0+i) := by
        rw [hi]; exact Finset.mem_image.mpr ⟨i, Finset.mem_Ico.mpr ⟨le_rfl, hil⟩, rfl⟩
      have hxi := hx (q0+i) (by omega)
      rcases h.step (q0+i) with ⟨b1, b2, b3, b4, f⟩ | ⟨b1, b2, b3, f⟩ | ⟨b1, b2, b3, f⟩ | ⟨b1, b2, b3, f⟩
      · omega
      · omega
      · have e : y (q0+i) = r i := by
          have e1 := b3 _ hri
          rw [hi] at b2
          obtain ⟨j, hj, hj'⟩ := Finset.mem_image.mp b2
          rw [Finset.mem_Ico] at hj
          have := hmono i j hj.1 hj.2
          omega
        refine ⟨?_, fun _ => e, fun _ => by omega⟩
        rw [show q0 + (i+1) = q0 + i + 1 by omega, f, e, hi]
        ext w
        simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_Ico]
        constructor
        · rintro ⟨w1, j, ⟨j1, j2⟩, rfl⟩
          refine ⟨j, ⟨?_, j2⟩, rfl⟩
          by_contra hcon
          have : j = i := by omega
          exact w1 (by rw [this])
        · rintro ⟨j, ⟨j1, j2⟩, rfl⟩
          have := hr i j (by omega) j2
          exact ⟨by omega, j, ⟨by omega, j2⟩, rfl⟩
      · rw [b3] at hri; simp at hri
    · have hemp : u (q0+i) = ∅ := by rw [hi, Finset.Ico_eq_empty (by omega)]; simp
      refine ⟨?_, fun _ => by omega, fun _ => ?_⟩
      · rcases h.step (q0+i) with ⟨b1, b2, b3, b4, f⟩ | ⟨b1, b2, b3, f⟩ | ⟨b1, b2, b3, f⟩ | ⟨b1, b2, b3, f⟩
        · rw [hemp] at b2; simp at b2
        · have := hx (q0+i) (by omega); omega
        · rw [hemp] at b2; simp at b2
        · rw [show q0 + (i+1) = q0 + i + 1 by omega, f, Finset.Ico_eq_empty (by omega)]; simp
      · rcases h.step (q0+i) with ⟨b1, b2, b3, b4, f⟩ | ⟨b1, b2, b3, f⟩ | ⟨b1, b2, b3, f⟩ | ⟨b1, b2, b3, f⟩
        · rw [hemp] at b2; simp at b2
        · exact b2
        · rw [hemp] at b2; simp at b2
        · exact b2
  have all : ∀ i, u (q0+i) = (Finset.Ico i l).image r := by
    intro i
    induction i with
    | zero => rw [Nat.add_zero, hu, Finset.range_eq_Ico]
    | succ i ih => exact (step i ih).1
  exact ⟨all, fun i => (step i (all i)).2.1, fun i => (step i (all i)).2.2⟩

lemma strict (h : Mv n x y u) (g : Mv n y z v) (hx : ∀ q, q < n → x q < n) :
    ∀ q, q ≤ n → ∀ c, ((v q).filter (· ≤ c)).card ≤ ((u q).filter (· < c)).card := by
  intro q
  induction q with
  | zero => intro _ c; simp [g.u0]
  | succ q ih =>
    intro hq c
    have IH := ih (by omega)
    have hxq := hx q (by omega)
    have vfr := g.fresh (q := q) (m := q) le_rfl
    have ufr := h.fresh (q := q) (m := q) le_rfl
    rcases h.step q with ⟨a1, a2, a3, a4, e⟩ | ⟨a1, a2, a3, e⟩ | ⟨a1, a2, a3, e⟩ | ⟨a1, a2, a3, e⟩
    · -- bump d = y q
      have hd := h.lt q _ a2
      -- lower bound for new u
      have U1 : ((u q).filter (· < c)).card ≤ ((u (q+1)).filter (· < c)).card := by
        rw [e, Finset.filter_insert]
        by_cases hdc : y q < c
        · rw [if_pos (by omega), Finset.filter_erase, Finset.card_insert_of_notMem,
            Finset.card_erase_of_mem]
          · omega
          · rw [Finset.mem_filter]; exact ⟨a2, hdc⟩
          · intro hh
            exact ufr (Finset.mem_filter.mp (Finset.mem_of_mem_erase hh)).1
        · rw [Finset.filter_erase, Finset.erase_eq_of_notMem (a := y q)]
          · split
            · exact (Finset.card_le_card (Finset.subset_insert _ _))
            · exact le_rfl
          · rw [Finset.mem_filter]; omega
      have U2 : c = y q → ((u q).filter (· < c)).card + 1 ≤ ((u (q+1)).filter (· < c)).card := by
        intro hc
        rw [e, Finset.filter_insert, if_pos (by omega), Finset.filter_erase,
          Finset.card_insert_of_notMem]
        · rw [Finset.erase_eq_of_notMem (a := y q)]
          rw [Finset.mem_filter]; omega
        · intro hh
          exact ufr (Finset.mem_filter.mp (Finset.mem_of_mem_erase hh)).1
      have U3 : y q < c → ((u q).filter (· < y q)).card + 1 ≤ ((u q).filter (· < c)).card := by
        intro hc
        rw [← Finset.card_insert_of_notMem (a := y q) (s := (u q).filter (· < y q))]
        · apply Finset.card_le_card
          intro w hw
          rw [Finset.mem_insert, Finset.mem_filter] at hw
          rw [Finset.mem_filter]
          rcases hw with rfl | hw
          · exact ⟨a2, hc⟩
          · exact ⟨hw.1, by omega⟩
        · rw [Finset.mem_filter]; omega
      have key : ((v (q+1)).filter (· ≤ c)).card ≤ ((v q).filter (· ≤ c)).card ∨
          (c = y q ∧ ((v (q+1)).filter (· ≤ c)).card ≤ ((v q).filter (· ≤ c)).card + 1) ∨
          (y q < c ∧ ((v (q+1)).filter (· ≤ c)).card ≤ ((v q).filter (· ≤ y q)).card + 1) := by
        rcases g.step q with ⟨b1, b2, b3, b4, f⟩ | ⟨b1, b2, b3, f⟩ | ⟨b1, b2, b3, f⟩ | ⟨b1, b2, b3, f⟩
        · rw [f, Finset.filter_insert]
          by_cases hdc : y q ≤ c
          · rw [if_pos hdc, Finset.filter_erase]
            by_cases hzc : z q ≤ c
            · left
              rw [Finset.card_insert_of_notMem, Finset.card_erase_of_mem]
              · have : 0 < ((v q).filter (· ≤ c)).card :=
                  Finset.card_pos.mpr ⟨z q, by rw [Finset.mem_filter]; exact ⟨b2, hzc⟩⟩
                omega
              · rw [Finset.mem_filter]; exact ⟨b2, hzc⟩
              · intro hh
                exact vfr (Finset.mem_filter.mp (Finset.mem_of_mem_erase hh)).1
            · right
              have e1 : (v q).filter (· ≤ c) = (v q).filter (· ≤ y q) := by
                ext w; simp only [Finset.mem_filter]
                constructor
                · rintro ⟨hw, hwc⟩
                  refine ⟨hw, ?_⟩
                  by_contra hcon
                  have := b4 w hw (by omega)
                  omega
                · rintro ⟨hw, hwc⟩; exact ⟨hw, by omega⟩
              rw [Finset.erase_eq_of_notMem (by rw [Finset.mem_filter]; omega)]
              have := Finset.card_insert_le (y q) ((v q).filter (· ≤ c))
              rcases Nat.lt_or_ge (y q) c with h5 | h5
              · right; exact ⟨h5, by rw [← e1]; exact this⟩
              · left; exact ⟨by omega, this⟩
          · left
            rw [if_neg hdc, Finset.filter_erase]
            exact Finset.card_erase_le
        · rw [f, Finset.filter_insert]
          by_cases hdc : y q ≤ c
          · rw [if_pos hdc]
            right
            have e1 : (v q).filter (· ≤ c) = (v q).filter (· ≤ y q) := by
              ext w; simp only [Finset.mem_filter]
              constructor
              · rintro ⟨hw, hwc⟩; exact ⟨hw, (b3 w hw).le⟩
              · rintro ⟨hw, hwc⟩; exact ⟨hw, by omega⟩
            have := Finset.card_insert_le (y q) ((v q).filter (· ≤ c))
            rcases Nat.lt_or_ge (y q) c with h5 | h5
            · right; exact ⟨h5, by rw [← e1]; exact this⟩
            · left; exact ⟨by omega, this⟩
          · left; rw [if_neg hdc]
        · omega
        · omega
      have i1 := IH c
      have i2 := IH (y q)
      rcases key with k | ⟨k1, k⟩ | ⟨k1, k⟩
      · omega
      · have := U2 k1; omega
      · have := U3 k1; omega
    · have U1 : ((u q).filter (· < c)).card ≤ ((u (q+1)).filter (· < c)).card := by
        rw [e, Finset.filter_insert]
        split
        · exact (Finset.card_le_card (Finset.subset_insert _ _))
        · exact le_rfl
      have V1 : ((v (q+1)).filter (· ≤ c)).card ≤ ((v q).filter (· ≤ c)).card := by
        rcases g.step q with ⟨b1, b2, b3, b4, f⟩ | ⟨b1, b2, b3, f⟩ | ⟨b1, b2, b3, f⟩ | ⟨b1, b2, b3, f⟩
        · omega
        · omega
        · rw [f, Finset.filter_erase]; exact Finset.card_erase_le
        · rw [f]; simp
      have := IH c
      omega
    · omega
    · omega

lemma two_moves (h : Mv n x y u) (g : Mv n y z v) (hx : ∀ q, x q < n ↔ q < n) :
    ∃ l, (∀ q, (v q).card ≤ l) ∧ (∀ K, K ≤ l → ∀ q, n ≤ q → Good z K q) ∧
      (2 ≤ l → y n < y (n+1) ∧ y (n+1) < n) := by
  obtain ⟨r, hr, hur⟩ := enum (u n)
  set l := (u n).card with hl
  obtain ⟨E1, E2, E3⟩ := eject h hr hur (fun q hq => by have := hx q; omega)
  have ST := strict h g (fun q hq => (hx q).mpr hq)
  obtain ⟨s, hs, hvs⟩ := enum (v n)
  set m := (v n).card with hm
  have cardfull : ∀ q, q ≤ n → (v q).card ≤ (u q).card := by
    intro q hq
    have := ST q hq n
    rw [Finset.filter_eq_self.mpr (fun w hw => (g.lt q w hw).le),
      Finset.filter_eq_self.mpr (fun w hw => (h.lt q w hw))] at this
    exact this
  have umono : ∀ i, i ≤ n → (u (n - i)).card ≤ l := by
    intro i
    induction i with
    | zero => intro _; simp [hl]
    | succ i ih =>
      intro hi
      have hi' := ih (by omega)
      obtain ⟨q, hq⟩ : ∃ q, q = n - (i+1) := ⟨_, rfl⟩
      rw [show n - i = q + 1 by omega] at hi'
      rw [← hq]
      refine le_trans ?_ hi'
      have hxq := (hx q).mpr (by omega)
      have ufr := h.fresh (q := q) (m := q) le_rfl
      rcases h.step q with ⟨a1, a2, a3, a4, e⟩ | ⟨a1, a2, a3, e⟩ | ⟨a1, a2, a3, e⟩ | ⟨a1, a2, a3, e⟩
      · rw [e, Finset.card_insert_of_notMem, Finset.card_erase_of_mem a2]
        · have := Finset.card_pos.mpr ⟨_, a2⟩; omega
        · exact fun hh => ufr (Finset.mem_of_mem_erase hh)
      · rw [e]; exact Finset.card_le_card (Finset.subset_insert _ _)
      · omega
      · omega
  have hml : m ≤ l := cardfull n le_rfl
  have rlt : ∀ i, i < l → r i < n := by
    intro i hi
    apply h.lt n; rw [hur]; exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
  have slt : ∀ i, i < m → s i < n := by
    intro i hi
    apply g.lt n; rw [hvs]; exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
  have rs : ∀ i, i < m → r i < s i := by
    intro i hi
    by_contra hcon
    have hh := ST n le_rfl (s i)
    have c1 : i + 1 ≤ ((v n).filter (· ≤ s i)).card := by
      have hsub : (Finset.range (i+1)).image s ⊆ (v n).filter (· ≤ s i) := by
        intro w hw
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
        rw [Finset.mem_range] at hj
        rw [Finset.mem_filter]
        constructor
        · rw [hvs]; exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩
        · rcases Nat.lt_or_ge j i with h5 | h5
          · exact (hs j i h5 hi).le
          · have : j = i := by omega
            rw [this]
      have := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn, Finset.card_range] at this
      · exact this
      · intro j1 h1 j2 h2 e
        simp only [Finset.coe_range, Set.mem_Iio] at h1 h2
        rcases Nat.lt_trichotomy j1 j2 with h5 | h5 | h5
        · have := hs j1 j2 h5 (by omega); omega
        · exact h5
        · have := hs j2 j1 h5 (by omega); omega
    have c2 : ((u n).filter (· < s i)).card ≤ i := by
      have hsub : (u n).filter (· < s i) ⊆ (Finset.range i).image r := by
        intro w hw
        rw [Finset.mem_filter] at hw
        obtain ⟨w1, w2⟩ := hw
        rw [hur] at w1
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp w1
        rw [Finset.mem_range] at hj
        refine Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr ?_, rfl⟩
        by_contra hcon2
        rcases Nat.lt_or_ge i j with h5 | h5
        · have := hr i j h5 hj; omega
        · have : j = i := by omega
          subst this; omega
      have := (Finset.card_le_card hsub).trans Finset.card_image_le
      rwa [Finset.card_range] at this
    omega
  -- carrier between n and n + l at time 1
  have V : ∀ i, i ≤ l → (∀ w, w ∈ v (n+i) ↔ (∃ j, j < i ∧ r j = w) ∨ (∃ j, i ≤ j ∧ j < m ∧ s j = w)) ∧
      (∀ i', i' < i → (i' < m → z (n+i') = s i') ∧ (m ≤ i' → n ≤ z (n+i'))) := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨?_, fun i' hi' => by omega⟩
      intro w
      rw [Nat.add_zero, hvs, Finset.mem_image]
      constructor
      · rintro ⟨j, hj, e⟩; exact Or.inr ⟨j, by omega, Finset.mem_range.mp hj, e⟩
      · rintro (⟨j, hj, e⟩ | ⟨j, _, hj, e⟩)
        · omega
        · exact ⟨j, Finset.mem_range.mpr hj, e⟩
    | succ i ih =>
      intro hi
      obtain ⟨V1, V2⟩ := ih (by omega)
      have hyi := E2 i (by omega)
      have hri := rlt i (by omega)
      have hMS := g.mem_succ (n+i)
      have hout : (i < m → z (n+i) = s i) ∧ (m ≤ i → n ≤ z (n+i)) := by
        constructor
        · intro him
          have hsi : s i ∈ v (n+i) := by rw [V1]; exact Or.inr ⟨i, le_rfl, him, rfl⟩
          have hrs := rs i him
          rcases g.step (n+i) with ⟨b1, b2, b3, b4, f⟩ | ⟨b1, b2, b3, f⟩ | ⟨b1, b2, b3, f⟩ | ⟨b1, b2, b3, f⟩
          · have k1 := b4 _ hsi (by omega)
            rcases (V1 _).mp b2 with ⟨j, j1, e⟩ | ⟨j, j1, j2, e⟩
            · have := hr j i j1 (by omega); omega
            · rcases Nat.lt_or_ge i j with h5 | h5
              · have := hs i j h5 j2; omega
              · have : j = i := by omega
                rw [← e, this]
          · have := b3 _ hsi; omega
          · omega
          · omega
        · intro him
          rcases g.step (n+i) with ⟨b1, b2, b3, b4, f⟩ | ⟨b1, b2, b3, f⟩ | ⟨b1, b2, b3, f⟩ | ⟨b1, b2, b3, f⟩
          · rcases (V1 _).mp b2 with ⟨j, j1, e⟩ | ⟨j, j1, j2, e⟩
            · have := hr j i j1 (by omega); omega
            · omega
          · exact b2
          · omega
          · omega
      refine ⟨?_, ?_⟩
      · intro w
        rw [show n + (i+1) = n + i + 1 by omega, hMS, V1, hyi]
        constructor
        · rintro (⟨e, _⟩ | ⟨⟨j, j1, e⟩ | ⟨j, j1, j2, e⟩, h6⟩)
          · exact Or.inl ⟨i, by omega, e.symm⟩
          · exact Or.inl ⟨j, by omega, e⟩
          · refine Or.inr ⟨j, ?_, j2, e⟩
            by_contra hcon
            have hji : j = i := by omega
            subst hji
            exact h6 (by rw [hout.1 j2, e])
        · rintro (⟨j, j1, e⟩ | ⟨j, j1, j2, e⟩)
          · rcases Nat.lt_or_ge j i with h5 | h5
            · refine Or.inr ⟨Or.inl ⟨j, h5, e⟩, ?_⟩
              have := hr j i h5 (by omega)
              rcases Nat.lt_or_ge i m with h6 | h6
              · have k1 := hout.1 h6; have := rs i h6; omega
              · have := hout.2 h6; omega
            · have : j = i := by omega
              subst this
              exact Or.inl ⟨e.symm, hri⟩
          · refine Or.inr ⟨Or.inr ⟨j, by omega, j2, e⟩, ?_⟩
            have := hs i j (by omega) j2
            have k1 := hout.1 (by omega)
            omega
      · intro i' hi'
        rcases Nat.lt_or_ge i' i with h5 | h5
        · exact V2 i' h5
        · have : i' = i := by omega
          subst this; exact hout
  have hvl : v (n+l) = (Finset.range l).image r := by
    ext w
    rw [(V l le_rfl).1 w, Finset.mem_image]
    constructor
    · rintro (⟨j, j1, e⟩ | ⟨j, j1, j2, e⟩)
      · exact ⟨j, Finset.mem_range.mpr j1, e⟩
      · omega
    · rintro ⟨j, j1, e⟩; exact Or.inl ⟨j, Finset.mem_range.mp j1, e⟩
  obtain ⟨G1, G2, G3⟩ := eject g hr hvl (fun q hq => by
    obtain ⟨i, rfl⟩ : ∃ i, q = n + i := ⟨q - n, by omega⟩
    exact E3 i (by omega))
  refine ⟨l, ?_, ?_, ?_⟩
  · intro q
    rcases Nat.lt_or_ge n q with h1 | h1
    · obtain ⟨i, rfl⟩ : ∃ i, q = n + i := ⟨q - n, by omega⟩
      rcases Nat.lt_or_ge l i with h2 | h2
      · obtain ⟨j, rfl⟩ : ∃ j, i = l + j := ⟨i - l, by omega⟩
        rw [show n + (l+j) = n + l + j by omega, G1]
        refine Finset.card_image_le.trans ?_
        rw [Nat.card_Ico]; omega
      · have hsub : v (n+i) ⊆ (Finset.range i).image r ∪ (Finset.Ico i m).image s := by
          intro w hw
          rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
          rcases ((V i h2).1 w).mp hw with ⟨j, j1, e⟩ | ⟨j, j1, j2, e⟩
          · exact Or.inl ⟨j, Finset.mem_range.mpr j1, e⟩
          · exact Or.inr ⟨j, Finset.mem_Ico.mpr ⟨j1, j2⟩, e⟩
        have k1 := Finset.card_le_card hsub
        have k2 := Finset.card_union_le ((Finset.range i).image r) ((Finset.Ico i m).image s)
        have k3 := Finset.card_image_le (s := Finset.range i) (f := r)
        have k4 := Finset.card_image_le (s := Finset.Ico i m) (f := s)
        rw [Finset.card_range] at k3
        rw [Nat.card_Ico] at k4
        omega
    · have := umono (n - q) (by omega)
      rw [show n - (n - q) = q by omega] at this
      exact (cardfull q h1).trans this
  · intro K hK q hq b c hb hbc hc
    have Z : ∀ i, (i < m ∧ z (n+i) = s i ∧ s i < n ∧ r i < s i) ∨
        (m ≤ i ∧ i < l ∧ z (n+i) = n + (n+i)) ∨
        (∃ j, i = l + j ∧ j < l ∧ z (n+i) = r j ∧ r j < n) ∨ (2*l ≤ i ∧ z (n+i) = n + (n+i)) := by
      intro i
      rcases Nat.lt_or_ge i l with h1 | h1
      · have hV := ((V l le_rfl).2 i h1)
        rcases Nat.lt_or_ge i m with h2 | h2
        · exact Or.inl ⟨h2, hV.1 h2, slt i h2, rs i h2⟩
        · exact Or.inr (Or.inl ⟨h2, h1, g.ye _ (hV.2 h2)⟩)
      · obtain ⟨j, rfl⟩ : ∃ j, i = l + j := ⟨i - l, by omega⟩
        rcases Nat.lt_or_ge j l with h2 | h2
        · refine Or.inr (Or.inr (Or.inl ⟨j, rfl, h2, ?_, rlt j h2⟩))
          rw [← G2 j h2]; congr 1; omega
        · refine Or.inr (Or.inr (Or.inr ⟨by omega, ?_⟩))
          apply g.ye
          have := G3 j h2
          rwa [show n + (l + j) = n + l + j by omega]
    obtain ⟨i, rfl⟩ : ∃ i, q = n + i := ⟨q - n, by omega⟩
    obtain ⟨i1, rfl⟩ : ∃ i1, b = n + i1 := ⟨b - n, by omega⟩
    obtain ⟨i2, rfl⟩ : ∃ i2, c = n + i2 := ⟨c - n, by omega⟩
    have hi1 : i < i1 := by omega
    have hi2 : i1 < i2 := by omega
    have hi3 : i2 ≤ i + l := by omega
    have A := Z i
    have B := Z i1
    have C := Z i2
    generalize z (n+i) = za at *
    generalize z (n+i1) = zb at *
    generalize z (n+i2) = zc at *
    have mr : ∀ i j, i < j → j < l → r i < r j := hr
    unfold Cyc
    rcases A with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3⟩ | ⟨ja, a1, a2, a3, a4⟩ | ⟨a1, a2⟩ <;>
    rcases B with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3⟩ | ⟨jb, b1, b2, b3, b4⟩ | ⟨b1, b2⟩ <;>
    rcases C with ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3⟩ | ⟨jc, c1, c2, c3, c4⟩ | ⟨c1, c2⟩ <;>
    (try omega)
    · have := hs i i1 hi1 b1; have := hs i1 i2 hi2 c1; omega
    · have := hs i i1 hi1 b1; omega
    · have := hs i i1 hi1 b1
      have k : r jc ≤ r i := by
        rcases Nat.lt_or_ge jc i with h5 | h5
        · exact (hr jc i h5 (by omega)).le
        · have : jc = i := by omega
          rw [this]
      omega
    all_goals first
      | (have k : r jc ≤ r i := by
          rcases Nat.lt_or_ge jc i with h5 | h5
          · exact (hr jc i h5 (by omega)).le
          · have : jc = i := by omega
            rw [this]
         omega)
      | (have k : r jc ≤ r i := by
          rcases Nat.lt_or_ge jc i with h5 | h5
          · exact (hr jc i h5 (by omega)).le
          · have : jc = i := by omega
            rw [this]
         have := hr jb jc (by omega) c2
         omega)
      | (have := hr jb jc (by omega) c2; have := hr ja jb (by omega) b2; omega)
      | (have := hr jb jc (by omega) c2; omega)
      | (have := hr ja jb (by omega) b2; omega)
  · intro h2
    have e0 := E2 0 (by omega)
    have e1 := E2 1 (by omega)
    rw [Nat.add_zero] at e0
    rw [e0, e1]
    exact ⟨hr 0 1 (by omega) (by omega), rlt 1 (by omega)⟩

/-! ### The abstract main theorem -/

lemma sep_step (h : Mv n x y u) (g : Mv n y z v) (hs : Sep x u) : Sep y v := by
  intro K a hK ha hmin q hq
  obtain ⟨r, hr, hr'⟩ := load_back h g ha
  classical
  have ex : ∃ r, K ≤ (u r).card := ⟨r, hr'⟩
  have f1 := Nat.find_spec ex
  have f2 := Nat.find_min' ex hr'
  have hc := h.card_le (Nat.find ex)
  have hg := hs K (Nat.find ex) hK f1 (fun q hq => by
    have := Nat.find_min ex hq; omega)
  exact fat_step h (z0 := Nat.find ex - K) (by omega) (fun s hs => hg s (by omega)) (by omega)

theorem sep_main (hn : 5 ≤ n) (X : ℕ → ℕ → ℕ) (U : ℕ → ℕ → Finset ℕ)
    (H : ∀ t, Mv n (X t) (X (t+1)) (U t)) (hx : ∀ q, X 0 q < n ↔ q < n) :
    Sep (X (n-3)) (U (n-3)) := by
  obtain ⟨l, L1, L2, L3⟩ := two_moves (H 0) (H 1) hx
  simp only [Nat.zero_add, Nat.reduceAdd] at L1 L2 L3
  have low : ∀ t K q, K ≤ (U t q).card → K * (t+1) ≤ q := by
    intro t
    induction t with
    | zero => intro K q hK; have := (H 0).card_le q; omega
    | succ t ih =>
      intro K q hK
      obtain ⟨r, hr, hr'⟩ := load_back (H t) (H (t+1)) hK
      have := ih K r hr'
      rw [Nat.mul_add K (t+1) 1]; omega
  have top : ∀ t q, (U (t+1) q).card ≤ l := by
    intro t
    induction t with
    | zero => exact L1
    | succ t ih =>
      intro q
      obtain ⟨r, hr, hr'⟩ := load_back (H (t+1)) (H (t+1+1)) (le_refl (U (t+1+1) q).card)
      exact hr'.trans (ih r)
  have fat : ∀ K, 1 ≤ K → K ≤ l → ∀ t q, n + (K-1) * t ≤ q → Good (X (t+2)) K q := by
    intro K hK1 hK t
    induction t with
    | zero => intro q hq; exact L2 K hK q (by omega)
    | succ t ih =>
      intro q hq
      refine fat_step (H (t+2)) (z0 := n + (K-1)*t) hK1 ih ?_
      rw [Nat.mul_add (K-1) t 1] at hq
      omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  have e3 : m + 5 - 3 = m + 2 := by omega
  rw [e3]
  intro K a hK ha hmin q hq
  have hKl : K ≤ l := ha.trans (top (m+1) a)
  have hlow := low (m+2) K a ha
  have hf := fat K (by omega) hKl m
  rcases Nat.lt_or_ge 2 K with hK3 | hK3
  · apply hf
    obtain ⟨k, rfl⟩ : ∃ k, K = k + 3 := ⟨K - 3, by omega⟩
    have : (k + 3 - 1) * m = k * m + 2 * m := by
      rw [show k + 3 - 1 = k + 2 by omega]; ring
    have : (k + 3) * (m + 2 + 1) = k * m + 3 * k + 3 * m + 9 := by ring
    omega
  · have hK2 : K = 2 := by omega
    subst hK2
    have hf' : ∀ q, 2 * m + 5 ≤ q → Good (X (m+2)) 2 q := fun q hq => hf q (by omega)
    obtain ⟨r, hr, hr'⟩ := load_back (H (m+1)) (H (m+2)) ha
    classical
    have ex : ∃ r, 2 ≤ (U (m+1) r).card := ⟨r, hr'⟩
    obtain ⟨a', ha'⟩ : ∃ a', a' = Nat.find ex := ⟨_, rfl⟩
    have f1 : 2 ≤ (U (m+1) a').card := ha' ▸ Nat.find_spec ex
    have f2 : a' ≤ r := ha' ▸ Nat.find_min' ex hr'
    have f3 : ∀ q, q < a' → (U (m+1) q).card < 2 := fun q hq => by
      have := Nat.find_min ex (ha' ▸ hq); omega
    have hlow' := low (m+1) 2 a' f1
    by_cases hb : 2 * m + 5 ≤ q
    · exact hf' q hb
    have hqa : q = a' := by omega
    have haa : a = a' + 2 := by omega
    have haq : a' = 2 * m + 4 := by omega
    subst haa
    intro b c hb1 hb2 hb3
    have : b = q + 1 := by omega
    have : c = q + 2 := by omega
    subst_vars
    refine sharp (H (m+1)) (H (m+2)) f1 f3 ha hmin ?_
    rcases Nat.eq_zero_or_pos m with hm0 | hm0
    · right
      subst hm0
      have := L3 hKl
      rw [show Nat.find ex = 4 by omega]
      exact this
    · left
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have := fat 2 (by omega) hKl m' (Nat.find ex) (by omega)
      exact this _ _ (by omega) (by omega) (by omega)

theorem abstract_main (hn : 5 ≤ n) (X : ℕ → ℕ → ℕ) (U : ℕ → ℕ → Finset ℕ)
    (H : ∀ t, Mv n (X t) (X (t+1)) (U t)) (hx : ∀ q, X 0 q < n ↔ q < n) (s a b : ℕ) :
    LinkW n (X (n-3+s)) a b ↔ LinkW n (X (n-3)) a b := by
  have hsep : ∀ s, Sep (X (n-3+s)) (U (n-3+s)) := by
    intro s
    induction s with
    | zero => exact sep_main hn X U H hx
    | succ s ih => exact sep_step (H (n-3+s)) (H (n-3+s+1)) ih
  induction s with
  | zero => rfl
  | succ s ih =>
    exact (link_step (H (n-3+s)) (hsep s) a b).symm.trans ih

/-! ### From ball positions to words -/

section concrete
open OMA.S_arxiv_2209_09277

noncomputable def st {n : ℕ} (p : Fin n → ℤ) (k : ℕ) : Fin n → ℤ :=
  ((List.finRange n).take k).foldl jump p

lemma st_succ {n : ℕ} (p : Fin n → ℤ) (k : Fin n) :
    st p (k+1) = jump (st p k) k := by
  unfold st
  rw [List.take_add_one, List.foldl_append]
  have : (List.finRange n)[(k:ℕ)]? = some k := by
    rw [List.getElem?_eq_getElem (by simp)]
    simp
  rw [this]; rfl

lemma st_ne {n : ℕ} (p : Fin n → ℤ) (k j : Fin n) (h : j ≠ k) : st p (k+1) j = st p k j := by
  rw [st_succ, jump, Function.update_of_ne h]

lemma st_before {n : ℕ} (p : Fin n → ℤ) (j : Fin n) : ∀ k : ℕ, k ≤ j → st p k j = p j := by
  intro k
  induction k with
  | zero => intro _; simp [st]
  | succ k ih =>
    intro hk
    rw [← ih (by omega)]
    exact st_ne p ⟨k, by omega⟩ j (by intro h; have := congrArg Fin.val h; simp at this; omega)

lemma st_after {n : ℕ} (p : Fin n → ℤ) (j : Fin n) : ∀ k : ℕ, (j:ℕ) < k → k ≤ n → st p k j = st p (j+1) j := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => intro _; rfl
  | succ k hk ih =>
    intro hkn
    rw [← ih (by omega)]
    exact st_ne p ⟨k, by omega⟩ j (by intro h; have := congrArg Fin.val h; simp at this; omega)

lemma st_n {n : ℕ} (p : Fin n → ℤ) : st p n = move p := by
  unfold st move
  rw [List.take_of_length_le (by simp)]

lemma move_spec {n : ℕ} (p : Fin n → ℤ) (b : Fin n) :
    p b < move p b ∧ (∀ j, j < b → move p j ≠ move p b) ∧ (∀ j, b < j → p j ≠ move p b) ∧
    (∀ z, p b < z → z < move p b → (∃ j, j < b ∧ move p j = z) ∨ (∃ j, b < j ∧ p j = z)) := by
  have hstb : ∀ j, j < b → st p b j = move p j := by
    intro j hj
    have hj' : (j:ℕ) < b := hj
    rw [st_after p j b hj' (by omega), ← st_n, st_after p j n (by omega) le_rfl]
  have hsta : ∀ j, b ≤ j → st p b j = p j := fun j hj => st_before p j b hj
  have hm : move p b = sInf {z : ℤ | p b < z ∧ ∀ j, st p b j ≠ z} := by
    rw [← st_n, st_after p b n b.2 le_rfl, st_succ, jump, Function.update_self, hsta b le_rfl]
  have hbdd : BddBelow {z : ℤ | p b < z ∧ ∀ j, st p b j ≠ z} := ⟨p b, fun z hz => hz.1.le⟩
  have hne : {z : ℤ | p b < z ∧ ∀ j, st p b j ≠ z}.Nonempty := by
    obtain ⟨M, hM⟩ := (Set.finite_range (st p b)).bddAbove
    refine ⟨max M (p b) + 1, ?_, ?_⟩
    · have := le_max_right M (p b); omega
    · intro j hj
      have h1 := hM ⟨j, rfl⟩
      have := le_max_left M (p b)
      omega
  have hmem := Int.csInf_mem hne hbdd
  rw [← hm] at hmem
  obtain ⟨m1, m2⟩ := hmem
  refine ⟨m1, ?_, ?_, ?_⟩
  · intro j hj; rw [← hstb j hj]; exact m2 j
  · intro j hj; rw [← hsta j hj.le]; exact m2 j
  · intro z hz1 hz2
    rw [hm] at hz2
    have := notMem_of_lt_csInf hz2 hbdd
    simp only [Set.mem_setOf_eq, not_and, not_forall, not_not] at this
    obtain ⟨j, hj⟩ := this hz1
    rcases lt_trichotomy j b with h | h | h
    · left; exact ⟨j, h, by rw [← hstb j h]; exact hj⟩
    · subst h; rw [hsta j le_rfl] at hj; omega
    · right; exact ⟨j, h, by rw [← hsta j h.le]; exact hj⟩

lemma move_inj {n : ℕ} (p : Fin n → ℤ) : Function.Injective (move p) := by
  intro a b hab
  rcases lt_trichotomy a b with h | h | h
  · exact absurd hab ((move_spec p b).2.1 a h)
  · exact h
  · exact absurd hab.symm ((move_spec p a).2.1 b h)

open Classical in
noncomputable def W {n : ℕ} (p : Fin n → ℤ) (q : ℕ) : ℕ :=
  if h : ∃ b, p b = (q:ℤ) then (h.choose : Fin n).val else n + q

lemma W_ball {n : ℕ} {p : Fin n → ℤ} (hp : Function.Injective p) {q : ℕ} {b : Fin n}
    (h : p b = q) : W p q = b := by
  have hex : ∃ b, p b = (q:ℤ) := ⟨b, h⟩
  unfold W
  rw [dif_pos hex]
  congr 1
  exact hp (hex.choose_spec.trans h.symm)

lemma W_empty {n : ℕ} {p : Fin n → ℤ} {q : ℕ} (h : ¬ ∃ b, p b = (q:ℤ)) : W p q = n + q := by
  unfold W; rw [dif_neg h]

lemma W_e {n : ℕ} {p : Fin n → ℤ} (hp : Function.Injective p) (q : ℕ) (h : n ≤ W p q) :
    W p q = n + q := by
  by_cases hex : ∃ b, p b = (q:ℤ)
  · obtain ⟨b, hb⟩ := hex
    rw [W_ball hp hb] at h
    have := b.2; omega
  · exact W_empty hex

lemma W_eq {n : ℕ} {p : Fin n → ℤ} (hp : Function.Injective p) {q : ℕ} {b : Fin n}
    (h : W p q = b) : p b = q := by
  by_cases hex : ∃ b, p b = (q:ℤ)
  · obtain ⟨c, hc⟩ := hex
    rw [W_ball hp hc] at h
    rw [← Fin.ext h]; exact hc
  · rw [W_empty hex] at h
    have := b.2; omega

lemma W_inj {n : ℕ} {p : Fin n → ℤ} (hp : Function.Injective p) : Function.Injective (W p) := by
  intro q q' h
  by_cases hex : ∃ b, p b = (q:ℤ)
  · obtain ⟨c, hc⟩ := hex
    rw [W_ball hp hc] at h
    have := W_eq hp h.symm
    omega
  · rw [W_empty hex] at h
    have := W_e hp q' (by omega)
    omega

noncomputable def Uc {n : ℕ} (p : Fin n → ℤ) (q : ℕ) : Finset ℕ :=
  (Finset.univ.filter (fun b : Fin n => p b < q ∧ (q:ℤ) ≤ move p b)).image Fin.val

lemma mem_Uc {n : ℕ} {p : Fin n → ℤ} {q w : ℕ} :
    w ∈ Uc p q ↔ ∃ b : Fin n, (p b < q ∧ (q:ℤ) ≤ move p b) ∧ b.val = w := by
  simp [Uc]

lemma mv_concrete {n : ℕ} {p : Fin n → ℤ} (hp : Function.Injective p) (h0 : ∀ b, 0 ≤ p b) :
    Mv n (W p) (W (move p)) (Uc p) where
  u0 := by
    ext w
    rw [mem_Uc]
    constructor
    · rintro ⟨b, ⟨h1, _⟩, _⟩
      have := h0 b
      simp at h1; omega
    · intro h; simp at h
  lt := by
    intro q z hz
    obtain ⟨b, _, rfl⟩ := mem_Uc.mp hz
    exact b.2
  mem := by
    intro q z hz
    obtain ⟨b, ⟨h1, _⟩, rfl⟩ := mem_Uc.mp hz
    have := h0 b
    refine ⟨(p b).toNat, by omega, W_ball hp (by omega)⟩
  xe := W_e hp
  ye := W_e (move_inj p)
  xinj := W_inj hp
  yinj := W_inj (move_inj p)
  step := by
    intro q
    have hM := move_inj p
    have F1 : ∀ c L : Fin n, p c = q → move p L = q → c < L := by
      intro c L hc hL
      obtain ⟨s1, s2, s3, s4⟩ := move_spec p L
      rcases lt_trichotomy c L with h | h | h
      · exact h
      · subst h; omega
      · exact absurd (hc.trans hL.symm) (s3 c h)
    have F2 : ∀ b : Fin n, p b < q → (q:ℤ) ≤ move p b → (∀ c, p c = q → c < b) →
        ∃ L, L ≤ b ∧ move p L = q := by
      intro b h1 h2 h3
      obtain ⟨s1, s2, s3, s4⟩ := move_spec p b
      rcases eq_or_lt_of_le h2 with h | h
      · exact ⟨b, le_rfl, h.symm⟩
      · rcases s4 q h1 h with ⟨j, j1, j2⟩ | ⟨j, j1, j2⟩
        · exact ⟨j, j1.le, j2⟩
        · exact absurd (h3 j j2) (not_lt.mpr j1.le)
    have F3 : ∀ b, p b < move p b := fun b => (move_spec p b).1
    have memS : ∀ w, w ∈ Uc p (q+1) ↔
        ∃ b : Fin n, ((p b = q ∨ p b < q) ∧ (q:ℤ) < move p b) ∧ b.val = w := by
      intro w
      rw [mem_Uc]
      constructor
      · rintro ⟨b, ⟨h1, h2⟩, h3⟩
        push_cast at h1 h2
        exact ⟨b, ⟨by omega, by omega⟩, h3⟩
      · rintro ⟨b, ⟨h1, h2⟩, h3⟩
        refine ⟨b, ⟨?_, ?_⟩, h3⟩
        · push_cast; omega
        · push_cast; omega
    by_cases hc : ∃ c, p c = (q:ℤ)
    · obtain ⟨c, hc⟩ := hc
      rw [W_ball hp hc]
      by_cases hL : ∃ L, move p L = (q:ℤ)
      · obtain ⟨L, hL⟩ := hL
        rw [W_ball hM hL]
        have hcL := F1 c L hc hL
        left
        refine ⟨c.2, mem_Uc.mpr ⟨L, ⟨by have := F3 L; omega, hL.ge⟩, rfl⟩, hcL, ?_, ?_⟩
        · intro w hw hcw
          obtain ⟨b, ⟨b1, b2⟩, rfl⟩ := mem_Uc.mp hw
          obtain ⟨L', h1, h2⟩ := F2 b b1 b2 (fun c' hc' => by
            rw [hp (hc'.trans hc.symm)]; exact hcw)
          rw [hM (hL.trans h2.symm)]; exact h1
        · ext w
          rw [memS, Finset.mem_insert, Finset.mem_erase, mem_Uc]
          constructor
          · rintro ⟨b, ⟨b1 | b1, b2⟩, rfl⟩
            · left; rw [hp (b1.trans hc.symm)]
            · right
              refine ⟨?_, b, ⟨b1, b2.le⟩, rfl⟩
              intro h
              have := Fin.ext h
              subst this; omega
          · rintro (rfl | ⟨h1, b, ⟨b1, b2⟩, rfl⟩)
            · exact ⟨c, ⟨Or.inl hc, by have := F3 c; omega⟩, rfl⟩
            · refine ⟨b, ⟨Or.inr b1, ?_⟩, rfl⟩
              rcases eq_or_lt_of_le b2 with h | h
              · exact absurd (congrArg Fin.val (hM (h.symm.trans hL.symm))) h1
              · exact h
      · rw [W_empty hL]
        right; left
        refine ⟨c.2, by omega, ?_, ?_⟩
        · intro w hw
          obtain ⟨b, ⟨b1, b2⟩, rfl⟩ := mem_Uc.mp hw
          by_contra hcon
          have hne : b ≠ c := by rintro rfl; omega
          have hlt : c < b := lt_of_le_of_ne (not_lt.mp hcon) hne.symm
          obtain ⟨L', h1, h2⟩ := F2 b b1 b2 (fun c' hc' => by
            rw [hp (hc'.trans hc.symm)]; exact hlt)
          exact hL ⟨L', h2⟩
        · ext w
          rw [memS, Finset.mem_insert, mem_Uc]
          constructor
          · rintro ⟨b, ⟨b1 | b1, b2⟩, rfl⟩
            · left; rw [hp (b1.trans hc.symm)]
            · right; exact ⟨b, ⟨b1, b2.le⟩, rfl⟩
          · rintro (rfl | ⟨b, ⟨b1, b2⟩, rfl⟩)
            · exact ⟨c, ⟨Or.inl hc, by have := F3 c; omega⟩, rfl⟩
            · refine ⟨b, ⟨Or.inr b1, ?_⟩, rfl⟩
              rcases eq_or_lt_of_le b2 with h | h
              · exact absurd ⟨b, h.symm⟩ hL
              · exact h
    · rw [W_empty hc]
      by_cases hL : ∃ L, move p L = (q:ℤ)
      · obtain ⟨L, hL⟩ := hL
        rw [W_ball hM hL]
        right; right; left
        refine ⟨by omega, mem_Uc.mpr ⟨L, ⟨by have := F3 L; omega, hL.ge⟩, rfl⟩, ?_, ?_⟩
        · intro w hw
          obtain ⟨b, ⟨b1, b2⟩, rfl⟩ := mem_Uc.mp hw
          obtain ⟨L', h1, h2⟩ := F2 b b1 b2 (fun c' hc' => absurd ⟨c', hc'⟩ hc)
          rw [hM (hL.trans h2.symm)]; exact h1
        · ext w
          rw [memS, Finset.mem_erase, mem_Uc]
          constructor
          · rintro ⟨b, ⟨b1 | b1, b2⟩, rfl⟩
            · exact absurd ⟨b, b1⟩ hc
            · refine ⟨?_, b, ⟨b1, b2.le⟩, rfl⟩
              intro h
              have := Fin.ext h
              subst this; omega
          · rintro ⟨h1, b, ⟨b1, b2⟩, rfl⟩
            refine ⟨b, ⟨Or.inr b1, ?_⟩, rfl⟩
            rcases eq_or_lt_of_le b2 with h | h
            · exact absurd (congrArg Fin.val (hM (h.symm.trans hL.symm))) h1
            · exact h
      · rw [W_empty hL]
        right; right; right
        have hU : Uc p q = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro w hw
          obtain ⟨b, ⟨b1, b2⟩, rfl⟩ := mem_Uc.mp hw
          obtain ⟨L', h1, h2⟩ := F2 b b1 b2 (fun c' hc' => absurd ⟨c', hc'⟩ hc)
          exact hL ⟨L', h2⟩
        refine ⟨by omega, by omega, hU, ?_⟩
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw
        obtain ⟨b, ⟨b1 | b1, b2⟩, rfl⟩ := (memS w).mp hw
        · exact hc ⟨b, b1⟩
        · have : b.val ∈ Uc p q := mem_Uc.mpr ⟨b, ⟨b1, b2.le⟩, rfl⟩
          rw [hU] at this; simp at this

lemma link_word {n : ℕ} {p : Fin n → ℤ} (hp : Function.Injective p) (h0 : ∀ b, 0 ≤ p b)
    (a b : Fin n) : Link p a b ↔ LinkW n (W p) a b := by
  constructor
  · rintro ⟨h1, h2⟩
    have := h0 a
    refine ⟨(p a).toNat, W_ball hp (by omega), W_ball hp (by push_cast; omega), h1, b.2⟩
  · rintro ⟨i, h1, h2, h3, _⟩
    have e1 := W_eq hp h1
    have e2 := W_eq hp h2
    refine ⟨h3, ?_⟩
    rw [e1, e2]; push_cast; rfl

theorem final (n : ℕ) (hn : 5 ≤ n) (w : Equiv.Perm (Fin n)) :
    SteadyState (move^[n - 3] (initial w)) := by
  have hP : ∀ t, Function.Injective (move^[t] (initial w)) ∧ ∀ b, 0 ≤ move^[t] (initial w) b := by
    intro t
    induction t with
    | zero =>
      refine ⟨?_, fun b => ?_⟩
      · intro a b hab
        simp only [Function.iterate_zero, id_eq, initial] at hab
        apply w.symm.injective
        apply Fin.ext
        exact_mod_cast hab
      · simp [initial]
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨move_inj _, fun b => (ih.2 b).trans (move_spec _ b).1.le⟩
  intro s a b
  rw [← Function.iterate_add_apply, Nat.add_comm s (n-3), link_word (hP _).1 (hP _).2,
    link_word (hP _).1 (hP _).2]
  refine abstract_main hn (fun t => W (move^[t] (initial w))) (fun t => Uc (move^[t] (initial w)))
    (fun t => ?_) ?_ s a b
  · have := mv_concrete (hP t).1 (hP t).2
    simp only [Function.iterate_succ_apply']
    exact this
  · intro q
    simp only [Function.iterate_zero, id_eq]
    constructor
    · intro hq
      by_contra hcon
      rw [W_empty] at hq
      · omega
      · rintro ⟨b, hb⟩
        simp only [initial] at hb
        have := (w.symm b).2
        omega
    · intro hq
      have h0 : Function.Injective (initial w) := (hP 0).1
      have h1 : initial w (w ⟨q, hq⟩) = (q:ℤ) := by simp [initial]
      rw [W_ball h0 h1]
      exact (w ⟨q, hq⟩).2

end concrete

end BBSproof

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_09277.main := by
  intro n hn w
  exact BBSproof.final n hn w
