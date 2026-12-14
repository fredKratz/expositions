import OMAStatements.S_oeis_a118767

open OMA.S_oeis_a118767

namespace A118767Proof

def p (j : ℕ) : ℕ := 10 ^ j

lemma p_pos (j : ℕ) : 0 < p j := by
  unfold p
  positivity

lemma p_succ (j : ℕ) : p (j + 1) = 10 * p j := by
  unfold p
  rw [pow_succ, Nat.mul_comm]

lemma p_dvd {i j : ℕ} (h : i ≤ j) : p i ∣ p j :=
  Nat.pow_dvd_pow 10 h

def word (n : ℕ) : List ℕ := (decimalDigits n).reverse

def low : ℕ → ℕ → List ℕ
  | 0, _ => []
  | j + 1, n => n % 10 :: low j (n / 10)

@[simp] lemma low_len (j n : ℕ) : (low j n).length = j := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih => simp [low, ih]

lemma word_pos {n : ℕ} (h : n ≠ 0) : word n = Nat.digits 10 n := by
  simp [word, decimalDigits, h]

lemma word_value (n : ℕ) : Nat.ofDigits 10 (word n) = n := by
  by_cases h : n = 0
  · subst n
    rfl
  · rw [word_pos h, Nat.ofDigits_digits]

lemma word_inj {x y : ℕ} (h : word x = word y) : x = y := by
  calc
    x = Nat.ofDigits 10 (word x) := (word_value x).symm
    _ = Nat.ofDigits 10 (word y) := congrArg (Nat.ofDigits 10) h
    _ = y := word_value y

lemma digits_pad (j : ℕ) {r q : ℕ} (hr : r < p j) (hq : 0 < q) :
    Nat.digits 10 (r + p j * q) = low j r ++ Nat.digits 10 q := by
  induction j generalizing r with
  | zero =>
    change r < 1 at hr
    have h : r = 0 := by omega
    subst r
    simp [p, low]
  | succ j ih =>
    have hr' : r / 10 < p j := by
      rw [p_succ] at hr
      omega
    have hq' : 0 < r / 10 + p j * q := by
      have := Nat.mul_pos (p_pos j) hq
      omega
    have h : r + p (j + 1) * q = r % 10 + 10 * (r / 10 + p j * q) := by
      rw [p_succ, Nat.mul_add, ← Nat.add_assoc, Nat.mod_add_div, Nat.mul_assoc]
    rw [h, Nat.digits_add 10 (by decide) _ _ (Nat.mod_lt _ (by decide))
      (Or.inr (Nat.ne_of_gt hq')), ih hr'] <;> rfl

lemma word_pad (j : ℕ) {r q : ℕ} (hr : r < p j) (hq : 0 < q) :
    word (r + p j * q) = low j r ++ Nat.digits 10 q := by
  have hn : r + p j * q ≠ 0 := by
    have := Nat.mul_pos (p_pos j) hq
    omega
  rw [word_pos hn, digits_pad j hr hq]

lemma low_inj {j r t : ℕ} (hr : r < p j) (ht : t < p j)
    (h : low j r = low j t) : r = t := by
  have h' : word (r + p j * 1) = word (t + p j * 1) := by
    rw [word_pad j hr (by decide), word_pad j ht (by decide), h]
  have := word_inj h'
  omega

lemma word_units (t d : ℕ) (hd : d < 10) :
    word (d + 10 * t) = d :: Nat.digits 10 t := by
  by_cases h : d = 0 ∧ t = 0
  · obtain ⟨rfl, rfl⟩ := h
    rfl
  · rw [word_pos (by omega), Nat.digits_add 10 (by decide) d t hd (by omega)]

lemma replace_edit {x y d e : ℕ} {l w : List ℕ}
    (hx : word x = l ++ (d :: w)) (hy : word y = l ++ (e :: w)) (hde : d ≠ e) :
    OneEdit (decimalDigits x) (decimalDigits y) := by
  refine ⟨w.reverse, l.reverse, d, Or.inr (Or.inr ⟨e, hde, ?_, ?_⟩)⟩
  · simpa [word, List.reverse_append, List.reverse_cons, List.append_assoc] using
      congrArg List.reverse hx
  · simpa [word, List.reverse_append, List.reverse_cons, List.append_assoc] using
      congrArg List.reverse hy

lemma block_edit {t d e : ℕ} (hd : d < 10) (he : e < 10) (hne : d ≠ e) :
    OneEdit (decimalDigits (10 * t + d)) (decimalDigits (10 * t + e)) := by
  apply replace_edit (l := []) (w := Nat.digits 10 t) (d := d) (e := e)
  · simpa [Nat.add_comm] using word_units t d hd
  · simpa [Nat.add_comm] using word_units t e he
  · exact hne

def substWord : List ℕ → List ℕ → Prop
  | a :: l, b :: r => (a ≠ b ∧ l = r) ∨ (a = b ∧ substWord l r)
  | _, _ => False

lemma subst_here (l w : List ℕ) {d e : ℕ} (h : d ≠ e) :
    substWord (l ++ (d :: w)) (l ++ (e :: w)) := by
  induction l with
  | nil => exact Or.inl ⟨h, rfl⟩
  | cons a l ih => exact Or.inr ⟨rfl, ih⟩

lemma subst_of_edit {x y : ℕ} (hlen : (word x).length = (word y).length)
    (h : OneEdit (decimalDigits x) (decimalDigits y)) : substWord (word x) (word y) := by
  have hlen' : (decimalDigits x).length = (decimalDigits y).length := by
    simpa [word] using hlen
  obtain ⟨stem, tail, d, h⟩ := h
  rcases h with h | h | ⟨e, hne, hx, hy⟩
  · simp [h.1, h.2] at hlen'
  · simp [h.1, h.2] at hlen'
  · simpa [word, hx, hy, List.reverse_append, List.reverse_cons, List.append_assoc] using
      subst_here tail.reverse stem.reverse hne

lemma append_parts {l r u v : List ℕ} (h : l.length = r.length)
    (he : l ++ u = r ++ v) : l = r ∧ u = v := by
  induction l generalizing r with
  | nil => cases r <;> simp_all
  | cons a l ih =>
    cases r with
    | nil => simp at h
    | cons b r =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl, he⟩ := he
      obtain ⟨rfl, rfl⟩ := ih h he
      exact ⟨rfl, rfl⟩

lemma subst_split {l r u v : List ℕ} (h : l.length = r.length)
    (he : substWord (l ++ u) (r ++ v)) : l = r ∨ u = v := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => exact Or.inl rfl
    | cons b r => simp at h
  | cons a l ih =>
    cases r with
    | nil => simp at h
    | cons b r =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      change (a ≠ b ∧ l ++ u = r ++ v) ∨
        (a = b ∧ substWord (l ++ u) (r ++ v)) at he
      rcases he with ⟨_, he⟩ | ⟨rfl, he⟩
      · exact Or.inr (append_parts h he).2
      · rcases ih h he with h' | h'
        · exact Or.inl (congrArg (List.cons a) h')
        · exact Or.inr h'

def Best (x m y : ℕ) : Prop :=
  OneEdit (decimalDigits x) (decimalDigits y) ∧
    ∀ z, m ≤ z → z < y → ¬ OneEdit (decimalDigits x) (decimalDigits z)

lemma best_replace {j r a d e : ℕ} (hr : r < p j) (hd : d < 10) (he : e < 10)
    (hne : d ≠ e) (hxd : 0 < d + 10 * a) (hye : 0 < e + 10 * a) :
    Best (r + p j * (d + 10 * a)) (p j * (e + 10 * a))
      (r + p j * (e + 10 * a)) := by
  have hx : word (r + p j * (d + 10 * a)) = low j r ++ (d :: Nat.digits 10 a) := by
    rw [word_pad j hr hxd, Nat.digits_add 10 (by decide) d a hd (by omega)]
  have hy : word (r + p j * (e + 10 * a)) = low j r ++ (e :: Nat.digits 10 a) := by
    rw [word_pad j hr hye, Nat.digits_add 10 (by decide) e a he (by omega)]
  refine ⟨replace_edit hx hy hne, ?_⟩
  intro z hz hzy hzedit
  let t := z - p j * (e + 10 * a)
  have ht : t < r := by dsimp [t]; omega
  have htz : z = t + p j * (e + 10 * a) := by dsimp [t]; omega
  have hzw : word z = low j t ++ (e :: Nat.digits 10 a) := by
    rw [htz, word_pad j (ht.trans hr) hye,
      Nat.digits_add 10 (by decide) e a he (by omega)]
  have hlen : (word (r + p j * (d + 10 * a))).length = (word z).length := by
    simp [hx, hzw]
  have hsub := subst_of_edit hlen hzedit
  rw [hx, hzw] at hsub
  rcases subst_split (by simp) hsub with h | h
  · have := low_inj hr (ht.trans hr) h
    omega
  · exact hne (List.cons.inj h).1

lemma best_insert {j r : ℕ} (hr : r < p j) :
    Best (r + p j * 9) (p (j + 1)) (p (j + 1) + (r + p j * 9)) := by
  let x := r + p j * 9
  change Best x (p (j + 1)) (p (j + 1) + x)
  have hxpos : 0 < x := by
    have := p_pos j
    dsimp [x]
    omega
  have hxlt : x < p (j + 1) := by
    dsimp [x]
    rw [p_succ]
    omega
  have hpow := p_pos (j + 1)
  have hd9 : Nat.digits 10 9 = [9] := Nat.digits_of_lt 10 9 (by decide) (by decide)
  have hd1 : Nat.digits 10 1 = [1] := Nat.digits_of_lt 10 1 (by decide) (by decide)
  have wx : word x = low j r ++ [9] := by
    simpa only [hd9] using word_pad j hr (show 0 < (9 : ℕ) by decide)
  have rx : decimalDigits x = 9 :: (low j r).reverse := by
    simpa [word, List.reverse_append] using congrArg List.reverse wx
  have hxlen : (Nat.digits 10 x).length = j + 1 := by
    rw [← word_pos (Nat.ne_of_gt hxpos), wx]
    simp
  have wy : word (p (j + 1) + x) = word x ++ [1] := by
    rw [word_pos (by omega), word_pos (Nat.ne_of_gt hxpos), Nat.add_comm (p (j + 1)) x]
    have h := Nat.digits_append_digits (b := 10) (m := 1) (n := x) (by decide)
    simpa only [hxlen, hd1, p, Nat.mul_one] using h.symm
  have ry : decimalDigits (p (j + 1) + x) = 1 :: decimalDigits x := by
    simpa [word, List.reverse_append] using congrArg List.reverse wy
  refine ⟨⟨[], decimalDigits x, 1, Or.inl ⟨rfl, ry⟩⟩, ?_⟩
  intro z hz hzy h
  let t := z - p (j + 1)
  have ht : t < p (j + 1) := by
    have htx : t < x := by
      dsimp [t]
      omega
    exact htx.trans hxlt
  have hz' : z = t + p (j + 1) * 1 := by dsimp [t]; omega
  have wz : word z = low (j + 1) t ++ [1] := by
    rw [hz']
    simpa only [hd1] using word_pad (j + 1) ht (show 0 < (1 : ℕ) by decide)
  have rz : decimalDigits z = 1 :: (low (j + 1) t).reverse := by
    simpa [word, List.reverse_append] using congrArg List.reverse wz
  have lx : (decimalDigits x).length = j + 1 := by simp [rx]
  have lz : (decimalDigits z).length = j + 2 := by simp [rz]
  obtain ⟨stem, tail, d, h⟩ := h
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨e, _, h₁, h₂⟩
  · cases stem with
    | nil =>
      simp only [List.nil_append] at h₁ h₂
      have hd : 1 = d := (List.cons.inj (rz.symm.trans h₂)).1
      have he : decimalDigits z = decimalDigits (p (j + 1) + x) := by
        rw [h₂, ← h₁, ← hd, ry]
      have he' : word z = word (p (j + 1) + x) := congrArg List.reverse he
      have := word_inj he'
      omega
    | cons c stem =>
      rw [rx, List.cons_append] at h₁
      rw [rz, List.cons_append] at h₂
      have h₁' := (List.cons.inj h₁).1
      have h₂' := (List.cons.inj h₂).1
      omega
  · simp only [h₁, List.length_append, List.length_cons] at lx
    simp only [h₂, List.length_append] at lz
    omega
  · simp only [h₁, List.length_append, List.length_cons] at lx
    simp only [h₂, List.length_append, List.length_cons] at lz
    omega

def ord (s : ℕ) : ℕ :=
  if s % 10000000 = 0 then 7 else
  if s % 1000000 = 0 then 6 else
  if s % 100000 = 0 then 5 else
  if s % 10000 = 0 then 4 else
  if s % 1000 = 0 then 3 else
  if s % 100 = 0 then 2 else
  if s % 10 = 0 then 1 else 0

def lastDigit (s : ℕ) : ℕ :=
  9 - ord s - (if (s / p (ord s)) % 2 = 0 then 1 else 0)

def landing (s j : ℕ) : ℕ :=
  10 * (s + p j - 1) + lastDigit s

lemma ord_le (s : ℕ) : ord s ≤ 7 := by
  unfold ord
  split_ifs <;> decide

lemma digit_lt (s : ℕ) : lastDigit s < 10 := by
  unfold lastDigit
  omega

set_option maxHeartbeats 2000000 in
lemma ord_info {s : ℕ} (hs : 0 < s) (hb : s < 100000000) :
    p (ord s) ∣ s ∧ ¬ p (ord s + 1) ∣ s := by
  unfold ord
  split_ifs <;> simp only [Nat.dvd_iff_mod_eq_zero] <;> norm_num [p] <;> omega

lemma ord_dvd {s j : ℕ} (hs : 0 < s) (hb : s < 100000000) :
    p j ∣ s ↔ j ≤ ord s := by
  have h := ord_info hs hb
  constructor
  · intro hd
    by_contra! hlt
    exact h.2 ((p_dvd (show ord s + 1 ≤ j by omega)).trans hd)
  · intro hj
    exact (p_dvd hj).trans h.1

lemma ord_repr {s : ℕ} (hs : 0 < s) (hb : s < 100000000) :
    s = p (ord s) * (s / p (ord s)) :=
  (Nat.mul_div_cancel' (ord_info hs hb).1).symm

lemma ord_quot {s : ℕ} (hs : 0 < s) (hb : s < 100000000) :
    (s / p (ord s)) % 10 ≠ 0 := by
  let k := ord s
  let q := s / p k
  change q % 10 ≠ 0
  intro he
  have hr : s = p k * q := ord_repr hs hb
  have hd : p (k + 1) ∣ s := by
    rw [hr, p_succ, Nat.mul_comm 10 (p k)]
    exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mod_eq_zero he)
  exact (ord_info hs hb).2 hd

lemma pos_of_mod_ne_zero {q : ℕ} (h : q % 10 ≠ 0) : 0 < q :=
  Nat.pos_of_ne_zero (fun e => h (congrArg (fun n : ℕ => n % 10) e))

lemma ord_of_repr {s j q : ℕ} (hs : 0 < s) (hb : s < 100000000)
    (hr : s = p j * q) (hq : q % 10 ≠ 0) : ord s = j := by
  have hj : j ≤ ord s := (ord_dvd hs hb).1 ⟨q, hr⟩
  apply Nat.le_antisymm ?_ hj
  by_contra! hlt
  have hd := (ord_dvd hs hb).2 (show j + 1 ≤ ord s by omega)
  rw [hr, p_succ, Nat.mul_comm 10 (p j)] at hd
  exact hq (Nat.mod_eq_zero_of_dvd ((Nat.mul_dvd_mul_iff_left (p_pos j)).1 hd))

lemma digit_of_repr {s j q : ℕ} (hs : 0 < s) (hb : s < 100000000)
    (hr : s = p j * q) (hq : q % 10 ≠ 0) :
    lastDigit s = 9 - j - (if q % 2 = 0 then 1 else 0) := by
  have hdiv : s / p j = q :=
    ((Nat.div_mod_unique (a := s) (d := q) (c := 0) (p_pos j)).2
      ⟨by simpa only [Nat.zero_add] using hr.symm, p_pos j⟩).1
  unfold lastDigit
  rw [ord_of_repr hs hb hr hq, hdiv]

lemma previous_repr {s j q : ℕ} (hr : s = p j * q) (hq : 0 < q) :
    s - p j = p j * (q - 1) := by
  have h : p j * (q - 1) + p j = s := by
    calc
      p j * (q - 1) + p j = p j * (q - 1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = s := by rw [show q - 1 + 1 = q by omega, ← hr]
  omega

lemma digit_lower {s j : ℕ} (hs : 0 < s) (hb : s < 100000000) (hj : j < ord s) :
    p j < s ∧ lastDigit (s - p j) = 9 - j := by
  have hd := (ord_dvd hs hb).2 (show j + 1 ≤ ord s by omega)
  have hle := Nat.le_of_dvd hs hd
  rw [p_succ] at hle
  have hp := p_pos j
  have hlt : p j < s := by omega
  obtain ⟨u, hu⟩ := hd
  have hu' : 0 < u := by
    by_contra! h
    have he : u = 0 := by omega
    simp [he] at hu
    omega
  have hr : s = p j * (10 * u) := by rw [hu, p_succ]; ring
  have h := digit_of_repr (show 0 < s - p j by omega) (show s - p j < 100000000 by omega)
    (previous_repr hr (by omega)) (show (10 * u - 1) % 10 ≠ 0 by omega)
  have hodd : (10 * u - 1) % 2 ≠ 0 := by omega
  exact ⟨hlt, by simpa [hodd] using h⟩

lemma digit_top {s : ℕ} (hs : 0 < s) (hb : s < 100000000) (hp : p (ord s) < s) :
    lastDigit (s - p (ord s)) ≤ 9 - ord s ∧
    (lastDigit (s - p (ord s)) = 9 - ord s ↔ (s / p (ord s)) % 2 = 0) := by
  let k := ord s
  let q := s / p k
  change lastDigit (s - p k) ≤ 9 - k ∧
    (lastDigit (s - p k) = 9 - k ↔ q % 2 = 0)
  have hk : k ≤ 7 := ord_le s
  have hr : s = p k * q := ord_repr hs hb
  have hqmod : q % 10 ≠ 0 := ord_quot hs hb
  have hq : 0 < q := pos_of_mod_ne_zero hqmod
  have he := previous_repr hr hq
  have hs' : 0 < s - p k := Nat.sub_pos_of_lt hp
  have hb' : s - p k < 100000000 := (Nat.sub_le s (p k)).trans_lt hb
  by_cases h : (q - 1) % 10 = 0
  · have hd : p (k + 1) ∣ s - p k := by
      rw [he, p_succ, Nat.mul_comm 10 (p k)]
      exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mod_eq_zero h)
    have hle := (ord_dvd hs' hb').1 hd
    have hodd : q % 2 ≠ 0 := by omega
    unfold lastDigit
    split_ifs <;> omega
  · rw [digit_of_repr hs' hb' he h]
    split_ifs <;> omega

lemma prior_lt {s i j : ℕ} (hs : 0 < s) (hb : s < 100000000)
    (hij : i < j) (hj : j ≤ ord s) (hp : p j < s) :
    lastDigit (s - p j) < lastDigit (s - p i) := by
  rw [(digit_lower hs hb (show i < ord s by omega)).2]
  by_cases h : j < ord s
  · rw [(digit_lower hs hb h).2]
    have := ord_le s
    omega
  · have he : j = ord s := by omega
    subst j
    have := (digit_top hs hb hp).1
    have := ord_le s
    omega

lemma not_last_prior {s j : ℕ} (hs : 0 < s) (hb : s < 100000000)
    (hj : j ≤ ord s) (hp : p j < s) :
    lastDigit (s - p j) ≠ lastDigit s := by
  have hk := ord_le s
  by_cases hlt : j < ord s
  · rw [(digit_lower hs hb hlt).2]
    unfold lastDigit
    split_ifs <;> omega
  · have he : j = ord s := by omega
    subst j
    have ht := digit_top hs hb hp
    intro he
    have hf : lastDigit s =
        9 - ord s - (if (s / p (ord s)) % 2 = 0 then 1 else 0) := rfl
    by_cases h : (s / p (ord s)) % 2 = 0
    · have h' := ht.2.mpr h
      simp [h] at hf
      omega
    · have h' : lastDigit (s - p (ord s)) ≠ 9 - ord s := fun hh => h (ht.2.mp hh)
      simp [h] at hf
      omega

lemma greater_prior {s d : ℕ} (hs : 0 < s) (hb : s < 100000000)
    (hd : d < 10) (hgt : lastDigit s < d) :
    ∃ j, j ≤ ord s ∧ p j < s ∧ lastDigit (s - p j) = d := by
  let j := 9 - d
  have hk := ord_le s
  have hf : lastDigit s =
      9 - ord s - (if (s / p (ord s)) % 2 = 0 then 1 else 0) := rfl
  by_cases h : j < ord s
  · obtain ⟨hp, he⟩ := digit_lower hs hb h
    refine ⟨j, Nat.le_of_lt h, hp, he.trans ?_⟩
    change 9 - (9 - d) = d
    omega
  · have hq : (s / p (ord s)) % 2 = 0 := by
      by_contra hn
      simp [hn] at hf
      dsimp [j] at h
      omega
    simp [hq] at hf
    have hd' : d = 9 - ord s := by dsimp [j] at h; omega
    have hqpos : 0 < s / p (ord s) := pos_of_mod_ne_zero (ord_quot hs hb)
    have hq' : 1 < s / p (ord s) := by omega
    have hp : p (ord s) < s := by
      calc
        p (ord s) = p (ord s) * 1 := (Nat.mul_one _).symm
        _ < p (ord s) * (s / p (ord s)) := Nat.mul_lt_mul_of_pos_left hq' (p_pos _)
        _ = s := (ord_repr hs hb).symm
    exact ⟨ord s, le_rfl, hp, ((digit_top hs hb hp).2.mpr hq).trans hd'.symm⟩

lemma landing_eq {s j t d : ℕ} (hd : d < 10) (h : 10 * t + d = landing s j) :
    s + p j = t + 1 ∧ lastDigit s = d := by
  have := digit_lt s
  have := p_pos j
  unfold landing at h
  omega

set_option maxHeartbeats 2000000 in
lemma landing_inj {s r i j : ℕ} (hs : 0 < s) (hr : 0 < r)
    (hsb : s ≤ 10000020) (hrb : r ≤ 10000020) (hi : i ≤ ord s) (hj : j ≤ ord r)
    (h : landing s i = landing r j) : s = r ∧ i = j := by
  have hpi := p_pos i
  have hpj := p_pos j
  have hsi := digit_lt s
  have hrj := digit_lt r
  have he : s + p i = r + p j ∧ lastDigit s = lastDigit r := by
    unfold landing at h
    omega
  let u := s + p i
  have hup : p i ≤ 10000000 := by
    have hh := Nat.le_of_dvd (p_pos 7) (p_dvd (hi.trans (ord_le s)))
    exact hh
  have hu : 0 < u := by dsimp [u]; omega
  have hub : u < 100000000 := by dsimp [u]; omega
  have hui : p i ∣ u :=
    Nat.dvd_add ((ord_dvd hs (by omega)).2 hi) (dvd_refl _)
  have huj : p j ∣ u := by
    change p j ∣ s + p i
    rw [he.1]
    exact Nat.dvd_add ((ord_dvd hr (by omega)).2 hj) (dvd_refl _)
  have hi' := (ord_dvd hu hub).1 hui
  have hj' := (ord_dvd hu hub).1 huj
  have esi : u - p i = s := by dsimp [u]; omega
  have erj : u - p j = r := by dsimp [u]; omega
  have hij : i = j := by
    rcases lt_trichotomy i j with hh | hh | hh
    · have hh' := prior_lt hu hub hh hj' (show p j < u by dsimp [u]; omega)
      rw [esi, erj] at hh'
      omega
    · exact hh
    · have hh' := prior_lt hu hub hh hi' (show p i < u by dsimp [u]; omega)
      rw [esi, erj] at hh'
      omega
  refine ⟨?_, hij⟩
  rw [hij] at he
  omega

set_option maxHeartbeats 2000000 in
lemma best_first {s : ℕ} (hs : 0 < s) (hb : s < 100000000) :
    Best (10 * (s - 1) + lastDigit s) (10 * s) (landing s (ord s)) := by
  let j := ord s
  let q := s / p j
  let r := 10 * (p j - 1) + lastDigit s
  have hp := p_pos j
  have hd := digit_lt s
  have hqmod : q % 10 ≠ 0 := ord_quot hs hb
  have hq : 0 < q := pos_of_mod_ne_zero hqmod
  have hrep : s = p j * q := ord_repr hs hb
  have hps : p j ≤ s := Nat.le_of_dvd hs ⟨q, hrep⟩
  have hr : r < p (j + 1) := by
    dsimp [r]
    rw [p_succ]
    omega
  have hm : 10 * s = p (j + 1) * q := by rw [hrep, p_succ]; ring
  have hx : 10 * (s - 1) + lastDigit s = r + p (j + 1) * (q - 1) := by
    have hh := previous_repr hrep hq
    have hsplit : p j - 1 + (s - p j) = s - 1 := by omega
    rw [p_succ, Nat.mul_assoc, ← hh]
    change 10 * (s - 1) + lastDigit s =
      (10 * (p j - 1) + lastDigit s) + 10 * (s - p j)
    rw [← hsplit, Nat.mul_add]
    ac_rfl
  have hy : landing s j = r + p (j + 1) * q := by
    unfold landing
    rw [← hm]
    dsimp [r]
    omega
  change Best (10 * (s - 1) + lastDigit s) (10 * s) (landing s j)
  by_cases hq1 : q = 1
  · have hlead : ∃ t, t < p j ∧ r = t + p j * 9 := by
      by_cases hj : j = 0
      · have hs1 : s = 1 := by simpa [hj, hq1, p] using hrep
        have h9 : lastDigit s = 9 := by rw [hs1] <;> decide
        exact ⟨0, by simp [hj, p], by simp [r, hj, p, h9]⟩
      · have hp' : 10 ≤ p j := by
          exact Nat.le_of_dvd hp (p_dvd (show 1 ≤ j by omega))
        refine ⟨p j - 10 + lastDigit s, by omega, ?_⟩
        dsimp [r]
        omega
    obtain ⟨t, ht, he⟩ := hlead
    have h := best_insert ht
    rw [← he] at h
    rw [hx, hm, hy, hq1]
    simpa [Nat.add_comm] using h
  · have he : q % 10 + 10 * (q / 10) = q := Nat.mod_add_div q 10
    have he' : q % 10 - 1 + 10 * (q / 10) = q - 1 := by omega
    have h := best_replace (a := q / 10) (d := q % 10 - 1) (e := q % 10) hr
      (by omega) (Nat.mod_lt _ (by decide)) (by omega) (by omega) (by omega)
    rw [he, he'] at h
    rw [hx, hm, hy]
    exact h

lemma best_down {s j : ℕ} (hs : 0 < s) (hb : s < 100000000) (hj : j < ord s) :
    Best (landing s (j + 1)) (10 * s) (landing s j) := by
  obtain ⟨a, ha⟩ := (ord_dvd hs hb).2 (show j + 1 ≤ ord s by omega)
  have ha' : 0 < a := by
    by_contra! h
    have h0 : a = 0 := by omega
    simp [h0] at ha
    omega
  let r := 10 * (p j - 1) + lastDigit s
  have hp := p_pos j
  have hd := digit_lt s
  have hr : r < p (j + 1) := by
    dsimp [r]
    rw [p_succ]
    omega
  have hm : 10 * s = p (j + 1) * (0 + 10 * a) := by rw [ha]; ring
  have hy : landing s j = r + p (j + 1) * (0 + 10 * a) := by
    rw [← hm]
    unfold landing
    dsimp [r]
    omega
  have hx : landing s (j + 1) = r + p (j + 1) * (9 + 10 * a) := by
    have hh : p (j + 1) * (9 + 10 * a) = 10 * s + 9 * p (j + 1) := by
      rw [ha]
      ring
    rw [hh]
    unfold landing
    rw [p_succ]
    dsimp [r]
    omega
  rw [hx, hm, hy]
  exact best_replace hr (by decide) (by decide) (by decide) (by omega) (by omega)

def Seen (a : ℕ → ℕ) (n x : ℕ) : Prop :=
  ∃ i ≤ n, a i = x

def Run (y : ℕ) (V : ℕ → Prop) : Prop :=
  ∃ n a, GreedyPrefix a n ∧ a n = y ∧ ∀ x, Seen a n x ↔ V x

lemma append_step {n y : ℕ} {a : ℕ → ℕ} (h : GreedyPrefix a n)
    (hnew : ¬ Seen a n y) (hedit : OneEdit (decimalDigits (a n)) (decimalDigits y))
    (hmin : ∀ z < y, OneEdit (decimalDigits (a n)) (decimalDigits z) → Seen a n z) :
    ∃ b, GreedyPrefix b (n + 1) ∧ b (n + 1) = y ∧
      ∀ z, Seen b (n + 1) z ↔ Seen a n z ∨ z = y := by
  let b : ℕ → ℕ := fun i => if i = n + 1 then y else a i
  have same (i : ℕ) (hi : i ≤ n) : b i = a i := if_neg (by omega)
  have hb : b (n + 1) = y := if_pos rfl
  refine ⟨b, ⟨?_, ?_⟩, hb, ?_⟩
  · rw [same 0 (Nat.zero_le n)]
    exact h.1
  · intro j hj
    by_cases hjn : j < n
    · have old := h.2 j hjn
      have ho : (∀ i ≤ j, a i ≠ a (j + 1)) ∧
          OneEdit (decimalDigits (a j)) (decimalDigits (a (j + 1))) := old.1
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro i hi
        rw [same i (by omega), same (j + 1) (by omega)]
        exact ho.1 i hi
      · rw [same j (by omega), same (j + 1) (by omega)]
        exact ho.2
      · intro z hz
        have hz' : (∀ i ≤ j, b i ≠ z) ∧
            OneEdit (decimalDigits (b j)) (decimalDigits z) := hz
        change b (j + 1) ≤ z
        rw [same (j + 1) (by omega)]
        apply old.2
        refine ⟨?_, ?_⟩
        · intro i hi
          rw [← same i (by omega)]
          exact hz'.1 i hi
        · simpa only [same j (by omega)] using hz'.2
    · have he : j = n := by omega
      subst j
      rw [hb]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro i hi he
        exact hnew ⟨i, hi, (same i hi).symm.trans he⟩
      · simpa only [same n le_rfl] using hedit
      · intro z hz
        have hz' : (∀ i ≤ n, b i ≠ z) ∧
            OneEdit (decimalDigits (b n)) (decimalDigits z) := hz
        change y ≤ z
        by_contra! hlt
        have hE : OneEdit (decimalDigits (a n)) (decimalDigits z) := by
          simpa only [same n le_rfl] using hz'.2
        obtain ⟨i, hi, he⟩ := hmin z hlt hE
        exact hz'.1 i hi ((same i hi).trans he)
  · intro z
    constructor
    · rintro ⟨i, hi, he⟩
      by_cases hi' : i ≤ n
      · exact Or.inl ⟨i, hi', (same i hi').symm.trans he⟩
      · have he' : i = n + 1 := by omega
        subst i
        exact Or.inr (he.symm.trans hb)
    · rintro (⟨i, hi, he⟩ | he)
      · exact ⟨i, by omega, (same i hi).trans he⟩
      · exact ⟨n + 1, le_rfl, hb.trans he.symm⟩

lemma run_congr {x : ℕ} {V W : ℕ → Prop} (h : Run x V) (he : ∀ z, W z ↔ V z) :
    Run x W := by
  obtain ⟨n, a, hn, hx, hv⟩ := h
  exact ⟨n, a, hn, hx, fun z => (hv z).trans (he z).symm⟩

lemma grow {x y : ℕ} {V W : ℕ → Prop} (h : Run x V) (hnew : ¬ V y)
    (hedit : OneEdit (decimalDigits x) (decimalDigits y))
    (hmin : ∀ z < y, OneEdit (decimalDigits x) (decimalDigits z) → V z)
    (hw : ∀ z, W z ↔ V z ∨ z = y) : Run y W := by
  obtain ⟨n, a, hn, hx, hv⟩ := h
  obtain ⟨b, hb, hy, hvb⟩ := append_step hn
    (fun h => hnew ((hv y).mp h)) (by simpa only [hx] using hedit)
    (fun z hz he => (hv z).mpr (hmin z hz (by simpa only [hx] using he)))
  exact ⟨n + 1, b, hb, hy, fun z => (hvb z).trans
    ((or_congr (hv z) Iff.rfl).trans (hw z).symm)⟩

lemma grow_best {x m y : ℕ} {V W : ℕ → Prop} (h : Run x V) (hnew : ¬ V y)
    (hbest : Best x m y) (hsmall : ∀ z < m, V z) (hw : ∀ z, W z ↔ V z ∨ z = y) :
    Run y W := by
  apply grow h hnew hbest.1 ?_ hw
  intro z hz he
  by_cases hlt : z < m
  · exact hsmall z hlt
  · exact False.elim (hbest.2 z (by omega) hz he)

def Covered (s x : ℕ) : Prop :=
  x < 10 * s ∨ ∃ r j, 0 < r ∧ r < s ∧ j ≤ ord r ∧ x = landing r j

def Reached (s j x : ℕ) : Prop :=
  Covered s x ∨ ∃ i, j ≤ i ∧ i ≤ ord s ∧ x = landing s i

def Filled (s d x : ℕ) : Prop :=
  Reached s 0 x ∨ (10 * s ≤ x ∧ x < 10 * s + d)

lemma landing_new {s j : ℕ} (hs : 0 < s) (hb : s ≤ 10000020) (hj : j ≤ ord s) :
    ¬ Covered s (landing s j) := by
  rintro (h | ⟨r, i, hr, hrs, hi, he⟩)
  · have := p_pos j
    unfold landing at h
    omega
  · have := (landing_inj hs hr hb (by omega) hj hi he).1
    omega

set_option maxHeartbeats 2000000 in
lemma run_chain {s j : ℕ} (hs : 0 < s) (hb : s ≤ 10000020)
    (h : Run (10 * (s - 1) + lastDigit s) (Covered s)) (hj : j ≤ ord s) :
    Run (landing s j) (Reached s j) := by
  refine Nat.decreasingInduction (motive := fun i _ => Run (landing s i) (Reached s i))
    ?_ ?_ hj
  · intro i hi hp
    refine grow_best hp ?_ (best_down hs (by omega) hi)
      (fun z hz => Or.inl (Or.inl hz)) ?_
    · rintro (hc | ⟨k, hk, hk', he⟩)
      · exact landing_new hs hb (by omega) hc
      · have := (landing_inj hs hs hb hb (by omega) hk' he).2
        omega
    · intro z
      constructor
      · rintro (hc | ⟨k, hk, hk', he⟩)
        · exact Or.inl (Or.inl hc)
        · by_cases hki : k = i
          · subst k
            exact Or.inr he
          · exact Or.inl (Or.inr ⟨k, by omega, hk', he⟩)
      · rintro ((hc | ⟨k, hk, hk', he⟩) | he)
        · exact Or.inl hc
        · exact Or.inr ⟨k, by omega, hk', he⟩
        · exact Or.inr ⟨i, le_rfl, by omega, he⟩
  · refine grow_best h (landing_new hs hb le_rfl) (best_first hs (by omega))
      (fun z hz => Or.inl hz) ?_
    intro z
    constructor
    · rintro (hc | ⟨i, hi, hi', he⟩)
      · exact Or.inl hc
      · have hh : i = ord s := by omega
        subst i
        exact Or.inr he
    · rintro (hc | he)
      · exact Or.inl hc
      · exact Or.inr ⟨ord s, le_rfl, le_rfl, he⟩

lemma reached_digit {s d : ℕ} (hs : 0 < s) (hb : s ≤ 10000020) (hd : d < 10) :
    Reached s 0 (10 * s + d) ↔
      ∃ j, j ≤ ord (s + 1) ∧ p j < s + 1 ∧ lastDigit (s + 1 - p j) = d := by
  constructor
  · have aux (r j : ℕ) (hr : 0 < r) (hrs : r ≤ s) (hj : j ≤ ord r)
        (he : 10 * s + d = landing r j) :
        ∃ i, i ≤ ord (s + 1) ∧ p i < s + 1 ∧ lastDigit (s + 1 - p i) = d := by
      obtain ⟨he', hD⟩ := landing_eq hd he
      have hdiv : p j ∣ s + 1 := by
        rw [← he']
        exact Nat.dvd_add ((ord_dvd hr (by omega)).2 hj) (dvd_refl _)
      refine ⟨j, (ord_dvd (by omega) (by omega)).1 hdiv, by omega, ?_⟩
      rw [show s + 1 - p j = r by omega, hD]
    rintro ((h | ⟨r, j, hr, hrs, hj, he⟩) | ⟨j, _, hj, he⟩)
    · omega
    · exact aux r j hr (by omega) hj he
    · exact aux s j hs le_rfl hj he
  · rintro ⟨j, hj, hp, he⟩
    let r := s + 1 - p j
    have hpos := p_pos j
    have hr : 0 < r := by dsimp [r]; omega
    have hrs : r ≤ s := by dsimp [r]; omega
    have hdvd : p j ∣ r :=
      Nat.dvd_sub ((ord_dvd (by omega) (by omega)).2 hj) (dvd_refl _)
    have hjr := (ord_dvd hr (by omega)).1 hdvd
    have he' : 10 * s + d = landing r j := by
      change lastDigit r = d at he
      unfold landing
      rw [he]
      have hh : r + p j = s + 1 := by dsimp [r]; omega
      omega
    by_cases hlt : r < s
    · exact Or.inl (Or.inr ⟨r, j, hr, hlt, hjr, he'⟩)
    · have eq : r = s := by omega
      rw [eq] at hjr he'
      exact Or.inr ⟨j, Nat.zero_le _, hjr, he'⟩

lemma filled_succ (s d z : ℕ) :
    Filled s (d + 1) z ↔ Filled s d z ∨ z = 10 * s + d := by
  constructor
  · rintro (h | ⟨h₁, h₂⟩)
    · exact Or.inl (Or.inl h)
    · by_cases h : z < 10 * s + d
      · exact Or.inl (Or.inr ⟨h₁, h⟩)
      · exact Or.inr (by omega)
  · rintro ((h | ⟨h₁, h₂⟩) | rfl)
    · exact Or.inl h
    · exact Or.inr ⟨h₁, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩

lemma grow_block {s d x : ℕ} (hd : d < 10) (hx : 10 * s ≤ x) (hx' : x < 10 * s + 10)
    (h : Run x (Filled s d)) (hnew : ¬ Filled s d (10 * s + d)) :
    Run (10 * s + d) (Filled s (d + 1)) := by
  have hne : x ≠ 10 * s + d := by
    intro he
    obtain ⟨n, a, _, ha, hv⟩ := h
    exact hnew ((hv _).1 ⟨n, le_rfl, ha.trans he⟩)
  have hedit : OneEdit (decimalDigits x) (decimalDigits (10 * s + d)) := by
    have he : x = 10 * s + (x - 10 * s) := by omega
    have hh := block_edit (t := s) (d := x - 10 * s) (e := d)
      (by omega) hd (by omega)
    rwa [← he] at hh
  refine grow h hnew hedit ?_ (filled_succ s d)
  intro z hz _
  by_cases hlt : z < 10 * s
  · exact Or.inl (Or.inl (Or.inl hlt))
  · exact Or.inr ⟨by omega, hz⟩

lemma run_fill {s : ℕ} (h : Run (landing s 0) (Reached s 0)) {d : ℕ} (hd : d ≤ 10) :
    ∃ x, 10 * s ≤ x ∧ x < 10 * s + 10 ∧ Run x (Filled s d) := by
  induction d with
  | zero =>
    have he : landing s 0 = 10 * s + lastDigit s := by simp [landing, p]
    have := digit_lt s
    refine ⟨landing s 0, by omega, by omega, run_congr h ?_⟩
    intro z
    unfold Filled
    constructor
    · rintro (h' | ⟨h₁, h₂⟩)
      · exact h'
      · omega
    · exact Or.inl
  | succ d ih =>
    obtain ⟨x, hx, hx', hp⟩ := ih (by omega)
    by_cases hh : Filled s d (10 * s + d)
    · refine ⟨x, hx, hx', run_congr hp ?_⟩
      intro z
      rw [filled_succ]
      constructor
      · rintro (h' | rfl)
        · exact h'
        · exact hh
      · exact Or.inl
    · exact ⟨10 * s + d, by omega, by omega, grow_block (by omega) hx hx' hp hh⟩

set_option maxHeartbeats 2000000 in
lemma advance {s : ℕ} (hs : 0 < s) (hb : s < 10000020)
    (h : Run (10 * (s - 1) + lastDigit s) (Covered s)) :
    Run (10 * (s + 1 - 1) + lastDigit (s + 1)) (Covered (s + 1)) := by
  let d := lastDigit (s + 1)
  have hd : d < 10 := digit_lt _
  have hc := run_chain hs (by omega) h (Nat.zero_le _)
  obtain ⟨x, hx, hx', hp⟩ := run_fill hc (d := d) (by omega)
  have hnew : ¬ Filled s d (10 * s + d) := by
    rintro (h' | h')
    · obtain ⟨j, hj, hj', he⟩ := (reached_digit hs (by omega) hd).1 h'
      exact not_last_prior (by omega) (by omega) hj hj' he
    · omega
  have hrun := grow_block hd hx hx' hp hnew
  have he : 10 * (s + 1 - 1) + lastDigit (s + 1) = 10 * s + d := by
    simp [d]
  rw [he]
  refine run_congr hrun ?_
  intro z
  constructor
  · rintro (hsmall | ⟨r, j, hr, hrs, hj, hz⟩)
    · by_cases hh : z < 10 * s
      · exact Or.inl (Or.inl (Or.inl hh))
      · let e := z - 10 * s
        have he' : z = 10 * s + e := by dsimp [e]; omega
        have he10 : e < 10 := by omega
        by_cases hle : e ≤ d
        · exact Or.inr ⟨by omega, by omega⟩
        · apply Or.inl
          rw [he']
          exact (reached_digit hs (by omega) he10).2
            (greater_prior (by omega) (by omega) he10 (show d < e by omega))
    · by_cases hlt : r < s
      · exact Or.inl (Or.inl (Or.inr ⟨r, j, hr, hlt, hj, hz⟩))
      · have hrs' : r = s := by omega
        subst r
        exact Or.inl (Or.inr ⟨j, Nat.zero_le _, hj, hz⟩)
  · rintro (((hsmall | ⟨r, j, hr, hrs, hj, hz⟩) | ⟨i, _, hi, hz⟩) | ⟨hlo, hhi⟩)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨r, j, hr, by omega, hj, hz⟩
    · exact Or.inr ⟨s, i, hs, by omega, hi, hz⟩
    · exact Or.inl (by omega)

lemma run_start : Run (10 * (1 - 1) + lastDigit 1) (Covered 1) := by
  refine ⟨9, id, ⟨rfl, ?_⟩, by decide, ?_⟩
  · intro j hj
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i hi
      change i ≠ j + 1
      omega
    · simpa using block_edit (t := 0) (d := j) (e := j + 1)
        (by omega) (by omega) (by omega)
    · intro k hk
      have hh : ∀ i ≤ j, (id i : ℕ) ≠ k := hk.1
      change j + 1 ≤ k
      by_contra! hlt
      exact hh k (by omega) rfl
  · intro z
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact Or.inl (by change i < 10 * 1; omega)
    · rintro (h | ⟨r, j, hr, hrs, hj, he⟩)
      · exact ⟨z, by omega, rfl⟩
      · omega

lemma run_stages (s : ℕ) (hs : 0 < s) (hb : s ≤ 10000020) :
    Run (10 * (s - 1) + lastDigit s) (Covered s) := by
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases h : s = 0
    · subst s
      exact run_start
    · exact advance (by omega) (by omega) (ih (by omega) (by omega))

def extras : Finset ℕ :=
  {100000992, 100009992, 100099992, 100999992, 109999992, 199999992}

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
lemma far_landing {r j : ℕ} (hr : 0 < r) (hrs : r < 10000020)
    (hj : j ≤ ord r) (hfar : 100000200 ≤ landing r j) :
    r = 10000000 ∧ 2 ≤ j ∧ j ≤ 7 := by
  have hj7 : j ≤ 7 := hj.trans (ord_le r)
  have hm := Nat.mod_eq_zero_of_dvd ((ord_dvd hr (by omega)).2 hj)
  have hnear : 10000021 ≤ r + p j := by
    have hd := digit_lt r
    unfold landing at hfar
    omega
  interval_cases j <;> norm_num [p] at hm hnear ⊢ <;> omega

set_option maxRecDepth 16384 in
lemma extras_landing {j : ℕ} (hj : 2 ≤ j) (hj' : j ≤ 7) :
    landing 10000000 j ∈ extras := by
  interval_cases j <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
lemma final_covered (x : ℕ) :
    Covered 10000020 x ↔ x < 100000200 ∨ x ∈ extras := by
  constructor
  · rintro (hx | ⟨r, j, hr, hrs, hj, he⟩)
    · exact Or.inl hx
    · by_cases hx : x < 100000200
      · exact Or.inl hx
      · have hfar : 100000200 ≤ landing r j := by omega
        obtain ⟨rfl, hjlo, hjhi⟩ := far_landing hr hrs hj hfar
        right
        rw [he]
        exact extras_landing hjlo hjhi
  · rintro (hx | hx)
    · exact Or.inl hx
    · right
      simp only [extras, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨10000000, 2, by decide, by decide, by decide, by decide⟩
      · exact ⟨10000000, 3, by decide, by decide, by decide, by decide⟩
      · exact ⟨10000000, 4, by decide, by decide, by decide, by decide⟩
      · exact ⟨10000000, 5, by decide, by decide, by decide, by decide⟩
      · exact ⟨10000000, 6, by decide, by decide, by decide, by decide⟩
      · exact ⟨10000000, 7, by decide, by decide, by decide, by decide⟩

def finalExtras : Finset ℕ := insert 100000207 (insert 100000297 extras)

lemma final_reached (x : ℕ) :
    Reached 10000020 0 x ↔ x ∈ Finset.range 100000200 ∪ finalExtras := by
  have ho : ord 10000020 = 1 := by decide
  have h0 : landing 10000020 0 = 100000207 := by decide
  have h1 : landing 10000020 1 = 100000297 := by decide
  unfold Reached
  rw [final_covered]
  simp only [ho, finalExtras, Finset.mem_union, Finset.mem_range, Finset.mem_insert]
  constructor
  · rintro ((h | h) | ⟨i, _, hi, h⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
    · have hh : i = 0 ∨ i = 1 := by omega
      rcases hh with rfl | rfl
      · exact Or.inr (Or.inl (h.trans h0))
      · exact Or.inr (Or.inr (Or.inl (h.trans h1)))
  · rintro (h | h | h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr ⟨0, by omega, by omega, h.trans h0.symm⟩
    · exact Or.inr ⟨1, by omega, by omega, h.trans h1.symm⟩
    · exact Or.inl (Or.inr h)

lemma prefix_inj {a : ℕ → ℕ} {n i j : ℕ} (h : GreedyPrefix a n)
    (hi : i ≤ n) (hj : j ≤ n) (he : a i = a j) : i = j := by
  have neq (u v : ℕ) (huv : u < v) (hv : v ≤ n) : a u ≠ a v := by
    obtain ⟨k, rfl⟩ : ∃ k, v = k + 1 := ⟨v - 1, by omega⟩
    have hm : (∀ l ≤ k, a l ≠ a (k + 1)) ∧
        OneEdit (decimalDigits (a k)) (decimalDigits (a (k + 1))) :=
      (h.2 k (by omega)).1
    exact hm.1 u (by omega)
  rcases lt_trichotomy i j with hlt | hEq | hgt
  · exact False.elim (neq i j hlt hj he)
  · exact hEq
  · exact False.elim (neq j i hgt hi he.symm)

lemma final_index {a : ℕ → ℕ} {n : ℕ} (h : GreedyPrefix a n)
    (hs : ∀ x, Seen a n x ↔ Reached 10000020 0 x) : n = 100000207 := by
  have he : (Finset.range (n + 1)).image a = Finset.range 100000200 ∪ finalExtras := by
    ext x
    rw [← final_reached, ← hs]
    simp only [Finset.mem_image, Finset.mem_range, Seen]
    constructor <;> rintro ⟨i, hi, hE⟩ <;> exact ⟨i, by omega, hE⟩
  have hcard := Finset.card_image_of_injOn (s := Finset.range (n + 1)) (f := a)
    (by
      intro i hi j hj hij
      have hi' := Finset.mem_range.mp hi
      have hj' := Finset.mem_range.mp hj
      exact prefix_inj h (by omega) (by omega) hij)
  have hdis : Disjoint (Finset.range 100000200) finalExtras := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_range] at hx
    simp only [finalExtras, extras, Finset.mem_insert, Finset.mem_singleton] at hx'
    omega
  have hcount : finalExtras.card = 8 := by decide
  rw [he, Finset.card_union_of_disjoint hdis, Finset.card_range, Finset.card_range, hcount] at hcard
  omega

end A118767Proof

open A118767Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a118767.main := by
  have h := run_stages 10000020 (by decide) (by decide)
  obtain ⟨n, a, hp, ha, hs⟩ := run_chain (j := 0) (by decide) (by decide) h (Nat.zero_le _)
  have hn := final_index hp hs
  have ha' : landing 10000020 0 = 100000207 := by decide
  exact ⟨n, by rw [hn]; decide, a, hp, ha.trans (ha'.trans hn.symm)⟩
