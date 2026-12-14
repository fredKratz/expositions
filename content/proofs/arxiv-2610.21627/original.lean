import OMAStatements.S_arxiv_2610_21627
import Mathlib.Tactic

namespace OMA_2610_21627

section PartitionFunctions

/-- Number of positive integer pairs (u, v) with a * u + b * v = m. -/
def pi2 (a b : ℕ) (m : ℤ) : ℤ :=
  if m ≤ 0 ∨ a = 0 ∨ b = 0 then 0
  else
    ((Finset.Icc 1 (m.toNat / a)).filter
      (fun u => a * u < m.toNat ∧ b ∣ (m.toNat - a * u))).card

/-- Number of positive integer triples (u, v, w) with p * u + q * v + r * w = m. -/
def pi3 (p q r : ℕ) (m : ℤ) : ℤ :=
  if m ≤ 0 ∨ p = 0 then 0
  else ∑ u ∈ Finset.Icc 1 (m.toNat / p), pi2 q r (m - (p : ℤ) * (u : ℤ))

lemma pi2_nonneg (a b : ℕ) (m : ℤ) : 0 ≤ pi2 a b m := by
  unfold pi2
  split_ifs
  · exact le_refl 0
  · exact Nat.cast_nonneg _

lemma pi2_eq_zero_of_le (a b : ℕ) {m : ℤ} (hm : m ≤ 0) : pi2 a b m = 0 := by
  unfold pi2
  rw [if_pos (Or.inl hm)]

lemma mul_div_gcd_eq_mul_div (a b : ℕ) (ha : 0 < a) :
    a * b / Nat.gcd a b = a * (b / Nat.gcd a b) := by
  have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  have h1 : a * b = Nat.gcd a b * (a * (b / Nat.gcd a b)) := by
    calc a * b = a * (Nat.gcd a b * (b / Nat.gcd a b)) := by
            rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)]
      _ = Nat.gcd a b * (a * (b / Nat.gcd a b)) := by ring
  rw [h1, Nat.mul_div_cancel_left _ hg]

lemma mul_div_gcd_eq_mul_div_left (a b : ℕ) (ha : 0 < a) :
    a * b / Nat.gcd a b = b * (a / Nat.gcd a b) := by
  rw [mul_comm a b, Nat.gcd_comm a b]
  have hg : 0 < Nat.gcd b a := Nat.gcd_pos_of_pos_right b ha
  have h1 : b * a = Nat.gcd b a * (b * (a / Nat.gcd b a)) := by
    calc b * a = b * (Nat.gcd b a * (a / Nat.gcd b a)) := by
            rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right b a)]
      _ = Nat.gcd b a * (b * (a / Nat.gcd b a)) := by ring
  rw [h1, Nat.mul_div_cancel_left _ hg]

lemma pi2_eq_zero_of_lt (a b : ℕ) (ha : 0 < a) (hb : 0 < b) {m : ℤ}
    (hm : m < (a : ℤ) + (b : ℤ)) : pi2 a b m = 0 := by
  by_cases h0 : m ≤ 0
  · exact pi2_eq_zero_of_le a b h0
  · unfold pi2
    rw [if_neg (by omega)]
    suffices h : (Finset.Icc 1 (m.toNat / a)).filter
        (fun u => a * u < m.toNat ∧ b ∣ (m.toNat - a * u)) = ∅ by
      rw [h]; simp
    rw [Finset.filter_eq_empty_iff]
    intro u hu
    rw [Finset.mem_Icc] at hu
    rintro ⟨hlt, hdvd⟩
    obtain ⟨v, hv⟩ := hdvd
    have hv1 : 1 ≤ v := by
      rcases Nat.eq_zero_or_pos v with rfl | hpos
      · omega
      · exact hpos
    have hmn : m.toNat < a + b := by omega
    have h1 : a ≤ a * u := Nat.le_mul_of_pos_right a hu.1
    have h2 : b ≤ b * v := Nat.le_mul_of_pos_right b hv1
    omega

/-- Bijective characterization of pi2 as cardinality of pairs in a box. -/
lemma pi2_eq_card_pairs (a b : ℕ) (ha : 0 < a) (hb : 0 < b) {m : ℤ} (hm : 0 < m) :
    pi2 a b m =
      (((Finset.Icc 1 m.toNat) ×ˢ (Finset.Icc 1 m.toNat)).filter
        (fun uv => a * uv.1 + b * uv.2 = m.toNat)).card := by
  unfold pi2
  rw [if_neg (by omega)]
  norm_cast
  symm
  refine Finset.card_bij (fun uv _ => uv.1) ?_ ?_ ?_
  · intro ⟨u, v⟩ huv
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at huv ⊢
    refine ⟨⟨huv.1.1.1, ?_⟩, ?_, ?_⟩
    · exact (Nat.le_div_iff_mul_le ha).2 (by nlinarith)
    · nlinarith
    · exact ⟨v, by omega⟩
  · intro ⟨u1, v1⟩ h1 ⟨u2, v2⟩ h2 heq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h1 h2
    simp only at heq
    subst heq
    have hv : b * v1 = b * v2 := by omega
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hb hv)
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_Icc] at hu
    obtain ⟨v, hv⟩ := hu.2.2
    have hv1 : 1 ≤ v := by
      rcases Nat.eq_zero_or_pos v with rfl | hp
      · omega
      · exact hp
    refine ⟨(u, v), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    have hu_le : u ≤ a * u := Nat.le_mul_of_pos_left u ha
    have hv_le : v ≤ b * v := Nat.le_mul_of_pos_left v hb
    exact ⟨⟨⟨hu.1.1, by omega⟩, ⟨hv1, by omega⟩⟩, by omega⟩

lemma pi2_comm (a b : ℕ) (m : ℤ) : pi2 a b m = pi2 b a m := by
  by_cases h : m ≤ 0 ∨ a = 0 ∨ b = 0
  · unfold pi2
    rw [if_pos h, if_pos (by tauto)]
  · push Not at h
    rcases h with ⟨hm, ha, hb⟩
    have ha' : 0 < a := Nat.pos_of_ne_zero ha
    have hb' : 0 < b := Nat.pos_of_ne_zero hb
    rw [pi2_eq_card_pairs a b ha' hb' hm, pi2_eq_card_pairs b a hb' ha' hm]
    norm_cast
    refine Finset.card_bij (fun uv _ => (uv.2, uv.1)) ?_ ?_ ?_
    · intro ⟨u, v⟩ h; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h ⊢; omega
    · intro ⟨u1, v1⟩ _ ⟨u2, v2⟩ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
    · intro ⟨v, u⟩ h; refine ⟨(u, v), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h ⊢; omega

lemma pi2_eq_zero_of_not_dvd_gcd (a b : ℕ) (ha : 0 < a) (hb : 0 < b) {m : ℤ}
    (hnd : ¬ ((Nat.gcd a b : ℤ) ∣ m)) : pi2 a b m = 0 := by
  by_cases hm : m ≤ 0
  · exact pi2_eq_zero_of_le a b hm
  · rw [pi2_eq_card_pairs a b ha hb (by omega)]
    suffices h : ((Finset.Icc 1 m.toNat) ×ˢ (Finset.Icc 1 m.toNat)).filter
        (fun uv => a * uv.1 + b * uv.2 = m.toNat) = ∅ by
      simp [h]
    rw [Finset.filter_eq_empty_iff]
    intro ⟨u, v⟩ _ heq
    apply hnd
    have h1 : Nat.gcd a b ∣ a * u + b * v :=
      dvd_add (dvd_mul_of_dvd_left (Nat.gcd_dvd_left a b) u)
              (dvd_mul_of_dvd_left (Nat.gcd_dvd_right a b) v)
    rw [heq] at h1
    have h1' : (Nat.gcd a b : ℤ) ∣ (m.toNat : ℤ) := Int.ofNat_dvd.2 h1
    rwa [Int.toNat_of_nonneg (by omega)] at h1'

/-- Fundamental step identity for pi2: adding a adds 1 iff m >= 1 and b | m. -/
lemma pi2_add_left (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (m : ℤ) :
    pi2 a b (m + (a : ℤ)) - pi2 a b m = if 1 ≤ m ∧ (b : ℤ) ∣ m then 1 else 0 := by
  by_cases hm : m ≤ 0
  · rw [pi2_eq_zero_of_le a b hm, sub_zero, if_neg (by omega)]
    exact pi2_eq_zero_of_lt a b ha hb (by omega)
  · have hm1 : 1 ≤ m := by omega
    have hm_pos : 0 < m := by omega
    have hma_pos : 0 < m + a := by omega
    rw [pi2_eq_card_pairs a b ha hb hma_pos, pi2_eq_card_pairs a b ha hb hm_pos]
    have htoNat : (m + (a : ℤ)).toNat = m.toNat + a := by omega
    set M := m.toNat with hM
    have hM_pos : 1 ≤ M := by omega
    set S1 := ((Finset.Icc 1 (M + a)) ×ˢ (Finset.Icc 1 (M + a))).filter
      (fun uv => a * uv.1 + b * uv.2 = M + a)
    set S0 := ((Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M)).filter
      (fun uv => a * uv.1 + b * uv.2 = M)
    set S1_ge2 := S1.filter (fun uv => 2 ≤ uv.1)
    set S1_eq1 := S1.filter (fun uv => ¬ 2 ≤ uv.1)
    have hsplit : S1.card = S1_ge2.card + S1_eq1.card := by
      rw [← Finset.card_filter_add_card_filter_not (s := S1) (p := fun uv => 2 ≤ uv.1)]
    have hcard_ge2 : S1_ge2.card = S0.card := by
      refine Finset.card_bij (fun uv _ => (uv.1 - 1, uv.2)) ?_ ?_ ?_
      · intro ⟨u, v⟩ h
        simp only [S1_ge2, S1, S0, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h ⊢
        rcases h with ⟨⟨⟨⟨hu1, _⟩, ⟨hv1, _⟩⟩, heq⟩, hu2⟩
        have hsub : a * (u - 1) + a = a * u := by
          have : a * (u - 1) + a = a * (u - 1 + 1) := by rw [Nat.mul_add, mul_one]
          rw [this, Nat.sub_add_cancel (by omega)]
        have heq' : a * (u - 1) + b * v = M := by omega
        have hu_le : u - 1 ≤ a * (u - 1) := Nat.le_mul_of_pos_left (u - 1) ha
        have hv_le : v ≤ b * v := Nat.le_mul_of_pos_left v hb
        exact ⟨⟨⟨by omega, by omega⟩, ⟨hv1, by omega⟩⟩, heq'⟩
      · intro ⟨u1, v1⟩ h1 ⟨u2, v2⟩ h2 heq
        simp only [S1_ge2, Finset.mem_filter] at h1 h2
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext (by omega) heq.2
      · intro ⟨u, v⟩ h
        simp only [S0, S1_ge2, S1, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h ⊢
        refine ⟨(u + 1, v), ⟨⟨⟨⟨by omega, by omega⟩, ⟨h.1.2.1, by omega⟩⟩, by nlinarith⟩, by omega⟩, ?_⟩
        simp
    have hdvd_iff : ((b : ℤ) ∣ m) ↔ (b ∣ M) := by
      have h1 : m = (M : ℤ) := by omega
      rw [h1, Int.ofNat_dvd]
    have hcard_eq1 : S1_eq1.card = if b ∣ M then 1 else 0 := by
      by_cases hd : b ∣ M
      · rw [if_pos hd]
        obtain ⟨v, hv⟩ := hd
        have hv1 : 1 ≤ v := by
          rcases Nat.eq_zero_or_pos v with rfl | hp
          · omega
          · exact hp
        have hsing : S1_eq1 = {(1, v)} := by
          ext ⟨u', v'⟩
          simp only [S1_eq1, S1, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
            Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨⟨⟨hu1, _⟩, ⟨hv'1, _⟩⟩, heq⟩, hnot2⟩
            have hu_eq : u' = 1 := by omega
            subst hu_eq
            have hbv : b * v' = b * v := by omega
            exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hb hbv⟩
          · rintro ⟨rfl, rfl⟩
            refine ⟨⟨⟨⟨le_refl 1, by omega⟩, ⟨hv1, by nlinarith⟩⟩, by omega⟩, by omega⟩
        rw [hsing, Finset.card_singleton]
      · rw [if_neg hd]
        suffices h : S1_eq1 = ∅ by simp [h]
        rw [Finset.filter_eq_empty_iff]
        intro ⟨u', v'⟩ hmem hnot2
        simp only [S1, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hmem
        have hu_eq : u' = 1 := by omega
        subst hu_eq
        apply hd
        exact ⟨v', by omega⟩
    rw [htoNat]
    have hcast : (S1.card : ℤ) - (S0.card : ℤ) = (S1_eq1.card : ℤ) := by omega
    change (S1.card : ℤ) - (S0.card : ℤ) = _
    rw [hcast, hcard_eq1]
    by_cases hd : (b : ℤ) ∣ m
    · rw [if_pos (hdvd_iff.1 hd), if_pos ⟨hm1, hd⟩]; norm_num
    · rw [if_neg (fun h => hd (hdvd_iff.2 h)), if_neg (by tauto)]; norm_num

lemma pi2_add_right (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (m : ℤ) :
    pi2 a b (m + (b : ℤ)) - pi2 a b m = if 1 ≤ m ∧ (a : ℤ) ∣ m then 1 else 0 := by
  rw [pi2_comm a b (m + b), pi2_comm a b m]
  exact pi2_add_left b a hb ha m

lemma pi2_mono_add_left (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (m : ℤ) :
    pi2 a b m ≤ pi2 a b (m + (a : ℤ)) := by
  have h := pi2_add_left a b ha hb m
  split_ifs at h <;> omega

lemma pi2_mono_add_mul_left (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (m : ℤ) (k : ℕ) :
    pi2 a b m ≤ pi2 a b (m + (k : ℤ) * (a : ℤ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : m + ((k + 1 : ℕ) : ℤ) * (a : ℤ) = (m + (k : ℤ) * (a : ℤ)) + (a : ℤ) := by push_cast; ring
    rw [h1]
    exact le_trans ih (pi2_mono_add_left a b ha hb _)

/-- Shift identity for pi2 by lcm(a, b) = a * b / gcd(a, b). -/
lemma pi2_add_lcm (a b : ℕ) (ha : 0 < a) (hb : 0 < b) {m : ℤ} (hm : 1 ≤ m)
    (hg : (Nat.gcd a b : ℤ) ∣ m) :
    pi2 a b (m + ((a * b / Nat.gcd a b : ℕ) : ℤ)) = pi2 a b m + 1 := by
  set g := Nat.gcd a b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b ha
  set a' := a / g
  set b' := b / g
  have ha_eq : g * a' = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hb_eq : g * b' = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have ha'_pos : 0 < a' := by nlinarith
  have hb'_pos : 0 < b' := by nlinarith
  have hcop : Nat.Coprime a' b' := Nat.coprime_div_gcd_div_gcd hg_pos
  set K := a * b / g
  have hK_eq1 : K = a * b' := mul_div_gcd_eq_mul_div a b ha
  have hK_eq2 : K = b * a' := mul_div_gcd_eq_mul_div_left a b ha
  have hK_pos : 0 < K := by rw [hK_eq1]; exact Nat.mul_pos ha hb'_pos
  rw [pi2_eq_card_pairs a b ha hb (by omega), pi2_eq_card_pairs a b ha hb (by omega)]
  have htoNat : (m + (K : ℤ)).toNat = m.toNat + K := by omega
  rw [htoNat]
  set M := m.toNat
  have hM_pos : 1 ≤ M := by omega
  have hgM : g ∣ M := by
    have h1 : m = (M : ℤ) := by omega
    rw [h1, Int.ofNat_dvd] at hg
    exact hg
  obtain ⟨M', hM'⟩ := hgM
  have hM'_pos : 1 ≤ M' := by nlinarith
  set S1 := ((Finset.Icc 1 (M + K)) ×ˢ (Finset.Icc 1 (M + K))).filter
    (fun uv => a * uv.1 + b * uv.2 = M + K)
  set S0 := ((Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M)).filter
    (fun uv => a * uv.1 + b * uv.2 = M)
  set S1_hi := S1.filter (fun uv => b' < uv.1)
  set S1_lo := S1.filter (fun uv => ¬ b' < uv.1)
  have hsplit : S1.card = S1_hi.card + S1_lo.card := by
    rw [← Finset.card_filter_add_card_filter_not (s := S1) (p := fun uv => b' < uv.1)]
  have hhi : S1_hi.card = S0.card := by
    refine Finset.card_bij (fun uv _ => (uv.1 - b', uv.2)) ?_ ?_ ?_
    · intro ⟨u, v⟩ h
      simp only [S1_hi, S1, S0, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h ⊢
      rcases h with ⟨⟨⟨⟨_, _⟩, ⟨hv1, _⟩⟩, heq⟩, hgt⟩
      have hsub : a * (u - b') + a * b' = a * u := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hgt)]
      have heq' : a * (u - b') + b * v = M := by omega
      have hu_le : u - b' ≤ a * (u - b') := Nat.le_mul_of_pos_left (u - b') ha
      have hv_le : v ≤ b * v := Nat.le_mul_of_pos_left v hb
      exact ⟨⟨⟨by omega, by omega⟩, ⟨hv1, by omega⟩⟩, heq'⟩
    · intro ⟨u1, v1⟩ h1 ⟨u2, v2⟩ h2 heq
      simp only [S1_hi, Finset.mem_filter] at h1 h2
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (by omega) heq.2
    · intro ⟨u, v⟩ h
      simp only [S0, S1_hi, S1, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h ⊢
      rcases h with ⟨⟨⟨hu1, _⟩, ⟨hv1, _⟩⟩, heq⟩
      have heq' : a * (u + b') + b * v = M + K := by rw [Nat.mul_add, hK_eq1]; omega
      have hu_le : u + b' ≤ a * (u + b') := Nat.le_mul_of_pos_left (u + b') ha
      have hv_le : v ≤ b * v := Nat.le_mul_of_pos_left v hb
      exact ⟨(u + b', v), ⟨⟨⟨⟨by omega, by omega⟩, ⟨hv1, by omega⟩⟩, heq'⟩, by omega⟩, by simp⟩
  -- Unique solution with 1 <= u <= b': a' * u ≡ M' (mod b')
  have hlo : S1_lo.card = 1 := by
    have hxy := Nat.gcd_eq_gcd_ab a' b'
    set x := Nat.gcdA a' b'
    set y := Nat.gcdB a' b'
    rw [hcop.gcd_eq_one] at hxy
    -- Pick u0 in [1, b'] with (a' * u0 : Z) ≡ M' (mod b')
    set r0 : ℤ := ((x * (M' : ℤ)) % (b' : ℤ))
    set u0 : ℕ := if r0 = 0 then b' else r0.toNat
    have hr0_nonneg : 0 ≤ r0 := Int.emod_nonneg _ (by omega)
    have hr0_lt : r0 < (b' : ℤ) := Int.emod_lt_of_pos _ (by omega)
    have hu0_pos : 1 ≤ u0 := by
      dsimp only [u0]; split_ifs with hz
      · exact hb'_pos
      · omega
    have hu0_le : u0 ≤ b' := by
      dsimp only [u0]; split_ifs with hz
      · exact le_refl b'
      · omega
    have hu0_mod : ((b' : ℤ)) ∣ ((a' : ℤ) * (u0 : ℤ) - (M' : ℤ)) := by
      have hu0_z : (u0 : ℤ) ≡ x * (M' : ℤ) [ZMOD (b' : ℤ)] := by
        dsimp only [u0]; split_ifs with hz
        · rw [Int.ModEq, Int.emod_self]; exact hz.symm
        · rw [Int.ModEq, Int.toNat_of_nonneg hr0_nonneg, Int.emod_emod]
      have h1 : (a' : ℤ) * (u0 : ℤ) ≡ (a' : ℤ) * (x * (M' : ℤ)) [ZMOD (b' : ℤ)] :=
        hu0_z.mul_left (a' : ℤ)
      have hxy1 : (a' : ℤ) * x + (b' : ℤ) * y = 1 := by exact_mod_cast hxy.symm
      have h2 : (a' : ℤ) * (x * (M' : ℤ)) - (M' : ℤ) = -(b' : ℤ) * (y * (M' : ℤ)) := by
        calc (a' : ℤ) * (x * (M' : ℤ)) - (M' : ℤ)
            = ((a' : ℤ) * x - 1) * (M' : ℤ) := by ring
          _ = (-(b' : ℤ) * y) * (M' : ℤ) := by rw [show (a' : ℤ) * x - 1 = -(b' : ℤ) * y by linarith]
          _ = -(b' : ℤ) * (y * (M' : ℤ)) := by ring
      have h3 : (b' : ℤ) ∣ ((a' : ℤ) * (u0 : ℤ) - (a' : ℤ) * (x * (M' : ℤ))) :=
        Int.ModEq.dvd h1.symm
      have h4 : (b' : ℤ) ∣ ((a' : ℤ) * (x * (M' : ℤ)) - (M' : ℤ)) :=
        ⟨-(y * (M' : ℤ)), by linarith⟩
      have h5 := dvd_add h3 h4
      have hsum : (a' : ℤ) * (u0 : ℤ) - (a' : ℤ) * (x * (M' : ℤ)) +
          ((a' : ℤ) * (x * (M' : ℤ)) - (M' : ℤ)) = (a' : ℤ) * (u0 : ℤ) - (M' : ℤ) := by ring
      rwa [hsum] at h5
    have hau0_lt : a * u0 < M + K := by
      have : a * u0 ≤ a * b' := Nat.mul_le_mul_left a hu0_le
      omega
    have hbdvd : b ∣ (M + K - a * u0) := by
      obtain ⟨t, ht⟩ := hu0_mod
      have hdiff : ((M + K - a * u0 : ℕ) : ℤ) = (b : ℤ) * ((a' : ℤ) - t) := by
        have h1 : ((M + K - a * u0 : ℕ) : ℤ) = (M : ℤ) + (K : ℤ) - (a : ℤ) * (u0 : ℤ) := by omega
        have ha_z : (a : ℤ) = (g : ℤ) * (a' : ℤ) := by exact_mod_cast ha_eq.symm
        have hb_z : (b : ℤ) = (g : ℤ) * (b' : ℤ) := by exact_mod_cast hb_eq.symm
        have hM_z : (M : ℤ) = (g : ℤ) * (M' : ℤ) := by exact_mod_cast hM'
        have hK_z : (K : ℤ) = (b : ℤ) * (a' : ℤ) := by exact_mod_cast hK_eq2
        calc ((M + K - a * u0 : ℕ) : ℤ)
            = (M : ℤ) + (K : ℤ) - (a : ℤ) * (u0 : ℤ) := h1
          _ = (g : ℤ) * (M' : ℤ) + ((g : ℤ) * (b' : ℤ)) * (a' : ℤ) - ((g : ℤ) * (a' : ℤ)) * (u0 : ℤ) := by
                rw [hM_z, hK_z, ha_z, hb_z]
          _ = (g : ℤ) * (b' : ℤ) * (a' : ℤ) - (g : ℤ) * ((a' : ℤ) * (u0 : ℤ) - (M' : ℤ)) := by ring
          _ = (g : ℤ) * (b' : ℤ) * (a' : ℤ) - (g : ℤ) * ((b' : ℤ) * t) := by rw [ht]
          _ = ((g : ℤ) * (b' : ℤ)) * ((a' : ℤ) - t) := by ring
          _ = (b : ℤ) * ((a' : ℤ) - t) := by rw [← hb_z]
      have hpos : 0 ≤ (a' : ℤ) - t := by
        have hgt : (0 : ℤ) < (b : ℤ) * ((a' : ℤ) - t) := by omega
        have hb_z : (0 : ℤ) < (b : ℤ) := by exact_mod_cast hb
        exact le_of_lt (pos_of_mul_pos_right hgt (le_of_lt hb_z))
      refine ⟨((a' : ℤ) - t).toNat, ?_⟩
      have hcast : (((a' : ℤ) - t).toNat : ℤ) = (a' : ℤ) - t := Int.toNat_of_nonneg hpos
      have : ((M + K - a * u0 : ℕ) : ℤ) = (b : ℤ) * (((a' : ℤ) - t).toNat : ℤ) := by
        rw [hcast]; exact hdiff
      exact_mod_cast this
    obtain ⟨v0, hv0⟩ := hbdvd
    have hv0_pos : 1 ≤ v0 := by
      rcases Nat.eq_zero_or_pos v0 with rfl | hp
      · omega
      · exact hp
    have hsing : S1_lo = {(u0, v0)} := by
      ext ⟨u, v⟩
      simp only [S1_lo, S1, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨⟨hu1, _⟩, ⟨hv1, _⟩⟩, heq⟩, hnotgt⟩
        have hle : u ≤ b' := by omega
        have heq0 : a * u0 + b * v0 = M + K := by omega
        have hd : (b' : ℤ) ∣ (a' : ℤ) * ((u : ℤ) - (u0 : ℤ)) := by
          refine ⟨(v0 : ℤ) - (v : ℤ), ?_⟩
          have ha_z : (a : ℤ) = (g : ℤ) * (a' : ℤ) := by exact_mod_cast ha_eq.symm
          have hb_z : (b : ℤ) = (g : ℤ) * (b' : ℤ) := by exact_mod_cast hb_eq.symm
          have heq_z : (a : ℤ) * (u : ℤ) + (b : ℤ) * (v : ℤ) = (a : ℤ) * (u0 : ℤ) + (b : ℤ) * (v0 : ℤ) := by
            exact_mod_cast heq.trans heq0.symm
          rw [ha_z, hb_z] at heq_z
          have hg_ne : (g : ℤ) ≠ 0 := by omega
          exact mul_left_cancel₀ hg_ne (by linarith)
        have hcop_z : IsCoprime (b' : ℤ) (a' : ℤ) := (Nat.coprime_comm.1 hcop).isCoprime
        have hd2 : (b' : ℤ) ∣ ((u : ℤ) - (u0 : ℤ)) := hcop_z.dvd_of_dvd_mul_left hd
        obtain ⟨k, hk⟩ := hd2
        have hk0 : k = 0 := by
          by_contra hne
          have hb'_z : (0 : ℤ) ≤ (b' : ℤ) := Int.natCast_nonneg b'
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h1 : (b' : ℤ) * k ≤ (b' : ℤ) * (-1) := mul_le_mul_of_nonneg_left (by omega) hb'_z
            omega
          · have h1 : (b' : ℤ) * 1 ≤ (b' : ℤ) * k := mul_le_mul_of_nonneg_left (by omega) hb'_z
            omega
        subst hk0; simp only [mul_zero] at hk
        have hu_eq : u = u0 := by omega
        subst hu_eq
        have hbv : b * v = b * v0 := by omega
        exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hb hbv⟩
      · rintro ⟨rfl, rfl⟩
        have h1 : u0 ≤ a * u0 := Nat.le_mul_of_pos_left u0 ha
        have h2 : v ≤ b * v := Nat.le_mul_of_pos_left v hb
        exact ⟨⟨⟨⟨hu0_pos, by omega⟩, ⟨hv0_pos, by omega⟩⟩, by omega⟩, by omega⟩
    rw [hsing, Finset.card_singleton]
  change (S1.card : ℤ) = (S0.card : ℤ) + 1
  omega

lemma pi2_add_mul_lcm (a b : ℕ) (ha : 0 < a) (hb : 0 < b) {m : ℤ} (hm : 1 ≤ m)
    (hg : (Nat.gcd a b : ℤ) ∣ m) (k : ℕ) :
    pi2 a b (m + (k : ℤ) * ((a * b / Nat.gcd a b : ℕ) : ℤ)) = pi2 a b m + (k : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hK_pos : 0 < a * b / Nat.gcd a b := by
      have hg_pos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
      have : a * b = Nat.gcd a b * (a * (b / Nat.gcd a b)) := by
        rw [show Nat.gcd a b * (a * (b / Nat.gcd a b)) = a * (Nat.gcd a b * (b / Nat.gcd a b)) by ring,
            Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)]
      rw [this, Nat.mul_div_cancel_left _ hg_pos]
      exact Nat.mul_pos ha (Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)) hg_pos)
    have hstep : m + ((k + 1 : ℕ) : ℤ) * ((a * b / Nat.gcd a b : ℕ) : ℤ) =
        (m + (k : ℤ) * ((a * b / Nat.gcd a b : ℕ) : ℤ)) + ((a * b / Nat.gcd a b : ℕ) : ℤ) := by
      push_cast; ring
    rw [hstep]
    have hg_K : (Nat.gcd a b : ℤ) ∣ ((a * b / Nat.gcd a b : ℕ) : ℤ) := by
      have : a * b / Nat.gcd a b = a * (b / Nat.gcd a b) := by
        have hg_pos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
        have h1 : a * b = Nat.gcd a b * (a * (b / Nat.gcd a b)) := by
          rw [show Nat.gcd a b * (a * (b / Nat.gcd a b)) = a * (Nat.gcd a b * (b / Nat.gcd a b)) by ring,
              Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)]
        rw [h1, Nat.mul_div_cancel_left _ hg_pos]
      rw [this]
      exact Int.ofNat_dvd.2 (dvd_mul_of_dvd_left (Nat.gcd_dvd_left a b) _)
    have hg' : (Nat.gcd a b : ℤ) ∣ (m + (k : ℤ) * ((a * b / Nat.gcd a b : ℕ) : ℤ)) :=
      dvd_add hg (dvd_mul_of_dvd_right hg_K _)
    rw [pi2_add_lcm a b ha hb (by nlinarith) hg', ih]
    push_cast; ring

/-- On [1, K], pi2 a b m <= 1. -/
lemma pi2_le_one_of_le_lcm (a b : ℕ) (ha : 0 < a) (hb : 0 < b) {m : ℤ}
    (hm : m ≤ ((a * b / Nat.gcd a b : ℕ) : ℤ)) : pi2 a b m ≤ 1 := by
  by_cases h0 : m ≤ 0
  · rw [pi2_eq_zero_of_le a b h0]; omega
  · set g := Nat.gcd a b
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b ha
    set b' := b / g
    have hb_eq : g * b' = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
    have hK_eq : a * b / g = a * b' := by
      rw [show a * b = g * (a * b') by rw [← hb_eq]; ring]
      exact Nat.mul_div_cancel_left _ hg_pos
    rw [pi2_eq_card_pairs a b ha hb (by omega)]
    norm_cast
    rw [Finset.card_le_one]
    intro ⟨u1, v1⟩ h1 ⟨u2, v2⟩ h2
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h1 h2
    set a' := a / g
    have ha_eq : g * a' = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
    have hcop : Nat.Coprime a' b' := Nat.coprime_div_gcd_div_gcd hg_pos
    have hd : (b' : ℤ) ∣ (a' : ℤ) * ((u1 : ℤ) - (u2 : ℤ)) := by
      refine ⟨(v2 : ℤ) - (v1 : ℤ), ?_⟩
      have ha_z : (a : ℤ) = (g : ℤ) * (a' : ℤ) := by exact_mod_cast ha_eq.symm
      have hb_z : (b : ℤ) = (g : ℤ) * (b' : ℤ) := by exact_mod_cast hb_eq.symm
      have heq : (a : ℤ) * (u1 : ℤ) + (b : ℤ) * (v1 : ℤ) = (a : ℤ) * (u2 : ℤ) + (b : ℤ) * (v2 : ℤ) := by
        exact_mod_cast h1.2.trans h2.2.symm
      rw [ha_z, hb_z] at heq
      nlinarith
    have hd2 : (b' : ℤ) ∣ ((u1 : ℤ) - (u2 : ℤ)) := (Nat.coprime_comm.1 hcop).isCoprime.dvd_of_dvd_mul_left hd
    obtain ⟨k, hk⟩ := hd2
    have hu1_lt : u1 < b' := by
      have : a * u1 < m.toNat := by nlinarith
      have : a * u1 < a * b' := by omega
      exact (Nat.mul_lt_mul_left ha).1 this
    have hu2_lt : u2 < b' := by
      have : a * u2 < m.toNat := by nlinarith
      have : a * u2 < a * b' := by omega
      exact (Nat.mul_lt_mul_left ha).1 this
    have hu1_lt_z : (u1 : ℤ) < (b' : ℤ) := by exact_mod_cast hu1_lt
    have hu2_lt_z : (u2 : ℤ) < (b' : ℤ) := by exact_mod_cast hu2_lt
    have hk0 : k = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (u1 : ℤ) - (u2 : ℤ) ≤ -(b' : ℤ) := by
          have : (b' : ℤ) * k ≤ -(b' : ℤ) := by nlinarith
          linarith
        omega
      · have : (b' : ℤ) ≤ (u1 : ℤ) - (u2 : ℤ) := by
          have : (b' : ℤ) ≤ (b' : ℤ) * k := by nlinarith
          linarith
        omega
    subst hk0; simp only [mul_zero] at hk
    have hu_eq : u1 = u2 := by omega
    subst hu_eq
    have hbv : b * v1 = b * v2 := by
      have h1e : a * u1 + b * v1 = m.toNat := h1.2
      have h2e : a * u1 + b * v2 = m.toNat := h2.2
      omega
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hb hbv)

/-- On [1, K], if a | m or b | m then pi2 a b m = 0. -/
lemma pi2_eq_zero_of_dvd_of_le_lcm (a b : ℕ) (ha : 0 < a) (hb : 0 < b) {m : ℤ}
    (hm : m ≤ ((a * b / Nat.gcd a b : ℕ) : ℤ))
    (hd : (a : ℤ) ∣ m ∨ (b : ℤ) ∣ m) : pi2 a b m = 0 := by
  by_cases h0 : m ≤ 0
  · exact pi2_eq_zero_of_le a b h0
  · suffices h : ∀ (x y : ℕ), 0 < x → 0 < y → m ≤ ((x * y / Nat.gcd x y : ℕ) : ℤ) →
        (x : ℤ) ∣ m → pi2 x y m = 0 by
      rcases hd with hda | hdb
      · exact h a b ha hb hm hda
      · rw [pi2_comm]
        have hK : b * a / Nat.gcd b a = a * b / Nat.gcd a b := by rw [mul_comm, Nat.gcd_comm]
        rw [← hK] at hm
        exact h b a hb ha hm hdb
    intro x y hx hy hxm hdx
    rw [pi2_eq_card_pairs x y hx hy (by omega)]
    suffices hemp : ((Finset.Icc 1 m.toNat) ×ˢ (Finset.Icc 1 m.toNat)).filter
        (fun uv => x * uv.1 + y * uv.2 = m.toNat) = ∅ by rw [hemp]; simp
    rw [Finset.filter_eq_empty_iff]
    intro ⟨u, v⟩ hmem heq
    simp only [Finset.mem_product, Finset.mem_Icc] at hmem
    dsimp only at heq
    set g := Nat.gcd x y
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left y hx
    have hdx' : x ∣ m.toNat := by
      have : m = (m.toNat : ℤ) := by omega
      rw [this, Int.ofNat_dvd] at hdx; exact hdx
    have hdyv : x ∣ y * v := by
      have h1 : x ∣ x * u + y * v := by rwa [heq]
      exact (Nat.dvd_add_right (dvd_mul_right x u)).1 h1
    have hcop : Nat.Coprime (x / g) (y / g) := Nat.coprime_div_gcd_div_gcd hg_pos
    have hx_eq : g * (x / g) = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)
    have hy_eq : g * (y / g) = y := Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)
    have hdv : (x / g) ∣ v := by
      have h1 : (x / g) ∣ (y / g) * v := by
        obtain ⟨t, ht⟩ := hdyv
        refine ⟨t, ?_⟩
        have : g * ((y / g) * v) = g * ((x / g) * t) := by
          calc g * ((y / g) * v) = (g * (y / g)) * v := by ring
            _ = y * v := by rw [hy_eq]
            _ = x * t := ht
            _ = (g * (x / g)) * t := by rw [hx_eq]
            _ = g * ((x / g) * t) := by ring
        exact Nat.eq_of_mul_eq_mul_left hg_pos this
      exact hcop.dvd_of_dvd_mul_left h1
    have hv_ge : x / g ≤ v := Nat.le_of_dvd hmem.2.1 hdv
    have hK_eq : x * y / g = y * (x / g) := mul_div_gcd_eq_mul_div_left x y hx
    have hyv_ge : x * y / g ≤ y * v := by rw [hK_eq]; exact Nat.mul_le_mul_left y hv_ge
    have hxu_ge : x ≤ x * u := Nat.le_mul_of_pos_right x hmem.1.1
    omega

/-- General lower bound for pi2: K * (pi2 a b m + 1) >= m (for m >= 1, g | m). -/
lemma pi2_lower_bound (a b : ℕ) (ha : 0 < a) (hb : 0 < b) {m : ℤ} (hm : 1 ≤ m)
    (hg : (Nat.gcd a b : ℤ) ∣ m) :
    m ≤ ((a * b / Nat.gcd a b : ℕ) : ℤ) * (pi2 a b m + 1) := by
  set g := Nat.gcd a b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b ha
  set K := a * b / g
  have hK_eq : K = a * (b / g) := mul_div_gcd_eq_mul_div a b ha
  have hK_pos : 0 < K := by
    rw [hK_eq]; exact Nat.mul_pos ha (Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)) hg_pos)
  set q : ℕ := ((m - 1).toNat) / K
  set r : ℤ := m - (q : ℤ) * (K : ℤ)
  have hr_ge : 1 ≤ r := by
    dsimp only [r, q]
    have := Nat.div_mul_le_self (m - 1).toNat K
    omega
  have hr_le : r ≤ (K : ℤ) := by
    dsimp only [r, q]
    have := Nat.lt_div_mul_add (a := (m - 1).toNat) hK_pos
    omega
  have hg_K : (g : ℤ) ∣ (K : ℤ) := by
    rw [hK_eq]; exact Int.ofNat_dvd.2 (dvd_mul_of_dvd_left (Nat.gcd_dvd_left a b) _)
  have hgr : (g : ℤ) ∣ r := dvd_sub hg (dvd_mul_of_dvd_right hg_K _)
  have hm_eq : m = r + (q : ℤ) * (K : ℤ) := by dsimp only [r]; ring
  rw [hm_eq, pi2_add_mul_lcm a b ha hb hr_ge hgr q]
  have hnn : 0 ≤ pi2 a b r := pi2_nonneg a b r
  nlinarith

/-- General upper bound for pi2: K * pi2 a b m <= m + K - a - b (for m >= 1, g | m). -/
lemma pi2_upper_bound (a b : ℕ) (ha : 0 < a) (hb : 0 < b) {m : ℤ} (hm : 1 ≤ m)
    (hg : (Nat.gcd a b : ℤ) ∣ m) :
    ((a * b / Nat.gcd a b : ℕ) : ℤ) * pi2 a b m ≤ m + ((a * b / Nat.gcd a b : ℕ) : ℤ) - (a : ℤ) - (b : ℤ) := by
  set g := Nat.gcd a b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b ha
  set K := a * b / g
  have ha_eq : g * (a / g) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hb_eq : g * (b / g) = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hK_eq : K = a * (b / g) := mul_div_gcd_eq_mul_div a b ha
  have hK_pos : 0 < K := by
    rw [hK_eq]; exact Nat.mul_pos ha (Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)) hg_pos)
  set q : ℕ := ((m - 1).toNat) / K
  set r : ℤ := m - (q : ℤ) * (K : ℤ)
  have hr_ge : 1 ≤ r := by
    dsimp only [r, q]; have := Nat.div_mul_le_self (m - 1).toNat K; omega
  have hr_le : r ≤ (K : ℤ) := by
    dsimp only [r, q]; have := Nat.lt_div_mul_add (a := (m - 1).toNat) hK_pos; omega
  have hg_K : (g : ℤ) ∣ (K : ℤ) := by
    rw [hK_eq]; exact Int.ofNat_dvd.2 (dvd_mul_of_dvd_left (Nat.gcd_dvd_left a b) _)
  have hgr : (g : ℤ) ∣ r := dvd_sub hg (dvd_mul_of_dvd_right hg_K _)
  have hm_eq : m = r + (q : ℤ) * (K : ℤ) := by dsimp only [r]; ring
  rw [hm_eq, pi2_add_mul_lcm a b ha hb hr_ge hgr q]
  suffices hbase : (K : ℤ) * pi2 a b r ≤ r + (K : ℤ) - (a : ℤ) - (b : ℤ) by nlinarith
  by_cases hlt : r < (a : ℤ) + (b : ℤ)
  · rw [pi2_eq_zero_of_lt a b ha hb hlt, mul_zero]
    have hrg : (g : ℤ) ≤ r := Int.le_of_dvd (by omega) hgr
    have ha'_pos : 1 ≤ a / g := Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)) hg_pos
    have hb'_pos : 1 ≤ b / g := Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)) hg_pos
    have ha'_z : (1 : ℤ) ≤ ((a / g : ℕ) : ℤ) := by exact_mod_cast ha'_pos
    have hb'_z : (1 : ℤ) ≤ ((b / g : ℕ) : ℤ) := by exact_mod_cast hb'_pos
    have hprod : ((a / g : ℕ) : ℤ) + ((b / g : ℕ) : ℤ) ≤ ((a / g : ℕ) : ℤ) * ((b / g : ℕ) : ℤ) + 1 := by
      nlinarith
    have hK_z : (K : ℤ) = (g : ℤ) * ((a / g : ℕ) : ℤ) * ((b / g : ℕ) : ℤ) := by
      have : K = g * (a / g) * (b / g) := by rw [hK_eq, ha_eq]
      exact_mod_cast this
    have ha_z : (a : ℤ) = (g : ℤ) * ((a / g : ℕ) : ℤ) := by exact_mod_cast ha_eq.symm
    have hb_z : (b : ℤ) = (g : ℤ) * ((b / g : ℕ) : ℤ) := by exact_mod_cast hb_eq.symm
    nlinarith
  · have hle1 := pi2_le_one_of_le_lcm a b ha hb hr_le
    nlinarith

/-- Exact formula for pi2 when a | m or b | m (and m >= 1): pi2 a b m = (m - 1) / K. -/
lemma pi2_eq_of_dvd (a b : ℕ) (ha : 0 < a) (hb : 0 < b) {m : ℤ} (hm : 1 ≤ m)
    (hd : (a : ℤ) ∣ m ∨ (b : ℤ) ∣ m) :
    pi2 a b m = (((m - 1).toNat / (a * b / Nat.gcd a b) : ℕ) : ℤ) := by
  set g := Nat.gcd a b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b ha
  set K := a * b / g
  have hK_eq1 : K = a * (b / g) := mul_div_gcd_eq_mul_div a b ha
  have hK_eq2 : K = b * (a / g) := mul_div_gcd_eq_mul_div_left a b ha
  have hK_pos : 0 < K := by
    rw [hK_eq1]; exact Nat.mul_pos ha (Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)) hg_pos)
  set q : ℕ := ((m - 1).toNat) / K
  set r : ℤ := m - (q : ℤ) * (K : ℤ)
  have hr_ge : 1 ≤ r := by
    dsimp only [r, q]; have := Nat.div_mul_le_self (m - 1).toNat K; omega
  have hr_le : r ≤ (K : ℤ) := by
    dsimp only [r, q]; have := Nat.lt_div_mul_add (a := (m - 1).toNat) hK_pos; omega
  have ha_K : (a : ℤ) ∣ (K : ℤ) := by rw [hK_eq1]; exact Int.ofNat_dvd.2 (dvd_mul_right a _)
  have hb_K : (b : ℤ) ∣ (K : ℤ) := by rw [hK_eq2]; exact Int.ofNat_dvd.2 (dvd_mul_right b _)
  have hdr : (a : ℤ) ∣ r ∨ (b : ℤ) ∣ r := by
    rcases hd with hda | hdb
    · left; exact dvd_sub hda (dvd_mul_of_dvd_right ha_K _)
    · right; exact dvd_sub hdb (dvd_mul_of_dvd_right hb_K _)
  have hgr : (g : ℤ) ∣ r := by
    rcases hdr with hda | hdb
    · exact dvd_trans (Int.ofNat_dvd.2 (Nat.gcd_dvd_left a b)) hda
    · exact dvd_trans (Int.ofNat_dvd.2 (Nat.gcd_dvd_right a b)) hdb
  have hm_eq : m = r + (q : ℤ) * (K : ℤ) := by dsimp only [r]; ring
  rw [hm_eq, pi2_add_mul_lcm a b ha hb hr_ge hgr q, pi2_eq_zero_of_dvd_of_le_lcm a b ha hb hr_le hdr]
  simp

/-- Exact formula for pi2 when b | (m - a) and m > a: pi2 a b m = (m - a - 1) / K + 1. -/
lemma pi2_eq_of_dvd_sub_left (a b : ℕ) (ha : 0 < a) (hb : 0 < b) {m : ℤ}
    (hm : (a : ℤ) < m) (hd : (b : ℤ) ∣ (m - (a : ℤ))) :
    pi2 a b m = (((m - (a : ℤ) - 1).toNat / (a * b / Nat.gcd a b) : ℕ) : ℤ) + 1 := by
  have h1 := pi2_add_left a b ha hb (m - (a : ℤ))
  have hm' : 1 ≤ m - (a : ℤ) := by omega
  rw [show m - (a : ℤ) + (a : ℤ) = m by ring, if_pos ⟨hm', hd⟩] at h1
  have h2 := pi2_eq_of_dvd a b ha hb hm' (Or.inr hd)
  omega

/-- Exact formula for pi2 when K | m (and m >= 1): pi2 a b m = m / K - 1. -/
lemma pi2_eq_of_dvd_lcm (a b : ℕ) (ha : 0 < a) (hb : 0 < b) {k : ℕ} (hk : 1 ≤ k) :
    pi2 a b ((k : ℤ) * ((a * b / Nat.gcd a b : ℕ) : ℤ)) = (k : ℤ) - 1 := by
  set g := Nat.gcd a b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b ha
  set K := a * b / g
  have hK_eq1 : K = a * (b / g) := mul_div_gcd_eq_mul_div a b ha
  have hK_pos : 0 < K := by
    rw [hK_eq1]; exact Nat.mul_pos ha (Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)) hg_pos)
  have hm1 : 1 ≤ (k : ℤ) * (K : ℤ) := by nlinarith
  have hda : (a : ℤ) ∣ (k : ℤ) * (K : ℤ) := by
    have : (a : ℤ) ∣ (K : ℤ) := by rw [hK_eq1]; exact Int.ofNat_dvd.2 (dvd_mul_right a _)
    exact dvd_mul_of_dvd_right this _
  rw [pi2_eq_of_dvd a b ha hb hm1 (Or.inl hda)]
  have hdiv : (((k : ℤ) * (K : ℤ) - 1).toNat) / K = k - 1 := by
    have h1 : ((k : ℤ) * (K : ℤ) - 1).toNat = K * (k - 1) + (K - 1) := by
      have : k * K = (k - 1) * K + K := by
        rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left K hk)]
      have : (k - 1) * K = K * (k - 1) := mul_comm _ _
      omega
    rw [h1, Nat.mul_add_div hK_pos, Nat.div_eq_of_lt (by omega : K - 1 < K), add_zero]
  rw [hdiv]
  omega

/-- pi3 as cardinality of positive integer triples in a box. -/
lemma pi3_eq_card_triples (p q r : ℕ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) {m : ℤ} (hm : 0 < m) :
    pi3 p q r m =
      (((Finset.Icc 1 m.toNat) ×ˢ ((Finset.Icc 1 m.toNat) ×ˢ (Finset.Icc 1 m.toNat))).filter
        (fun uvw => p * uvw.1 + q * uvw.2.1 + r * uvw.2.2 = m.toNat)).card := by
  unfold pi3
  rw [if_neg (by omega)]
  set M := m.toNat
  have hM : (M : ℤ) = m := Int.toNat_of_nonneg (by omega)
  have hsum : ∀ u ∈ Finset.Icc 1 (M / p),
      pi2 q r (m - (p : ℤ) * (u : ℤ)) =
        (((Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M)).filter
          (fun vw => p * u + q * vw.1 + r * vw.2 = M)).card := by
    intro u hu
    rw [Finset.mem_Icc] at hu
    by_cases hrem : m - (p : ℤ) * (u : ℤ) ≤ 0
    · rw [pi2_eq_zero_of_le q r hrem]
      symm; norm_cast
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro ⟨v, w⟩ hvw heq
      simp only [Finset.mem_product, Finset.mem_Icc] at hvw
      dsimp only at heq
      nlinarith
    · rw [pi2_eq_card_pairs q r hq hr (by omega)]
      norm_cast
      refine Finset.card_bij (fun vw _ => vw) ?_ ?_ ?_
      · intro ⟨v, w⟩ h
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h ⊢
        refine ⟨⟨⟨h.1.1.1, by omega⟩, ⟨h.1.2.1, by omega⟩⟩, by omega⟩
      · intro _ _ _ _ h; exact h
      · intro ⟨v, w⟩ h
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h
        have hv_le : v ≤ q * v := Nat.le_mul_of_pos_left v hq
        have hw_le : w ≤ r * w := Nat.le_mul_of_pos_left w hr
        refine ⟨(v, w), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨⟨h.1.1.1, by omega⟩, ⟨h.1.2.1, by omega⟩⟩, by omega⟩
  rw [Finset.sum_congr rfl hsum]
  norm_cast
  have hfiber :
      (((Finset.Icc 1 M) ×ˢ ((Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M))).filter
        (fun uvw => p * uvw.1 + q * uvw.2.1 + r * uvw.2.2 = M)).card =
      ∑ u ∈ Finset.Icc 1 M,
        (((Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M)).filter
          (fun vw => p * u + q * vw.1 + r * vw.2 = M)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.card_filter]
  rw [hfiber]
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.div_le_self M p)) ?_
  intro u hu hnot
  rw [Finset.mem_Icc] at hu hnot
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro ⟨v, w⟩ hvw heq
  simp only [Finset.mem_product, Finset.mem_Icc] at hvw
  dsimp only at heq
  have hle : u ≤ M / p := (Nat.le_div_iff_mul_le hp).2 (by nlinarith)
  exact hnot ⟨hu.1, hle⟩

lemma pi3_eq_zero_of_le (p q r : ℕ) {m : ℤ} (hm : m ≤ 0) : pi3 p q r m = 0 := by
  unfold pi3; rw [if_pos (Or.inl hm)]

lemma pi3_eq_zero_of_lt (p q r : ℕ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) {m : ℤ}
    (hm : m < (p : ℤ) + (q : ℤ) + (r : ℤ)) : pi3 p q r m = 0 := by
  by_cases h0 : m ≤ 0
  · exact pi3_eq_zero_of_le p q r h0
  · rw [pi3_eq_card_triples p q r hp hq hr (by omega)]
    suffices h : ((Finset.Icc 1 m.toNat) ×ˢ ((Finset.Icc 1 m.toNat) ×ˢ (Finset.Icc 1 m.toNat))).filter
        (fun uvw => p * uvw.1 + q * uvw.2.1 + r * uvw.2.2 = m.toNat) = ∅ by rw [h]; simp
    rw [Finset.filter_eq_empty_iff]
    intro ⟨u, v, w⟩ hmem heq
    simp only [Finset.mem_product, Finset.mem_Icc] at hmem
    dsimp only at heq
    have : p ≤ p * u := Nat.le_mul_of_pos_right p hmem.1.1
    have : q ≤ q * v := Nat.le_mul_of_pos_right q hmem.2.1.1
    have : r ≤ r * w := Nat.le_mul_of_pos_right r hmem.2.2.1
    omega

lemma pi3_at_sum (p q r : ℕ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    pi3 p q r ((p : ℤ) + (q : ℤ) + (r : ℤ)) = 1 := by
  rw [pi3_eq_card_triples p q r hp hq hr (by omega)]
  norm_cast
  suffices h : ((Finset.Icc 1 (p + q + r)) ×ˢ ((Finset.Icc 1 (p + q + r)) ×ˢ (Finset.Icc 1 (p + q + r)))).filter
      (fun uvw => p * uvw.1 + q * uvw.2.1 + r * uvw.2.2 = p + q + r) = {(1, (1, 1))} by
    rw [h, Finset.card_singleton]
  ext ⟨u, v, w⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨⟨hu1, _⟩, ⟨hv1, _⟩, ⟨hw1, _⟩⟩, heq⟩
    have hpu : p ≤ p * u := Nat.le_mul_of_pos_right p hu1
    have hqv : q ≤ q * v := Nat.le_mul_of_pos_right q hv1
    have hrw : r ≤ r * w := Nat.le_mul_of_pos_right r hw1
    have h1 : p * u = p := by omega
    have h2 : q * v = q := by omega
    have h3 : r * w = r := by omega
    exact ⟨Nat.eq_of_mul_eq_mul_left hp (by omega),
           Nat.eq_of_mul_eq_mul_left hq (by omega),
           Nat.eq_of_mul_eq_mul_left hr (by omega)⟩
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨⟨⟨le_refl 1, by omega⟩, ⟨le_refl 1, by omega⟩, ⟨le_refl 1, by omega⟩⟩, by omega⟩

lemma pi3_comm12 (p q r : ℕ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (m : ℤ) :
    pi3 p q r m = pi3 q p r m := by
  by_cases hm : m ≤ 0
  · rw [pi3_eq_zero_of_le p q r hm, pi3_eq_zero_of_le q p r hm]
  · rw [pi3_eq_card_triples p q r hp hq hr (by omega), pi3_eq_card_triples q p r hq hp hr (by omega)]
    norm_cast
    refine Finset.card_bij (fun uvw _ => (uvw.2.1, (uvw.1, uvw.2.2))) ?_ ?_ ?_
    · intro ⟨u, v, w⟩ h; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h ⊢; omega
    · intro ⟨u1, v1, w1⟩ _ ⟨u2, v2, w2⟩ _ h; simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2.1 (Prod.ext h.1 h.2.2)
    · intro ⟨v, u, w⟩ h; refine ⟨(u, (v, w)), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h ⊢; omega

lemma pi3_comm13 (p q r : ℕ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (m : ℤ) :
    pi3 p q r m = pi3 r q p m := by
  by_cases hm : m ≤ 0
  · rw [pi3_eq_zero_of_le p q r hm, pi3_eq_zero_of_le r q p hm]
  · rw [pi3_eq_card_triples p q r hp hq hr (by omega), pi3_eq_card_triples r q p hr hq hp (by omega)]
    norm_cast
    refine Finset.card_bij (fun uvw _ => (uvw.2.2, (uvw.2.1, uvw.1))) ?_ ?_ ?_
    · intro ⟨u, v, w⟩ h; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h ⊢; omega
    · intro ⟨u1, v1, w1⟩ _ ⟨u2, v2, w2⟩ _ h; simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2.2 (Prod.ext h.2.1 h.1)
    · intro ⟨w, v, u⟩ h; refine ⟨(u, (v, w)), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h ⊢; omega

/-- Fundamental step identity for pi3: pi3 p q r (m + p) - pi3 p q r m = pi2 q r m. -/
lemma pi3_add_p (p q r : ℕ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (m : ℤ) :
    pi3 p q r (m + (p : ℤ)) - pi3 p q r m = pi2 q r m := by
  by_cases hm : m ≤ 0
  · rw [pi3_eq_zero_of_le p q r hm, pi2_eq_zero_of_le q r hm, sub_zero]
    exact pi3_eq_zero_of_lt p q r hp hq hr (by omega)
  · unfold pi3
    rw [if_neg (by omega), if_neg (by omega)]
    have hdiv : (m + (p : ℤ)).toNat / p = m.toNat / p + 1 := by
      have h1 : (m + (p : ℤ)).toNat = m.toNat + p := by omega
      rw [h1, Nat.add_div_right _ hp]
    rw [hdiv]
    set N := m.toNat / p
    have hsplit : ∑ u ∈ Finset.Icc 1 (N + 1), pi2 q r (m + (p : ℤ) - (p : ℤ) * (u : ℤ)) =
        pi2 q r m + ∑ u ∈ Finset.Icc 1 N, pi2 q r (m - (p : ℤ) * (u : ℤ)) := by
      have h1 : Finset.Icc 1 (N + 1) = insert 1 ((Finset.Icc 1 N).image (· + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]; constructor
        · intro hx
          by_cases hx1 : x = 1
          · left; exact hx1
          · right; exact ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩
        · rintro (rfl | ⟨y, hy, rfl⟩)
          · exact ⟨le_refl 1, Nat.succ_le_succ (Nat.zero_le N)⟩
          · omega
      rw [h1, Finset.sum_insert (by simp)]
      rw [Finset.sum_image (by intro x _ y _ h; simp only at h; omega)]
      congr 1
      · ring_nf
      · refine Finset.sum_congr rfl (fun u _ => ?_)
        congr 1; push_cast; ring
    rw [hsplit]; ring

lemma pi3_add_q (p q r : ℕ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (m : ℤ) :
    pi3 p q r (m + (q : ℤ)) - pi3 p q r m = pi2 p r m := by
  rw [pi3_comm12 p q r hp hq hr (m + q), pi3_comm12 p q r hp hq hr m]
  exact pi3_add_p q p r hq hp hr m

lemma pi3_add_r (p q r : ℕ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (m : ℤ) :
    pi3 p q r (m + (r : ℤ)) - pi3 p q r m = pi2 p q m := by
  rw [pi3_comm13 p q r hp hq hr (m + r), pi3_comm13 p q r hp hq hr m]
  rw [pi2_comm p q m]
  exact pi3_add_p r q p hr hq hp m

end PartitionFunctions

section PrefixSumsAndObjective

/-- Signed prefix sum S(n, A; s, g) = sum_{1 <= u <= A, g | (n - s*u)} u (and negated for A < 0). -/
noncomputable def S_sum (s g : ℕ) (n A : ℤ) : ℤ :=
  if 0 ≤ A then
    ∑ u ∈ Finset.Icc (1 : ℤ) A, if (g : ℤ) ∣ (n - (s : ℤ) * u) then u else 0
  else
    - ∑ u ∈ Finset.Icc (A + 1) (0 : ℤ), if (g : ℤ) ∣ (n - (s : ℤ) * u) then u else 0

/-- Signed hit count D(n, A; s, g) = S(n + s, A + 1) - S(n, A). -/
noncomputable def D_cnt (s g : ℕ) (n A : ℤ) : ℤ :=
  if 0 ≤ A then
    ∑ u ∈ Finset.Icc (0 : ℤ) A, if (g : ℤ) ∣ (n - (s : ℤ) * u) then (1 : ℤ) else 0
  else
    - ∑ u ∈ Finset.Icc (A + 1) (-1 : ℤ), if (g : ℤ) ∣ (n - (s : ℤ) * u) then (1 : ℤ) else 0

lemma S_sum_zero (s g : ℕ) (n : ℤ) : S_sum s g n 0 = 0 := by
  unfold S_sum; simp

lemma S_sum_step (s g : ℕ) (n A : ℤ) :
    S_sum s g n (A + 1) - S_sum s g n A =
      if (g : ℤ) ∣ (n - (s : ℤ) * (A + 1)) then A + 1 else 0 := by
  unfold S_sum
  by_cases hA : 0 ≤ A
  · rw [if_pos (by omega), if_pos hA]
    have hsplit : Finset.Icc (1 : ℤ) (A + 1) = insert (A + 1) (Finset.Icc 1 A) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    ring
  · by_cases hA1 : 0 ≤ A + 1
    · have hAeq : A = -1 := by omega
      subst hAeq
      simp
    · rw [if_neg hA1, if_neg hA]
      have hsplit : Finset.Icc (A + 1) (0 : ℤ) = insert (A + 1) (Finset.Icc (A + 1 + 1) 0) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      ring

lemma S_sum_add_dvd (s g : ℕ) {n t : ℤ} (ht : (g : ℤ) ∣ t) (A : ℤ) :
    S_sum s g (n + t) A = S_sum s g n A := by
  have hiff : ∀ u : ℤ, ((g : ℤ) ∣ (n + t - (s : ℤ) * u)) ↔ ((g : ℤ) ∣ (n - (s : ℤ) * u)) := by
    intro u
    have hrew : n + t - (s : ℤ) * u = (n - (s : ℤ) * u) + t := by ring
    rw [hrew, dvd_add_left ht]
  unfold S_sum
  split_ifs <;> simp [hiff]

lemma D_cnt_step (s g : ℕ) (n A : ℤ) :
    D_cnt s g n (A + 1) - D_cnt s g n A =
      if (g : ℤ) ∣ (n - (s : ℤ) * (A + 1)) then 1 else 0 := by
  unfold D_cnt
  by_cases hA : 0 ≤ A
  · rw [if_pos (by omega), if_pos hA]
    have hsplit : Finset.Icc (0 : ℤ) (A + 1) = insert (A + 1) (Finset.Icc 0 A) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    ring
  · by_cases hA1 : 0 ≤ A + 1
    · have hAeq : A = -1 := by omega
      subst hAeq
      simp only [show (-1 : ℤ) + 1 = 0 by ring, le_refl, ↓reduceIte,
        show ¬ (0 : ℤ) ≤ -1 by omega, Finset.Icc_self, Finset.sum_singleton, mul_zero, sub_zero]
      by_cases hd : (g : ℤ) ∣ n <;> simp [hd]
    · rw [if_neg hA1, if_neg hA]
      have hsplit : Finset.Icc (A + 1) (-1 : ℤ) = insert (A + 1) (Finset.Icc (A + 1 + 1) (-1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      ring

lemma D_cnt_mono (s g : ℕ) (n : ℤ) {A1 A2 : ℤ} (h : A1 ≤ A2) :
    D_cnt s g n A1 ≤ D_cnt s g n A2 := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h)
  have hA2 : A2 = A1 + (k : ℤ) := by linarith
  rw [hA2]
  clear hk hA2 h A2
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := D_cnt_step s g n (A1 + (k : ℤ))
    have h1 : A1 + ((k + 1 : ℕ) : ℤ) = A1 + (k : ℤ) + 1 := by push_cast; ring
    rw [h1]
    split_ifs at hstep <;> linarith

lemma D_cnt_add_dvd (s g : ℕ) {n t : ℤ} (ht : (g : ℤ) ∣ t) (A : ℤ) :
    D_cnt s g (n + t) A = D_cnt s g n A := by
  have hiff : ∀ u : ℤ, ((g : ℤ) ∣ (n + t - (s : ℤ) * u)) ↔ ((g : ℤ) ∣ (n - (s : ℤ) * u)) := by
    intro u
    have hrew : n + t - (s : ℤ) * u = (n - (s : ℤ) * u) + t := by ring
    rw [hrew, dvd_add_left ht]
  unfold D_cnt
  split_ifs <;> simp [hiff]

lemma S_sum_translate (s g : ℕ) (n A : ℤ) :
    S_sum s g (n + (s : ℤ)) (A + 1) - S_sum s g n A = D_cnt s g n A := by
  -- Both sides agree at A = 0 and have the exact same step in A!
  suffices h : ∀ k : ℕ,
      (S_sum s g (n + (s : ℤ)) ((k : ℤ) + 1) - S_sum s g n (k : ℤ) = D_cnt s g n (k : ℤ)) ∧
      (S_sum s g (n + (s : ℤ)) (-(k : ℤ) + 1) - S_sum s g n (-(k : ℤ)) = D_cnt s g n (-(k : ℤ))) by
    by_cases hA : 0 ≤ A
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hA
      rw [hk]; exact (h k).1
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -A by omega)
      have hAeq : A = -(k : ℤ) := by omega
      rw [hAeq]; exact (h k).2
  have hstep_eq : ∀ X : ℤ,
      (S_sum s g (n + (s : ℤ)) (X + 1 + 1) - S_sum s g n (X + 1)) -
      (S_sum s g (n + (s : ℤ)) (X + 1) - S_sum s g n X) =
      D_cnt s g n (X + 1) - D_cnt s g n X := by
    intro X
    have h1 := S_sum_step s g (n + (s : ℤ)) (X + 1)
    have h2 := S_sum_step s g n X
    have h3 := D_cnt_step s g n X
    have hrew : n + (s : ℤ) - (s : ℤ) * (X + 1 + 1) = n - (s : ℤ) * (X + 1) := by ring
    rw [hrew] at h1
    split_ifs at h1 h2 h3 <;> linarith
  have hbase : S_sum s g (n + (s : ℤ)) 1 - S_sum s g n 0 = D_cnt s g n 0 := by
    have h1 := S_sum_step s g (n + (s : ℤ)) 0
    rw [S_sum_zero, zero_add] at h1
    rw [S_sum_zero]
    unfold D_cnt
    have hrew : n + (s : ℤ) - (s : ℤ) * 1 = n - (s : ℤ) * 0 := by ring
    simp only [le_refl, ↓reduceIte, Finset.Icc_self, Finset.sum_singleton]
    rw [hrew] at h1
    split_ifs at h1 ⊢ <;> linarith
  intro k
  induction k with
  | zero => simp [hbase]
  | succ k ih =>
    constructor
    · have hs := hstep_eq (k : ℤ)
      have h1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
      rw [h1]; linarith [ih.1]
    · have hs := hstep_eq (-((k + 1 : ℕ) : ℤ))
      have h1 : -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) := by push_cast; ring
      rw [h1] at hs ⊢
      linarith [ih.2]

/-- Exact sum over one full block of length g when gcd(s, g) = 1. -/
lemma S_sum_add_block (s g : ℕ) (hg : 0 < g) (hcop : Nat.Coprime s g) (n A : ℤ) :
    ∃ r : ℤ, 1 ≤ r ∧ r ≤ (g : ℤ) ∧ (g : ℤ) ∣ (n - (s : ℤ) * (A + r)) ∧
      S_sum s g n (A + (g : ℤ)) - S_sum s g n A = A + r := by
  have hxy := Nat.gcd_eq_gcd_ab s g
  rw [hcop.gcd_eq_one] at hxy
  set x := Nat.gcdA s g
  set y := Nat.gcdB s g
  have hxy1 : (s : ℤ) * x + (g : ℤ) * y = 1 := by exact_mod_cast hxy.symm
  set M := n - (s : ℤ) * A
  set rem := (x * M) % (g : ℤ)
  set r : ℤ := if rem = 0 then (g : ℤ) else rem
  have hrem_nn : 0 ≤ rem := Int.emod_nonneg _ (by omega)
  have hrem_lt : rem < (g : ℤ) := Int.emod_lt_of_pos _ (by omega)
  have hr1 : 1 ≤ r := by dsimp only [r]; split_ifs <;> omega
  have hrg : r ≤ (g : ℤ) := by dsimp only [r]; split_ifs <;> omega
  have hr_dvd : (g : ℤ) ∣ (n - (s : ℤ) * (A + r)) := by
    have hr_mod : r ≡ x * M [ZMOD (g : ℤ)] := by
      dsimp only [r]; split_ifs with hz
      · rw [Int.ModEq, Int.emod_self]; exact hz.symm
      · rw [Int.ModEq, Int.emod_emod]
    have h1 : (s : ℤ) * r ≡ (s : ℤ) * (x * M) [ZMOD (g : ℤ)] := hr_mod.mul_left (s : ℤ)
    have h2 : (g : ℤ) ∣ ((s : ℤ) * (x * M) - (s : ℤ) * r) := Int.ModEq.dvd h1
    have h3 : (g : ℤ) ∣ (M - (s : ℤ) * (x * M)) := ⟨y * M, by
      calc M - (s : ℤ) * (x * M) = (1 - (s : ℤ) * x) * M := by ring
        _ = ((g : ℤ) * y) * M := by rw [show 1 - (s : ℤ) * x = (g : ℤ) * y by linarith]
        _ = (g : ℤ) * (y * M) := by ring⟩
    have h4 := dvd_add h3 h2
    have h5 : M - (s : ℤ) * (x * M) + ((s : ℤ) * (x * M) - (s : ℤ) * r) = n - (s : ℤ) * (A + r) := by
      dsimp only [M]; ring
    rwa [h5] at h4
  -- Uniqueness of r in [1, g]
  have hr_uniq : ∀ j : ℤ, 1 ≤ j → j ≤ (g : ℤ) → (g : ℤ) ∣ (n - (s : ℤ) * (A + j)) → j = r := by
    intro j hj1 hjg hjd
    have hdiff : (g : ℤ) ∣ (s : ℤ) * (j - r) := by
      have h1 := dvd_sub hr_dvd hjd
      have h2 : n - (s : ℤ) * (A + r) - (n - (s : ℤ) * (A + j)) = (s : ℤ) * (j - r) := by ring
      rwa [h2] at h1
    have hcop_z : IsCoprime (g : ℤ) (s : ℤ) := (Nat.coprime_comm.1 hcop).isCoprime
    have hd2 : (g : ℤ) ∣ (j - r) := hcop_z.dvd_of_dvd_mul_left hdiff
    obtain ⟨k, hk⟩ := hd2
    have hk0 : k = 0 := by
      by_contra hne
      have hgz : (0 : ℤ) ≤ (g : ℤ) := Int.natCast_nonneg g
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (g : ℤ) * k ≤ (g : ℤ) * (-1) := mul_le_mul_of_nonneg_left (by omega) hgz
        omega
      · have : (g : ℤ) * 1 ≤ (g : ℤ) * k := mul_le_mul_of_nonneg_left (by omega) hgz
        omega
    subst hk0; omega
  -- Telescope S_sum s g n (A + g) - S_sum s g n A as sum over j in Icc 1 g
  have htelesc : ∀ k : ℕ, S_sum s g n (A + (k : ℤ)) - S_sum s g n A =
      ∑ j ∈ Finset.Icc (1 : ℤ) (k : ℤ), if (g : ℤ) ∣ (n - (s : ℤ) * (A + j)) then A + j else 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := S_sum_step s g n (A + (k : ℤ))
      have h1 : A + ((k + 1 : ℕ) : ℤ) = A + (k : ℤ) + 1 := by push_cast; ring
      rw [h1]
      have hsplit : Finset.Icc (1 : ℤ) (((k + 1 : ℕ) : ℤ)) =
          insert (((k + 1 : ℕ) : ℤ)) (Finset.Icc 1 (k : ℤ)) := by
        ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      rw [← h1] at hstep ⊢
      linarith [ih, hstep]
  refine ⟨r, hr1, hrg, hr_dvd, ?_⟩
  rw [htelesc g]
  rw [Finset.sum_eq_single r]
  · rw [if_pos hr_dvd]
  · intro j hj hne
    rw [Finset.mem_Icc] at hj
    rw [if_neg (fun hd => hne (hr_uniq j hj.1 hj.2 hd))]
  · intro hnot; exact absurd (Finset.mem_Icc.2 ⟨hr1, hrg⟩) hnot

/-- Exact sum over s blocks of length g when gcd(s, g) = 1. -/
lemma S_sum_add_mul_block (s g : ℕ) (hg : 0 < g) (hcop : Nat.Coprime s g) (n A : ℤ)
    (r : ℤ) (hr1 : 1 ≤ r) (hrg : r ≤ (g : ℤ)) (hr_dvd : (g : ℤ) ∣ (n - (s : ℤ) * (A + r))) (k : ℕ) :
    2 * (S_sum s g n (A + (k : ℤ) * (g : ℤ)) - S_sum s g n A) =
      2 * (k : ℤ) * (A + r) + (k : ℤ) * ((k : ℤ) - 1) * (g : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : A + ((k + 1 : ℕ) : ℤ) * (g : ℤ) = (A + (k : ℤ) * (g : ℤ)) + (g : ℤ) := by
      push_cast; ring
    rw [hstep]
    obtain ⟨r', hr'1, hr'g, hr'_dvd, hblk⟩ :=
      S_sum_add_block s g hg hcop n (A + (k : ℤ) * (g : ℤ))
    -- Note r' = r by uniqueness!
    have hr_dvd' : (g : ℤ) ∣ (n - (s : ℤ) * (A + (k : ℤ) * (g : ℤ) + r)) := by
      have hrew : n - (s : ℤ) * (A + (k : ℤ) * (g : ℤ) + r) =
          (n - (s : ℤ) * (A + r)) - (g : ℤ) * ((s : ℤ) * (k : ℤ)) := by ring
      rw [hrew]
      exact dvd_sub hr_dvd (dvd_mul_right _ _)
    have hrr' : r' = r := by
      have hdiff : (g : ℤ) ∣ (s : ℤ) * (r' - r) := by
        have h1 := dvd_sub hr_dvd' hr'_dvd
        have h2 : n - (s : ℤ) * (A + (k : ℤ) * (g : ℤ) + r) -
            (n - (s : ℤ) * (A + (k : ℤ) * (g : ℤ) + r')) = (s : ℤ) * (r' - r) := by ring
        rwa [h2] at h1
      have hcop_z : IsCoprime (g : ℤ) (s : ℤ) := (Nat.coprime_comm.1 hcop).isCoprime
      obtain ⟨t, ht⟩ := hcop_z.dvd_of_dvd_mul_left hdiff
      have ht0 : t = 0 := by
        by_contra hne
        have hgz : (0 : ℤ) ≤ (g : ℤ) := Int.natCast_nonneg g
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (g : ℤ) * t ≤ (g : ℤ) * (-1) := mul_le_mul_of_nonneg_left (by omega) hgz
          omega
        · have : (g : ℤ) * 1 ≤ (g : ℤ) * t := mul_le_mul_of_nonneg_left (by omega) hgz
          omega
      subst ht0; omega
    rw [hrr'] at hblk
    have h1 : S_sum s g n (A + (k : ℤ) * (g : ℤ) + (g : ℤ)) - S_sum s g n A =
        (S_sum s g n (A + (k : ℤ) * (g : ℤ) + (g : ℤ)) - S_sum s g n (A + (k : ℤ) * (g : ℤ))) +
        (S_sum s g n (A + (k : ℤ) * (g : ℤ)) - S_sum s g n A) := by ring
    rw [h1, mul_add, hblk, ih]
    push_cast; ring

/-- The core objective function F(n; A, B, C). -/
noncomputable def F_obj (p q r : ℕ) (n A B C : ℤ) : ℤ :=
  S_sum p (Nat.gcd q r) n A + S_sum q (Nat.gcd p r) n B + S_sum r (Nat.gcd p q) n C +
    pi3 p q r (n - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C)

lemma F_step_A (p q r : ℕ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (n A B C : ℤ) :
    F_obj p q r n (A + 1) B C - F_obj p q r n A B C =
      (if (Nat.gcd q r : ℤ) ∣ (n - (p : ℤ) * (A + 1) - (q : ℤ) * B - (r : ℤ) * C) then A + 1 else 0) -
        pi2 q r (n - (p : ℤ) * (A + 1) - (q : ℤ) * B - (r : ℤ) * C) := by
  unfold F_obj
  have hS := S_sum_step p (Nat.gcd q r) n A
  have hpi := pi3_add_p p q r hp hq hr (n - (p : ℤ) * (A + 1) - (q : ℤ) * B - (r : ℤ) * C)
  have hrew : n - (p : ℤ) * (A + 1) - (q : ℤ) * B - (r : ℤ) * C + (p : ℤ) =
      n - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C := by ring
  rw [hrew] at hpi
  have hdvd_iff : ((Nat.gcd q r : ℤ) ∣ (n - (p : ℤ) * (A + 1))) ↔
      ((Nat.gcd q r : ℤ) ∣ (n - (p : ℤ) * (A + 1) - (q : ℤ) * B - (r : ℤ) * C)) := by
    have hq_d : (Nat.gcd q r : ℤ) ∣ (q : ℤ) := Int.ofNat_dvd.2 (Nat.gcd_dvd_left q r)
    have hr_d : (Nat.gcd q r : ℤ) ∣ (r : ℤ) := Int.ofNat_dvd.2 (Nat.gcd_dvd_right q r)
    have hqr_d : (Nat.gcd q r : ℤ) ∣ ((q : ℤ) * B + (r : ℤ) * C) :=
      dvd_add (dvd_mul_of_dvd_left hq_d B) (dvd_mul_of_dvd_left hr_d C)
    have hsplit : n - (p : ℤ) * (A + 1) =
        (n - (p : ℤ) * (A + 1) - (q : ℤ) * B - (r : ℤ) * C) + ((q : ℤ) * B + (r : ℤ) * C) := by ring
    conv_lhs => rw [hsplit]
    exact dvd_add_left hqr_d
  rw [if_congr hdvd_iff rfl rfl] at hS
  linarith

lemma F_step_B (p q r : ℕ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (n A B C : ℤ) :
    F_obj p q r n A (B + 1) C - F_obj p q r n A B C =
      (if (Nat.gcd p r : ℤ) ∣ (n - (p : ℤ) * A - (q : ℤ) * (B + 1) - (r : ℤ) * C) then B + 1 else 0) -
        pi2 p r (n - (p : ℤ) * A - (q : ℤ) * (B + 1) - (r : ℤ) * C) := by
  unfold F_obj
  have hS := S_sum_step q (Nat.gcd p r) n B
  have hpi := pi3_add_q p q r hp hq hr (n - (p : ℤ) * A - (q : ℤ) * (B + 1) - (r : ℤ) * C)
  have hrew : n - (p : ℤ) * A - (q : ℤ) * (B + 1) - (r : ℤ) * C + (q : ℤ) =
      n - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C := by ring
  rw [hrew] at hpi
  have hdvd_iff : ((Nat.gcd p r : ℤ) ∣ (n - (q : ℤ) * (B + 1))) ↔
      ((Nat.gcd p r : ℤ) ∣ (n - (p : ℤ) * A - (q : ℤ) * (B + 1) - (r : ℤ) * C)) := by
    have hp_d : (Nat.gcd p r : ℤ) ∣ (p : ℤ) := Int.ofNat_dvd.2 (Nat.gcd_dvd_left p r)
    have hr_d : (Nat.gcd p r : ℤ) ∣ (r : ℤ) := Int.ofNat_dvd.2 (Nat.gcd_dvd_right p r)
    have hpr_d : (Nat.gcd p r : ℤ) ∣ ((p : ℤ) * A + (r : ℤ) * C) :=
      dvd_add (dvd_mul_of_dvd_left hp_d A) (dvd_mul_of_dvd_left hr_d C)
    have hsplit : n - (q : ℤ) * (B + 1) =
        (n - (p : ℤ) * A - (q : ℤ) * (B + 1) - (r : ℤ) * C) + ((p : ℤ) * A + (r : ℤ) * C) := by ring
    conv_lhs => rw [hsplit]
    exact dvd_add_left hpr_d
  rw [if_congr hdvd_iff rfl rfl] at hS
  linarith

lemma F_step_C (p q r : ℕ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (n A B C : ℤ) :
    F_obj p q r n A B (C + 1) - F_obj p q r n A B C =
      (if (Nat.gcd p q : ℤ) ∣ (n - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * (C + 1)) then C + 1 else 0) -
        pi2 p q (n - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * (C + 1)) := by
  unfold F_obj
  have hS := S_sum_step r (Nat.gcd p q) n C
  have hpi := pi3_add_r p q r hp hq hr (n - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * (C + 1))
  have hrew : n - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * (C + 1) + (r : ℤ) =
      n - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C := by ring
  rw [hrew] at hpi
  have hdvd_iff : ((Nat.gcd p q : ℤ) ∣ (n - (r : ℤ) * (C + 1))) ↔
      ((Nat.gcd p q : ℤ) ∣ (n - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * (C + 1))) := by
    have hp_d : (Nat.gcd p q : ℤ) ∣ (p : ℤ) := Int.ofNat_dvd.2 (Nat.gcd_dvd_left p q)
    have hq_d : (Nat.gcd p q : ℤ) ∣ (q : ℤ) := Int.ofNat_dvd.2 (Nat.gcd_dvd_right p q)
    have hpq_d : (Nat.gcd p q : ℤ) ∣ ((p : ℤ) * A + (q : ℤ) * B) :=
      dvd_add (dvd_mul_of_dvd_left hp_d A) (dvd_mul_of_dvd_left hq_d B)
    have hsplit : n - (r : ℤ) * (C + 1) =
        (n - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * (C + 1)) + ((p : ℤ) * A + (q : ℤ) * B) := by ring
    conv_lhs => rw [hsplit]
    exact dvd_add_left hpq_d
  rw [if_congr hdvd_iff rfl rfl] at hS
  linarith

lemma F_trans_p (p q r : ℕ) (n A B C : ℤ) :
    F_obj p q r (n + (p : ℤ)) (A + 1) B C - F_obj p q r n A B C = D_cnt p (Nat.gcd q r) n A := by
  unfold F_obj
  have h1 := S_sum_translate p (Nat.gcd q r) n A
  have h2 := S_sum_add_dvd q (Nat.gcd p r) (Int.ofNat_dvd.2 (Nat.gcd_dvd_left p r)) B (n := n)
  have h3 := S_sum_add_dvd r (Nat.gcd p q) (Int.ofNat_dvd.2 (Nat.gcd_dvd_left p q)) C (n := n)
  have hm : n + (p : ℤ) - (p : ℤ) * (A + 1) - (q : ℤ) * B - (r : ℤ) * C =
      n - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C := by ring
  rw [hm, h2, h3]
  linarith

lemma F_trans_q (p q r : ℕ) (n A B C : ℤ) :
    F_obj p q r (n + (q : ℤ)) A (B + 1) C - F_obj p q r n A B C = D_cnt q (Nat.gcd p r) n B := by
  unfold F_obj
  have h1 := S_sum_add_dvd p (Nat.gcd q r) (Int.ofNat_dvd.2 (Nat.gcd_dvd_left q r)) A (n := n)
  have h2 := S_sum_translate q (Nat.gcd p r) n B
  have h3 := S_sum_add_dvd r (Nat.gcd p q) (Int.ofNat_dvd.2 (Nat.gcd_dvd_right p q)) C (n := n)
  have hm : n + (q : ℤ) - (p : ℤ) * A - (q : ℤ) * (B + 1) - (r : ℤ) * C =
      n - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C := by ring
  rw [hm, h1, h3]
  linarith

lemma F_trans_r (p q r : ℕ) (n A B C : ℤ) :
    F_obj p q r (n + (r : ℤ)) A B (C + 1) - F_obj p q r n A B C = D_cnt r (Nat.gcd p q) n C := by
  unfold F_obj
  have h1 := S_sum_add_dvd p (Nat.gcd q r) (Int.ofNat_dvd.2 (Nat.gcd_dvd_right q r)) A (n := n)
  have h2 := S_sum_add_dvd q (Nat.gcd p r) (Int.ofNat_dvd.2 (Nat.gcd_dvd_right p r)) B (n := n)
  have h3 := S_sum_translate r (Nat.gcd p q) n C
  have hm : n + (r : ℤ) - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * (C + 1) =
      n - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C := by ring
  rw [hm, h1, h2]
  linarith

lemma F_trans_qr (p q r : ℕ) (n A B C : ℤ) :
    F_obj p q r (n + (q : ℤ) + (r : ℤ)) A (B + 1) (C + 1) - F_obj p q r n A B C =
      D_cnt q (Nat.gcd p r) n B + D_cnt r (Nat.gcd p q) n C := by
  have h1 := F_trans_q p q r n A B C
  have h2 := F_trans_r p q r (n + (q : ℤ)) A (B + 1) C
  have h3 := D_cnt_add_dvd r (Nat.gcd p q) (Int.ofNat_dvd.2 (Nat.gcd_dvd_right p q)) C (n := n)
  rw [h3] at h2
  linarith

lemma F_trans_L (p q r : ℕ) (n A B C : ℤ) :
    F_obj p q r (n + (p : ℤ) + (q : ℤ) + (r : ℤ)) (A + 1) (B + 1) (C + 1) - F_obj p q r n A B C =
      D_cnt p (Nat.gcd q r) n A + D_cnt q (Nat.gcd p r) n B + D_cnt r (Nat.gcd p q) n C := by
  have h1 := F_trans_p p q r n A B C
  have h2 := F_trans_qr p q r (n + (p : ℤ)) (A + 1) B C
  have h3 := D_cnt_add_dvd q (Nat.gcd p r) (Int.ofNat_dvd.2 (Nat.gcd_dvd_left p r)) B (n := n)
  have h4 := D_cnt_add_dvd r (Nat.gcd p q) (Int.ofNat_dvd.2 (Nat.gcd_dvd_left p q)) C (n := n)
  rw [h3, h4] at h2
  have hrew : n + (p : ℤ) + (q : ℤ) + (r : ℤ) = (n + (p : ℤ)) + (q : ℤ) + (r : ℤ) := by ring
  rw [hrew]
  linarith

/-- Residue r_s(m) in [1, g] satisfying s * r_s(m) ≡ m (mod g) when gcd(s, g) = 1. -/
def resBlock (s g : ℕ) (m : ℤ) : ℤ :=
  let rem := (Nat.gcdA s g * m) % (g : ℤ)
  if rem = 0 then (g : ℤ) else rem

lemma resBlock_spec (s g : ℕ) (hg : 0 < g) (hcop : Nat.Coprime s g) (m : ℤ) :
    1 ≤ resBlock s g m ∧ resBlock s g m ≤ (g : ℤ) ∧
      (g : ℤ) ∣ (m - (s : ℤ) * resBlock s g m) := by
  unfold resBlock
  set x := Nat.gcdA s g
  set y := Nat.gcdB s g
  have hxy := Nat.gcd_eq_gcd_ab s g
  rw [hcop.gcd_eq_one] at hxy
  have hxy1 : (s : ℤ) * x + (g : ℤ) * y = 1 := by exact_mod_cast hxy.symm
  set rem := (x * m) % (g : ℤ)
  have hrem_nn : 0 ≤ rem := Int.emod_nonneg _ (by omega)
  have hrem_lt : rem < (g : ℤ) := Int.emod_lt_of_pos _ (by omega)
  refine ⟨by dsimp only; split_ifs <;> omega, by dsimp only; split_ifs <;> omega, ?_⟩
  have hr_mod : (if rem = 0 then (g : ℤ) else rem) ≡ x * m [ZMOD (g : ℤ)] := by
    split_ifs with hz
    · rw [Int.ModEq, Int.emod_self]; exact hz.symm
    · rw [Int.ModEq, Int.emod_emod]
  have h1 : (s : ℤ) * (if rem = 0 then (g : ℤ) else rem) ≡ (s : ℤ) * (x * m) [ZMOD (g : ℤ)] :=
    hr_mod.mul_left (s : ℤ)
  have h2 : (g : ℤ) ∣ ((s : ℤ) * (x * m) - (s : ℤ) * (if rem = 0 then (g : ℤ) else rem)) :=
    Int.ModEq.dvd h1
  have h3 : (g : ℤ) ∣ (m - (s : ℤ) * (x * m)) := ⟨y * m, by
    calc m - (s : ℤ) * (x * m) = (1 - (s : ℤ) * x) * m := by ring
      _ = ((g : ℤ) * y) * m := by rw [show 1 - (s : ℤ) * x = (g : ℤ) * y by linarith]
      _ = (g : ℤ) * (y * m) := by ring⟩
  have h4 := dvd_add h3 h2
  have h5 : m - (s : ℤ) * (x * m) + ((s : ℤ) * (x * m) - (s : ℤ) * (if rem = 0 then (g : ℤ) else rem)) =
      m - (s : ℤ) * (if rem = 0 then (g : ℤ) else rem) := by ring
  rwa [h5] at h4

lemma resBlock_unique (s g : ℕ) (hcop : Nat.Coprime s g) (m r1 r2 : ℤ)
    (h1l : 1 ≤ r1) (h1u : r1 ≤ (g : ℤ)) (hd1 : (g : ℤ) ∣ (m - (s : ℤ) * r1))
    (h2l : 1 ≤ r2) (h2u : r2 ≤ (g : ℤ)) (hd2 : (g : ℤ) ∣ (m - (s : ℤ) * r2)) : r1 = r2 := by
  have hdiff : (g : ℤ) ∣ (s : ℤ) * (r1 - r2) := by
    have h1 := dvd_sub hd2 hd1
    have h2 : m - (s : ℤ) * r2 - (m - (s : ℤ) * r1) = (s : ℤ) * (r1 - r2) := by ring
    rwa [h2] at h1
  have hcop_z : IsCoprime (g : ℤ) (s : ℤ) := (Nat.coprime_comm.1 hcop).isCoprime
  obtain ⟨t, ht⟩ := hcop_z.dvd_of_dvd_mul_left hdiff
  have ht0 : t = 0 := by
    by_contra hne
    have hgz : (0 : ℤ) ≤ (g : ℤ) := Int.natCast_nonneg g
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (g : ℤ) * t ≤ (g : ℤ) * (-1) := mul_le_mul_of_nonneg_left (by omega) hgz
      omega
    · have : (g : ℤ) * 1 ≤ (g : ℤ) * t := mul_le_mul_of_nonneg_left (by omega) hgz
      omega
  subst ht0; omega

lemma resBlock_add_dvd (s g : ℕ) (hg : 0 < g) (hcop : Nat.Coprime s g) {m t : ℤ}
    (ht : (g : ℤ) ∣ t) : resBlock s g (m + t) = resBlock s g m := by
  have hs1 := resBlock_spec s g hg hcop (m + t)
  have hs2 := resBlock_spec s g hg hcop m
  have hd : (g : ℤ) ∣ (m - (s : ℤ) * resBlock s g (m + t)) := by
    have h1 := dvd_sub hs1.2.2 ht
    have h2 : m + t - (s : ℤ) * resBlock s g (m + t) - t = m - (s : ℤ) * resBlock s g (m + t) := by ring
    rwa [h2] at h1
  exact resBlock_unique s g hcop m _ _ hs1.1 hs1.2.1 hd hs2.1 hs2.2.1 hs2.2.2

lemma resBlock_add_s (s g : ℕ) (hg : 0 < g) (hcop : Nat.Coprime s g) (m : ℤ) :
    resBlock s g (m + (s : ℤ)) - resBlock s g m =
      if (g : ℤ) ∣ m then 1 - (g : ℤ) else 1 := by
  have hs := resBlock_spec s g hg hcop m
  have hs' := resBlock_spec s g hg hcop (m + (s : ℤ))
  by_cases hgd : (g : ℤ) ∣ m
  · rw [if_pos hgd]
    have hrm : resBlock s g m = (g : ℤ) := by
      refine resBlock_unique s g hcop m (resBlock s g m) (g : ℤ) hs.1 hs.2.1 hs.2.2 (by omega) (le_refl _) ?_
      exact dvd_sub hgd (dvd_mul_left _ _)
    have hrm' : resBlock s g (m + (s : ℤ)) = 1 := by
      refine resBlock_unique s g hcop (m + (s : ℤ)) (resBlock s g (m + (s : ℤ))) 1
        hs'.1 hs'.2.1 hs'.2.2 (le_refl 1) (by omega) ?_
      have hrew : m + (s : ℤ) - (s : ℤ) * 1 = m := by ring
      rw [hrew]; exact hgd
    omega
  · rw [if_neg hgd]
    have hlt : resBlock s g m < (g : ℤ) := by
      by_contra hge
      have heq : resBlock s g m = (g : ℤ) := by omega
      apply hgd
      have h1 := hs.2.2
      rw [heq] at h1
      have h2 := dvd_add h1 (dvd_mul_left (g : ℤ) (s : ℤ))
      have h3 : m - (s : ℤ) * (g : ℤ) + (s : ℤ) * (g : ℤ) = m := by ring
      rwa [h3] at h2
    have hrm' : resBlock s g (m + (s : ℤ)) = resBlock s g m + 1 := by
      refine resBlock_unique s g hcop (m + (s : ℤ)) (resBlock s g (m + (s : ℤ))) (resBlock s g m + 1)
        hs'.1 hs'.2.1 hs'.2.2 (by omega) (by omega) ?_
      have hrew : m + (s : ℤ) - (s : ℤ) * (resBlock s g m + 1) = m - (s : ℤ) * resBlock s g m := by ring
      rw [hrew]; exact hs.2.2
    omega

lemma sum_resBlock_period (s g : ℕ) (hg : 0 < g) (hcop : Nat.Coprime s g) :
    2 * (∑ m ∈ Finset.Icc (1 : ℤ) (g : ℤ), resBlock s g m) = (g : ℤ) * ((g : ℤ) + 1) := by
  have hbij : ∑ m ∈ Finset.Icc (1 : ℤ) (g : ℤ), resBlock s g m =
      ∑ r ∈ Finset.Icc (1 : ℤ) (g : ℤ), r := by
    refine Finset.sum_bij (fun m _ => resBlock s g m) ?_ ?_ ?_ ?_
    · intro m _
      have hs := resBlock_spec s g hg hcop m
      exact Finset.mem_Icc.2 ⟨hs.1, hs.2.1⟩
    · intro m1 hm1 m2 hm2 heq
      rw [Finset.mem_Icc] at hm1 hm2
      have h1 := (resBlock_spec s g hg hcop m1).2.2
      have h2 := (resBlock_spec s g hg hcop m2).2.2
      rw [heq] at h1
      have hd : (g : ℤ) ∣ (m1 - m2) := by
        have h3 := dvd_sub h1 h2
        have h4 : m1 - (s : ℤ) * resBlock s g m2 - (m2 - (s : ℤ) * resBlock s g m2) = m1 - m2 := by ring
        rwa [h4] at h3
      obtain ⟨k, hk⟩ := hd
      have hk0 : k = 0 := by
        by_contra hne
        have hgz : (0 : ℤ) ≤ (g : ℤ) := Int.natCast_nonneg g
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (g : ℤ) * k ≤ (g : ℤ) * (-1) := mul_le_mul_of_nonneg_left (by omega) hgz
          omega
        · have : (g : ℤ) * 1 ≤ (g : ℤ) * k := mul_le_mul_of_nonneg_left (by omega) hgz
          omega
      subst hk0; omega
    · intro r hr
      rw [Finset.mem_Icc] at hr
      set rem := ((s : ℤ) * r) % (g : ℤ)
      set m : ℤ := if rem = 0 then (g : ℤ) else rem
      have hrem_nn : 0 ≤ rem := Int.emod_nonneg _ (by omega)
      have hrem_lt : rem < (g : ℤ) := Int.emod_lt_of_pos _ (by omega)
      have hm1 : 1 ≤ m := by dsimp only [m]; split_ifs <;> omega
      have hmg : m ≤ (g : ℤ) := by dsimp only [m]; split_ifs <;> omega
      have hmd : (g : ℤ) ∣ (m - (s : ℤ) * r) := by
        have hmod : m ≡ (s : ℤ) * r [ZMOD (g : ℤ)] := by
          dsimp only [m]; split_ifs with hz
          · rw [Int.ModEq, Int.emod_self]; exact hz.symm
          · rw [Int.ModEq, Int.emod_emod]
        exact Int.ModEq.dvd hmod.symm
      refine ⟨m, Finset.mem_Icc.2 ⟨hm1, hmg⟩, ?_⟩
      have hs := resBlock_spec s g hg hcop m
      exact resBlock_unique s g hcop m _ _ hs.1 hs.2.1 hs.2.2 hr.1 hr.2 hmd
    · intro _ _; rfl
  rw [hbij]
  clear hbij hcop hg
  induction g with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc (1 : ℤ) (((k + 1 : ℕ) : ℤ)) =
        insert (((k + 1 : ℕ) : ℤ)) (Finset.Icc 1 (k : ℤ)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    push_cast at ih ⊢
    linarith

lemma sum_resBlock_mul_period (s g : ℕ) (hg : 0 < g) (hcop : Nat.Coprime s g) (K : ℕ) :
    2 * (∑ m ∈ Finset.Icc (1 : ℤ) ((K * g : ℕ) : ℤ), resBlock s g m) =
      (K : ℤ) * (g : ℤ) * ((g : ℤ) + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hKg : (((K + 1) * g : ℕ) : ℤ) = ((K * g : ℕ) : ℤ) + (g : ℤ) := by push_cast; ring
    have hsplit : Finset.Icc (1 : ℤ) ((((K + 1) * g : ℕ) : ℤ)) =
        Finset.Icc (1 : ℤ) ((K * g : ℕ) : ℤ) ∪
        Finset.Icc (((K * g : ℕ) : ℤ) + 1) ((((K + 1) * g : ℕ) : ℤ)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc (1 : ℤ) ((K * g : ℕ) : ℤ))
        (Finset.Icc (((K * g : ℕ) : ℤ) + 1) ((((K + 1) * g : ℕ) : ℤ))) := by
      rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj, mul_add, ih]
    have hshift : ∑ m ∈ Finset.Icc (((K * g : ℕ) : ℤ) + 1) ((((K + 1) * g : ℕ) : ℤ)), resBlock s g m =
        ∑ m ∈ Finset.Icc (1 : ℤ) (g : ℤ), resBlock s g m := by
      refine Finset.sum_bij (fun m _ => m - ((K * g : ℕ) : ℤ)) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
      · intro m1 _ m2 _ h; omega
      · intro m hm; refine ⟨m + ((K * g : ℕ) : ℤ), ?_, by ring⟩
        simp only [Finset.mem_Icc] at hm ⊢; omega
      · intro m _
        have hd : (g : ℤ) ∣ ((K * g : ℕ) : ℤ) := Int.ofNat_dvd.2 (dvd_mul_left g K)
        have hrew : m = (m - ((K * g : ℕ) : ℤ)) + ((K * g : ℕ) : ℤ) := by ring
        conv_lhs => rw [hrew]
        exact resBlock_add_dvd s g hg hcop hd
    rw [hshift, sum_resBlock_period s g hg hcop]
    push_cast; ring

/-- Helper: Bezout decomposition for gcd(gcd(p, q), r) = 1. -/
lemma bezout_three (p q r : ℕ) (hcop : Nat.gcd (Nat.gcd p q) r = 1) :
    ∃ (a1 b1 c1 a2 b2 c2 : ℕ),
      (a1 : ℤ) * (p : ℤ) + (b1 : ℤ) * (q : ℤ) + (c1 : ℤ) * (r : ℤ) =
      1 + (a2 : ℤ) * (p : ℤ) + (b2 : ℤ) * (q : ℤ) + (c2 : ℤ) * (r : ℤ) := by
  have h1 := Nat.gcd_eq_gcd_ab p q
  have h2 := Nat.gcd_eq_gcd_ab (Nat.gcd p q) r
  rw [hcop] at h2
  set u := Nat.gcdA (Nat.gcd p q) r * Nat.gcdA p q
  set v := Nat.gcdA (Nat.gcd p q) r * Nat.gcdB p q
  set w := Nat.gcdB (Nat.gcd p q) r
  have hlin : u * (p : ℤ) + v * (q : ℤ) + w * (r : ℤ) = 1 := by
    dsimp only [u, v, w]
    have h2' : ((Nat.gcd p q : ℕ) : ℤ) * Nat.gcdA (Nat.gcd p q) r + (r : ℤ) * Nat.gcdB (Nat.gcd p q) r = 1 := by
      exact_mod_cast h2.symm
    rw [h1] at h2'
    linarith
  refine ⟨u.toNat, v.toNat, w.toNat, (-u).toNat, (-v).toNat, (-w).toNat, ?_⟩
  have hu : (u.toNat : ℤ) - ((-u).toNat : ℤ) = u := by omega
  have hv : (v.toNat : ℤ) - ((-v).toNat : ℤ) = v := by omega
  have hw : (w.toNat : ℤ) - ((-w).toNat : ℤ) = w := by omega
  have hcomb : ((u.toNat : ℤ) - ((-u).toNat : ℤ)) * (p : ℤ) +
      ((v.toNat : ℤ) - ((-v).toNat : ℤ)) * (q : ℤ) +
      ((w.toNat : ℤ) - ((-w).toNat : ℤ)) * (r : ℤ) = 1 := by rw [hu, hv, hw]; exact hlin
  linarith

/-- Box-counting sum identity: sum_{x=1}^{pqr} 2*(pi3(x+pqr) - pi3(x)) = pqr*(2*pqr - p - q - r + 1). -/
lemma pi3_shift_pqr_sum_lhs (p q r : ℕ) (hp : 0 < p) (hpq : p < q) (hqr : q < r)
    (hcop : Nat.gcd (Nat.gcd p q) r = 1) :
    ∑ x ∈ Finset.Icc (1 : ℤ) ((p * q * r : ℕ) : ℤ),
      2 * (pi3 p q r (x + ((p * q * r : ℕ) : ℤ)) - pi3 p q r x) =
    ((p * q * r : ℕ) : ℤ) * (2 * ((p * q * r : ℕ) : ℤ) - (p : ℤ) - (q : ℤ) - (r : ℤ) + 1) := by
  have hq : 0 < q := by omega
  have hr : 0 < r := by omega
  set N := p * q * r
  have hN_pos : 0 < N := Nat.mul_pos (Nat.mul_pos hp hq) hr
  have hbez := bezout_three p q r hcop
  set B := (Finset.Icc 1 (q * r)) ×ˢ ((Finset.Icc 1 (p * r)) ×ˢ (Finset.Icc 1 (p * q)))
  set f : ℕ × (ℕ × ℕ) → ℕ := fun t => p * t.1 + q * t.2.1 + r * t.2.2
  have hB_card : B.card = N * N := by
    simp only [B, Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel]
    dsimp only [N]; ring
  set L := p + q + r
  have hT_eq : ∀ K : ℕ, (∑ x ∈ Finset.Icc (1 : ℤ) (K : ℤ), pi3 p q r x) =
      (((Finset.Icc 1 K) ×ˢ ((Finset.Icc 1 K) ×ˢ (Finset.Icc 1 K))).filter (fun t => f t ≤ K)).card := by
    intro K
    have h1 : ∑ x ∈ Finset.Icc (1 : ℤ) (K : ℤ), pi3 p q r x =
        ∑ m ∈ Finset.Icc 1 K,
          ((((Finset.Icc 1 K) ×ˢ ((Finset.Icc 1 K) ×ˢ (Finset.Icc 1 K))).filter
            (fun t => f t = m)).card : ℤ) := by
      refine Finset.sum_bij (fun x _ => x.toNat) ?_ ?_ ?_ ?_
      · intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
      · intro x1 hx1 x2 hx2 h; simp only [Finset.mem_Icc] at hx1 hx2; omega
      · intro m hm; refine ⟨(m : ℤ), ?_, by simp⟩; simp only [Finset.mem_Icc] at hm ⊢; omega
      · intro x hx
        simp only [Finset.mem_Icc] at hx
        rw [pi3_eq_card_triples p q r hp hq hr (by omega)]
        norm_cast
        refine Finset.card_bij (fun t _ => t) ?_ ?_ ?_
        · intro ⟨u, v, w⟩ h
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h ⊢
          exact ⟨⟨⟨h.1.1.1, by omega⟩, ⟨h.1.2.1.1, by omega⟩, ⟨h.1.2.2.1, by omega⟩⟩, h.2⟩
        · intro _ _ _ _ h; exact h
        · intro ⟨u, v, w⟩ h
          simp only [f, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h
          have hu : u ≤ p * u := Nat.le_mul_of_pos_left u hp
          have hv : v ≤ q * v := Nat.le_mul_of_pos_left v hq
          have hw : w ≤ r * w := Nat.le_mul_of_pos_left w hr
          refine ⟨(u, (v, w)), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
          exact ⟨⟨⟨h.1.1.1, by omega⟩, ⟨h.1.2.1.1, by omega⟩, ⟨h.1.2.2.1, by omega⟩⟩, h.2⟩
    rw [h1]
    norm_cast
    rw [← Finset.card_biUnion]
    · congr 1
      ext ⟨u, v, w⟩
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      constructor
      · rintro ⟨m, ⟨_, hmK⟩, hmem, hfm⟩; exact ⟨hmem, by omega⟩
      · rintro ⟨hmem, hle⟩
        refine ⟨f (u, (v, w)), ⟨?_, hle⟩, hmem, rfl⟩
        dsimp only [f]
        have : p ≤ p * u := Nat.le_mul_of_pos_right p hmem.1.1
        omega
    · intro m1 _ m2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro t h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  set B_leN := B.filter (fun t => f t ≤ N)
  set B_le2N := B.filter (fun t => f t ≤ 2 * N)
  set B_mid := B.filter (fun t => N < f t ∧ f t < N + L)
  set B_ge := B.filter (fun t => N + L ≤ f t)
  have hTN_eq : (∑ x ∈ Finset.Icc (1 : ℤ) (N : ℤ), pi3 p q r x) = (B_leN.card : ℤ) := by
    rw [hT_eq N]; norm_cast
    refine Finset.card_bij (fun t _ => t) ?_ ?_ ?_
    · intro ⟨u, v, w⟩ h
      simp only [B_leN, B, f, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h ⊢
      have hu : u ≤ q * r := by
        have : p * u < p * (q * r) := by
          have : q ≤ q * v := Nat.le_mul_of_pos_right q h.1.2.1.1
          have : r ≤ r * w := Nat.le_mul_of_pos_right r h.1.2.2.1
          have : p * (q * r) = N := by dsimp only [N]; ring
          omega
        exact le_of_lt ((Nat.mul_lt_mul_left hp).1 this)
      have hv : v ≤ p * r := by
        have : q * v < q * (p * r) := by
          have : p ≤ p * u := Nat.le_mul_of_pos_right p h.1.1.1
          have : r ≤ r * w := Nat.le_mul_of_pos_right r h.1.2.2.1
          have : q * (p * r) = N := by dsimp only [N]; ring
          omega
        exact le_of_lt ((Nat.mul_lt_mul_left hq).1 this)
      have hw : w ≤ p * q := by
        have : r * w < r * (p * q) := by
          have : p ≤ p * u := Nat.le_mul_of_pos_right p h.1.1.1
          have : q ≤ q * v := Nat.le_mul_of_pos_right q h.1.2.1.1
          have : r * (p * q) = N := by dsimp only [N]; ring
          omega
        exact le_of_lt ((Nat.mul_lt_mul_left hr).1 this)
      exact ⟨⟨⟨h.1.1.1, hu⟩, ⟨h.1.2.1.1, hv⟩, ⟨h.1.2.2.1, hw⟩⟩, h.2⟩
    · intro _ _ _ _ h; exact h
    · intro ⟨u, v, w⟩ h
      simp only [B_leN, B, f, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h
      have hu : u ≤ p * u := Nat.le_mul_of_pos_left u hp
      have hv : v ≤ q * v := Nat.le_mul_of_pos_left v hq
      have hw : w ≤ r * w := Nat.le_mul_of_pos_left w hr
      refine ⟨(u, (v, w)), ?_, rfl⟩
      simp only [f, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨h.1.1.1, by omega⟩, ⟨h.1.2.1.1, by omega⟩, ⟨h.1.2.2.1, by omega⟩⟩, h.2⟩
  have hT2N_eq : (∑ x ∈ Finset.Icc (1 : ℤ) ((2 * N : ℕ) : ℤ), pi3 p q r x) =
      3 * (B_leN.card : ℤ) + (B_le2N.card : ℤ) := by
    rw [hT_eq (2 * N)]
    set All2 := ((Finset.Icc 1 (2 * N)) ×ˢ ((Finset.Icc 1 (2 * N)) ×ˢ (Finset.Icc 1 (2 * N)))).filter
      (fun t => f t ≤ 2 * N)
    set A_in := All2.filter (fun t => t.1 ≤ q * r ∧ t.2.1 ≤ p * r ∧ t.2.2 ≤ p * q)
    set A_u := All2.filter (fun t => q * r < t.1)
    set A_v := All2.filter (fun t => p * r < t.2.1)
    set A_w := All2.filter (fun t => p * q < t.2.2)
    have hpart : All2 = A_in ∪ A_u ∪ A_v ∪ A_w := by
      ext t
      simp only [A_in, A_u, A_v, A_w, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro ht; by_cases h1 : q * r < t.1
        · left; left; right; exact ⟨ht, h1⟩
        · by_cases h2 : p * r < t.2.1
          · left; right; exact ⟨ht, h2⟩
          · by_cases h3 : p * q < t.2.2
            · right; exact ⟨ht, h3⟩
            · left; left; left; exact ⟨ht, by omega, by omega, by omega⟩
      · rintro (((⟨ht, _⟩ | ⟨ht, _⟩) | ⟨ht, _⟩) | ⟨ht, _⟩) <;> exact ht
    have hdisj_in_u : Disjoint A_in A_u := by
      rw [Finset.disjoint_left]; intro t h1 h2; simp only [A_in, A_u, Finset.mem_filter] at h1 h2; omega
    have hdisj_inu_v : Disjoint (A_in ∪ A_u) A_v := by
      rw [Finset.disjoint_left]; intro t h1 h2
      simp only [A_in, A_u, A_v, All2, f, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h1 h2
      rcases h1 with ⟨_, _, hv, _⟩ | ⟨_, hu⟩
      · omega
      · have h1p : N + p ≤ p * t.1 := by
          have : p * (q * r + 1) ≤ p * t.1 := Nat.mul_le_mul_left p hu
          have : p * (q * r + 1) = N + p := by dsimp only [N]; ring
          omega
        have h2q : N + q ≤ q * t.2.1 := by
          have : q * (p * r + 1) ≤ q * t.2.1 := Nat.mul_le_mul_left q h2.2
          have : q * (p * r + 1) = N + q := by dsimp only [N]; ring
          omega
        omega
    have hdisj_inuv_w : Disjoint (A_in ∪ A_u ∪ A_v) A_w := by
      rw [Finset.disjoint_left]; intro t h1 h2
      simp only [A_in, A_u, A_v, A_w, All2, f, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h1 h2
      have h3r : N + r ≤ r * t.2.2 := by
        have : r * (p * q + 1) ≤ r * t.2.2 := Nat.mul_le_mul_left r h2.2
        have : r * (p * q + 1) = N + r := by dsimp only [N]; ring
        omega
      rcases h1 with (⟨_, _, _, hw⟩ | ⟨_, hu⟩) | ⟨_, hv⟩
      · omega
      · have h1p : N + p ≤ p * t.1 := by
          have : p * (q * r + 1) ≤ p * t.1 := Nat.mul_le_mul_left p hu
          have : p * (q * r + 1) = N + p := by dsimp only [N]; ring
          omega
        omega
      · have h2q : N + q ≤ q * t.2.1 := by
          have : q * (p * r + 1) ≤ q * t.2.1 := Nat.mul_le_mul_left q hv
          have : q * (p * r + 1) = N + q := by dsimp only [N]; ring
          omega
        omega
    have hcard_in : A_in.card = B_le2N.card := by
      refine Finset.card_bij (fun t _ => t) ?_ ?_ ?_
      · intro ⟨u, v, w⟩ h
        simp only [A_in, All2, B_le2N, B, f, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h ⊢
        exact ⟨⟨⟨h.1.1.1.1, h.2.1⟩, ⟨h.1.1.2.1.1, h.2.2.1⟩, ⟨h.1.1.2.2.1, h.2.2.2⟩⟩, h.1.2⟩
      · intro _ _ _ _ h; exact h
      · intro ⟨u, v, w⟩ h
        simp only [B_le2N, B, f, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h
        have hu : u ≤ p * u := Nat.le_mul_of_pos_left u hp
        have hv : v ≤ q * v := Nat.le_mul_of_pos_left v hq
        have hw : w ≤ r * w := Nat.le_mul_of_pos_left w hr
        refine ⟨(u, (v, w)), ?_, rfl⟩
        simp only [A_in, All2, f, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨⟨⟨h.1.1.1, by omega⟩, ⟨h.1.2.1.1, by omega⟩, ⟨h.1.2.2.1, by omega⟩⟩, h.2⟩,
               h.1.1.2, h.1.2.1.2, h.1.2.2.2⟩
    have hcard_u : A_u.card = B_leN.card := by
      refine Finset.card_bij (fun t _ => (t.1 - q * r, (t.2.1, t.2.2))) ?_ ?_ ?_
      · intro ⟨u, v, w⟩ h
        simp only [A_u, All2, B_leN, B, f, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h ⊢
        have hsub : p * (u - q * r) + N = p * u := by
          have h1 : p * (u - q * r) + p * (q * r) = p * u := by
            rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt h.2)]
          have h2 : p * (q * r) = N := by dsimp only [N]; ring
          omega
        have hleN : p * (u - q * r) + q * v + r * w ≤ N := by omega
        have hu' : u - q * r ≤ q * r := by
          have : p * (u - q * r) < p * (q * r) := by
            have : q ≤ q * v := Nat.le_mul_of_pos_right q h.1.1.2.1.1
            have : r ≤ r * w := Nat.le_mul_of_pos_right r h.1.1.2.2.1
            have : p * (q * r) = N := by dsimp only [N]; ring
            omega
          exact le_of_lt ((Nat.mul_lt_mul_left hp).1 this)
        have hv' : v ≤ p * r := by
          have : q * v < q * (p * r) := by
            have : p ≤ p * (u - q * r) := Nat.le_mul_of_pos_right p (by omega)
            have : r ≤ r * w := Nat.le_mul_of_pos_right r h.1.1.2.2.1
            have : q * (p * r) = N := by dsimp only [N]; ring
            omega
          exact le_of_lt ((Nat.mul_lt_mul_left hq).1 this)
        have hw' : w ≤ p * q := by
          have : r * w < r * (p * q) := by
            have : p ≤ p * (u - q * r) := Nat.le_mul_of_pos_right p (by omega)
            have : q ≤ q * v := Nat.le_mul_of_pos_right q h.1.1.2.1.1
            have : r * (p * q) = N := by dsimp only [N]; ring
            omega
          exact le_of_lt ((Nat.mul_lt_mul_left hr).1 this)
        exact ⟨⟨⟨by omega, hu'⟩, ⟨h.1.1.2.1.1, hv'⟩, ⟨h.1.1.2.2.1, hw'⟩⟩, hleN⟩
      · intro ⟨u1, v1, w1⟩ h1 ⟨u2, v2, w2⟩ h2 heq
        simp only [A_u, Finset.mem_filter] at h1 h2
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext (by omega) (Prod.ext heq.2.1 heq.2.2)
      · intro ⟨u, v, w⟩ h
        simp only [B_leN, B, f, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h
        have hf' : p * (u + q * r) + q * v + r * w ≤ 2 * N := by
          have : p * (u + q * r) = p * u + N := by dsimp only [N]; ring
          omega
        have hu_le : u + q * r ≤ p * (u + q * r) := Nat.le_mul_of_pos_left _ hp
        have hv_le : v ≤ q * v := Nat.le_mul_of_pos_left _ hq
        have hw_le : w ≤ r * w := Nat.le_mul_of_pos_left _ hr
        refine ⟨(u + q * r, (v, w)), ?_, by simp⟩
        simp only [A_u, All2, f, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨⟨⟨by omega, by omega⟩, ⟨h.1.2.1.1, by omega⟩, ⟨h.1.2.2.1, by omega⟩⟩, hf'⟩, by omega⟩
    have hcard_v : A_v.card = B_leN.card := by
      refine Finset.card_bij (fun t _ => (t.1, (t.2.1 - p * r, t.2.2))) ?_ ?_ ?_
      · intro ⟨u, v, w⟩ h
        simp only [A_v, All2, B_leN, B, f, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h ⊢
        have hsub : q * (v - p * r) + N = q * v := by
          have h1 : q * (v - p * r) + q * (p * r) = q * v := by
            rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt h.2)]
          have h2 : q * (p * r) = N := by dsimp only [N]; ring
          omega
        have hleN : p * u + q * (v - p * r) + r * w ≤ N := by omega
        have hu' : u ≤ q * r := by
          have : p * u < p * (q * r) := by
            have : q ≤ q * (v - p * r) := Nat.le_mul_of_pos_right q (by omega)
            have : r ≤ r * w := Nat.le_mul_of_pos_right r h.1.1.2.2.1
            have : p * (q * r) = N := by dsimp only [N]; ring
            omega
          exact le_of_lt ((Nat.mul_lt_mul_left hp).1 this)
        have hv' : v - p * r ≤ p * r := by
          have : q * (v - p * r) < q * (p * r) := by
            have : p ≤ p * u := Nat.le_mul_of_pos_right p h.1.1.1.1
            have : r ≤ r * w := Nat.le_mul_of_pos_right r h.1.1.2.2.1
            have : q * (p * r) = N := by dsimp only [N]; ring
            omega
          exact le_of_lt ((Nat.mul_lt_mul_left hq).1 this)
        have hw' : w ≤ p * q := by
          have : r * w < r * (p * q) := by
            have : p ≤ p * u := Nat.le_mul_of_pos_right p h.1.1.1.1
            have : q ≤ q * (v - p * r) := Nat.le_mul_of_pos_right q (by omega)
            have : r * (p * q) = N := by dsimp only [N]; ring
            omega
          exact le_of_lt ((Nat.mul_lt_mul_left hr).1 this)
        exact ⟨⟨⟨h.1.1.1.1, hu'⟩, ⟨by omega, hv'⟩, ⟨h.1.1.2.2.1, hw'⟩⟩, hleN⟩
      · intro ⟨u1, v1, w1⟩ h1 ⟨u2, v2, w2⟩ h2 heq
        simp only [A_v, Finset.mem_filter] at h1 h2
        dsimp only at h1 h2 heq
        simp only [Prod.mk.injEq] at heq ⊢
        exact ⟨heq.1, by omega, heq.2.2⟩
      · intro ⟨u, v, w⟩ h
        simp only [B_leN, B, f, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h
        have hf' : p * u + q * (v + p * r) + r * w ≤ 2 * N := by
          have : q * (v + p * r) = q * v + N := by dsimp only [N]; ring
          omega
        have hu_le : u ≤ p * u := Nat.le_mul_of_pos_left _ hp
        have hv_le : v + p * r ≤ q * (v + p * r) := Nat.le_mul_of_pos_left _ hq
        have hw_le : w ≤ r * w := Nat.le_mul_of_pos_left _ hr
        refine ⟨(u, (v + p * r, w)), ?_, by simp⟩
        simp only [A_v, All2, f, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨⟨⟨h.1.1.1, by omega⟩, ⟨by omega, by omega⟩, ⟨h.1.2.2.1, by omega⟩⟩, hf'⟩, by omega⟩
    have hcard_w : A_w.card = B_leN.card := by
      refine Finset.card_bij (fun t _ => (t.1, (t.2.1, t.2.2 - p * q))) ?_ ?_ ?_
      · intro ⟨u, v, w⟩ h
        simp only [A_w, All2, B_leN, B, f, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h ⊢
        have hsub : r * (w - p * q) + N = r * w := by
          have h1 : r * (w - p * q) + r * (p * q) = r * w := by
            rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt h.2)]
          have h2 : r * (p * q) = N := by dsimp only [N]; ring
          omega
        have hleN : p * u + q * v + r * (w - p * q) ≤ N := by omega
        have hu' : u ≤ q * r := by
          have : p * u < p * (q * r) := by
            have : q ≤ q * v := Nat.le_mul_of_pos_right q h.1.1.2.1.1
            have : r ≤ r * (w - p * q) := Nat.le_mul_of_pos_right r (by omega)
            have : p * (q * r) = N := by dsimp only [N]; ring
            omega
          exact le_of_lt ((Nat.mul_lt_mul_left hp).1 this)
        have hv' : v ≤ p * r := by
          have : q * v < q * (p * r) := by
            have : p ≤ p * u := Nat.le_mul_of_pos_right p h.1.1.1.1
            have : r ≤ r * (w - p * q) := Nat.le_mul_of_pos_right r (by omega)
            have : q * (p * r) = N := by dsimp only [N]; ring
            omega
          exact le_of_lt ((Nat.mul_lt_mul_left hq).1 this)
        have hw' : w - p * q ≤ p * q := by
          have : r * (w - p * q) < r * (p * q) := by
            have : p ≤ p * u := Nat.le_mul_of_pos_right p h.1.1.1.1
            have : q ≤ q * v := Nat.le_mul_of_pos_right q h.1.1.2.1.1
            have : r * (p * q) = N := by dsimp only [N]; ring
            omega
          exact le_of_lt ((Nat.mul_lt_mul_left hr).1 this)
        exact ⟨⟨⟨h.1.1.1.1, hu'⟩, ⟨h.1.1.2.1.1, hv'⟩, ⟨by omega, hw'⟩⟩, hleN⟩
      · intro ⟨u1, v1, w1⟩ h1 ⟨u2, v2, w2⟩ h2 heq
        simp only [A_w, Finset.mem_filter] at h1 h2
        dsimp only at h1 h2 heq
        simp only [Prod.mk.injEq] at heq ⊢
        exact ⟨heq.1, heq.2.1, by omega⟩
      · intro ⟨u, v, w⟩ h
        simp only [B_leN, B, f, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h
        have hf' : p * u + q * v + r * (w + p * q) ≤ 2 * N := by
          have : r * (w + p * q) = r * w + N := by dsimp only [N]; ring
          omega
        have hu_le : u ≤ p * u := Nat.le_mul_of_pos_left _ hp
        have hv_le : v ≤ q * v := Nat.le_mul_of_pos_left _ hq
        have hw_le : w + p * q ≤ r * (w + p * q) := Nat.le_mul_of_pos_left _ hr
        refine ⟨(u, (v, w + p * q)), ?_, by simp⟩
        simp only [A_w, All2, f, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨⟨⟨h.1.1.1, by omega⟩, ⟨h.1.2.1.1, by omega⟩, ⟨by omega, by omega⟩⟩, hf'⟩, by omega⟩
    have hcard_all : All2.card = B_le2N.card + B_leN.card + B_leN.card + B_leN.card := by
      rw [hpart, Finset.card_union_of_disjoint hdisj_inuv_w,
          Finset.card_union_of_disjoint hdisj_inu_v,
          Finset.card_union_of_disjoint hdisj_in_u,
          hcard_in, hcard_u, hcard_v, hcard_w]
    change (All2.card : ℤ) = _
    rw [hcard_all]; push_cast; ring
  set iota : ℕ × (ℕ × ℕ) → ℕ × (ℕ × ℕ) :=
    fun t => (q * r + 1 - t.1, (p * r + 1 - t.2.1, p * q + 1 - t.2.2))
  have hiota_mem : ∀ t ∈ B, iota t ∈ B := by
    intro ⟨u, v, w⟩ h
    simp only [B, iota, Finset.mem_product, Finset.mem_Icc] at h ⊢
    omega
  have hiota_inv : ∀ t ∈ B, iota (iota t) = t := by
    intro ⟨u, v, w⟩ h
    simp only [B, iota, Finset.mem_product, Finset.mem_Icc, Prod.mk.injEq] at h ⊢
    exact ⟨by omega, by omega, by omega⟩
  have hiota_f : ∀ t ∈ B, f (iota t) + f t = 3 * N + L := by
    intro ⟨u, v, w⟩ h
    simp only [B, iota, f, Finset.mem_product, Finset.mem_Icc] at h ⊢
    have h1 : p * (q * r + 1 - u) + p * u = N + p := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]; dsimp only [N]; ring
    have h2 : q * (p * r + 1 - v) + q * v = N + q := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]; dsimp only [N]; ring
    have h3 : r * (p * q + 1 - w) + r * w = N + r := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]; dsimp only [N]; ring
    dsimp only [L]; omega
  have hge_eq : B_le2N.card = B_ge.card := by
    refine Finset.card_bij (fun t _ => iota t) ?_ ?_ ?_
    · intro t ht
      simp only [B_le2N, B_ge, Finset.mem_filter] at ht ⊢
      have hf := hiota_f t ht.1
      exact ⟨hiota_mem t ht.1, by omega⟩
    · intro t1 h1 t2 h2 heq
      simp only [B_le2N, Finset.mem_filter] at h1 h2
      have h1' := hiota_inv t1 h1.1
      have h2' := hiota_inv t2 h2.1
      rw [← h1', ← h2', heq]
    · intro t ht
      simp only [B_le2N, B_ge, Finset.mem_filter] at ht ⊢
      have hf := hiota_f t ht.1
      exact ⟨iota t, ⟨hiota_mem t ht.1, by omega⟩, hiota_inv t ht.1⟩
  have hB_part : B.card = B_leN.card + B_mid.card + B_ge.card := by
    have h1 : B = B_leN ∪ B_mid ∪ B_ge := by
      ext t; simp only [B_leN, B_mid, B_ge, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro ht; by_cases c1 : f t ≤ N
        · left; left; exact ⟨ht, c1⟩
        · by_cases c2 : f t < N + L
          · left; right; exact ⟨ht, by omega, c2⟩
          · right; exact ⟨ht, by omega⟩
      · rintro ((⟨ht, _⟩ | ⟨ht, _⟩) | ⟨ht, _⟩) <;> exact ht
    have hd1 : Disjoint B_leN B_mid := by
      rw [Finset.disjoint_left]; intro t h1 h2; simp only [B_leN, B_mid, Finset.mem_filter] at h1 h2; omega
    have hd2 : Disjoint (B_leN ∪ B_mid) B_ge := by
      rw [Finset.disjoint_left]; intro t h1 h2
      simp only [B_leN, B_mid, B_ge, Finset.mem_union, Finset.mem_filter] at h1 h2
      rcases h1 with ⟨_, h⟩ | ⟨_, _, h⟩ <;> omega
    rw [h1, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  have hB_mid_card : 2 * B_mid.card = (L - 1) * N := by
    have hfiber_eq : ∀ s : ℕ, s < N → (B.filter (fun t => f t % N = s)).card = N := by
      obtain ⟨a1, b1, c1, a2, b2, c2, hbez_eq⟩ := hbez
      set du : ℤ := (a1 : ℤ) - (a2 : ℤ)
      set dv : ℤ := (b1 : ℤ) - (b2 : ℤ)
      set dw : ℤ := (c1 : ℤ) - (c2 : ℤ)
      have hlin : du * (p : ℤ) + dv * (q : ℤ) + dw * (r : ℤ) = 1 := by dsimp only [du, dv, dw]; linarith
      have hshift_bij : ∀ s : ℕ, (B.filter (fun t => f t % N = 0)).card =
          (B.filter (fun t => f t % N = s % N)).card := by
        intro s
        set sh : ℤ → ℕ × (ℕ × ℕ) → ℕ × (ℕ × ℕ) := fun k t =>
          ((((t.1 : ℤ) - 1 + k * du) % (q * r : ℕ)).toNat + 1,
           ((((t.2.1 : ℤ) - 1 + k * dv) % (p * r : ℕ)).toNat + 1,
            (((t.2.2 : ℤ) - 1 + k * dw) % (p * q : ℕ)).toNat + 1))
        have hqr_pos : 0 < q * r := Nat.mul_pos hq hr
        have hpr_pos : 0 < p * r := Nat.mul_pos hp hr
        have hpq_pos : 0 < p * q := Nat.mul_pos hp hq
        have hsh_mem : ∀ (k : ℤ) (t : ℕ × (ℕ × ℕ)), sh k t ∈ B := by
          intro k t
          simp only [B, sh, Finset.mem_product, Finset.mem_Icc]
          have h1 := Int.emod_nonneg ((t.1 : ℤ) - 1 + k * du) (show ((q * r : ℕ) : ℤ) ≠ 0 by omega)
          have h1u := Int.emod_lt_of_pos ((t.1 : ℤ) - 1 + k * du) (show (0 : ℤ) < ((q * r : ℕ) : ℤ) by omega)
          have h2 := Int.emod_nonneg ((t.2.1 : ℤ) - 1 + k * dv) (show ((p * r : ℕ) : ℤ) ≠ 0 by omega)
          have h2u := Int.emod_lt_of_pos ((t.2.1 : ℤ) - 1 + k * dv) (show (0 : ℤ) < ((p * r : ℕ) : ℤ) by omega)
          have h3 := Int.emod_nonneg ((t.2.2 : ℤ) - 1 + k * dw) (show ((p * q : ℕ) : ℤ) ≠ 0 by omega)
          have h3u := Int.emod_lt_of_pos ((t.2.2 : ℤ) - 1 + k * dw) (show (0 : ℤ) < ((p * q : ℕ) : ℤ) by omega)
          exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
        have hsh_comp : ∀ (k1 k2 : ℤ) (t : ℕ × (ℕ × ℕ)), t ∈ B → sh k1 (sh k2 t) = sh (k1 + k2) t := by
          intro k1 k2 ⟨u, v, w⟩ ht
          simp only [B, Finset.mem_product, Finset.mem_Icc] at ht
          simp only [sh, Prod.mk.injEq]
          have hstep : ∀ (x m : ℕ) (a b : ℤ), 0 < m →
              ((((((x : ℤ) - 1 + b) % (m : ℤ)).toNat + 1 : ℕ) : ℤ) - 1 + a) % (m : ℤ) =
              ((x : ℤ) - 1 + (a + b)) % (m : ℤ) := by
            intro x m a b hm
            have hnn := Int.emod_nonneg ((x : ℤ) - 1 + b) (show (m : ℤ) ≠ 0 by omega)
            have hrew : (((((x : ℤ) - 1 + b) % (m : ℤ)).toNat + 1 : ℕ) : ℤ) - 1 + a =
                (((x : ℤ) - 1 + b) % (m : ℤ)) + a := by omega
            rw [hrew, Int.add_emod, Int.emod_emod, ← Int.add_emod]
            congr 1; ring
          have h1 := hstep u (q * r) (k1 * du) (k2 * du) hqr_pos
          have h2 := hstep v (p * r) (k1 * dv) (k2 * dv) hpr_pos
          have h3 := hstep w (p * q) (k1 * dw) (k2 * dw) hpq_pos
          rw [show k1 * du + k2 * du = (k1 + k2) * du by ring] at h1
          rw [show k1 * dv + k2 * dv = (k1 + k2) * dv by ring] at h2
          rw [show k1 * dw + k2 * dw = (k1 + k2) * dw by ring] at h3
          exact ⟨by omega, by omega, by omega⟩
        have hsh_zero : ∀ t ∈ B, sh 0 t = t := by
          intro ⟨u, v, w⟩ ht
          simp only [B, sh, Finset.mem_product, Finset.mem_Icc, zero_mul, add_zero, Prod.mk.injEq] at ht ⊢
          have h1 : ((u : ℤ) - 1) % ((q * r : ℕ) : ℤ) = (u : ℤ) - 1 := Int.emod_eq_of_lt (by omega) (by omega)
          have h2 : ((v : ℤ) - 1) % ((p * r : ℕ) : ℤ) = (v : ℤ) - 1 := Int.emod_eq_of_lt (by omega) (by omega)
          have h3 : ((w : ℤ) - 1) % ((p * q : ℕ) : ℤ) = (w : ℤ) - 1 := Int.emod_eq_of_lt (by omega) (by omega)
          rw [h1, h2, h3]; exact ⟨by omega, by omega, by omega⟩
        have hsh_f : ∀ (k : ℤ) (t : ℕ × (ℕ × ℕ)),
            ((f (sh k t) : ℤ)) ≡ (f t : ℤ) + k [ZMOD (N : ℤ)] := by
          intro k ⟨u, v, w⟩
          dsimp only [f, sh]
          have h1n := Int.emod_nonneg ((u : ℤ) - 1 + k * du) (show ((q * r : ℕ) : ℤ) ≠ 0 by omega)
          have h2n := Int.emod_nonneg ((v : ℤ) - 1 + k * dv) (show ((p * r : ℕ) : ℤ) ≠ 0 by omega)
          have h3n := Int.emod_nonneg ((w : ℤ) - 1 + k * dw) (show ((p * q : ℕ) : ℤ) ≠ 0 by omega)
          have hu_m : ((((u : ℤ) - 1 + k * du) % ((q * r : ℕ) : ℤ)).toNat + 1 : ℤ) ≡
              (u : ℤ) + k * du [ZMOD ((q * r : ℕ) : ℤ)] := by
            rw [Int.toNat_of_nonneg h1n]
            have : ((u : ℤ) - 1 + k * du) % ((q * r : ℕ) : ℤ) ≡ (u : ℤ) - 1 + k * du [ZMOD ((q * r : ℕ) : ℤ)] :=
              Int.mod_modEq _ _
            have hadd := this.add_right 1
            convert hadd using 1; ring
          have hv_m : ((((v : ℤ) - 1 + k * dv) % ((p * r : ℕ) : ℤ)).toNat + 1 : ℤ) ≡
              (v : ℤ) + k * dv [ZMOD ((p * r : ℕ) : ℤ)] := by
            rw [Int.toNat_of_nonneg h2n]
            have : ((v : ℤ) - 1 + k * dv) % ((p * r : ℕ) : ℤ) ≡ (v : ℤ) - 1 + k * dv [ZMOD ((p * r : ℕ) : ℤ)] :=
              Int.mod_modEq _ _
            have hadd := this.add_right 1
            convert hadd using 1; ring
          have hw_m : ((((w : ℤ) - 1 + k * dw) % ((p * q : ℕ) : ℤ)).toNat + 1 : ℤ) ≡
              (w : ℤ) + k * dw [ZMOD ((p * q : ℕ) : ℤ)] := by
            rw [Int.toNat_of_nonneg h3n]
            have : ((w : ℤ) - 1 + k * dw) % ((p * q : ℕ) : ℤ) ≡ (w : ℤ) - 1 + k * dw [ZMOD ((p * q : ℕ) : ℤ)] :=
              Int.mod_modEq _ _
            have hadd := this.add_right 1
            convert hadd using 1; ring
          have hpu : (p : ℤ) * ((((u : ℤ) - 1 + k * du) % ((q * r : ℕ) : ℤ)).toNat + 1 : ℤ) ≡
              (p : ℤ) * ((u : ℤ) + k * du) [ZMOD (N : ℤ)] := by
            have h1 : (N : ℤ) = (p : ℤ) * ((q * r : ℕ) : ℤ) := by dsimp only [N]; push_cast; ring
            rw [h1]; exact hu_m.mul_left'
          have hqv : (q : ℤ) * ((((v : ℤ) - 1 + k * dv) % ((p * r : ℕ) : ℤ)).toNat + 1 : ℤ) ≡
              (q : ℤ) * ((v : ℤ) + k * dv) [ZMOD (N : ℤ)] := by
            have h1 : (N : ℤ) = (q : ℤ) * ((p * r : ℕ) : ℤ) := by dsimp only [N]; push_cast; ring
            rw [h1]; exact hv_m.mul_left'
          have hrw : (r : ℤ) * ((((w : ℤ) - 1 + k * dw) % ((p * q : ℕ) : ℤ)).toNat + 1 : ℤ) ≡
              (r : ℤ) * ((w : ℤ) + k * dw) [ZMOD (N : ℤ)] := by
            have h1 : (N : ℤ) = (r : ℤ) * ((p * q : ℕ) : ℤ) := by dsimp only [N]; push_cast; ring
            rw [h1]; exact hw_m.mul_left'
          have hsum := (hpu.add hqv).add hrw
          push_cast at hsum ⊢
          convert hsum using 1
          have : (p : ℤ) * ((u : ℤ) + k * du) + (q : ℤ) * ((v : ℤ) + k * dv) +
              (r : ℤ) * ((w : ℤ) + k * dw) =
              (p : ℤ) * (u : ℤ) + (q : ℤ) * (v : ℤ) + (r : ℤ) * (w : ℤ) +
              k * (du * (p : ℤ) + dv * (q : ℤ) + dw * (r : ℤ)) := by ring
          rw [this, hlin, mul_one]
        refine Finset.card_bij (fun t _ => sh (s : ℤ) t) ?_ ?_ ?_
        · intro t ht
          simp only [Finset.mem_filter] at ht ⊢
          refine ⟨hsh_mem (s : ℤ) t, ?_⟩
          have hmod := hsh_f (s : ℤ) t
          rw [Int.ModEq] at hmod
          have ht0 : ((f t : ℤ) % (N : ℤ)) = 0 := by exact_mod_cast ht.2
          have h1 : ((f (sh (s : ℤ) t) : ℤ) % (N : ℤ)) = (s : ℤ) % (N : ℤ) := by
            rw [hmod, Int.add_emod, ht0, zero_add, Int.emod_emod]
          exact_mod_cast h1
        · intro t1 h1 t2 h2 heq
          simp only [Finset.mem_filter] at h1 h2
          have hi1 := hsh_comp (-(s : ℤ)) (s : ℤ) t1 h1.1
          have hi2 := hsh_comp (-(s : ℤ)) (s : ℤ) t2 h2.1
          rw [neg_add_cancel, hsh_zero t1 h1.1] at hi1
          rw [neg_add_cancel, hsh_zero t2 h2.1] at hi2
          rw [← hi1, ← hi2, heq]
        · intro t ht
          simp only [Finset.mem_filter] at ht ⊢
          refine ⟨sh (-(s : ℤ)) t, ⟨hsh_mem (-(s : ℤ)) t, ?_⟩, ?_⟩
          · have hmod := hsh_f (-(s : ℤ)) t
            rw [Int.ModEq] at hmod
            have hts : ((f t : ℤ) % (N : ℤ)) = (s : ℤ) % (N : ℤ) := by exact_mod_cast ht.2
            have h1 : ((f (sh (-(s : ℤ)) t) : ℤ) % (N : ℤ)) = 0 := by
              rw [hmod, Int.add_emod, hts, ← Int.add_emod]
              have : (s : ℤ) + -(s : ℤ) = 0 := by ring
              rw [this, Int.zero_emod]
            exact_mod_cast h1
          · rw [hsh_comp (s : ℤ) (-(s : ℤ)) t ht.1, add_neg_cancel, hsh_zero t ht.1]
      have hsum_fib : B.card = ∑ s ∈ Finset.range N, (B.filter (fun t => f t % N = s)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext t; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
          exact ⟨fun ht => ⟨f t % N, Nat.mod_lt _ hN_pos, ht, rfl⟩, fun ⟨_, _, ht, _⟩ => ht⟩
        · intro s1 _ s2 _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]; intro t h1 h2
          simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
      have hsum_const : ∑ s ∈ Finset.range N, (B.filter (fun t => f t % N = s)).card =
          N * (B.filter (fun t => f t % N = 0)).card := by
        have hcongr : ∀ s ∈ Finset.range N,
            (B.filter (fun t => f t % N = s)).card = (B.filter (fun t => f t % N = 0)).card := by
          intro s hs
          rw [Finset.mem_range] at hs
          have h := (hshift_bij s).symm
          rwa [Nat.mod_eq_of_lt hs] at h
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul]
      intro s hs
      have h0 : (B.filter (fun t => f t % N = 0)).card = N := by
        have : N * (B.filter (fun t => f t % N = 0)).card = N * N := by
          rw [← hsum_const, ← hsum_fib, hB_card]
        exact Nat.eq_of_mul_eq_mul_left hN_pos this
      have h := (hshift_bij s).symm
      rw [Nat.mod_eq_of_lt hs, h0] at h
      exact h
    have hL_le_N : L ≤ N := by
      dsimp only [L, N]
      have h2 : q * r ≤ p * (q * r) := Nat.le_mul_of_pos_left (q * r) hp
      have h3 : p * (q * r) = p * q * r := by ring
      by_cases hq2 : q = 2
      · have hp1 : p = 1 := by omega
        have hr3 : 3 ≤ r := by omega
        have : 2 * r = q * r := by rw [hq2]
        omega
      · have hq3 : 3 ≤ q := by omega
        have h1 : 3 * r ≤ q * r := Nat.mul_le_mul_right r hq3
        omega
    set C_t : ℕ → Finset (ℕ × (ℕ × ℕ)) := fun s => B.filter (fun x => f x = N + s)
    set C_2t : ℕ → Finset (ℕ × (ℕ × ℕ)) := fun s => B.filter (fun x => f x = 2 * N + s)
    have hB_mid_sum : B_mid.card = ∑ s ∈ Finset.Icc 1 (L - 1), (C_t s).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext x; simp only [B_mid, C_t, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
        constructor
        · rintro ⟨hx, h1, h2⟩; exact ⟨f x - N, ⟨by omega, by omega⟩, hx, by omega⟩
        · rintro ⟨s, ⟨hs1, hs2⟩, hx, hfx⟩; exact ⟨hx, by omega, by omega⟩
      · intro s1 _ s2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro x h1 h2
        simp only [C_t, Finset.mem_filter] at h1 h2; omega
    have hC_sym : ∀ s ∈ Finset.Icc 1 (L - 1), (C_2t s).card = (C_t (L - s)).card := by
      intro s hs
      rw [Finset.mem_Icc] at hs
      refine Finset.card_bij (fun x _ => iota x) ?_ ?_ ?_
      · intro x hx
        simp only [C_2t, C_t, Finset.mem_filter] at hx ⊢
        have hf := hiota_f x hx.1
        exact ⟨hiota_mem x hx.1, by omega⟩
      · intro x1 h1 x2 h2 heq
        simp only [C_2t, Finset.mem_filter] at h1 h2
        rw [← hiota_inv x1 h1.1, ← hiota_inv x2 h2.1, heq]
      · intro x hx
        simp only [C_2t, C_t, Finset.mem_filter] at hx ⊢
        have hf := hiota_f x hx.1
        exact ⟨iota x, ⟨hiota_mem x hx.1, by omega⟩, hiota_inv x hx.1⟩
    have hfib_split : ∀ s ∈ Finset.Icc 1 (L - 1), (C_t s).card + (C_2t s).card = N := by
      intro s hs
      rw [Finset.mem_Icc] at hs
      rw [← hfiber_eq s (by omega), ← Finset.card_union_of_disjoint]
      · congr 1; ext x
        simp only [C_t, C_2t, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hx, hfx⟩ | ⟨hx, hfx⟩)
          · refine ⟨hx, ?_⟩
            rw [hfx, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          · refine ⟨hx, ?_⟩
            rw [hfx, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        · rintro ⟨hx, hmod⟩
          have hxB := hx
          simp only [B, Finset.mem_product, Finset.mem_Icc] at hxB
          have hfl : L ≤ f x := by
            dsimp only [f, L]
            have : p ≤ p * x.1 := Nat.le_mul_of_pos_right p hxB.1.1
            have : q ≤ q * x.2.1 := Nat.le_mul_of_pos_right q hxB.2.1.1
            have : r ≤ r * x.2.2 := Nat.le_mul_of_pos_right r hxB.2.2.1
            omega
          have hfu : f x ≤ 3 * N := by
            dsimp only [f]
            have h1 : p * x.1 ≤ N := by
              have := Nat.mul_le_mul_left p hxB.1.2
              have : p * (q * r) = N := by dsimp only [N]; ring
              omega
            have h2 : q * x.2.1 ≤ N := by
              have := Nat.mul_le_mul_left q hxB.2.1.2
              have : q * (p * r) = N := by dsimp only [N]; ring
              omega
            have h3 : r * x.2.2 ≤ N := by
              have := Nat.mul_le_mul_left r hxB.2.2.2
              have : r * (p * q) = N := by dsimp only [N]; ring
              omega
            omega
          have hq_div := Nat.div_add_mod (f x) N
          set qd := f x / N
          have hq_eq : N * qd + s = f x := by rw [← hmod]; exact hq_div
          have hqd_cases : qd = 1 ∨ qd = 2 := by
            have hge1 : 1 ≤ qd := by
              rcases Nat.eq_zero_or_pos qd with hq0 | hpos
              · rw [hq0, mul_zero, zero_add] at hq_eq; omega
              · exact hpos
            have hle2 : qd ≤ 2 := by
              by_contra h3
              have h3le : 3 ≤ qd := Nat.le_of_not_lt (fun hlt => h3 (Nat.le_of_lt_succ hlt))
              have : 3 * N ≤ N * qd := by
                calc 3 * N = N * 3 := by ring
                  _ ≤ N * qd := Nat.mul_le_mul_left N h3le
              omega
            omega
          rcases hqd_cases with hq1 | hq2
          · left; refine ⟨hx, ?_⟩; rw [hq1, mul_one] at hq_eq; exact hq_eq.symm
          · right; refine ⟨hx, ?_⟩; rw [hq2] at hq_eq; omega
      · rw [Finset.disjoint_left]; intro x h1 h2
        simp only [C_t, C_2t, Finset.mem_filter] at h1 h2; omega
    have hsum_sym : ∑ s ∈ Finset.Icc 1 (L - 1), (C_t (L - s)).card =
        ∑ s ∈ Finset.Icc 1 (L - 1), (C_t s).card := by
      refine Finset.sum_bij (fun s _ => L - s) ?_ ?_ ?_ ?_
      · intro s hs; simp only [Finset.mem_Icc] at hs ⊢; omega
      · intro s1 h1 s2 h2 heq; simp only [Finset.mem_Icc] at h1 h2; omega
      · intro s hs; refine ⟨L - s, ?_, by simp only [Finset.mem_Icc] at hs; omega⟩
        simp only [Finset.mem_Icc] at hs ⊢; omega
      · intro _ _; rfl
    have h2sum : 2 * (∑ s ∈ Finset.Icc 1 (L - 1), (C_t s).card) =
        ∑ s ∈ Finset.Icc 1 (L - 1), ((C_t s).card + (C_2t s).card) := by
      rw [Finset.sum_add_distrib, Finset.sum_congr rfl hC_sym, hsum_sym]; ring
    rw [hB_mid_sum, h2sum, Finset.sum_congr rfl hfib_split]
    simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]
  have hsplit_sum : ∑ x ∈ Finset.Icc (1 : ℤ) ((2 * N : ℕ) : ℤ), pi3 p q r x =
      (∑ x ∈ Finset.Icc (1 : ℤ) (N : ℤ), pi3 p q r x) +
      (∑ x ∈ Finset.Icc (1 : ℤ) (N : ℤ), pi3 p q r (x + (N : ℤ))) := by
    have hU : Finset.Icc (1 : ℤ) ((2 * N : ℕ) : ℤ) =
        Finset.Icc (1 : ℤ) (N : ℤ) ∪ Finset.Icc ((N : ℤ) + 1) ((2 * N : ℕ) : ℤ) := by
      ext z; simp only [Finset.mem_Icc, Finset.mem_union]; push_cast; omega
    have hD : Disjoint (Finset.Icc (1 : ℤ) (N : ℤ)) (Finset.Icc ((N : ℤ) + 1) ((2 * N : ℕ) : ℤ)) := by
      rw [Finset.disjoint_left]; intro z h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hU, Finset.sum_union hD]
    congr 1
    refine Finset.sum_bij (fun z _ => z - (N : ℤ)) ?_ ?_ ?_ ?_
    · intro z hz; simp only [Finset.mem_Icc] at hz ⊢; push_cast at hz; omega
    · intro z1 _ z2 _ h; omega
    · intro z hz; refine ⟨z + (N : ℤ), ?_, by ring⟩
      simp only [Finset.mem_Icc] at hz ⊢; push_cast; omega
    · intro z _; congr 1; ring
  have hL_ge1 : 1 ≤ L := by dsimp only [L]; omega
  have hlhs_eq : ∑ x ∈ Finset.Icc (1 : ℤ) (N : ℤ), 2 * (pi3 p q r (x + (N : ℤ)) - pi3 p q r x) =
      2 * ((B_leN.card : ℤ) + (B_le2N.card : ℤ)) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    linarith [hsplit_sum, hTN_eq, hT2N_eq]
  rw [hlhs_eq]
  have hB_z : ((B.card : ℕ) : ℤ) = (N : ℤ) * (N : ℤ) := by exact_mod_cast hB_card
  have hBp_z : ((B.card : ℕ) : ℤ) = (B_leN.card : ℤ) + (B_mid.card : ℤ) + (B_ge.card : ℤ) := by
    exact_mod_cast hB_part
  have hge_z : (B_le2N.card : ℤ) = (B_ge.card : ℤ) := by exact_mod_cast hge_eq
  have hmid_z : 2 * (B_mid.card : ℤ) = ((L : ℤ) - 1) * (N : ℤ) := by
    have : ((2 * B_mid.card : ℕ) : ℤ) = (((L - 1) * N : ℕ) : ℤ) := by exact_mod_cast hB_mid_card
    push_cast [Nat.cast_sub hL_ge1] at this
    exact this
  have hL_z : (L : ℤ) = (p : ℤ) + (q : ℤ) + (r : ℤ) := by dsimp only [L]; push_cast; ring
  calc 2 * ((B_leN.card : ℤ) + (B_le2N.card : ℤ))
      = 2 * ((B.card : ℕ) : ℤ) - 2 * (B_mid.card : ℤ) := by linarith
    _ = 2 * ((N : ℤ) * (N : ℤ)) - ((L : ℤ) - 1) * (N : ℤ) := by rw [hB_z, hmid_z]
    _ = (N : ℤ) * (2 * (N : ℤ) - (p : ℤ) - (q : ℤ) - (r : ℤ) + 1) := by rw [hL_z]; ring

/-- Key Lemma 4a: Exact formula for pi3(m + p*q*r) - pi3(m) for all m >= 1. -/
lemma pi3_shift_pqr (p q r : ℕ) (hp : 0 < p) (hpq : p < q) (hqr : q < r)
    (hcop : Nat.gcd (Nat.gcd p q) r = 1) {m : ℤ} (hm : 1 ≤ m) :
    2 * (pi3 p q r (m + ((p * q * r : ℕ) : ℤ)) - pi3 p q r m) =
      2 * m - 2 * ((p : ℤ) * resBlock p (Nat.gcd q r) m +
                   (q : ℤ) * resBlock q (Nat.gcd p r) m +
                   (r : ℤ) * resBlock r (Nat.gcd p q) m) +
      ((p * q * r : ℕ) : ℤ) +
      (Nat.gcd q r : ℤ) * (p : ℤ) + (Nat.gcd p r : ℤ) * (q : ℤ) + (Nat.gcd p q : ℤ) * (r : ℤ) := by
  have hq : 0 < q := by omega
  have hr : 0 < r := by omega
  set g1 := Nat.gcd q r
  set g2 := Nat.gcd p r
  set g3 := Nat.gcd p q
  have hg1 : 0 < g1 := Nat.gcd_pos_of_pos_left r hq
  have hg2 : 0 < g2 := Nat.gcd_pos_of_pos_left r hp
  have hg3 : 0 < g3 := Nat.gcd_pos_of_pos_left q hp
  have hcop1 : Nat.Coprime p g1 := by
    rw [Nat.Coprime]
    calc Nat.gcd p (Nat.gcd q r) = Nat.gcd (Nat.gcd p q) r := (Nat.gcd_assoc p q r).symm
      _ = 1 := hcop
  have hcop2 : Nat.Coprime q g2 := by
    rw [Nat.Coprime]
    calc Nat.gcd q (Nat.gcd p r) = Nat.gcd (Nat.gcd q p) r := (Nat.gcd_assoc q p r).symm
      _ = Nat.gcd (Nat.gcd p q) r := by rw [Nat.gcd_comm q p]
      _ = 1 := hcop
  have hcop3 : Nat.Coprime r g3 := by
    rw [Nat.Coprime, Nat.gcd_comm]
    exact hcop
  set E : ℤ → ℤ := fun x =>
    2 * (pi3 p q r (x + ((p * q * r : ℕ) : ℤ)) - pi3 p q r x) -
    (2 * x - 2 * ((p : ℤ) * resBlock p g1 x + (q : ℤ) * resBlock q g2 x + (r : ℤ) * resBlock r g3 x) +
      ((p * q * r : ℕ) : ℤ) + (g1 : ℤ) * (p : ℤ) + (g2 : ℤ) * (q : ℤ) + (g3 : ℤ) * (r : ℤ))
  have hEp : ∀ x : ℤ, 1 ≤ x → E (x + (p : ℤ)) = E x := by
    intro x hx
    have hpi1 := pi3_add_p p q r hp hq hr (x + ((p * q * r : ℕ) : ℤ))
    have hpi2 := pi3_add_p p q r hp hq hr x
    have hrew1 : x + (p : ℤ) + ((p * q * r : ℕ) : ℤ) = x + ((p * q * r : ℕ) : ℤ) + (p : ℤ) := by ring
    have hdiff_pi : pi2 q r (x + ((p * q * r : ℕ) : ℤ)) - pi2 q r x =
        if (g1 : ℤ) ∣ x then (p : ℤ) * (g1 : ℤ) else 0 := by
      have hpqr_eq : p * q * r = (p * g1) * (q * r / g1) := by
        have h1 : g1 * (q * r / g1) = q * r :=
          Nat.mul_div_cancel' (dvd_mul_of_dvd_left (Nat.gcd_dvd_left q r) r)
        calc p * q * r = p * (q * r) := by ring
          _ = p * (g1 * (q * r / g1)) := by rw [h1]
          _ = (p * g1) * (q * r / g1) := by ring
      by_cases hgd : (g1 : ℤ) ∣ x
      · rw [if_pos hgd]
        have hcast : ((p * q * r : ℕ) : ℤ) = ((p * g1 : ℕ) : ℤ) * ((q * r / g1 : ℕ) : ℤ) := by
          exact_mod_cast hpqr_eq
        rw [hcast, pi2_add_mul_lcm q r hq hr hx hgd (p * g1)]
        push_cast; ring
      · rw [if_neg hgd]
        have hgd' : ¬ ((g1 : ℤ) ∣ (x + ((p * q * r : ℕ) : ℤ))) := by
          have hg1_pqr : (g1 : ℤ) ∣ ((p * q * r : ℕ) : ℤ) := by
            have : g1 ∣ p * q * r := by
              rw [show p * q * r = p * (q * r) by ring]
              exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left q r) r) p
            exact Int.ofNat_dvd.2 this
          rwa [dvd_add_left hg1_pqr]
        rw [pi2_eq_zero_of_not_dvd_gcd q r hq hr hgd', pi2_eq_zero_of_not_dvd_gcd q r hq hr hgd]; ring
    have hr1 := resBlock_add_s p g1 hg1 hcop1 x
    have hr2 := resBlock_add_dvd q g2 hg2 hcop2 (Int.ofNat_dvd.2 (Nat.gcd_dvd_left p r)) (m := x)
    have hr3 := resBlock_add_dvd r g3 hg3 hcop3 (Int.ofNat_dvd.2 (Nat.gcd_dvd_left p q)) (m := x)
    dsimp only [E]
    rw [hrew1, hr2, hr3]
    by_cases hgd : (g1 : ℤ) ∣ x
    · rw [if_pos hgd] at hdiff_pi hr1
      have hr1p : (p : ℤ) * resBlock p g1 (x + (p : ℤ)) - (p : ℤ) * resBlock p g1 x = (p : ℤ) * (1 - (g1 : ℤ)) := by
        calc (p : ℤ) * resBlock p g1 (x + (p : ℤ)) - (p : ℤ) * resBlock p g1 x
            = (p : ℤ) * (resBlock p g1 (x + (p : ℤ)) - resBlock p g1 x) := by ring
          _ = (p : ℤ) * (1 - (g1 : ℤ)) := by rw [hr1]
      linarith
    · rw [if_neg hgd] at hdiff_pi hr1
      have hr1p : (p : ℤ) * resBlock p g1 (x + (p : ℤ)) - (p : ℤ) * resBlock p g1 x = (p : ℤ) := by
        calc (p : ℤ) * resBlock p g1 (x + (p : ℤ)) - (p : ℤ) * resBlock p g1 x
            = (p : ℤ) * (resBlock p g1 (x + (p : ℤ)) - resBlock p g1 x) := by ring
          _ = (p : ℤ) * 1 := by rw [hr1]
          _ = (p : ℤ) := mul_one _
      linarith
  have hEq : ∀ x : ℤ, 1 ≤ x → E (x + (q : ℤ)) = E x := by
    intro x hx
    have hpi1 := pi3_add_q p q r hp hq hr (x + ((p * q * r : ℕ) : ℤ))
    have hpi2 := pi3_add_q p q r hp hq hr x
    have hrew1 : x + (q : ℤ) + ((p * q * r : ℕ) : ℤ) = x + ((p * q * r : ℕ) : ℤ) + (q : ℤ) := by ring
    have hdiff_pi : pi2 p r (x + ((p * q * r : ℕ) : ℤ)) - pi2 p r x =
        if (g2 : ℤ) ∣ x then (q : ℤ) * (g2 : ℤ) else 0 := by
      have hpqr_eq : p * q * r = (q * g2) * (p * r / g2) := by
        have h1 : g2 * (p * r / g2) = p * r :=
          Nat.mul_div_cancel' (dvd_mul_of_dvd_left (Nat.gcd_dvd_left p r) r)
        calc p * q * r = q * (p * r) := by ring
          _ = q * (g2 * (p * r / g2)) := by rw [h1]
          _ = (q * g2) * (p * r / g2) := by ring
      by_cases hgd : (g2 : ℤ) ∣ x
      · rw [if_pos hgd]
        have hcast : ((p * q * r : ℕ) : ℤ) = ((q * g2 : ℕ) : ℤ) * ((p * r / g2 : ℕ) : ℤ) := by
          exact_mod_cast hpqr_eq
        rw [hcast, pi2_add_mul_lcm p r hp hr hx hgd (q * g2)]
        push_cast; ring
      · rw [if_neg hgd]
        have hgd' : ¬ ((g2 : ℤ) ∣ (x + ((p * q * r : ℕ) : ℤ))) := by
          have hg2_pqr : (g2 : ℤ) ∣ ((p * q * r : ℕ) : ℤ) :=
            Int.ofNat_dvd.2 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_left p r) q) r)
          rwa [dvd_add_left hg2_pqr]
        rw [pi2_eq_zero_of_not_dvd_gcd p r hp hr hgd', pi2_eq_zero_of_not_dvd_gcd p r hp hr hgd]; ring
    have hr1 := resBlock_add_dvd p g1 hg1 hcop1 (Int.ofNat_dvd.2 (Nat.gcd_dvd_left q r)) (m := x)
    have hr2 := resBlock_add_s q g2 hg2 hcop2 x
    have hr3 := resBlock_add_dvd r g3 hg3 hcop3 (Int.ofNat_dvd.2 (Nat.gcd_dvd_right p q)) (m := x)
    dsimp only [E]
    rw [hrew1, hr1, hr3]
    by_cases hgd : (g2 : ℤ) ∣ x
    · rw [if_pos hgd] at hdiff_pi hr2
      have hr2q : (q : ℤ) * resBlock q g2 (x + (q : ℤ)) - (q : ℤ) * resBlock q g2 x = (q : ℤ) * (1 - (g2 : ℤ)) := by
        calc (q : ℤ) * resBlock q g2 (x + (q : ℤ)) - (q : ℤ) * resBlock q g2 x
            = (q : ℤ) * (resBlock q g2 (x + (q : ℤ)) - resBlock q g2 x) := by ring
          _ = (q : ℤ) * (1 - (g2 : ℤ)) := by rw [hr2]
      linarith
    · rw [if_neg hgd] at hdiff_pi hr2
      have hr2q : (q : ℤ) * resBlock q g2 (x + (q : ℤ)) - (q : ℤ) * resBlock q g2 x = (q : ℤ) := by
        calc (q : ℤ) * resBlock q g2 (x + (q : ℤ)) - (q : ℤ) * resBlock q g2 x
            = (q : ℤ) * (resBlock q g2 (x + (q : ℤ)) - resBlock q g2 x) := by ring
          _ = (q : ℤ) * 1 := by rw [hr2]
          _ = (q : ℤ) := mul_one _
      linarith
  have hEr : ∀ x : ℤ, 1 ≤ x → E (x + (r : ℤ)) = E x := by
    intro x hx
    have hpi1 := pi3_add_r p q r hp hq hr (x + ((p * q * r : ℕ) : ℤ))
    have hpi2 := pi3_add_r p q r hp hq hr x
    have hrew1 : x + (r : ℤ) + ((p * q * r : ℕ) : ℤ) = x + ((p * q * r : ℕ) : ℤ) + (r : ℤ) := by ring
    have hdiff_pi : pi2 p q (x + ((p * q * r : ℕ) : ℤ)) - pi2 p q x =
        if (g3 : ℤ) ∣ x then (r : ℤ) * (g3 : ℤ) else 0 := by
      have hpqr_eq : p * q * r = (r * g3) * (p * q / g3) := by
        have h1 : g3 * (p * q / g3) = p * q :=
          Nat.mul_div_cancel' (dvd_mul_of_dvd_left (Nat.gcd_dvd_left p q) q)
        calc p * q * r = r * (p * q) := by ring
          _ = r * (g3 * (p * q / g3)) := by rw [h1]
          _ = (r * g3) * (p * q / g3) := by ring
      by_cases hgd : (g3 : ℤ) ∣ x
      · rw [if_pos hgd]
        have hcast : ((p * q * r : ℕ) : ℤ) = ((r * g3 : ℕ) : ℤ) * ((p * q / g3 : ℕ) : ℤ) := by
          exact_mod_cast hpqr_eq
        rw [hcast, pi2_add_mul_lcm p q hp hq hx hgd (r * g3)]
        push_cast; ring
      · rw [if_neg hgd]
        have hgd' : ¬ ((g3 : ℤ) ∣ (x + ((p * q * r : ℕ) : ℤ))) := by
          have hg3_pqr : (g3 : ℤ) ∣ ((p * q * r : ℕ) : ℤ) :=
            Int.ofNat_dvd.2 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_left p q) q) r)
          rwa [dvd_add_left hg3_pqr]
        rw [pi2_eq_zero_of_not_dvd_gcd p q hp hq hgd', pi2_eq_zero_of_not_dvd_gcd p q hp hq hgd]; ring
    have hr1 := resBlock_add_dvd p g1 hg1 hcop1 (Int.ofNat_dvd.2 (Nat.gcd_dvd_right q r)) (m := x)
    have hr2 := resBlock_add_dvd q g2 hg2 hcop2 (Int.ofNat_dvd.2 (Nat.gcd_dvd_right p r)) (m := x)
    have hr3 := resBlock_add_s r g3 hg3 hcop3 x
    dsimp only [E]
    rw [hrew1, hr1, hr2]
    by_cases hgd : (g3 : ℤ) ∣ x
    · rw [if_pos hgd] at hdiff_pi hr3
      have hr3r : (r : ℤ) * resBlock r g3 (x + (r : ℤ)) - (r : ℤ) * resBlock r g3 x = (r : ℤ) * (1 - (g3 : ℤ)) := by
        calc (r : ℤ) * resBlock r g3 (x + (r : ℤ)) - (r : ℤ) * resBlock r g3 x
            = (r : ℤ) * (resBlock r g3 (x + (r : ℤ)) - resBlock r g3 x) := by ring
          _ = (r : ℤ) * (1 - (g3 : ℤ)) := by rw [hr3]
      linarith
    · rw [if_neg hgd] at hdiff_pi hr3
      have hr3r : (r : ℤ) * resBlock r g3 (x + (r : ℤ)) - (r : ℤ) * resBlock r g3 x = (r : ℤ) := by
        calc (r : ℤ) * resBlock r g3 (x + (r : ℤ)) - (r : ℤ) * resBlock r g3 x
            = (r : ℤ) * (resBlock r g3 (x + (r : ℤ)) - resBlock r g3 x) := by ring
          _ = (r : ℤ) * 1 := by rw [hr3]
          _ = (r : ℤ) := mul_one _
      linarith
  have hE_add_comb : ∀ (a b c : ℕ) (x : ℤ), 1 ≤ x →
      E (x + (a : ℤ) * (p : ℤ) + (b : ℤ) * (q : ℤ) + (c : ℤ) * (r : ℤ)) = E x := by
    intro a b c
    have ha : ∀ (k : ℕ) (x : ℤ), 1 ≤ x → E (x + (k : ℤ) * (p : ℤ)) = E x := by
      intro k; induction k with
      | zero => intro x _; simp
      | succ k ih =>
        intro x hx
        rw [show x + ((k + 1 : ℕ) : ℤ) * (p : ℤ) = (x + (k : ℤ) * (p : ℤ)) + (p : ℤ) by push_cast; ring]
        rw [hEp _ (by nlinarith), ih x hx]
    have hb : ∀ (k : ℕ) (x : ℤ), 1 ≤ x → E (x + (k : ℤ) * (q : ℤ)) = E x := by
      intro k; induction k with
      | zero => intro x _; simp
      | succ k ih =>
        intro x hx
        rw [show x + ((k + 1 : ℕ) : ℤ) * (q : ℤ) = (x + (k : ℤ) * (q : ℤ)) + (q : ℤ) by push_cast; ring]
        rw [hEq _ (by nlinarith), ih x hx]
    have hc : ∀ (k : ℕ) (x : ℤ), 1 ≤ x → E (x + (k : ℤ) * (r : ℤ)) = E x := by
      intro k; induction k with
      | zero => intro x _; simp
      | succ k ih =>
        intro x hx
        rw [show x + ((k + 1 : ℕ) : ℤ) * (r : ℤ) = (x + (k : ℤ) * (r : ℤ)) + (r : ℤ) by push_cast; ring]
        rw [hEr _ (by nlinarith), ih x hx]
    intro x hx
    rw [hc c _ (by nlinarith), hb b _ (by nlinarith), ha a x hx]
  have hE_const : ∀ x : ℤ, 1 ≤ x → E x = E 1 := by
    obtain ⟨a1, b1, c1, a2, b2, c2, hbez_eq⟩ := bezout_three p q r hcop
    have hE_succ : ∀ x : ℤ, 1 ≤ x → E (x + 1) = E x := by
      intro x hx
      have h1 := hE_add_comb a2 b2 c2 (x + 1) (by omega)
      have h2 := hE_add_comb a1 b1 c1 x hx
      have heq : x + 1 + (a2 : ℤ) * (p : ℤ) + (b2 : ℤ) * (q : ℤ) + (c2 : ℤ) * (r : ℤ) =
          x + (a1 : ℤ) * (p : ℤ) + (b1 : ℤ) * (q : ℤ) + (c1 : ℤ) * (r : ℤ) := by linarith
      rw [heq] at h1
      linarith
    intro x hx
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ x - 1 by omega)
    have hxeq : x = 1 + (k : ℤ) := by omega
    rw [hxeq]
    clear hk hxeq hx x
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show (1 : ℤ) + ((k + 1 : ℕ) : ℤ) = (1 + (k : ℤ)) + 1 by push_cast; ring]
      rw [hE_succ _ (by omega), ih]
  set N := p * q * r
  have hN_pos : 0 < N := Nat.mul_pos (Nat.mul_pos hp hq) hr
  have hcardN : (Finset.Icc (1 : ℤ) (N : ℤ)).card = N := by
    rw [Int.card_Icc, add_sub_cancel_right, Int.toNat_natCast]
  have hsum_E_const : ∑ x ∈ Finset.Icc (1 : ℤ) (N : ℤ), E x = (N : ℤ) * E 1 := by
    rw [Finset.sum_congr rfl (fun x hx => hE_const x (Finset.mem_Icc.1 hx).1)]
    rw [Finset.sum_const, hcardN, nsmul_eq_mul]
  have hsum_rhs :
      ∑ x ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        (2 * x - 2 * ((p : ℤ) * resBlock p g1 x + (q : ℤ) * resBlock q g2 x + (r : ℤ) * resBlock r g3 x) +
          (N : ℤ) + (g1 : ℤ) * (p : ℤ) + (g2 : ℤ) * (q : ℤ) + (g3 : ℤ) * (r : ℤ)) =
      (N : ℤ) * (2 * (N : ℤ) - (p : ℤ) - (q : ℤ) - (r : ℤ) + 1) := by
    have hsum_id : 2 * (∑ x ∈ Finset.Icc (1 : ℤ) (N : ℤ), x) = (N : ℤ) * ((N : ℤ) + 1) := by
      clear hsum_E_const hE_const hE_add_comb hEr hEq hEp hcardN
      induction N with
      | zero => simp
      | succ k ih =>
        have hsplit : Finset.Icc (1 : ℤ) (((k + 1 : ℕ) : ℤ)) =
            insert (((k + 1 : ℕ) : ℤ)) (Finset.Icc 1 (k : ℤ)) := by
          ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
        push_cast at ih ⊢; linarith
    have hN1 : N = (p * (q * r / g1)) * g1 := by
      have h1 : g1 * (q * r / g1) = q * r :=
        Nat.mul_div_cancel' (dvd_mul_of_dvd_left (Nat.gcd_dvd_left q r) r)
      calc N = p * (q * r) := by dsimp only [N]; ring
        _ = p * (g1 * (q * r / g1)) := by rw [h1]
        _ = (p * (q * r / g1)) * g1 := by ring
    have hN2 : N = (q * (p * r / g2)) * g2 := by
      have h1 : g2 * (p * r / g2) = p * r :=
        Nat.mul_div_cancel' (dvd_mul_of_dvd_left (Nat.gcd_dvd_left p r) r)
      calc N = q * (p * r) := by dsimp only [N]; ring
        _ = q * (g2 * (p * r / g2)) := by rw [h1]
        _ = (q * (p * r / g2)) * g2 := by ring
    have hN3 : N = (r * (p * q / g3)) * g3 := by
      have h1 : g3 * (p * q / g3) = p * q :=
        Nat.mul_div_cancel' (dvd_mul_of_dvd_left (Nat.gcd_dvd_left p q) q)
      calc N = r * (p * q) := by dsimp only [N]; ring
        _ = r * (g3 * (p * q / g3)) := by rw [h1]
        _ = (r * (p * q / g3)) * g3 := by ring
    have hr1_sum : 2 * (∑ x ∈ Finset.Icc (1 : ℤ) (N : ℤ), resBlock p g1 x) = (N : ℤ) * ((g1 : ℤ) + 1) := by
      conv_lhs => rw [hN1]
      rw [sum_resBlock_mul_period p g1 hg1 hcop1 (p * (q * r / g1))]
      have hN1z : ((p * (q * r / g1) : ℕ) : ℤ) * (g1 : ℤ) = (N : ℤ) := by exact_mod_cast hN1.symm
      rw [hN1z]
    have hr2_sum : 2 * (∑ x ∈ Finset.Icc (1 : ℤ) (N : ℤ), resBlock q g2 x) = (N : ℤ) * ((g2 : ℤ) + 1) := by
      conv_lhs => rw [hN2]
      rw [sum_resBlock_mul_period q g2 hg2 hcop2 (q * (p * r / g2))]
      have hN2z : ((q * (p * r / g2) : ℕ) : ℤ) * (g2 : ℤ) = (N : ℤ) := by exact_mod_cast hN2.symm
      rw [hN2z]
    have hr3_sum : 2 * (∑ x ∈ Finset.Icc (1 : ℤ) (N : ℤ), resBlock r g3 x) = (N : ℤ) * ((g3 : ℤ) + 1) := by
      conv_lhs => rw [hN3]
      rw [sum_resBlock_mul_period r g3 hg3 hcop3 (r * (p * q / g3))]
      have hN3z : ((r * (p * q / g3) : ℕ) : ℤ) * (g3 : ℤ) = (N : ℤ) := by exact_mod_cast hN3.symm
      rw [hN3z]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      hcardN, nsmul_eq_mul]
    set S1 := ∑ x ∈ Finset.Icc (1 : ℤ) (N : ℤ), resBlock p g1 x
    set S2 := ∑ x ∈ Finset.Icc (1 : ℤ) (N : ℤ), resBlock q g2 x
    set S3 := ∑ x ∈ Finset.Icc (1 : ℤ) (N : ℤ), resBlock r g3 x
    set S0 := ∑ x ∈ Finset.Icc (1 : ℤ) (N : ℤ), x
    have h2S0 : ∑ x ∈ Finset.Icc (1 : ℤ) (N : ℤ), 2 * x = 2 * S0 := by
      dsimp only [S0]; rw [← Finset.mul_sum]
    have h1 : 2 * ((p : ℤ) * S1 + (q : ℤ) * S2 + (r : ℤ) * S3) =
        (p : ℤ) * (2 * S1) + (q : ℤ) * (2 * S2) + (r : ℤ) * (2 * S3) := by ring
    rw [h2S0, h1, hr1_sum, hr2_sum, hr3_sum, hsum_id]
    ring
  have hsum_lhs := pi3_shift_pqr_sum_lhs p q r hp hpq hqr hcop
  have hsum_zero : ∑ x ∈ Finset.Icc (1 : ℤ) (N : ℤ), E x = 0 := by
    dsimp only [E]
    rw [Finset.sum_sub_distrib, hsum_lhs, hsum_rhs, sub_self]
  have hE1_zero : E 1 = 0 := by
    have hNz : (N : ℤ) ≠ 0 := by omega
    have h1 : (N : ℤ) * E 1 = 0 := by linarith
    exact (mul_eq_zero.1 h1).resolve_left hNz
  have hEm_zero : E m = 0 := by rw [hE_const m hm, hE1_zero]
  dsimp only [E] at hEm_zero
  linarith

/-- Key Lemma 4: Exact period shift of F_obj by P = growthPeriod p q r. -/
lemma F_shift_P (p q r : ℕ) (hp : 0 < p) (hpq : p < q) (hqr : q < r)
    (hcop : Nat.gcd (Nat.gcd p q) r = 1) (n A B C : ℤ)
    (hm : 1 ≤ n - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C) :
    let P := OMA.S_arxiv_2610_21627.growthPeriod p q r
    let g1 := Nat.gcd q r
    let g2 := Nat.gcd p r
    let g3 := Nat.gcd p q
    2 * (F_obj p q r (n + (P : ℤ)) (A + ((p * g1 : ℕ) : ℤ)) (B + ((q * g2 : ℕ) : ℤ))
      (C + ((r * g3 : ℕ) : ℤ)) - F_obj p q r n A B C) = 2 * n + (P : ℤ) := by
  have hq : 0 < q := by omega
  have hr : 0 < r := by omega
  set g1 := Nat.gcd q r
  set g2 := Nat.gcd p r
  set g3 := Nat.gcd p q
  set P := OMA.S_arxiv_2610_21627.growthPeriod p q r
  have hg1 : 0 < g1 := Nat.gcd_pos_of_pos_left r hq
  have hg2 : 0 < g2 := Nat.gcd_pos_of_pos_left r hp
  have hg3 : 0 < g3 := Nat.gcd_pos_of_pos_left q hp
  have hcop1 : Nat.Coprime p g1 := by
    rw [Nat.Coprime]
    calc Nat.gcd p (Nat.gcd q r) = Nat.gcd (Nat.gcd p q) r := (Nat.gcd_assoc p q r).symm
      _ = 1 := hcop
  have hcop2 : Nat.Coprime q g2 := by
    rw [Nat.Coprime]
    calc Nat.gcd q (Nat.gcd p r) = Nat.gcd (Nat.gcd q p) r := (Nat.gcd_assoc q p r).symm
      _ = Nat.gcd (Nat.gcd p q) r := by rw [Nat.gcd_comm q p]
      _ = 1 := hcop
  have hcop3 : Nat.Coprime r g3 := by rw [Nat.Coprime, Nat.gcd_comm]; exact hcop
  have hP_def : (P : ℤ) = (g3 : ℤ) * (r : ℤ) ^ 2 + (g2 : ℤ) * (q : ℤ) ^ 2 +
      (g1 : ℤ) * (p : ℤ) ^ 2 + (p : ℤ) * (q : ℤ) * (r : ℤ) := by
    dsimp only [P, OMA.S_arxiv_2610_21627.growthPeriod, g1, g2, g3]; push_cast; ring
  have hg1_P : (g1 : ℤ) ∣ (P : ℤ) := by
    rw [hP_def]
    have hq1 : (g1 : ℤ) ∣ (q : ℤ) := Int.ofNat_dvd.2 (Nat.gcd_dvd_left q r)
    have hr1 : (g1 : ℤ) ∣ (r : ℤ) := Int.ofNat_dvd.2 (Nat.gcd_dvd_right q r)
    exact dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (dvd_pow hr1 (by norm_num)) _)
      (dvd_mul_of_dvd_right (dvd_pow hq1 (by norm_num)) _))
      (dvd_mul_right _ _)) (dvd_mul_of_dvd_right hr1 _)
  have hg2_P : (g2 : ℤ) ∣ (P : ℤ) := by
    rw [hP_def]
    have hp2 : (g2 : ℤ) ∣ (p : ℤ) := Int.ofNat_dvd.2 (Nat.gcd_dvd_left p r)
    have hr2 : (g2 : ℤ) ∣ (r : ℤ) := Int.ofNat_dvd.2 (Nat.gcd_dvd_right p r)
    exact dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (dvd_pow hr2 (by norm_num)) _)
      (dvd_mul_right _ _)) (dvd_mul_of_dvd_right (dvd_pow hp2 (by norm_num)) _))
      (dvd_mul_of_dvd_right hr2 _)
  have hg3_P : (g3 : ℤ) ∣ (P : ℤ) := by
    rw [hP_def]
    have hp3 : (g3 : ℤ) ∣ (p : ℤ) := Int.ofNat_dvd.2 (Nat.gcd_dvd_left p q)
    have hq3 : (g3 : ℤ) ∣ (q : ℤ) := Int.ofNat_dvd.2 (Nat.gcd_dvd_right p q)
    exact dvd_add (dvd_add (dvd_add (dvd_mul_right _ _)
      (dvd_mul_of_dvd_right (dvd_pow hq3 (by norm_num)) _))
      (dvd_mul_of_dvd_right (dvd_pow hp3 (by norm_num)) _))
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp3 _) _)
  set m := n - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C
  have hm_shift : (n + (P : ℤ)) - (p : ℤ) * (A + ((p * g1 : ℕ) : ℤ)) -
      (q : ℤ) * (B + ((q * g2 : ℕ) : ℤ)) - (r : ℤ) * (C + ((r * g3 : ℕ) : ℤ)) =
      m + ((p * q * r : ℕ) : ℤ) := by
    dsimp only [m]; rw [hP_def]; push_cast; ring
  have hS1 : 2 * (S_sum p g1 (n + (P : ℤ)) (A + ((p * g1 : ℕ) : ℤ)) - S_sum p g1 n A) =
      2 * (p : ℤ) * (A + resBlock p g1 m) + (p : ℤ) * ((p : ℤ) - 1) * (g1 : ℤ) := by
    rw [S_sum_add_dvd p g1 hg1_P]
    have hsp := resBlock_spec p g1 hg1 hcop1 m
    have hd : (g1 : ℤ) ∣ (n - (p : ℤ) * (A + resBlock p g1 m)) := by
      have hq1 : (g1 : ℤ) ∣ (q : ℤ) := Int.ofNat_dvd.2 (Nat.gcd_dvd_left q r)
      have hr1 : (g1 : ℤ) ∣ (r : ℤ) := Int.ofNat_dvd.2 (Nat.gcd_dvd_right q r)
      have hrew : n - (p : ℤ) * (A + resBlock p g1 m) =
          (m - (p : ℤ) * resBlock p g1 m) + (q : ℤ) * B + (r : ℤ) * C := by dsimp only [m]; ring
      rw [hrew]
      exact dvd_add (dvd_add hsp.2.2 (dvd_mul_of_dvd_left hq1 B)) (dvd_mul_of_dvd_left hr1 C)
    have hcast : ((p * g1 : ℕ) : ℤ) = (p : ℤ) * (g1 : ℤ) := by push_cast; ring
    rw [hcast]
    exact S_sum_add_mul_block p g1 hg1 hcop1 n A (resBlock p g1 m) hsp.1 hsp.2.1 hd p
  have hS2 : 2 * (S_sum q g2 (n + (P : ℤ)) (B + ((q * g2 : ℕ) : ℤ)) - S_sum q g2 n B) =
      2 * (q : ℤ) * (B + resBlock q g2 m) + (q : ℤ) * ((q : ℤ) - 1) * (g2 : ℤ) := by
    rw [S_sum_add_dvd q g2 hg2_P]
    have hsp := resBlock_spec q g2 hg2 hcop2 m
    have hd : (g2 : ℤ) ∣ (n - (q : ℤ) * (B + resBlock q g2 m)) := by
      have hp2 : (g2 : ℤ) ∣ (p : ℤ) := Int.ofNat_dvd.2 (Nat.gcd_dvd_left p r)
      have hr2 : (g2 : ℤ) ∣ (r : ℤ) := Int.ofNat_dvd.2 (Nat.gcd_dvd_right p r)
      have hrew : n - (q : ℤ) * (B + resBlock q g2 m) =
          (m - (q : ℤ) * resBlock q g2 m) + (p : ℤ) * A + (r : ℤ) * C := by dsimp only [m]; ring
      rw [hrew]
      exact dvd_add (dvd_add hsp.2.2 (dvd_mul_of_dvd_left hp2 A)) (dvd_mul_of_dvd_left hr2 C)
    have hcast : ((q * g2 : ℕ) : ℤ) = (q : ℤ) * (g2 : ℤ) := by push_cast; ring
    rw [hcast]
    exact S_sum_add_mul_block q g2 hg2 hcop2 n B (resBlock q g2 m) hsp.1 hsp.2.1 hd q
  have hS3 : 2 * (S_sum r g3 (n + (P : ℤ)) (C + ((r * g3 : ℕ) : ℤ)) - S_sum r g3 n C) =
      2 * (r : ℤ) * (C + resBlock r g3 m) + (r : ℤ) * ((r : ℤ) - 1) * (g3 : ℤ) := by
    rw [S_sum_add_dvd r g3 hg3_P]
    have hsp := resBlock_spec r g3 hg3 hcop3 m
    have hd : (g3 : ℤ) ∣ (n - (r : ℤ) * (C + resBlock r g3 m)) := by
      have hp3 : (g3 : ℤ) ∣ (p : ℤ) := Int.ofNat_dvd.2 (Nat.gcd_dvd_left p q)
      have hq3 : (g3 : ℤ) ∣ (q : ℤ) := Int.ofNat_dvd.2 (Nat.gcd_dvd_right p q)
      have hrew : n - (r : ℤ) * (C + resBlock r g3 m) =
          (m - (r : ℤ) * resBlock r g3 m) + (p : ℤ) * A + (q : ℤ) * B := by dsimp only [m]; ring
      rw [hrew]
      exact dvd_add (dvd_add hsp.2.2 (dvd_mul_of_dvd_left hp3 A)) (dvd_mul_of_dvd_left hq3 B)
    have hcast : ((r * g3 : ℕ) : ℤ) = (r : ℤ) * (g3 : ℤ) := by push_cast; ring
    rw [hcast]
    exact S_sum_add_mul_block r g3 hg3 hcop3 n C (resBlock r g3 m) hsp.1 hsp.2.1 hd r
  have hpi := pi3_shift_pqr p q r hp hpq hqr hcop hm
  dsimp only [F_obj]
  rw [hm_shift]
  have hpqr_cast : ((p * q * r : ℕ) : ℤ) = (p : ℤ) * (q : ℤ) * (r : ℤ) := by push_cast; ring
  have hn_eq : n = m + (p : ℤ) * A + (q : ℤ) * B + (r : ℤ) * C := by dsimp only [m]; ring
  linarith

end PrefixSumsAndObjective

section GlobalMinimalityAndQWindow

/-- Reduced coefficients and period parameters for a coprime triple (p, q, r). -/
def g1Of (q r : ℕ) : ℕ := Nat.gcd q r
def g2Of (p r : ℕ) : ℕ := Nat.gcd p r
def g3Of (p q : ℕ) : ℕ := Nat.gcd p q
def a0Of (p q r : ℕ) : ℕ := p / (g2Of p r * g3Of p q)
def b0Of (p q r : ℕ) : ℕ := q / (g1Of q r * g3Of p q)
def c0Of (p q r : ℕ) : ℕ := r / (g1Of q r * g2Of p r)
def K1Of (q r : ℕ) : ℕ := q * r / g1Of q r
def K2Of (p r : ℕ) : ℕ := p * r / g2Of p r
def K3Of (p q : ℕ) : ℕ := p * q / g3Of p q
def M0Of (p q r : ℕ) : ℕ := a0Of p q r * K1Of q r
def QOf (p q r : ℕ) : ℕ := p * a0Of p q r + q * b0Of p q r + r * c0Of p q r + M0Of p q r

def floorA (p q r : ℕ) (n : ℕ) : ℤ := ((a0Of p q r * n / QOf p q r : ℕ) : ℤ)
def floorB (p q r : ℕ) (n : ℕ) : ℤ := ((b0Of p q r * n / QOf p q r : ℕ) : ℤ)
def floorC (p q r : ℕ) (n : ℕ) : ℤ := ((c0Of p q r * n / QOf p q r : ℕ) : ℤ)

noncomputable def M_val (p q r : ℕ) (n : ℕ) : ℤ :=
  F_obj p q r (n : ℤ) (floorA p q r n) (floorB p q r n) (floorC p q r n) -
    if QOf p q r ∣ n then 1 else 0

noncomputable def k_tilde (p q r : ℕ) (n : ℕ) : ℤ :=
  M_val p q r n - if QOf p q r ∣ n then 1 else 0

/-- Basic arithmetic identities for a coprime triple 1 <= p < q < r. -/
structure TripleFacts (p q r : ℕ) where
  hp : 0 < p
  hq : 0 < q
  hr : 0 < r
  hpq : p < q
  hqr : q < r
  hg1_pos : 0 < g1Of q r
  hg2_pos : 0 < g2Of p r
  hg3_pos : 0 < g3Of p q
  hcop_g12 : Nat.Coprime (g1Of q r) (g2Of p r)
  hcop_g13 : Nat.Coprime (g1Of q r) (g3Of p q)
  hcop_g23 : Nat.Coprime (g2Of p r) (g3Of p q)
  hp_eq : g2Of p r * g3Of p q * a0Of p q r = p
  hq_eq : g1Of q r * g3Of p q * b0Of p q r = q
  hr_eq : g1Of q r * g2Of p r * c0Of p q r = r
  ha0_pos : 0 < a0Of p q r
  hb0_pos : 0 < b0Of p q r
  hc0_pos : 0 < c0Of p q r
  hcop_ab : Nat.Coprime (a0Of p q r) (b0Of p q r)
  hcop_ac : Nat.Coprime (a0Of p q r) (c0Of p q r)
  hcop_bc : Nat.Coprime (b0Of p q r) (c0Of p q r)
  hK1_pos : 0 < K1Of q r
  hK2_pos : 0 < K2Of p r
  hK3_pos : 0 < K3Of p q
  hK1_eq : K1Of q r = g1Of q r * g2Of p r * g3Of p q * b0Of p q r * c0Of p q r
  hK2_eq : K2Of p r = g1Of q r * g2Of p r * g3Of p q * a0Of p q r * c0Of p q r
  hK3_eq : K3Of p q = g1Of q r * g2Of p r * g3Of p q * a0Of p q r * b0Of p q r
  hM0_1 : M0Of p q r = a0Of p q r * K1Of q r
  hM0_2 : M0Of p q r = b0Of p q r * K2Of p r
  hM0_3 : M0Of p q r = c0Of p q r * K3Of p q
  hM0_pos : 0 < M0Of p q r
  hP_eq : OMA.S_arxiv_2610_21627.growthPeriod p q r = g1Of q r * g2Of p r * g3Of p q * QOf p q r
  hQ_pos : 0 < QOf p q r
  hL_lt_Q : p + q + r < QOf p q r
  hpg1 : p * g1Of q r = a0Of p q r * (g1Of q r * g2Of p r * g3Of p q)
  hqg2 : q * g2Of p r = b0Of p q r * (g1Of q r * g2Of p r * g3Of p q)
  hrg3 : r * g3Of p q = c0Of p q r * (g1Of q r * g2Of p r * g3Of p q)

lemma mkTripleFacts {p q r : ℕ} (hp1 : 1 ≤ p) (hpq : p < q) (hqr : q < r)
    (hcop : Nat.gcd (Nat.gcd p q) r = 1) : TripleFacts p q r := by
  have hp : 0 < p := by omega
  have hq : 0 < q := by omega
  have hr : 0 < r := by omega
  set g1 := g1Of q r
  set g2 := g2Of p r
  set g3 := g3Of p q
  have hg1_pos : 0 < g1 := Nat.gcd_pos_of_pos_left r hq
  have hg2_pos : 0 < g2 := Nat.gcd_pos_of_pos_left r hp
  have hg3_pos : 0 < g3 := Nat.gcd_pos_of_pos_left q hp
  have hcop_g12 : Nat.Coprime g1 g2 := by
    rw [Nat.Coprime]
    have hd : Nat.gcd g1 g2 ∣ Nat.gcd (Nat.gcd p q) r := by
      refine Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) ?_
      · exact dvd_trans (Nat.gcd_dvd_right g1 g2) (Nat.gcd_dvd_left p r)
      · exact dvd_trans (Nat.gcd_dvd_left g1 g2) (Nat.gcd_dvd_left q r)
      · exact dvd_trans (Nat.gcd_dvd_left g1 g2) (Nat.gcd_dvd_right q r)
    rw [hcop] at hd; exact Nat.eq_one_of_dvd_one hd
  have hcop_g13 : Nat.Coprime g1 g3 := by
    rw [Nat.Coprime]
    have hd : Nat.gcd g1 g3 ∣ Nat.gcd (Nat.gcd p q) r := by
      refine Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) ?_
      · exact dvd_trans (Nat.gcd_dvd_right g1 g3) (Nat.gcd_dvd_left p q)
      · exact dvd_trans (Nat.gcd_dvd_right g1 g3) (Nat.gcd_dvd_right p q)
      · exact dvd_trans (Nat.gcd_dvd_left g1 g3) (Nat.gcd_dvd_right q r)
    rw [hcop] at hd; exact Nat.eq_one_of_dvd_one hd
  have hcop_g23 : Nat.Coprime g2 g3 := by
    rw [Nat.Coprime]
    have hd : Nat.gcd g2 g3 ∣ Nat.gcd (Nat.gcd p q) r := by
      refine Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) ?_
      · exact dvd_trans (Nat.gcd_dvd_right g2 g3) (Nat.gcd_dvd_left p q)
      · exact dvd_trans (Nat.gcd_dvd_right g2 g3) (Nat.gcd_dvd_right p q)
      · exact dvd_trans (Nat.gcd_dvd_left g2 g3) (Nat.gcd_dvd_right p r)
    rw [hcop] at hd; exact Nat.eq_one_of_dvd_one hd
  have hp_dvd : g2 * g3 ∣ p := hcop_g23.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left p r) (Nat.gcd_dvd_left p q)
  have hq_dvd : g1 * g3 ∣ q := hcop_g13.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left q r) (Nat.gcd_dvd_right p q)
  have hr_dvd : g1 * g2 ∣ r := hcop_g12.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_right q r) (Nat.gcd_dvd_right p r)
  have hp_eq : g2 * g3 * a0Of p q r = p := Nat.mul_div_cancel' hp_dvd
  have hq_eq : g1 * g3 * b0Of p q r = q := Nat.mul_div_cancel' hq_dvd
  have hr_eq : g1 * g2 * c0Of p q r = r := Nat.mul_div_cancel' hr_dvd
  have ha0_pos : 0 < a0Of p q r := by
    rcases Nat.eq_zero_or_pos (a0Of p q r) with h0 | hpos
    · rw [h0, mul_zero] at hp_eq; omega
    · exact hpos
  have hb0_pos : 0 < b0Of p q r := by
    rcases Nat.eq_zero_or_pos (b0Of p q r) with h0 | hpos
    · rw [h0, mul_zero] at hq_eq; omega
    · exact hpos
  have hc0_pos : 0 < c0Of p q r := by
    rcases Nat.eq_zero_or_pos (c0Of p q r) with h0 | hpos
    · rw [h0, mul_zero] at hr_eq; omega
    · exact hpos
  have hcop_ab : Nat.Coprime (a0Of p q r) (b0Of p q r) := by
    rw [Nat.Coprime]
    set d := Nat.gcd (a0Of p q r) (b0Of p q r)
    have hd_p : g3 * d ∣ p := by
      obtain ⟨k, hk⟩ := Nat.gcd_dvd_left (a0Of p q r) (b0Of p q r)
      exact ⟨g2 * k, by rw [← hp_eq, hk]; ring⟩
    have hd_q : g3 * d ∣ q := by
      obtain ⟨k, hk⟩ := Nat.gcd_dvd_right (a0Of p q r) (b0Of p q r)
      exact ⟨g1 * k, by rw [← hq_eq, hk]; ring⟩
    have hle : g3 * d ∣ g3 := Nat.dvd_gcd hd_p hd_q
    have hle' : g3 * d ≤ g3 * 1 := by rw [mul_one]; exact Nat.le_of_dvd hg3_pos hle
    have hd1 : d ≤ 1 := Nat.le_of_mul_le_mul_left hle' hg3_pos
    have hd0 : 0 < d := Nat.gcd_pos_of_pos_left _ ha0_pos
    omega
  have hcop_ac : Nat.Coprime (a0Of p q r) (c0Of p q r) := by
    rw [Nat.Coprime]
    set d := Nat.gcd (a0Of p q r) (c0Of p q r)
    have hd_p : g2 * d ∣ p := by
      obtain ⟨k, hk⟩ := Nat.gcd_dvd_left (a0Of p q r) (c0Of p q r)
      exact ⟨g3 * k, by rw [← hp_eq, hk]; ring⟩
    have hd_r : g2 * d ∣ r := by
      obtain ⟨k, hk⟩ := Nat.gcd_dvd_right (a0Of p q r) (c0Of p q r)
      exact ⟨g1 * k, by rw [← hr_eq, hk]; ring⟩
    have hle : g2 * d ∣ g2 := Nat.dvd_gcd hd_p hd_r
    have hle' : g2 * d ≤ g2 * 1 := by rw [mul_one]; exact Nat.le_of_dvd hg2_pos hle
    have hd1 : d ≤ 1 := Nat.le_of_mul_le_mul_left hle' hg2_pos
    have hd0 : 0 < d := Nat.gcd_pos_of_pos_left _ ha0_pos
    omega
  have hcop_bc : Nat.Coprime (b0Of p q r) (c0Of p q r) := by
    rw [Nat.Coprime]
    set d := Nat.gcd (b0Of p q r) (c0Of p q r)
    have hd_q : g1 * d ∣ q := by
      obtain ⟨k, hk⟩ := Nat.gcd_dvd_left (b0Of p q r) (c0Of p q r)
      exact ⟨g3 * k, by rw [← hq_eq, hk]; ring⟩
    have hd_r : g1 * d ∣ r := by
      obtain ⟨k, hk⟩ := Nat.gcd_dvd_right (b0Of p q r) (c0Of p q r)
      exact ⟨g2 * k, by rw [← hr_eq, hk]; ring⟩
    have hle : g1 * d ∣ g1 := Nat.dvd_gcd hd_q hd_r
    have hle' : g1 * d ≤ g1 * 1 := by rw [mul_one]; exact Nat.le_of_dvd hg1_pos hle
    have hd1 : d ≤ 1 := Nat.le_of_mul_le_mul_left hle' hg1_pos
    have hd0 : 0 < d := Nat.gcd_pos_of_pos_left _ hb0_pos
    omega
  have hK1_eq : K1Of q r = g1 * g2 * g3 * b0Of p q r * c0Of p q r := by
    unfold K1Of
    have h1 : q * r = g1 * (g1 * g2 * g3 * b0Of p q r * c0Of p q r) := by
      calc q * r = (g1 * g3 * b0Of p q r) * (g1 * g2 * c0Of p q r) := by rw [hq_eq, hr_eq]
        _ = g1 * (g1 * g2 * g3 * b0Of p q r * c0Of p q r) := by ring
    rw [h1, Nat.mul_div_cancel_left _ hg1_pos]
  have hK2_eq : K2Of p r = g1 * g2 * g3 * a0Of p q r * c0Of p q r := by
    unfold K2Of
    have h1 : p * r = g2 * (g1 * g2 * g3 * a0Of p q r * c0Of p q r) := by
      calc p * r = (g2 * g3 * a0Of p q r) * (g1 * g2 * c0Of p q r) := by rw [hp_eq, hr_eq]
        _ = g2 * (g1 * g2 * g3 * a0Of p q r * c0Of p q r) := by ring
    rw [h1, Nat.mul_div_cancel_left _ hg2_pos]
  have hK3_eq : K3Of p q = g1 * g2 * g3 * a0Of p q r * b0Of p q r := by
    unfold K3Of
    have h1 : p * q = g3 * (g1 * g2 * g3 * a0Of p q r * b0Of p q r) := by
      calc p * q = (g2 * g3 * a0Of p q r) * (g1 * g3 * b0Of p q r) := by rw [hp_eq, hq_eq]
        _ = g3 * (g1 * g2 * g3 * a0Of p q r * b0Of p q r) := by ring
    rw [h1, Nat.mul_div_cancel_left _ hg3_pos]
  have hK1_pos : 0 < K1Of q r := by
    rw [hK1_eq]; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hg1_pos hg2_pos) hg3_pos) hb0_pos) hc0_pos
  have hK2_pos : 0 < K2Of p r := by
    rw [hK2_eq]; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hg1_pos hg2_pos) hg3_pos) ha0_pos) hc0_pos
  have hK3_pos : 0 < K3Of p q := by
    rw [hK3_eq]; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hg1_pos hg2_pos) hg3_pos) ha0_pos) hb0_pos
  have hM0_1 : M0Of p q r = a0Of p q r * K1Of q r := rfl
  have hM0_2 : M0Of p q r = b0Of p q r * K2Of p r := by
    rw [hM0_1, hK1_eq, hK2_eq]; ring
  have hM0_3 : M0Of p q r = c0Of p q r * K3Of p q := by
    rw [hM0_1, hK1_eq, hK3_eq]; ring
  have hM0_pos : 0 < M0Of p q r := Nat.mul_pos ha0_pos hK1_pos
  have hP_eq : OMA.S_arxiv_2610_21627.growthPeriod p q r = g1 * g2 * g3 * QOf p q r := by
    unfold OMA.S_arxiv_2610_21627.growthPeriod QOf
    rw [hM0_1, hK1_eq]
    have h1 : g3 * r ^ 2 = g1 * g2 * g3 * (r * c0Of p q r) := by
      calc g3 * r ^ 2 = g3 * (r * (g1 * g2 * c0Of p q r)) := by rw [sq, hr_eq]
        _ = g1 * g2 * g3 * (r * c0Of p q r) := by ring
    have h2 : g2 * q ^ 2 = g1 * g2 * g3 * (q * b0Of p q r) := by
      calc g2 * q ^ 2 = g2 * (q * (g1 * g3 * b0Of p q r)) := by rw [sq, hq_eq]
        _ = g1 * g2 * g3 * (q * b0Of p q r) := by ring
    have h3 : g1 * p ^ 2 = g1 * g2 * g3 * (p * a0Of p q r) := by
      calc g1 * p ^ 2 = g1 * (p * (g2 * g3 * a0Of p q r)) := by rw [sq, hp_eq]
        _ = g1 * g2 * g3 * (p * a0Of p q r) := by ring
    have h4 : p * q * r = g1 * g2 * g3 * (a0Of p q r * (g1 * g2 * g3 * b0Of p q r * c0Of p q r)) := by
      calc p * q * r = (g2 * g3 * a0Of p q r) * (g1 * g3 * b0Of p q r) * (g1 * g2 * c0Of p q r) := by
            rw [hp_eq, hq_eq, hr_eq]
        _ = g1 * g2 * g3 * (a0Of p q r * (g1 * g2 * g3 * b0Of p q r * c0Of p q r)) := by ring
    change g3 * r ^ 2 + g2 * q ^ 2 + g1 * p ^ 2 + p * q * r = _
    rw [h1, h2, h3, h4]; ring
  have hL_lt_Q : p + q + r < QOf p q r := by
    unfold QOf
    have h1 : p ≤ p * a0Of p q r := Nat.le_mul_of_pos_right p ha0_pos
    have h2 : q ≤ q * b0Of p q r := Nat.le_mul_of_pos_right q hb0_pos
    have h3 : r ≤ r * c0Of p q r := Nat.le_mul_of_pos_right r hc0_pos
    omega
  have hQ_pos : 0 < QOf p q r := by omega
  have hpg1 : p * g1 = a0Of p q r * (g1 * g2 * g3) := by
    conv_lhs => rw [← hp_eq]
    ring
  have hqg2 : q * g2 = b0Of p q r * (g1 * g2 * g3) := by
    conv_lhs => rw [← hq_eq]
    ring
  have hrg3 : r * g3 = c0Of p q r * (g1 * g2 * g3) := by
    conv_lhs => rw [← hr_eq]
    ring
  exact ⟨hp, hq, hr, hpq, hqr, hg1_pos, hg2_pos, hg3_pos, hcop_g12, hcop_g13, hcop_g23,
    hp_eq, hq_eq, hr_eq, ha0_pos, hb0_pos, hc0_pos, hcop_ab, hcop_ac, hcop_bc,
    hK1_pos, hK2_pos, hK3_pos, hK1_eq, hK2_eq, hK3_eq, hM0_1, hM0_2, hM0_3, hM0_pos,
    hP_eq, hQ_pos, hL_lt_Q, hpg1, hqg2, hrg3⟩

/-- Shared bounds on a0*L, b0*L, c0*L relative to Q = QOf p q r. -/
private lemma L_mul_bounds {p q r : ℕ} (tf : TripleFacts p q r) :
    let L := p + q + r
    let Q := QOf p q r
    a0Of p q r * L < 2 * Q ∧
    b0Of p q r * L < 2 * Q ∧
    c0Of p q r * L < 2 * Q ∧
    (Q ≤ a0Of p q r * L → g1Of q r = q ∧ K1Of q r = r) ∧
    (Q ≤ b0Of p q r * L → g2Of p r = p ∧ K2Of p r = r ∧ a0Of p q r = 1) ∧
    (Q ≤ c0Of p q r * L → g3Of p q = p ∧ K3Of p q = q ∧ a0Of p q r = 1) ∧
    (a0Of p q r * L < Q ∨ b0Of p q r * L < Q) ∧
    (a0Of p q r * L < Q ∨ c0Of p q r * L < Q) ∧
    (b0Of p q r * L < Q ∨ c0Of p q r * L < Q) := by
  have hp := tf.hp; have hq := tf.hq; have hr := tf.hr
  have hpq := tf.hpq; have hqr := tf.hqr
  have hpa : 0 < p * a0Of p q r := Nat.mul_pos hp tf.ha0_pos
  have hqb : 0 < q * b0Of p q r := Nat.mul_pos hq tf.hb0_pos
  have hrc : 0 < r * c0Of p q r := Nat.mul_pos hr tf.hc0_pos
  have haL : a0Of p q r * (p + q + r) < 2 * QOf p q r := by
    have h1 : r ≤ K1Of q r := by
      have : K1Of q r = r * (q / g1Of q r) := mul_div_gcd_eq_mul_div_left q r hq
      rw [this]; exact Nat.le_mul_of_pos_right r (Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_left q r)) tf.hg1_pos)
    have hM : a0Of p q r * r ≤ M0Of p q r := by rw [tf.hM0_1]; exact Nat.mul_le_mul_left _ h1
    have hqlt : a0Of p q r * q < a0Of p q r * r := Nat.mul_lt_mul_of_pos_left hqr tf.ha0_pos
    unfold QOf
    have : a0Of p q r * (p + q + r) = p * a0Of p q r + a0Of p q r * q + a0Of p q r * r := by ring
    omega
  have hbL : b0Of p q r * (p + q + r) < 2 * QOf p q r := by
    have h1 : r ≤ K2Of p r := by
      have : K2Of p r = r * (p / g2Of p r) := mul_div_gcd_eq_mul_div_left p r hp
      rw [this]; exact Nat.le_mul_of_pos_right r (Nat.div_pos (Nat.le_of_dvd hp (Nat.gcd_dvd_left p r)) tf.hg2_pos)
    have hM : b0Of p q r * r ≤ M0Of p q r := by rw [tf.hM0_2]; exact Nat.mul_le_mul_left _ h1
    have hplt : b0Of p q r * p < b0Of p q r * r := Nat.mul_lt_mul_of_pos_left (lt_trans hpq hqr) tf.hb0_pos
    unfold QOf
    have : b0Of p q r * (p + q + r) = q * b0Of p q r + b0Of p q r * p + b0Of p q r * r := by ring
    omega
  have hcL : c0Of p q r * (p + q + r) < 2 * QOf p q r := by
    have h1 : q ≤ K3Of p q := by
      have : K3Of p q = q * (p / g3Of p q) := mul_div_gcd_eq_mul_div_left p q hp
      rw [this]; exact Nat.le_mul_of_pos_right q (Nat.div_pos (Nat.le_of_dvd hp (Nat.gcd_dvd_left p q)) tf.hg3_pos)
    have hM : c0Of p q r * q ≤ M0Of p q r := by rw [tf.hM0_3]; exact Nat.mul_le_mul_left _ h1
    have hplt : c0Of p q r * p < c0Of p q r * q := Nat.mul_lt_mul_of_pos_left hpq tf.hc0_pos
    unfold QOf
    have : c0Of p q r * (p + q + r) = r * c0Of p q r + c0Of p q r * p + c0Of p q r * q := by ring
    omega
  have hA_imp : QOf p q r ≤ a0Of p q r * (p + q + r) → g1Of q r = q ∧ K1Of q r = r := by
    intro hA
    have hK1_lt : K1Of q r < q + r := by
      by_contra hge
      have h1' : a0Of p q r * (q + r) ≤ M0Of p q r := by rw [tf.hM0_1]; exact Nat.mul_le_mul_left _ (by omega)
      unfold QOf at hA
      have : a0Of p q r * (p + q + r) = p * a0Of p q r + a0Of p q r * (q + r) := by ring
      omega
    have hg1_eq : g1Of q r = q := by
      have hd : g1Of q r ∣ q := Nat.gcd_dvd_left q r
      have hK1_def : K1Of q r = r * (q / g1Of q r) := mul_div_gcd_eq_mul_div_left q r hq
      have hqdiv : q / g1Of q r = 1 := by
        have hpos := Nat.div_pos (Nat.le_of_dvd hq hd) tf.hg1_pos
        by_contra hne
        have hge2 : 2 ≤ q / g1Of q r := by omega
        have : r * 2 ≤ K1Of q r := by rw [hK1_def]; exact Nat.mul_le_mul_left r hge2
        omega
      have := Nat.mul_div_cancel' hd; rw [hqdiv, mul_one] at this; exact this
    have hK1_r : K1Of q r = r := by
      unfold K1Of g1Of; rw [mul_div_gcd_eq_mul_div_left q r hq]; change r * (q / g1Of q r) = r
      rw [hg1_eq, Nat.div_self hq, mul_one]
    exact ⟨hg1_eq, hK1_r⟩
  have hB_imp : QOf p q r ≤ b0Of p q r * (p + q + r) → g2Of p r = p ∧ K2Of p r = r ∧ a0Of p q r = 1 := by
    intro hB
    have hK2_lt : K2Of p r < p + r := by
      by_contra hge
      have h1' : b0Of p q r * (p + r) ≤ M0Of p q r := by rw [tf.hM0_2]; exact Nat.mul_le_mul_left _ (by omega)
      unfold QOf at hB
      have : b0Of p q r * (p + q + r) = q * b0Of p q r + b0Of p q r * (p + r) := by ring
      omega
    have hg2_eq : g2Of p r = p := by
      have hd : g2Of p r ∣ p := Nat.gcd_dvd_left p r
      have hK2_def : K2Of p r = r * (p / g2Of p r) := mul_div_gcd_eq_mul_div_left p r hp
      have hpdiv : p / g2Of p r = 1 := by
        have hpos := Nat.div_pos (Nat.le_of_dvd hp hd) tf.hg2_pos
        by_contra hne
        have hge2 : 2 ≤ p / g2Of p r := by omega
        have : r * 2 ≤ K2Of p r := by rw [hK2_def]; exact Nat.mul_le_mul_left r hge2
        omega
      have := Nat.mul_div_cancel' hd; rw [hpdiv, mul_one] at this; exact this
    have hK2_r : K2Of p r = r := by
      unfold K2Of g2Of; rw [mul_div_gcd_eq_mul_div_left p r hp]; change r * (p / g2Of p r) = r
      rw [hg2_eq, Nat.div_self hp, mul_one]
    have ha0_1 : a0Of p q r = 1 := by
      have h1 := tf.hp_eq; rw [hg2_eq] at h1
      have h2 : p * (g3Of p q * a0Of p q r) = p * 1 := by linarith
      exact (mul_eq_one.1 (Nat.eq_of_mul_eq_mul_left hp h2)).2
    exact ⟨hg2_eq, hK2_r, ha0_1⟩
  have hC_imp : QOf p q r ≤ c0Of p q r * (p + q + r) → g3Of p q = p ∧ K3Of p q = q ∧ a0Of p q r = 1 := by
    intro hC
    have hK3_lt : K3Of p q < p + q := by
      by_contra hge
      have h1' : c0Of p q r * (p + q) ≤ M0Of p q r := by rw [tf.hM0_3]; exact Nat.mul_le_mul_left _ (by omega)
      unfold QOf at hC
      have : c0Of p q r * (p + q + r) = r * c0Of p q r + c0Of p q r * (p + q) := by ring
      omega
    have hg3_eq : g3Of p q = p := by
      have hd : g3Of p q ∣ p := Nat.gcd_dvd_left p q
      have hK3_def : K3Of p q = q * (p / g3Of p q) := mul_div_gcd_eq_mul_div_left p q hp
      have hpdiv : p / g3Of p q = 1 := by
        have hpos := Nat.div_pos (Nat.le_of_dvd hp hd) tf.hg3_pos
        by_contra hne
        have hge2 : 2 ≤ p / g3Of p q := by omega
        have : q * 2 ≤ K3Of p q := by rw [hK3_def]; exact Nat.mul_le_mul_left q hge2
        omega
      have := Nat.mul_div_cancel' hd; rw [hpdiv, mul_one] at this; exact this
    have hK3_q : K3Of p q = q := by
      unfold K3Of g3Of; rw [mul_div_gcd_eq_mul_div_left p q hp]; change q * (p / g3Of p q) = q
      rw [hg3_eq, Nat.div_self hp, mul_one]
    have ha0_1 : a0Of p q r = 1 := by
      have h1 := tf.hp_eq; rw [hg3_eq] at h1
      have h2 : p * (g2Of p r * a0Of p q r) = p * 1 := by linarith
      exact (mul_eq_one.1 (Nat.eq_of_mul_eq_mul_left hp h2)).2
    exact ⟨hg3_eq, hK3_q, ha0_1⟩
  have hnotAB : a0Of p q r * (p + q + r) < QOf p q r ∨ b0Of p q r * (p + q + r) < QOf p q r := by
    by_cases hB : b0Of p q r * (p + q + r) < QOf p q r
    · exact Or.inr hB
    · left; rw [(hB_imp (by omega)).2.2, one_mul]; exact tf.hL_lt_Q
  have hnotAC : a0Of p q r * (p + q + r) < QOf p q r ∨ c0Of p q r * (p + q + r) < QOf p q r := by
    by_cases hC : c0Of p q r * (p + q + r) < QOf p q r
    · exact Or.inr hC
    · left; rw [(hC_imp (by omega)).2.2, one_mul]; exact tf.hL_lt_Q
  have hnotBC : b0Of p q r * (p + q + r) < QOf p q r ∨ c0Of p q r * (p + q + r) < QOf p q r := by
    by_cases hB : b0Of p q r * (p + q + r) < QOf p q r
    · exact Or.inl hB
    · by_cases hC : c0Of p q r * (p + q + r) < QOf p q r
      · exact Or.inr hC
      · exfalso
        have ⟨hg2_eq, hK2_r, _⟩ := hB_imp (by omega)
        have ⟨hg3_eq, _, _⟩ := hC_imp (by omega)
        have hp1' : p = 1 := by
          have h1 := tf.hcop_g23; rw [hg2_eq, hg3_eq, Nat.Coprime, Nat.gcd_self] at h1; exact h1
        have hbc : b0Of p q r < c0Of p q r := by
          have hq' := tf.hq_eq; have hr' := tf.hr_eq
          rw [hg3_eq] at hq'; rw [hg2_eq] at hr'
          have hlt' : g1Of q r * p * b0Of p q r < g1Of q r * p * c0Of p q r := by omega
          exact (Nat.mul_lt_mul_left (Nat.mul_pos tf.hg1_pos hp)).1 hlt'
        have hpb : p * b0Of p q r = b0Of p q r := by
          calc p * b0Of p q r = 1 * b0Of p q r := congrArg (· * _) hp1'
            _ = b0Of p q r := one_mul _
        have hc_le : c0Of p q r ≤ r * c0Of p q r := Nat.le_mul_of_pos_left _ hr
        have hB' : QOf p q r ≤ b0Of p q r * (p + q + r) := by omega
        unfold QOf at hB'; rw [tf.hM0_2, hK2_r] at hB'
        have hexp : b0Of p q r * (p + q + r) = p * b0Of p q r + q * b0Of p q r + b0Of p q r * r := by ring
        omega
  exact ⟨haL, hbL, hcL, hA_imp, hB_imp, hC_imp, hnotAB, hnotAC, hnotBC⟩

/-- Initial conditions: for 1 <= n < p + q + r, k_tilde n = 0; and k_tilde (p + q + r) = 1. -/
lemma k_tilde_init {p q r : ℕ} (tf : TripleFacts p q r) :
    (∀ n : ℕ, 1 ≤ n → n < p + q + r → k_tilde p q r n = 0) ∧
    k_tilde p q r (p + q + r) = 1 := by
  have hp := tf.hp; have hq := tf.hq; have hr := tf.hr
  have hpa : 0 < p * a0Of p q r := Nat.mul_pos hp tf.ha0_pos
  have hqb : 0 < q * b0Of p q r := Nat.mul_pos hq tf.hb0_pos
  have hrc : 0 < r * c0Of p q r := Nat.mul_pos hr tf.hc0_pos
  obtain ⟨haL, hbL, hcL, hA_imp, hB_imp, hC_imp, hnotAB, hnotAC, hnotBC⟩ := L_mul_bounds tf
  have hF_eq_zero : ∀ n : ℕ, 1 ≤ n → n ≤ p + q + r →
      F_obj p q r (n : ℤ) (floorA p q r n) (floorB p q r n) (floorC p q r n) = pi3 p q r (n : ℤ) := by
    intro n hn1 hnL
    have hA_le : a0Of p q r * n / QOf p q r ≤ 1 := by
      have : a0Of p q r * n < 2 * QOf p q r := lt_of_le_of_lt (Nat.mul_le_mul_left _ hnL) haL
      exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul tf.hQ_pos).2 (by omega))
    have hB_le : b0Of p q r * n / QOf p q r ≤ 1 := by
      have : b0Of p q r * n < 2 * QOf p q r := lt_of_le_of_lt (Nat.mul_le_mul_left _ hnL) hbL
      exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul tf.hQ_pos).2 (by omega))
    have hC_le : c0Of p q r * n / QOf p q r ≤ 1 := by
      have : c0Of p q r * n < 2 * QOf p q r := lt_of_le_of_lt (Nat.mul_le_mul_left _ hnL) hcL
      exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul tf.hQ_pos).2 (by omega))
    have hF0 : F_obj p q r (n : ℤ) 0 0 0 = pi3 p q r (n : ℤ) := by
      unfold F_obj; rw [S_sum_zero, S_sum_zero, S_sum_zero]; simp
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hA_le with hA0 | hA1
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hB_le with hB0 | hB1
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hC_le with hC0 | hC1
        · unfold floorA floorB floorC; rw [hA0, hB0, hC0]; simpa using hF0
        · unfold floorA floorB floorC; rw [hA0, hB0, hC1]; push_cast
          have hQle : QOf p q r ≤ c0Of p q r * n := by
            have h1 : 1 * QOf p q r ≤ c0Of p q r * n := (Nat.le_div_iff_mul_le tf.hQ_pos).1 (by rw [hC1])
            omega
          have ⟨hg3_eq, hK3_q, _⟩ := hC_imp (le_trans hQle (Nat.mul_le_mul_left _ hnL))
          have hn_gt : q + r < n := by
            by_contra hle
            have h1' : c0Of p q r * n ≤ c0Of p q r * (q + r) := Nat.mul_le_mul_left _ (by omega)
            unfold QOf at hQle; rw [tf.hM0_3, hK3_q] at hQle
            have : c0Of p q r * (q + r) = r * c0Of p q r + c0Of p q r * q := by ring
            omega
          have hstep := F_step_C p q r hp hq hr (n : ℤ) 0 0 0
          simp only [zero_add, mul_zero, mul_one, sub_zero] at hstep
          by_cases hL : n = p + q + r
          · subst hL
            have hrew : ((p + q + r : ℕ) : ℤ) - (r : ℤ) = (p : ℤ) + (q : ℤ) := by push_cast; ring
            rw [hrew] at hstep
            have hdvd : (Nat.gcd p q : ℤ) ∣ ((p : ℤ) + (q : ℤ)) :=
              dvd_add (Int.ofNat_dvd.2 (Nat.gcd_dvd_left p q)) (Int.ofNat_dvd.2 (Nat.gcd_dvd_right p q))
            have hpi : pi2 p q ((p : ℤ) + (q : ℤ)) = 1 := by
              have h := pi2_add_left p q hp hq (q : ℤ)
              have h0 : pi2 p q (q : ℤ) = 0 := pi2_eq_zero_of_lt p q hp hq (by omega)
              rw [add_comm (q : ℤ) (p : ℤ), h0, sub_zero, if_pos ⟨by omega, dvd_refl _⟩] at h
              exact h
            rw [if_pos hdvd, hpi] at hstep; linarith [hF0]
          · have hndvd : ¬ ((Nat.gcd p q : ℤ) ∣ ((n : ℤ) - (r : ℤ))) := by
              intro hd
              have hd' : p ∣ (n - r) := by
                have h1' : (g3Of p q : ℤ) ∣ ((n - r : ℕ) : ℤ) := by rw [Nat.cast_sub (by omega : r ≤ n)]; exact hd
                rw [hg3_eq, Int.ofNat_dvd] at h1'; exact h1'
              have hdq : p ∣ q := by rw [← hg3_eq]; exact Nat.gcd_dvd_right p q
              have hdiff : p ∣ (n - r - q) := Nat.dvd_sub hd' hdq
              have hle : p ≤ n - r - q := Nat.le_of_dvd (by omega) hdiff
              omega
            rw [if_neg hndvd, pi2_eq_zero_of_not_dvd_gcd p q hp hq hndvd] at hstep
            linarith [hF0]
      · have hQle : QOf p q r ≤ b0Of p q r * n := by
          have h1 : 1 * QOf p q r ≤ b0Of p q r * n := (Nat.le_div_iff_mul_le tf.hQ_pos).1 (by rw [hB1])
          omega
        have hQB : QOf p q r ≤ b0Of p q r * (p + q + r) := le_trans hQle (Nat.mul_le_mul_left _ hnL)
        have hC0 : c0Of p q r * n / QOf p q r = 0 := by
          apply Nat.div_eq_of_lt
          exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hnL) (hnotBC.resolve_left (not_lt_of_ge hQB))
        unfold floorA floorB floorC; rw [hA0, hB1, hC0]; push_cast
        have ⟨hg2_eq, hK2_r, _⟩ := hB_imp hQB
        have hn_gt : q + r < n := by
          by_contra hle
          have h1' : b0Of p q r * n ≤ b0Of p q r * (q + r) := Nat.mul_le_mul_left _ (by omega)
          unfold QOf at hQle; rw [tf.hM0_2, hK2_r] at hQle
          have : b0Of p q r * (q + r) = q * b0Of p q r + b0Of p q r * r := by ring
          omega
        have hstep := F_step_B p q r hp hq hr (n : ℤ) 0 0 0
        simp only [zero_add, mul_zero, mul_one, sub_zero] at hstep
        by_cases hL : n = p + q + r
        · subst hL
          have hrew : ((p + q + r : ℕ) : ℤ) - (q : ℤ) = (p : ℤ) + (r : ℤ) := by push_cast; ring
          rw [hrew] at hstep
          have hdvd : (Nat.gcd p r : ℤ) ∣ ((p : ℤ) + (r : ℤ)) :=
            dvd_add (Int.ofNat_dvd.2 (Nat.gcd_dvd_left p r)) (Int.ofNat_dvd.2 (Nat.gcd_dvd_right p r))
          have hpi : pi2 p r ((p : ℤ) + (r : ℤ)) = 1 := by
            have h := pi2_add_left p r hp hr (r : ℤ)
            have h0 : pi2 p r (r : ℤ) = 0 := pi2_eq_zero_of_lt p r hp hr (by omega)
            rw [add_comm (r : ℤ) (p : ℤ), h0, sub_zero, if_pos ⟨by omega, dvd_refl _⟩] at h
            exact h
          rw [if_pos hdvd, hpi] at hstep; linarith [hF0]
        · have hndvd : ¬ ((Nat.gcd p r : ℤ) ∣ ((n : ℤ) - (q : ℤ))) := by
            intro hd
            have hd' : p ∣ (n - q) := by
              have h1' : (g2Of p r : ℤ) ∣ ((n - q : ℕ) : ℤ) := by rw [Nat.cast_sub (by omega : q ≤ n)]; exact hd
              rw [hg2_eq, Int.ofNat_dvd] at h1'; exact h1'
            have hdr : p ∣ r := by rw [← hg2_eq]; exact Nat.gcd_dvd_right p r
            have hdiff : p ∣ (n - q - r) := Nat.dvd_sub hd' hdr
            have hle : p ≤ n - q - r := Nat.le_of_dvd (by omega) hdiff
            omega
          rw [if_neg hndvd, pi2_eq_zero_of_not_dvd_gcd p r hp hr hndvd] at hstep
          linarith [hF0]
    · have hQle : QOf p q r ≤ a0Of p q r * n := by
        have h1 : 1 * QOf p q r ≤ a0Of p q r * n := (Nat.le_div_iff_mul_le tf.hQ_pos).1 (by rw [hA1])
        omega
      have hQA : QOf p q r ≤ a0Of p q r * (p + q + r) := le_trans hQle (Nat.mul_le_mul_left _ hnL)
      have hB0 : b0Of p q r * n / QOf p q r = 0 := by
        apply Nat.div_eq_of_lt
        exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hnL) (hnotAB.resolve_left (not_lt_of_ge hQA))
      have hC0 : c0Of p q r * n / QOf p q r = 0 := by
        apply Nat.div_eq_of_lt
        exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hnL) (hnotAC.resolve_left (not_lt_of_ge hQA))
      unfold floorA floorB floorC; rw [hA1, hB0, hC0]; push_cast
      have ⟨hg1_eq, hK1_r⟩ := hA_imp hQA
      have hn_gt : p + r < n := by
        by_contra hle
        have h1' : a0Of p q r * n ≤ a0Of p q r * (p + r) := Nat.mul_le_mul_left _ (by omega)
        unfold QOf at hQle; rw [tf.hM0_1, hK1_r] at hQle
        have : a0Of p q r * (p + r) = p * a0Of p q r + a0Of p q r * r := by ring
        omega
      have hstep := F_step_A p q r hp hq hr (n : ℤ) 0 0 0
      simp only [zero_add, mul_zero, mul_one, sub_zero] at hstep
      by_cases hL : n = p + q + r
      · subst hL
        have hrew : ((p + q + r : ℕ) : ℤ) - (p : ℤ) = (q : ℤ) + (r : ℤ) := by push_cast; ring
        rw [hrew] at hstep
        have hdvd : (Nat.gcd q r : ℤ) ∣ ((q : ℤ) + (r : ℤ)) :=
          dvd_add (Int.ofNat_dvd.2 (Nat.gcd_dvd_left q r)) (Int.ofNat_dvd.2 (Nat.gcd_dvd_right q r))
        have hpi : pi2 q r ((q : ℤ) + (r : ℤ)) = 1 := by
          have h := pi2_add_left q r hq hr (r : ℤ)
          have h0 : pi2 q r (r : ℤ) = 0 := pi2_eq_zero_of_lt q r hq hr (by omega)
          rw [add_comm (r : ℤ) (q : ℤ), h0, sub_zero, if_pos ⟨by omega, dvd_refl _⟩] at h
          exact h
        rw [if_pos hdvd, hpi] at hstep; linarith [hF0]
      · have hndvd : ¬ ((Nat.gcd q r : ℤ) ∣ ((n : ℤ) - (p : ℤ))) := by
          intro hd
          have hd' : q ∣ (n - p) := by
            have h1' : (g1Of q r : ℤ) ∣ ((n - p : ℕ) : ℤ) := by rw [Nat.cast_sub (by omega : p ≤ n)]; exact hd
            rw [hg1_eq, Int.ofNat_dvd] at h1'; exact h1'
          have hdr : q ∣ r := by rw [← hg1_eq]; exact Nat.gcd_dvd_right q r
          have hdiff : q ∣ (n - p - r) := Nat.dvd_sub hd' hdr
          have hle : q ≤ n - p - r := Nat.le_of_dvd (by omega) hdiff
          omega
        rw [if_neg hndvd, pi2_eq_zero_of_not_dvd_gcd q r hq hr hndvd] at hstep
        linarith [hF0]
  constructor
  · intro n hn1 hnlt
    unfold k_tilde M_val
    have hnd : ¬ (QOf p q r ∣ n) := Nat.not_dvd_of_pos_of_lt (by omega) (lt_trans hnlt tf.hL_lt_Q)
    rw [if_neg hnd, hF_eq_zero n hn1 (le_of_lt hnlt), pi3_eq_zero_of_lt p q r hp hq hr (by omega)]
    ring
  · unfold k_tilde M_val
    have hnd : ¬ (QOf p q r ∣ (p + q + r)) := Nat.not_dvd_of_pos_of_lt (by omega) tf.hL_lt_Q
    rw [if_neg hnd, hF_eq_zero (p + q + r) (by omega) (le_refl _)]
    have hcast : ((p + q + r : ℕ) : ℤ) = (p : ℤ) + (q : ℤ) + (r : ℤ) := by push_cast; ring
    rw [hcast, pi3_at_sum p q r hp hq hr]
    ring

/-- Shift identity for k_tilde by P = growthPeriod p q r (Corollary of Lemma 4). -/
lemma k_tilde_shift_P {p q r : ℕ} (tf : TripleFacts p q r) (hcop : Nat.gcd (Nat.gcd p q) r = 1)
    {n : ℕ} (hn : 1 ≤ n) :
    let P := OMA.S_arxiv_2610_21627.growthPeriod p q r
    2 * (k_tilde p q r (n + P) - k_tilde p q r n) = 2 * (n : ℤ) + (P : ℤ) := by
  set P := OMA.S_arxiv_2610_21627.growthPeriod p q r
  set G := g1Of q r * g2Of p r * g3Of p q
  have hP_def : P = G * QOf p q r := tf.hP_eq
  have hQP : QOf p q r ∣ P := ⟨G, by rw [hP_def]; ring⟩
  have hdiv_iff : (QOf p q r ∣ (n + P)) ↔ (QOf p q r ∣ n) := Nat.dvd_add_left hQP
  have hA_sh : floorA p q r (n + P) = floorA p q r n + ((p * g1Of q r : ℕ) : ℤ) := by
    unfold floorA
    have h1 : a0Of p q r * (n + P) = a0Of p q r * n + (p * g1Of q r) * QOf p q r := by
      rw [mul_add, hP_def]; dsimp only [G]; rw [tf.hpg1]; ring
    rw [h1, Nat.add_mul_div_right _ _ tf.hQ_pos]; push_cast; ring
  have hB_sh : floorB p q r (n + P) = floorB p q r n + ((q * g2Of p r : ℕ) : ℤ) := by
    unfold floorB
    have h1 : b0Of p q r * (n + P) = b0Of p q r * n + (q * g2Of p r) * QOf p q r := by
      rw [mul_add, hP_def]; dsimp only [G]; rw [tf.hqg2]; ring
    rw [h1, Nat.add_mul_div_right _ _ tf.hQ_pos]; push_cast; ring
  have hC_sh : floorC p q r (n + P) = floorC p q r n + ((r * g3Of p q : ℕ) : ℤ) := by
    unfold floorC
    have h1 : c0Of p q r * (n + P) = c0Of p q r * n + (r * g3Of p q) * QOf p q r := by
      rw [mul_add, hP_def]; dsimp only [G]; rw [tf.hrg3]; ring
    rw [h1, Nat.add_mul_div_right _ _ tf.hQ_pos]; push_cast; ring
  have hm_ge1 : 1 ≤ (n : ℤ) - (p : ℤ) * floorA p q r n - (q : ℤ) * floorB p q r n - (r : ℤ) * floorC p q r n := by
    have h1 : QOf p q r * (a0Of p q r * n / QOf p q r) ≤ a0Of p q r * n :=
      Nat.mul_div_le (a0Of p q r * n) (QOf p q r)
    have h2 : QOf p q r * (b0Of p q r * n / QOf p q r) ≤ b0Of p q r * n :=
      Nat.mul_div_le (b0Of p q r * n) (QOf p q r)
    have h3 : QOf p q r * (c0Of p q r * n / QOf p q r) ≤ c0Of p q r * n :=
      Nat.mul_div_le (c0Of p q r * n) (QOf p q r)
    have hQm : (M0Of p q r : ℤ) * (n : ℤ) ≤
        (QOf p q r : ℤ) * ((n : ℤ) - (p : ℤ) * floorA p q r n - (q : ℤ) * floorB p q r n - (r : ℤ) * floorC p q r n) := by
      unfold floorA floorB floorC
      have hQ_z : (QOf p q r : ℤ) = (p : ℤ) * (a0Of p q r : ℤ) + (q : ℤ) * (b0Of p q r : ℤ) +
          (r : ℤ) * (c0Of p q r : ℤ) + (M0Of p q r : ℤ) := by unfold QOf; push_cast; ring
      have h1z : (QOf p q r : ℤ) * ((a0Of p q r * n / QOf p q r : ℕ) : ℤ) ≤ (a0Of p q r : ℤ) * (n : ℤ) := by
        exact_mod_cast h1
      have h2z : (QOf p q r : ℤ) * ((b0Of p q r * n / QOf p q r : ℕ) : ℤ) ≤ (b0Of p q r : ℤ) * (n : ℤ) := by
        exact_mod_cast h2
      have h3z : (QOf p q r : ℤ) * ((c0Of p q r * n / QOf p q r : ℕ) : ℤ) ≤ (c0Of p q r : ℤ) * (n : ℤ) := by
        exact_mod_cast h3
      have h1p := mul_le_mul_of_nonneg_left h1z (Int.natCast_nonneg p)
      have h2q := mul_le_mul_of_nonneg_left h2z (Int.natCast_nonneg q)
      have h3r := mul_le_mul_of_nonneg_left h3z (Int.natCast_nonneg r)
      nlinarith
    have hpos : (0 : ℤ) < (M0Of p q r : ℤ) * (n : ℤ) := by
      have hM : (0 : ℤ) < (M0Of p q r : ℤ) := by exact_mod_cast tf.hM0_pos
      have hn' : (0 : ℤ) < (n : ℤ) := by omega
      exact mul_pos hM hn'
    have hQpos : (0 : ℤ) < (QOf p q r : ℤ) := by exact_mod_cast tf.hQ_pos
    have hgt0 : (0 : ℤ) < (n : ℤ) - (p : ℤ) * floorA p q r n - (q : ℤ) * floorB p q r n - (r : ℤ) * floorC p q r n :=
      pos_of_mul_pos_right (lt_of_lt_of_le hpos hQm) (le_of_lt hQpos)
    omega
  have hF := F_shift_P p q r tf.hp tf.hpq tf.hqr hcop (n : ℤ)
    (floorA p q r n) (floorB p q r n) (floorC p q r n) hm_ge1
  dsimp only
  unfold k_tilde M_val
  change 2 * (((F_obj p q r ((n + P : ℕ) : ℤ) (floorA p q r (n + P)) (floorB p q r (n + P)) (floorC p q r (n + P)) -
    if QOf p q r ∣ n + P then 1 else 0) - if QOf p q r ∣ n + P then 1 else 0) -
    ((F_obj p q r (n : ℤ) (floorA p q r n) (floorB p q r n) (floorC p q r n) -
    if QOf p q r ∣ n then 1 else 0) - if QOf p q r ∣ n then 1 else 0)) = 2 * (n : ℤ) + (P : ℤ)
  rw [hA_sh, hB_sh, hC_sh]
  have hcast : ((n + P : ℕ) : ℤ) = (n : ℤ) + (P : ℤ) := by push_cast; ring
  rw [hcast]
  dsimp only [g1Of, g2Of, g3Of] at hF ⊢
  by_cases hd : QOf p q r ∣ n
  · rw [if_pos hd, if_pos (hdiv_iff.2 hd)]; linarith
  · rw [if_neg hd, if_neg (fun h => hd (hdiv_iff.1 h))]; linarith

/-- Helper: exact F values on the 8 corners of the unit cube at n = m0 * Q. -/
lemma F_at_mul_Q_cube {p q r : ℕ} (tf : TripleFacts p q r) {m0 : ℕ} (hm0 : 1 ≤ m0) :
    let n : ℤ := ((m0 * QOf p q r : ℕ) : ℤ)
    let A0 : ℤ := ((m0 * a0Of p q r : ℕ) : ℤ)
    let B0 : ℤ := ((m0 * b0Of p q r : ℕ) : ℤ)
    let C0 : ℤ := ((m0 * c0Of p q r : ℕ) : ℤ)
    let V0 := F_obj p q r n A0 B0 C0
    F_obj p q r n (A0 - 1) B0 C0 = V0 - 1 ∧
    F_obj p q r n A0 (B0 - 1) C0 = V0 - 1 ∧
    F_obj p q r n A0 B0 (C0 - 1) = V0 - 1 ∧
    F_obj p q r n A0 (B0 - 1) (C0 - 1) = V0 - 1 ∧
    F_obj p q r n (A0 - 1) B0 (C0 - 1) = V0 - 1 ∧
    F_obj p q r n (A0 - 1) (B0 - 1) C0 = V0 - 1 ∧
    F_obj p q r n (A0 - 1) (B0 - 1) (C0 - 1) = V0 := by
  set n : ℤ := ((m0 * QOf p q r : ℕ) : ℤ)
  set A0 : ℤ := ((m0 * a0Of p q r : ℕ) : ℤ)
  set B0 : ℤ := ((m0 * b0Of p q r : ℕ) : ℤ)
  set C0 : ℤ := ((m0 * c0Of p q r : ℕ) : ℤ)
  set M : ℤ := ((m0 * M0Of p q r : ℕ) : ℤ)
  have hm_eq : n - (p : ℤ) * A0 - (q : ℤ) * B0 - (r : ℤ) * C0 = M := by
    dsimp only [n, A0, B0, C0, M]; unfold QOf; push_cast; ring
  have hM_K1 : M = A0 * (K1Of q r : ℤ) := by
    dsimp only [M, A0]; rw [tf.hM0_1]; push_cast; ring
  have hM_K2 : M = B0 * (K2Of p r : ℤ) := by
    dsimp only [M, B0]; rw [tf.hM0_2]; push_cast; ring
  have hM_K3 : M = C0 * (K3Of p q : ℤ) := by
    dsimp only [M, C0]; rw [tf.hM0_3]; push_cast; ring
  have hg1_M : (Nat.gcd q r : ℤ) ∣ M := by
    rw [hM_K1]; exact dvd_mul_of_dvd_right (Int.ofNat_dvd.2 (by
      rw [show K1Of q r = q * (r / Nat.gcd q r) from mul_div_gcd_eq_mul_div q r tf.hq]
      exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left q r) _)) _
  have hg2_M : (Nat.gcd p r : ℤ) ∣ M := by
    rw [hM_K2]; exact dvd_mul_of_dvd_right (Int.ofNat_dvd.2 (by
      rw [show K2Of p r = p * (r / Nat.gcd p r) from mul_div_gcd_eq_mul_div p r tf.hp]
      exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left p r) _)) _
  have hg3_M : (Nat.gcd p q : ℤ) ∣ M := by
    rw [hM_K3]; exact dvd_mul_of_dvd_right (Int.ofNat_dvd.2 (by
      rw [show K3Of p q = p * (q / Nat.gcd p q) from mul_div_gcd_eq_mul_div p q tf.hp]
      exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left p q) _)) _
  have hp_M : (p : ℤ) ∣ M := by
    rw [hM_K2]; exact dvd_mul_of_dvd_right (Int.ofNat_dvd.2 (by
      rw [show K2Of p r = p * (r / Nat.gcd p r) from mul_div_gcd_eq_mul_div p r tf.hp]
      exact dvd_mul_right p _)) _
  have hq_M : (q : ℤ) ∣ M := by
    rw [hM_K1]; exact dvd_mul_of_dvd_right (Int.ofNat_dvd.2 (by
      rw [show K1Of q r = q * (r / Nat.gcd q r) from mul_div_gcd_eq_mul_div q r tf.hq]
      exact dvd_mul_right q _)) _
  have hr_M : (r : ℤ) ∣ M := by
    rw [hM_K1]; exact dvd_mul_of_dvd_right (Int.ofNat_dvd.2 (by
      rw [show K1Of q r = r * (q / Nat.gcd q r) from mul_div_gcd_eq_mul_div_left q r tf.hq]
      exact dvd_mul_right r _)) _
  have hpi1 : pi2 q r M = A0 - 1 := by
    have h1 := pi2_eq_of_dvd_lcm q r tf.hq tf.hr (k := m0 * a0Of p q r) (Nat.mul_pos hm0 tf.ha0_pos)
    have harg : ((m0 * a0Of p q r : ℕ) : ℤ) * ((q * r / Nat.gcd q r : ℕ) : ℤ) = M := by
      rw [hM_K1]; rfl
    rw [harg] at h1; exact h1
  have hpi2 : pi2 p r M = B0 - 1 := by
    have h1 := pi2_eq_of_dvd_lcm p r tf.hp tf.hr (k := m0 * b0Of p q r) (Nat.mul_pos hm0 tf.hb0_pos)
    have harg : ((m0 * b0Of p q r : ℕ) : ℤ) * ((p * r / Nat.gcd p r : ℕ) : ℤ) = M := by
      rw [hM_K2]; rfl
    rw [harg] at h1; exact h1
  have hpi3 : pi2 p q M = C0 - 1 := by
    have h1 := pi2_eq_of_dvd_lcm p q tf.hp tf.hq (k := m0 * c0Of p q r) (Nat.mul_pos hm0 tf.hc0_pos)
    have harg : ((m0 * c0Of p q r : ℕ) : ℤ) * ((p * q / Nat.gcd p q : ℕ) : ℤ) = M := by
      rw [hM_K3]; rfl
    rw [harg] at h1; exact h1
  have hM_pos : 1 ≤ M := by
    dsimp only [M]; have := Nat.mul_pos hm0 tf.hM0_pos; omega
  -- Single steps down from (A0, B0, C0)
  have hA : F_obj p q r n (A0 - 1) B0 C0 = F_obj p q r n A0 B0 C0 - 1 := by
    have h := F_step_A p q r tf.hp tf.hq tf.hr n (A0 - 1) B0 C0
    rw [sub_add_cancel, hm_eq, if_pos hg1_M, hpi1] at h; linarith
  have hB : F_obj p q r n A0 (B0 - 1) C0 = F_obj p q r n A0 B0 C0 - 1 := by
    have h := F_step_B p q r tf.hp tf.hq tf.hr n A0 (B0 - 1) C0
    rw [sub_add_cancel, hm_eq, if_pos hg2_M, hpi2] at h; linarith
  have hC : F_obj p q r n A0 B0 (C0 - 1) = F_obj p q r n A0 B0 C0 - 1 := by
    have h := F_step_C p q r tf.hp tf.hq tf.hr n A0 B0 (C0 - 1)
    rw [sub_add_cancel, hm_eq, if_pos hg3_M, hpi3] at h; linarith
  -- Double steps down (each adds 0 because pi2 increases by 1!)
  have hBC : F_obj p q r n A0 (B0 - 1) (C0 - 1) = F_obj p q r n A0 B0 C0 - 1 := by
    have h := F_step_C p q r tf.hp tf.hq tf.hr n A0 (B0 - 1) (C0 - 1)
    have hrew : n - (p : ℤ) * A0 - (q : ℤ) * (B0 - 1) - (r : ℤ) * (C0 - 1 + 1) = M + (q : ℤ) := by
      linarith [hm_eq]
    rw [sub_add_cancel] at h
    have hrew' : n - (p : ℤ) * A0 - (q : ℤ) * (B0 - 1) - (r : ℤ) * C0 = M + (q : ℤ) := by linarith [hm_eq]
    rw [hrew'] at h
    have hd : (Nat.gcd p q : ℤ) ∣ (M + (q : ℤ)) := dvd_add hg3_M (Int.ofNat_dvd.2 (Nat.gcd_dvd_right p q))
    have hpi := pi2_add_right p q tf.hp tf.hq M
    rw [if_pos ⟨hM_pos, hp_M⟩, hpi3] at hpi
    rw [if_pos hd] at h; linarith
  have hAC : F_obj p q r n (A0 - 1) B0 (C0 - 1) = F_obj p q r n A0 B0 C0 - 1 := by
    have h := F_step_C p q r tf.hp tf.hq tf.hr n (A0 - 1) B0 (C0 - 1)
    rw [sub_add_cancel] at h
    have hrew' : n - (p : ℤ) * (A0 - 1) - (q : ℤ) * B0 - (r : ℤ) * C0 = M + (p : ℤ) := by linarith [hm_eq]
    rw [hrew'] at h
    have hd : (Nat.gcd p q : ℤ) ∣ (M + (p : ℤ)) := dvd_add hg3_M (Int.ofNat_dvd.2 (Nat.gcd_dvd_left p q))
    have hpi := pi2_add_left p q tf.hp tf.hq M
    rw [if_pos ⟨hM_pos, hq_M⟩, hpi3] at hpi
    rw [if_pos hd] at h; linarith
  have hAB : F_obj p q r n (A0 - 1) (B0 - 1) C0 = F_obj p q r n A0 B0 C0 - 1 := by
    have h := F_step_B p q r tf.hp tf.hq tf.hr n (A0 - 1) (B0 - 1) C0
    rw [sub_add_cancel] at h
    have hrew' : n - (p : ℤ) * (A0 - 1) - (q : ℤ) * B0 - (r : ℤ) * C0 = M + (p : ℤ) := by linarith [hm_eq]
    rw [hrew'] at h
    have hd : (Nat.gcd p r : ℤ) ∣ (M + (p : ℤ)) := dvd_add hg2_M (Int.ofNat_dvd.2 (Nat.gcd_dvd_left p r))
    have hpi := pi2_add_left p r tf.hp tf.hr M
    rw [if_pos ⟨hM_pos, hr_M⟩, hpi2] at hpi
    rw [if_pos hd] at h; linarith
  -- Triple step down adds +1 (back to V0!)
  have hABC : F_obj p q r n (A0 - 1) (B0 - 1) (C0 - 1) = F_obj p q r n A0 B0 C0 := by
    have h := F_step_C p q r tf.hp tf.hq tf.hr n (A0 - 1) (B0 - 1) (C0 - 1)
    rw [sub_add_cancel] at h
    have hrew' : n - (p : ℤ) * (A0 - 1) - (q : ℤ) * (B0 - 1) - (r : ℤ) * C0 = M + (p : ℤ) + (q : ℤ) := by
      linarith [hm_eq]
    rw [hrew'] at h
    have hd : (Nat.gcd p q : ℤ) ∣ (M + (p : ℤ) + (q : ℤ)) :=
      dvd_add (dvd_add hg3_M (Int.ofNat_dvd.2 (Nat.gcd_dvd_left p q))) (Int.ofNat_dvd.2 (Nat.gcd_dvd_right p q))
    have hpi_a := pi2_add_left p q tf.hp tf.hq M
    have hpi_b := pi2_add_right p q tf.hp tf.hq (M + (p : ℤ))
    rw [if_pos ⟨hM_pos, hq_M⟩, hpi3] at hpi_a
    rw [if_pos ⟨by omega, dvd_add hp_M (dvd_refl _)⟩] at hpi_b
    rw [if_pos hd] at h; linarith
  exact ⟨hA, hB, hC, hBC, hAC, hAB, hABC⟩

/-- Helper: step-down inequality in A for Lemma 1. -/
private lemma F_step_down_A_le {p q r : ℕ} (tf : TripleFacts p q r) {n : ℕ} (A B C : ℤ)
    (hA_nn : 0 ≤ A)
    (hlt : (QOf p q r : ℤ) * ((n : ℤ) - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C) -
        (M0Of p q r : ℤ) * (n : ℤ) <
      (K1Of q r : ℤ) * ((QOf p q r : ℤ) * A - (a0Of p q r : ℤ) * (n : ℤ)) +
        (QOf p q r : ℤ) * ((q : ℤ) + (r : ℤ))) :
    F_obj p q r (n : ℤ) (A - 1) B C ≤ F_obj p q r (n : ℤ) A B C := by
  set Q : ℤ := (QOf p q r : ℤ)
  set m : ℤ := (n : ℤ) - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C
  have hQ_pos : 0 < Q := by dsimp only [Q]; exact_mod_cast tf.hQ_pos
  have hK1_pos : (0 : ℤ) < (K1Of q r : ℤ) := by exact_mod_cast tf.hK1_pos
  have hM0 : (M0Of p q r : ℤ) = (a0Of p q r : ℤ) * (K1Of q r : ℤ) := by exact_mod_cast tf.hM0_1
  have hstep := F_step_A p q r tf.hp tf.hq tf.hr (n : ℤ) (A - 1) B C
  rw [sub_add_cancel] at hstep
  change F_obj p q r (n : ℤ) A B C - F_obj p q r (n : ℤ) (A - 1) B C =
    (if (Nat.gcd q r : ℤ) ∣ m then A else 0) - pi2 q r m at hstep
  by_cases hg : (Nat.gcd q r : ℤ) ∣ m
  · rw [if_pos hg] at hstep
    by_cases hm1 : 1 ≤ m
    · have hub := pi2_upper_bound q r tf.hq tf.hr hm1 hg
      change (K1Of q r : ℤ) * pi2 q r m ≤ m + (K1Of q r : ℤ) - (q : ℤ) - (r : ℤ) at hub
      have h1 := mul_le_mul_of_nonneg_left hub (le_of_lt hQ_pos)
      have hQub : Q * ((K1Of q r : ℤ) * pi2 q r m) < Q * ((K1Of q r : ℤ) * (A + 1)) := by
        have h2 : Q * ((K1Of q r : ℤ) * (A + 1)) =
            (K1Of q r : ℤ) * (Q * A - (a0Of p q r : ℤ) * (n : ℤ)) +
            (M0Of p q r : ℤ) * (n : ℤ) + Q * (K1Of q r : ℤ) := by rw [hM0]; ring
        have h3 : Q * (m + (K1Of q r : ℤ) - (q : ℤ) - (r : ℤ)) =
            Q * m + Q * (K1Of q r : ℤ) - Q * ((q : ℤ) + (r : ℤ)) := by ring
        linarith
      have hpi_lt : pi2 q r m < A + 1 :=
        lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_left hQub (le_of_lt hQ_pos)) (le_of_lt hK1_pos)
      omega
    · rw [pi2_eq_zero_of_le q r (by omega)] at hstep; omega
  · rw [if_neg hg, pi2_eq_zero_of_not_dvd_gcd q r tf.hq tf.hr hg] at hstep; omega

/-- Helper: step-down inequality in B for Lemma 1. -/
private lemma F_step_down_B_le {p q r : ℕ} (tf : TripleFacts p q r) {n : ℕ} (A B C : ℤ)
    (hB_nn : 0 ≤ B)
    (hlt : (QOf p q r : ℤ) * ((n : ℤ) - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C) -
        (M0Of p q r : ℤ) * (n : ℤ) <
      (K2Of p r : ℤ) * ((QOf p q r : ℤ) * B - (b0Of p q r : ℤ) * (n : ℤ)) +
        (QOf p q r : ℤ) * ((p : ℤ) + (r : ℤ))) :
    F_obj p q r (n : ℤ) A (B - 1) C ≤ F_obj p q r (n : ℤ) A B C := by
  set Q : ℤ := (QOf p q r : ℤ)
  set m : ℤ := (n : ℤ) - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C
  have hQ_pos : 0 < Q := by dsimp only [Q]; exact_mod_cast tf.hQ_pos
  have hK2_pos : (0 : ℤ) < (K2Of p r : ℤ) := by exact_mod_cast tf.hK2_pos
  have hM0 : (M0Of p q r : ℤ) = (b0Of p q r : ℤ) * (K2Of p r : ℤ) := by exact_mod_cast tf.hM0_2
  have hstep := F_step_B p q r tf.hp tf.hq tf.hr (n : ℤ) A (B - 1) C
  rw [sub_add_cancel] at hstep
  change F_obj p q r (n : ℤ) A B C - F_obj p q r (n : ℤ) A (B - 1) C =
    (if (Nat.gcd p r : ℤ) ∣ m then B else 0) - pi2 p r m at hstep
  by_cases hg : (Nat.gcd p r : ℤ) ∣ m
  · rw [if_pos hg] at hstep
    by_cases hm1 : 1 ≤ m
    · have hub := pi2_upper_bound p r tf.hp tf.hr hm1 hg
      change (K2Of p r : ℤ) * pi2 p r m ≤ m + (K2Of p r : ℤ) - (p : ℤ) - (r : ℤ) at hub
      have h1 := mul_le_mul_of_nonneg_left hub (le_of_lt hQ_pos)
      have hQub : Q * ((K2Of p r : ℤ) * pi2 p r m) < Q * ((K2Of p r : ℤ) * (B + 1)) := by
        have h2 : Q * ((K2Of p r : ℤ) * (B + 1)) =
            (K2Of p r : ℤ) * (Q * B - (b0Of p q r : ℤ) * (n : ℤ)) +
            (M0Of p q r : ℤ) * (n : ℤ) + Q * (K2Of p r : ℤ) := by rw [hM0]; ring
        have h3 : Q * (m + (K2Of p r : ℤ) - (p : ℤ) - (r : ℤ)) =
            Q * m + Q * (K2Of p r : ℤ) - Q * ((p : ℤ) + (r : ℤ)) := by ring
        linarith
      have hpi_lt : pi2 p r m < B + 1 :=
        lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_left hQub (le_of_lt hQ_pos)) (le_of_lt hK2_pos)
      omega
    · rw [pi2_eq_zero_of_le p r (by omega)] at hstep; omega
  · rw [if_neg hg, pi2_eq_zero_of_not_dvd_gcd p r tf.hp tf.hr hg] at hstep; omega

/-- Helper: step-down inequality in C for Lemma 1. -/
private lemma F_step_down_C_le {p q r : ℕ} (tf : TripleFacts p q r) {n : ℕ} (A B C : ℤ)
    (hC_nn : 0 ≤ C)
    (hlt : (QOf p q r : ℤ) * ((n : ℤ) - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C) -
        (M0Of p q r : ℤ) * (n : ℤ) <
      (K3Of p q : ℤ) * ((QOf p q r : ℤ) * C - (c0Of p q r : ℤ) * (n : ℤ)) +
        (QOf p q r : ℤ) * ((p : ℤ) + (q : ℤ))) :
    F_obj p q r (n : ℤ) A B (C - 1) ≤ F_obj p q r (n : ℤ) A B C := by
  set Q : ℤ := (QOf p q r : ℤ)
  set m : ℤ := (n : ℤ) - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C
  have hQ_pos : 0 < Q := by dsimp only [Q]; exact_mod_cast tf.hQ_pos
  have hK3_pos : (0 : ℤ) < (K3Of p q : ℤ) := by exact_mod_cast tf.hK3_pos
  have hM0 : (M0Of p q r : ℤ) = (c0Of p q r : ℤ) * (K3Of p q : ℤ) := by exact_mod_cast tf.hM0_3
  have hstep := F_step_C p q r tf.hp tf.hq tf.hr (n : ℤ) A B (C - 1)
  rw [sub_add_cancel] at hstep
  change F_obj p q r (n : ℤ) A B C - F_obj p q r (n : ℤ) A B (C - 1) =
    (if (Nat.gcd p q : ℤ) ∣ m then C else 0) - pi2 p q m at hstep
  by_cases hg : (Nat.gcd p q : ℤ) ∣ m
  · rw [if_pos hg] at hstep
    by_cases hm1 : 1 ≤ m
    · have hub := pi2_upper_bound p q tf.hp tf.hq hm1 hg
      change (K3Of p q : ℤ) * pi2 p q m ≤ m + (K3Of p q : ℤ) - (p : ℤ) - (q : ℤ) at hub
      have h1 := mul_le_mul_of_nonneg_left hub (le_of_lt hQ_pos)
      have hQub : Q * ((K3Of p q : ℤ) * pi2 p q m) < Q * ((K3Of p q : ℤ) * (C + 1)) := by
        have h2 : Q * ((K3Of p q : ℤ) * (C + 1)) =
            (K3Of p q : ℤ) * (Q * C - (c0Of p q r : ℤ) * (n : ℤ)) +
            (M0Of p q r : ℤ) * (n : ℤ) + Q * (K3Of p q : ℤ) := by rw [hM0]; ring
        have h3 : Q * (m + (K3Of p q : ℤ) - (p : ℤ) - (q : ℤ)) =
            Q * m + Q * (K3Of p q : ℤ) - Q * ((p : ℤ) + (q : ℤ)) := by ring
        linarith
      have hpi_lt : pi2 p q m < C + 1 :=
        lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_left hQub (le_of_lt hQ_pos)) (le_of_lt hK3_pos)
      omega
    · rw [pi2_eq_zero_of_le p q (by omega)] at hstep; omega
  · rw [if_neg hg, pi2_eq_zero_of_not_dvd_gcd p q tf.hp tf.hq hg] at hstep; omega

/-- Helper: step-up inequality in A for Lemma 1. -/
private lemma F_step_up_A_le {p q r : ℕ} (tf : TripleFacts p q r) {n : ℕ} (A B C : ℤ)
    (hgt : (K1Of q r : ℤ) * ((QOf p q r : ℤ) * A - (a0Of p q r : ℤ) * (n : ℤ) + (QOf p q r : ℤ)) +
        (QOf p q r : ℤ) * (p : ℤ) <
      (QOf p q r : ℤ) * ((n : ℤ) - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C) -
        (M0Of p q r : ℤ) * (n : ℤ)) :
    F_obj p q r (n : ℤ) (A + 1) B C ≤ F_obj p q r (n : ℤ) A B C := by
  set Q : ℤ := (QOf p q r : ℤ)
  set m : ℤ := (n : ℤ) - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C
  have hQ_pos : 0 < Q := by dsimp only [Q]; exact_mod_cast tf.hQ_pos
  have hK1_pos : (0 : ℤ) < (K1Of q r : ℤ) := by exact_mod_cast tf.hK1_pos
  have hM0 : (M0Of p q r : ℤ) = (a0Of p q r : ℤ) * (K1Of q r : ℤ) := by exact_mod_cast tf.hM0_1
  have hstep := F_step_A p q r tf.hp tf.hq tf.hr (n : ℤ) A B C
  have hrew : (n : ℤ) - (p : ℤ) * (A + 1) - (q : ℤ) * B - (r : ℤ) * C = m - (p : ℤ) := by dsimp only [m]; ring
  rw [hrew] at hstep
  by_cases hA0 : A + 1 ≤ 0
  · have hpi := pi2_nonneg q r (m - (p : ℤ))
    split_ifs at hstep <;> omega
  · by_cases hg : (Nat.gcd q r : ℤ) ∣ (m - (p : ℤ))
    · rw [if_pos hg] at hstep
      have h2 : Q * ((K1Of q r : ℤ) * (A + 1)) =
          (K1Of q r : ℤ) * (Q * A - (a0Of p q r : ℤ) * (n : ℤ) + Q) + (M0Of p q r : ℤ) * (n : ℤ) := by
        rw [hM0]; ring
      have h1 : Q * (m - (p : ℤ)) = Q * m - Q * (p : ℤ) := by ring
      have hmp_pos : 1 ≤ m - (p : ℤ) := by
        have h3 : (0 : ℤ) < Q * ((K1Of q r : ℤ) * (A + 1)) := mul_pos hQ_pos (mul_pos hK1_pos (by omega))
        have h4 : (0 : ℤ) < Q * (m - (p : ℤ)) := by linarith
        have h5 : (0 : ℤ) < m - (p : ℤ) := pos_of_mul_pos_right h4 (le_of_lt hQ_pos)
        omega
      have hlb := pi2_lower_bound q r tf.hq tf.hr hmp_pos hg
      change m - (p : ℤ) ≤ (K1Of q r : ℤ) * (pi2 q r (m - (p : ℤ)) + 1) at hlb
      have hQlb : Q * ((K1Of q r : ℤ) * (A + 1)) < Q * ((K1Of q r : ℤ) * (pi2 q r (m - (p : ℤ)) + 1)) := by
        have hml := mul_le_mul_of_nonneg_left hlb (le_of_lt hQ_pos)
        linarith
      have hpi_gt : A + 1 < pi2 q r (m - (p : ℤ)) + 1 :=
        lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_left hQlb (le_of_lt hQ_pos)) (le_of_lt hK1_pos)
      omega
    · rw [if_neg hg, pi2_eq_zero_of_not_dvd_gcd q r tf.hq tf.hr hg] at hstep; omega

/-- Helper: step-up inequality in B for Lemma 1. -/
private lemma F_step_up_B_le {p q r : ℕ} (tf : TripleFacts p q r) {n : ℕ} (A B C : ℤ)
    (hgt : (K2Of p r : ℤ) * ((QOf p q r : ℤ) * B - (b0Of p q r : ℤ) * (n : ℤ) + (QOf p q r : ℤ)) +
        (QOf p q r : ℤ) * (q : ℤ) <
      (QOf p q r : ℤ) * ((n : ℤ) - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C) -
        (M0Of p q r : ℤ) * (n : ℤ)) :
    F_obj p q r (n : ℤ) A (B + 1) C ≤ F_obj p q r (n : ℤ) A B C := by
  set Q : ℤ := (QOf p q r : ℤ)
  set m : ℤ := (n : ℤ) - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C
  have hQ_pos : 0 < Q := by dsimp only [Q]; exact_mod_cast tf.hQ_pos
  have hK2_pos : (0 : ℤ) < (K2Of p r : ℤ) := by exact_mod_cast tf.hK2_pos
  have hM0 : (M0Of p q r : ℤ) = (b0Of p q r : ℤ) * (K2Of p r : ℤ) := by exact_mod_cast tf.hM0_2
  have hstep := F_step_B p q r tf.hp tf.hq tf.hr (n : ℤ) A B C
  have hrew : (n : ℤ) - (p : ℤ) * A - (q : ℤ) * (B + 1) - (r : ℤ) * C = m - (q : ℤ) := by dsimp only [m]; ring
  rw [hrew] at hstep
  by_cases hB0 : B + 1 ≤ 0
  · have hpi := pi2_nonneg p r (m - (q : ℤ))
    split_ifs at hstep <;> omega
  · by_cases hg : (Nat.gcd p r : ℤ) ∣ (m - (q : ℤ))
    · rw [if_pos hg] at hstep
      have h2 : Q * ((K2Of p r : ℤ) * (B + 1)) =
          (K2Of p r : ℤ) * (Q * B - (b0Of p q r : ℤ) * (n : ℤ) + Q) + (M0Of p q r : ℤ) * (n : ℤ) := by
        rw [hM0]; ring
      have h1 : Q * (m - (q : ℤ)) = Q * m - Q * (q : ℤ) := by ring
      have hmq_pos : 1 ≤ m - (q : ℤ) := by
        have h3 : (0 : ℤ) < Q * ((K2Of p r : ℤ) * (B + 1)) := mul_pos hQ_pos (mul_pos hK2_pos (by omega))
        have h4 : (0 : ℤ) < Q * (m - (q : ℤ)) := by linarith
        have h5 : (0 : ℤ) < m - (q : ℤ) := pos_of_mul_pos_right h4 (le_of_lt hQ_pos)
        omega
      have hlb := pi2_lower_bound p r tf.hp tf.hr hmq_pos hg
      change m - (q : ℤ) ≤ (K2Of p r : ℤ) * (pi2 p r (m - (q : ℤ)) + 1) at hlb
      have hQlb : Q * ((K2Of p r : ℤ) * (B + 1)) < Q * ((K2Of p r : ℤ) * (pi2 p r (m - (q : ℤ)) + 1)) := by
        have hml := mul_le_mul_of_nonneg_left hlb (le_of_lt hQ_pos)
        linarith
      have hpi_gt : B + 1 < pi2 p r (m - (q : ℤ)) + 1 :=
        lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_left hQlb (le_of_lt hQ_pos)) (le_of_lt hK2_pos)
      omega
    · rw [if_neg hg, pi2_eq_zero_of_not_dvd_gcd p r tf.hp tf.hr hg] at hstep; omega

/-- Helper: step-up inequality in C for Lemma 1. -/
private lemma F_step_up_C_le {p q r : ℕ} (tf : TripleFacts p q r) {n : ℕ} (A B C : ℤ)
    (hgt : (K3Of p q : ℤ) * ((QOf p q r : ℤ) * C - (c0Of p q r : ℤ) * (n : ℤ) + (QOf p q r : ℤ)) +
        (QOf p q r : ℤ) * (r : ℤ) <
      (QOf p q r : ℤ) * ((n : ℤ) - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C) -
        (M0Of p q r : ℤ) * (n : ℤ)) :
    F_obj p q r (n : ℤ) A B (C + 1) ≤ F_obj p q r (n : ℤ) A B C := by
  set Q : ℤ := (QOf p q r : ℤ)
  set m : ℤ := (n : ℤ) - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C
  have hQ_pos : 0 < Q := by dsimp only [Q]; exact_mod_cast tf.hQ_pos
  have hK3_pos : (0 : ℤ) < (K3Of p q : ℤ) := by exact_mod_cast tf.hK3_pos
  have hM0 : (M0Of p q r : ℤ) = (c0Of p q r : ℤ) * (K3Of p q : ℤ) := by exact_mod_cast tf.hM0_3
  have hstep := F_step_C p q r tf.hp tf.hq tf.hr (n : ℤ) A B C
  have hrew : (n : ℤ) - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * (C + 1) = m - (r : ℤ) := by dsimp only [m]; ring
  rw [hrew] at hstep
  by_cases hC0 : C + 1 ≤ 0
  · have hpi := pi2_nonneg p q (m - (r : ℤ))
    split_ifs at hstep <;> omega
  · by_cases hg : (Nat.gcd p q : ℤ) ∣ (m - (r : ℤ))
    · rw [if_pos hg] at hstep
      have h2 : Q * ((K3Of p q : ℤ) * (C + 1)) =
          (K3Of p q : ℤ) * (Q * C - (c0Of p q r : ℤ) * (n : ℤ) + Q) + (M0Of p q r : ℤ) * (n : ℤ) := by
        rw [hM0]; ring
      have h1 : Q * (m - (r : ℤ)) = Q * m - Q * (r : ℤ) := by ring
      have hmr_pos : 1 ≤ m - (r : ℤ) := by
        have h3 : (0 : ℤ) < Q * ((K3Of p q : ℤ) * (C + 1)) := mul_pos hQ_pos (mul_pos hK3_pos (by omega))
        have h4 : (0 : ℤ) < Q * (m - (r : ℤ)) := by linarith
        have h5 : (0 : ℤ) < m - (r : ℤ) := pos_of_mul_pos_right h4 (le_of_lt hQ_pos)
        omega
      have hlb := pi2_lower_bound p q tf.hp tf.hq hmr_pos hg
      change m - (r : ℤ) ≤ (K3Of p q : ℤ) * (pi2 p q (m - (r : ℤ)) + 1) at hlb
      have hQlb : Q * ((K3Of p q : ℤ) * (C + 1)) < Q * ((K3Of p q : ℤ) * (pi2 p q (m - (r : ℤ)) + 1)) := by
        have hml := mul_le_mul_of_nonneg_left hlb (le_of_lt hQ_pos)
        linarith
      have hpi_gt : C + 1 < pi2 p q (m - (r : ℤ)) + 1 :=
        lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_left hQlb (le_of_lt hQ_pos)) (le_of_lt hK3_pos)
      omega
    · rw [if_neg hg, pi2_eq_zero_of_not_dvd_gcd p q tf.hp tf.hq hg] at hstep; omega

/-- Helper: floor bounds -Q < Q * floor(k*n/Q) - k*n <= 0. -/
private lemma floor_mul_bounds {Q : ℕ} (hQ : 0 < Q) (k n : ℕ) :
    -(Q : ℤ) < (Q : ℤ) * ((k * n / Q : ℕ) : ℤ) - (k : ℤ) * (n : ℤ) ∧
    (Q : ℤ) * ((k * n / Q : ℕ) : ℤ) - (k : ℤ) * (n : ℤ) ≤ 0 := by
  constructor
  · have hnat := Nat.lt_div_mul_add (a := k * n) hQ
    have h1 : (k : ℤ) * (n : ℤ) < ((k * n / Q : ℕ) : ℤ) * (Q : ℤ) + (Q : ℤ) := by exact_mod_cast hnat
    linarith
  · have hnat := Nat.mul_div_le (k * n) Q
    have h1 : (Q : ℤ) * ((k * n / Q : ℕ) : ℤ) ≤ (k : ℤ) * (n : ℤ) := by exact_mod_cast hnat
    linarith

/-- Helper: Q-divisibility corner closure for Lemma 1. -/
private lemma M_val_le_F_Q_corner {p q r : ℕ} (tf : TripleFacts p q r) {n : ℕ} (hn : 1 ≤ n)
    (A B C : ℤ)
    (h1 : (QOf p q r : ℤ) * A - (a0Of p q r : ℤ) * (n : ℤ) = 0 ∨
          (QOf p q r : ℤ) * A - (a0Of p q r : ℤ) * (n : ℤ) + (QOf p q r : ℤ) = 0)
    (h2 : (QOf p q r : ℤ) * B - (b0Of p q r : ℤ) * (n : ℤ) = 0 ∨
          (QOf p q r : ℤ) * B - (b0Of p q r : ℤ) * (n : ℤ) + (QOf p q r : ℤ) = 0)
    (h3 : (QOf p q r : ℤ) * C - (c0Of p q r : ℤ) * (n : ℤ) = 0 ∨
          (QOf p q r : ℤ) * C - (c0Of p q r : ℤ) * (n : ℤ) + (QOf p q r : ℤ) = 0) :
    M_val p q r n ≤ F_obj p q r (n : ℤ) A B C := by
  set Q := QOf p q r
  have hQ_pos_z : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast tf.hQ_pos
  have hd1 : (Q : ℤ) ∣ (a0Of p q r : ℤ) * (n : ℤ) := by
    rcases h1 with h | h
    · exact ⟨A, by linarith⟩
    · exact ⟨A + 1, by linarith⟩
  have hd2 : (Q : ℤ) ∣ (b0Of p q r : ℤ) * (n : ℤ) := by
    rcases h2 with h | h
    · exact ⟨B, by linarith⟩
    · exact ⟨B + 1, by linarith⟩
  have h1' : Q ∣ a0Of p q r * n := Int.ofNat_dvd.1 (by exact_mod_cast hd1)
  have h2' : Q ∣ b0Of p q r * n := Int.ofNat_dvd.1 (by exact_mod_cast hd2)
  have hQn : Q ∣ n := by
    have hg := Nat.dvd_gcd h1' h2'
    rw [Nat.gcd_mul_right, tf.hcop_ab.gcd_eq_one, one_mul] at hg
    exact hg
  obtain ⟨m0, hm0_eq⟩ := hQn
  have hm0_pos : 1 ≤ m0 := Nat.pos_of_ne_zero (by rintro rfl; simp at hm0_eq; omega)
  set A0 : ℤ := ((m0 * a0Of p q r : ℕ) : ℤ)
  set B0 : ℤ := ((m0 * b0Of p q r : ℕ) : ℤ)
  set C0 : ℤ := ((m0 * c0Of p q r : ℕ) : ℤ)
  have hAn : floorA p q r n = A0 := by
    unfold floorA; dsimp only [A0]
    rw [hm0_eq, show a0Of p q r * (Q * m0) = Q * (m0 * a0Of p q r) by ring,
        Nat.mul_div_cancel_left _ tf.hQ_pos]
  have hBn : floorB p q r n = B0 := by
    unfold floorB; dsimp only [B0]
    rw [hm0_eq, show b0Of p q r * (Q * m0) = Q * (m0 * b0Of p q r) by ring,
        Nat.mul_div_cancel_left _ tf.hQ_pos]
  have hCn : floorC p q r n = C0 := by
    unfold floorC; dsimp only [C0]
    rw [hm0_eq, show c0Of p q r * (Q * m0) = Q * (m0 * c0Of p q r) by ring,
        Nat.mul_div_cancel_left _ tf.hQ_pos]
  have hA_cases : A = A0 ∨ A = A0 - 1 := by
    rcases h1 with h | h
    · left; rw [hm0_eq] at h; push_cast at h
      exact mul_left_cancel₀ (ne_of_gt hQ_pos_z) (by dsimp only [A0]; push_cast; linarith)
    · right; rw [hm0_eq] at h; push_cast at h
      have := mul_left_cancel₀ (ne_of_gt hQ_pos_z) (show (Q : ℤ) * (A + 1) = (Q : ℤ) * A0 by
        dsimp only [A0]; push_cast; linarith); omega
  have hB_cases : B = B0 ∨ B = B0 - 1 := by
    rcases h2 with h | h
    · left; rw [hm0_eq] at h; push_cast at h
      exact mul_left_cancel₀ (ne_of_gt hQ_pos_z) (by dsimp only [B0]; push_cast; linarith)
    · right; rw [hm0_eq] at h; push_cast at h
      have := mul_left_cancel₀ (ne_of_gt hQ_pos_z) (show (Q : ℤ) * (B + 1) = (Q : ℤ) * B0 by
        dsimp only [B0]; push_cast; linarith); omega
  have hC_cases : C = C0 ∨ C = C0 - 1 := by
    rcases h3 with h | h
    · left; rw [hm0_eq] at h; push_cast at h
      exact mul_left_cancel₀ (ne_of_gt hQ_pos_z) (by dsimp only [C0]; push_cast; linarith)
    · right; rw [hm0_eq] at h; push_cast at h
      have := mul_left_cancel₀ (ne_of_gt hQ_pos_z) (show (Q : ℤ) * (C + 1) = (Q : ℤ) * C0 by
        dsimp only [C0]; push_cast; linarith); omega
  have hn_cast : (n : ℤ) = ((m0 * QOf p q r : ℕ) : ℤ) := by rw [hm0_eq]; push_cast; ring
  have hcube := F_at_mul_Q_cube tf hm0_pos
  unfold M_val
  rw [if_pos ⟨m0, hm0_eq⟩, hAn, hBn, hCn, hn_cast]
  rcases hA_cases with rfl | rfl <;> rcases hB_cases with rfl | rfl <;> rcases hC_cases with rfl | rfl <;>
    linarith [hcube.1, hcube.2.1, hcube.2.2.1, hcube.2.2.2.1, hcube.2.2.2.2.1, hcube.2.2.2.2.2.1, hcube.2.2.2.2.2.2]

/-- Key Lemma 1: Global minimality of M_val(n) over all (A, B, C) in Z^3! -/
lemma M_val_le_F {p q r : ℕ} (tf : TripleFacts p q r) {n : ℕ} (hn : 1 ≤ n) (A B C : ℤ) :
    M_val p q r n ≤ F_obj p q r (n : ℤ) A B C := by
  set Q := QOf p q r
  set a0 := a0Of p q r
  set b0 := b0Of p q r
  set c0 := c0Of p q r
  set A_n := floorA p q r n
  set B_n := floorB p q r n
  set C_n := floorC p q r n
  have hQ_pos_z : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast tf.hQ_pos
  have hp_z : (0 : ℤ) < (p : ℤ) := by exact_mod_cast tf.hp
  have hq_z : (0 : ℤ) < (q : ℤ) := by exact_mod_cast tf.hq
  have hr_z : (0 : ℤ) < (r : ℤ) := by exact_mod_cast tf.hr
  have hK1_z : (0 : ℤ) < (K1Of q r : ℤ) := by exact_mod_cast tf.hK1_pos
  have hK2_z : (0 : ℤ) < (K2Of p r : ℤ) := by exact_mod_cast tf.hK2_pos
  have hK3_z : (0 : ℤ) < (K3Of p q : ℤ) := by exact_mod_cast tf.hK3_pos
  have ⟨hAn_lo, hAn_hi⟩ := floor_mul_bounds tf.hQ_pos a0 n
  have ⟨hBn_lo, hBn_hi⟩ := floor_mul_bounds tf.hQ_pos b0 n
  have ⟨hCn_lo, hCn_hi⟩ := floor_mul_bounds tf.hQ_pos c0 n
  change -(Q : ℤ) < (Q : ℤ) * A_n - (a0 : ℤ) * (n : ℤ) at hAn_lo
  change (Q : ℤ) * A_n - (a0 : ℤ) * (n : ℤ) ≤ 0 at hAn_hi
  change -(Q : ℤ) < (Q : ℤ) * B_n - (b0 : ℤ) * (n : ℤ) at hBn_lo
  change (Q : ℤ) * B_n - (b0 : ℤ) * (n : ℤ) ≤ 0 at hBn_hi
  change -(Q : ℤ) < (Q : ℤ) * C_n - (c0 : ℤ) * (n : ℤ) at hCn_lo
  change (Q : ℤ) * C_n - (c0 : ℤ) * (n : ℤ) ≤ 0 at hCn_hi
  suffices h : ∀ (d : ℕ) (A B C : ℤ),
      (|A - A_n| + |B - B_n| + |C - C_n|).toNat ≤ d → M_val p q r n ≤ F_obj p q r (n : ℤ) A B C by
    exact h (|A - A_n| + |B - B_n| + |C - C_n|).toNat A B C (le_refl _)
  intro d
  induction d with
  | zero =>
    intro A B C hd
    have hnn : 0 ≤ |A - A_n| + |B - B_n| + |C - C_n| := by positivity
    have h0 : |A - A_n| + |B - B_n| + |C - C_n| = 0 := by omega
    have hA : A = A_n := by
      have : |A - A_n| = 0 := by linarith [abs_nonneg (A - A_n), abs_nonneg (B - B_n), abs_nonneg (C - C_n)]
      linarith [abs_eq_zero.1 this]
    have hB : B = B_n := by
      have : |B - B_n| = 0 := by linarith [abs_nonneg (A - A_n), abs_nonneg (B - B_n), abs_nonneg (C - C_n)]
      linarith [abs_eq_zero.1 this]
    have hC : C = C_n := by
      have : |C - C_n| = 0 := by linarith [abs_nonneg (A - A_n), abs_nonneg (B - B_n), abs_nonneg (C - C_n)]
      linarith [abs_eq_zero.1 this]
    rw [hA, hB, hC]; unfold M_val; split_ifs <;> linarith
  | succ d ih =>
    intro A B C hd
    by_cases hle : (|A - A_n| + |B - B_n| + |C - C_n|).toNat ≤ d
    · exact ih A B C hle
    set m : ℤ := (n : ℤ) - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C
    set E1 : ℤ := (Q : ℤ) * A - (a0 : ℤ) * (n : ℤ)
    set E2 : ℤ := (Q : ℤ) * B - (b0 : ℤ) * (n : ℤ)
    set E3 : ℤ := (Q : ℤ) * C - (c0 : ℤ) * (n : ℤ)
    set WQ : ℤ := -(p : ℤ) * E1 - (q : ℤ) * E2 - (r : ℤ) * E3
    have hWQ_eq : WQ = (Q : ℤ) * m - (M0Of p q r : ℤ) * (n : ℤ) := by
      dsimp only [WQ, E1, E2, E3, m]
      have hQ_z : (Q : ℤ) = (p : ℤ) * (a0 : ℤ) + (q : ℤ) * (b0 : ℤ) + (r : ℤ) * (c0 : ℤ) + (M0Of p q r : ℤ) := by
        dsimp only [Q, a0, b0, c0]; unfold QOf; push_cast; ring
      rw [hQ_z]; ring
    by_cases h1d : A_n < A ∧ WQ < (K1Of q r : ℤ) * E1 + (Q : ℤ) * ((q : ℤ) + (r : ℤ))
    · have hAn_nn : 0 ≤ A_n := Int.natCast_nonneg _
      have hF := F_step_down_A_le tf A B C (by omega) (by rw [← hWQ_eq]; exact h1d.2)
      have hd' : (|(A - 1) - A_n| + |B - B_n| + |C - C_n|).toNat ≤ d := by
        have : |(A - 1) - A_n| = |A - A_n| - 1 := by rw [abs_of_nonneg (by omega), abs_of_pos (by omega)]; ring
        omega
      exact le_trans (ih (A - 1) B C hd') hF
    by_cases h2d : B_n < B ∧ WQ < (K2Of p r : ℤ) * E2 + (Q : ℤ) * ((p : ℤ) + (r : ℤ))
    · have hBn_nn : 0 ≤ B_n := Int.natCast_nonneg _
      have hF := F_step_down_B_le tf A B C (by omega) (by rw [← hWQ_eq]; exact h2d.2)
      have hd' : (|A - A_n| + |(B - 1) - B_n| + |C - C_n|).toNat ≤ d := by
        have : |(B - 1) - B_n| = |B - B_n| - 1 := by rw [abs_of_nonneg (by omega), abs_of_pos (by omega)]; ring
        omega
      exact le_trans (ih A (B - 1) C hd') hF
    by_cases h3d : C_n < C ∧ WQ < (K3Of p q : ℤ) * E3 + (Q : ℤ) * ((p : ℤ) + (q : ℤ))
    · have hCn_nn : 0 ≤ C_n := Int.natCast_nonneg _
      have hF := F_step_down_C_le tf A B C (by omega) (by rw [← hWQ_eq]; exact h3d.2)
      have hd' : (|A - A_n| + |B - B_n| + |(C - 1) - C_n|).toNat ≤ d := by
        have : |(C - 1) - C_n| = |C - C_n| - 1 := by rw [abs_of_nonneg (by omega), abs_of_pos (by omega)]; ring
        omega
      exact le_trans (ih A B (C - 1) hd') hF
    by_cases h1u : A < A_n ∧ (K1Of q r : ℤ) * (E1 + (Q : ℤ)) + (Q : ℤ) * (p : ℤ) < WQ
    · have hF := F_step_up_A_le tf A B C (by rw [← hWQ_eq]; exact h1u.2)
      have hd' : (|(A + 1) - A_n| + |B - B_n| + |C - C_n|).toNat ≤ d := by
        have : |(A + 1) - A_n| = |A - A_n| - 1 := by rw [abs_of_nonpos (by omega), abs_of_neg (by omega)]; ring
        omega
      exact le_trans (ih (A + 1) B C hd') hF
    by_cases h2u : B < B_n ∧ (K2Of p r : ℤ) * (E2 + (Q : ℤ)) + (Q : ℤ) * (q : ℤ) < WQ
    · have hF := F_step_up_B_le tf A B C (by rw [← hWQ_eq]; exact h2u.2)
      have hd' : (|A - A_n| + |(B + 1) - B_n| + |C - C_n|).toNat ≤ d := by
        have : |(B + 1) - B_n| = |B - B_n| - 1 := by rw [abs_of_nonpos (by omega), abs_of_neg (by omega)]; ring
        omega
      exact le_trans (ih A (B + 1) C hd') hF
    by_cases h3u : C < C_n ∧ (K3Of p q : ℤ) * (E3 + (Q : ℤ)) + (Q : ℤ) * (r : ℤ) < WQ
    · have hF := F_step_up_C_le tf A B C (by rw [← hWQ_eq]; exact h3u.2)
      have hd' : (|A - A_n| + |B - B_n| + |(C + 1) - C_n|).toNat ≤ d := by
        have : |(C + 1) - C_n| = |C - C_n| - 1 := by rw [abs_of_nonpos (by omega), abs_of_neg (by omega)]; ring
        omega
      exact le_trans (ih A B (C + 1) hd') hF
    have hE1_pos : A_n < A → 0 < E1 := by
      intro h; have : (Q : ℤ) * (A_n + 1) ≤ (Q : ℤ) * A := mul_le_mul_of_nonneg_left (by omega) (le_of_lt hQ_pos_z)
      linarith
    have hE2_pos : B_n < B → 0 < E2 := by
      intro h; have : (Q : ℤ) * (B_n + 1) ≤ (Q : ℤ) * B := mul_le_mul_of_nonneg_left (by omega) (le_of_lt hQ_pos_z)
      linarith
    have hE3_pos : C_n < C → 0 < E3 := by
      intro h; have : (Q : ℤ) * (C_n + 1) ≤ (Q : ℤ) * C := mul_le_mul_of_nonneg_left (by omega) (le_of_lt hQ_pos_z)
      linarith
    have hE1_neg : A < A_n → E1 + (Q : ℤ) ≤ 0 := by
      intro h; have : (Q : ℤ) * (A + 1) ≤ (Q : ℤ) * A_n := mul_le_mul_of_nonneg_left (by omega) (le_of_lt hQ_pos_z)
      linarith
    have hE2_neg : B < B_n → E2 + (Q : ℤ) ≤ 0 := by
      intro h; have : (Q : ℤ) * (B + 1) ≤ (Q : ℤ) * B_n := mul_le_mul_of_nonneg_left (by omega) (le_of_lt hQ_pos_z)
      linarith
    have hE3_neg : C < C_n → E3 + (Q : ℤ) ≤ 0 := by
      intro h; have : (Q : ℤ) * (C + 1) ≤ (Q : ℤ) * C_n := mul_le_mul_of_nonneg_left (by omega) (le_of_lt hQ_pos_z)
      linarith
    have hE1_le : A ≤ A_n → E1 ≤ 0 := by
      intro h; have := mul_le_mul_of_nonneg_left h (le_of_lt hQ_pos_z); linarith
    have hE2_le : B ≤ B_n → E2 ≤ 0 := by
      intro h; have := mul_le_mul_of_nonneg_left h (le_of_lt hQ_pos_z); linarith
    have hE3_le : C ≤ C_n → E3 ≤ 0 := by
      intro h; have := mul_le_mul_of_nonneg_left h (le_of_lt hQ_pos_z); linarith
    have hE1_ge : A_n ≤ A → -(Q : ℤ) < E1 := by
      intro h; have := mul_le_mul_of_nonneg_left h (le_of_lt hQ_pos_z); linarith
    have hE2_ge : B_n ≤ B → -(Q : ℤ) < E2 := by
      intro h; have := mul_le_mul_of_nonneg_left h (le_of_lt hQ_pos_z); linarith
    have hE3_ge : C_n ≤ C → -(Q : ℤ) < E3 := by
      intro h; have := mul_le_mul_of_nonneg_left h (le_of_lt hQ_pos_z); linarith
    have hQp : (0 : ℤ) < (Q : ℤ) * (p : ℤ) := mul_pos hQ_pos_z hp_z
    have hQq : (0 : ℤ) < (Q : ℤ) * (q : ℤ) := mul_pos hQ_pos_z hq_z
    have hQr : (0 : ℤ) < (Q : ℤ) * (r : ℤ) := mul_pos hQ_pos_z hr_z
    have hno_pos : A ≤ A_n ∧ B ≤ B_n ∧ C ≤ C_n := by
      have hnot_Agt : ¬ (A_n < A) := by
        intro hAgt
        have hWge : (K1Of q r : ℤ) * E1 + (Q : ℤ) * ((q : ℤ) + (r : ℤ)) ≤ WQ := le_of_not_gt (fun h => h1d ⟨hAgt, h⟩)
        have hE1p : 0 < E1 := hE1_pos hAgt
        have hKE : 0 < (K1Of q r : ℤ) * E1 := mul_pos hK1_z hE1p
        have hWgt : (Q : ℤ) * ((q : ℤ) + (r : ℤ)) < WQ := by linarith
        by_cases hBlt : B < B_n
        · have hWle : WQ ≤ (K2Of p r : ℤ) * (E2 + (Q : ℤ)) + (Q : ℤ) * (q : ℤ) := le_of_not_gt (fun h => h2u ⟨hBlt, h⟩)
          have : (K2Of p r : ℤ) * (E2 + (Q : ℤ)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hK2_z) (hE2_neg hBlt)
          have : (Q : ℤ) * ((q : ℤ) + (r : ℤ)) = (Q : ℤ) * (q : ℤ) + (Q : ℤ) * (r : ℤ) := by ring
          linarith
        · by_cases hClt : C < C_n
          · have hWle : WQ ≤ (K3Of p q : ℤ) * (E3 + (Q : ℤ)) + (Q : ℤ) * (r : ℤ) := le_of_not_gt (fun h => h3u ⟨hClt, h⟩)
            have : (K3Of p q : ℤ) * (E3 + (Q : ℤ)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hK3_z) (hE3_neg hClt)
            have : (Q : ℤ) * ((q : ℤ) + (r : ℤ)) = (Q : ℤ) * (q : ℤ) + (Q : ℤ) * (r : ℤ) := by ring
            linarith
          · have h1 : (0 : ℤ) < (p : ℤ) * E1 := mul_pos hp_z hE1p
            have h2 : (q : ℤ) * (-(Q : ℤ)) < (q : ℤ) * E2 := mul_lt_mul_of_pos_left (hE2_ge (by omega)) hq_z
            have h3 : (r : ℤ) * (-(Q : ℤ)) < (r : ℤ) * E3 := mul_lt_mul_of_pos_left (hE3_ge (by omega)) hr_z
            have : (Q : ℤ) * ((q : ℤ) + (r : ℤ)) = (q : ℤ) * (Q : ℤ) + (r : ℤ) * (Q : ℤ) := by ring
            linarith
      have hnot_Bgt : ¬ (B_n < B) := by
        intro hBgt
        have hWge : (K2Of p r : ℤ) * E2 + (Q : ℤ) * ((p : ℤ) + (r : ℤ)) ≤ WQ := le_of_not_gt (fun h => h2d ⟨hBgt, h⟩)
        have hE2p : 0 < E2 := hE2_pos hBgt
        have hKE : 0 < (K2Of p r : ℤ) * E2 := mul_pos hK2_z hE2p
        have hWgt : (Q : ℤ) * ((p : ℤ) + (r : ℤ)) < WQ := by linarith
        by_cases hAlt : A < A_n
        · have hWle : WQ ≤ (K1Of q r : ℤ) * (E1 + (Q : ℤ)) + (Q : ℤ) * (p : ℤ) := le_of_not_gt (fun h => h1u ⟨hAlt, h⟩)
          have : (K1Of q r : ℤ) * (E1 + (Q : ℤ)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hK1_z) (hE1_neg hAlt)
          have : (Q : ℤ) * ((p : ℤ) + (r : ℤ)) = (Q : ℤ) * (p : ℤ) + (Q : ℤ) * (r : ℤ) := by ring
          linarith
        · by_cases hClt : C < C_n
          · have hWle : WQ ≤ (K3Of p q : ℤ) * (E3 + (Q : ℤ)) + (Q : ℤ) * (r : ℤ) := le_of_not_gt (fun h => h3u ⟨hClt, h⟩)
            have : (K3Of p q : ℤ) * (E3 + (Q : ℤ)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hK3_z) (hE3_neg hClt)
            have : (Q : ℤ) * ((p : ℤ) + (r : ℤ)) = (Q : ℤ) * (p : ℤ) + (Q : ℤ) * (r : ℤ) := by ring
            linarith
          · have h1 : (0 : ℤ) < (q : ℤ) * E2 := mul_pos hq_z hE2p
            have h2 : (p : ℤ) * (-(Q : ℤ)) < (p : ℤ) * E1 := mul_lt_mul_of_pos_left (hE1_ge (by omega)) hp_z
            have h3 : (r : ℤ) * (-(Q : ℤ)) < (r : ℤ) * E3 := mul_lt_mul_of_pos_left (hE3_ge (by omega)) hr_z
            have : (Q : ℤ) * ((p : ℤ) + (r : ℤ)) = (p : ℤ) * (Q : ℤ) + (r : ℤ) * (Q : ℤ) := by ring
            linarith
      have hnot_Cgt : ¬ (C_n < C) := by
        intro hCgt
        have hWge : (K3Of p q : ℤ) * E3 + (Q : ℤ) * ((p : ℤ) + (q : ℤ)) ≤ WQ := le_of_not_gt (fun h => h3d ⟨hCgt, h⟩)
        have hE3p : 0 < E3 := hE3_pos hCgt
        have hKE : 0 < (K3Of p q : ℤ) * E3 := mul_pos hK3_z hE3p
        have hWgt : (Q : ℤ) * ((p : ℤ) + (q : ℤ)) < WQ := by linarith
        by_cases hAlt : A < A_n
        · have hWle : WQ ≤ (K1Of q r : ℤ) * (E1 + (Q : ℤ)) + (Q : ℤ) * (p : ℤ) := le_of_not_gt (fun h => h1u ⟨hAlt, h⟩)
          have : (K1Of q r : ℤ) * (E1 + (Q : ℤ)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hK1_z) (hE1_neg hAlt)
          have : (Q : ℤ) * ((p : ℤ) + (q : ℤ)) = (Q : ℤ) * (p : ℤ) + (Q : ℤ) * (q : ℤ) := by ring
          linarith
        · by_cases hBlt : B < B_n
          · have hWle : WQ ≤ (K2Of p r : ℤ) * (E2 + (Q : ℤ)) + (Q : ℤ) * (q : ℤ) := le_of_not_gt (fun h => h2u ⟨hBlt, h⟩)
            have : (K2Of p r : ℤ) * (E2 + (Q : ℤ)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hK2_z) (hE2_neg hBlt)
            have : (Q : ℤ) * ((p : ℤ) + (q : ℤ)) = (Q : ℤ) * (p : ℤ) + (Q : ℤ) * (q : ℤ) := by ring
            linarith
          · have h1 : (0 : ℤ) < (r : ℤ) * E3 := mul_pos hr_z hE3p
            have h2 : (p : ℤ) * (-(Q : ℤ)) < (p : ℤ) * E1 := mul_lt_mul_of_pos_left (hE1_ge (by omega)) hp_z
            have h3 : (q : ℤ) * (-(Q : ℤ)) < (q : ℤ) * E2 := mul_lt_mul_of_pos_left (hE2_ge (by omega)) hq_z
            have : (Q : ℤ) * ((p : ℤ) + (q : ℤ)) = (p : ℤ) * (Q : ℤ) + (q : ℤ) * (Q : ℤ) := by ring
            linarith
      exact ⟨by omega, by omega, by omega⟩
    have hE1l := hE1_le hno_pos.1
    have hE2l := hE2_le hno_pos.2.1
    have hE3l := hE3_le hno_pos.2.2
    have hstrict : A < A_n ∨ B < B_n ∨ C < C_n := by
      by_contra hnone
      have h1 : A = A_n := by omega
      have h2 : B = B_n := by omega
      have h3 : C = C_n := by omega
      rw [h1, h2, h3] at hle; simp at hle
    have hzero3 : ∀ (c1 c2 c3 x1 x2 x3 : ℤ), 0 < c1 → 0 < c2 → 0 < c3 →
        0 ≤ x1 → 0 ≤ x2 → 0 ≤ x3 → c1 * x1 + c2 * x2 + c3 * x3 ≤ 0 →
        x1 = 0 ∧ x2 = 0 ∧ x3 = 0 := by
      intro c1 c2 c3 x1 x2 x3 hc1 hc2 hc3 hx1 hx2 hx3 hsum
      have ht1 := mul_nonneg (le_of_lt hc1) hx1
      have ht2 := mul_nonneg (le_of_lt hc2) hx2
      have ht3 := mul_nonneg (le_of_lt hc3) hx3
      exact ⟨(mul_eq_zero.1 (by linarith)).resolve_left (ne_of_gt hc1),
             (mul_eq_zero.1 (by linarith)).resolve_left (ne_of_gt hc2),
             (mul_eq_zero.1 (by linarith)).resolve_left (ne_of_gt hc3)⟩
    rcases hstrict with hAlt | hBlt | hClt
    · have hWle : WQ ≤ (K1Of q r : ℤ) * (E1 + (Q : ℤ)) + (Q : ℤ) * (p : ℤ) := le_of_not_gt (fun h => h1u ⟨hAlt, h⟩)
      have hE1n := hE1_neg hAlt
      have ⟨h1, h2, h3⟩ := hzero3 ((p : ℤ) + (K1Of q r : ℤ)) (q : ℤ) (r : ℤ) (-(E1 + (Q : ℤ))) (-E2) (-E3)
        (add_pos hp_z hK1_z) hq_z hr_z (neg_nonneg.2 hE1n) (neg_nonneg.2 hE2l) (neg_nonneg.2 hE3l)
        (by dsimp only [WQ] at hWle; linarith)
      exact M_val_le_F_Q_corner tf hn A B C (Or.inr (neg_eq_zero.1 h1)) (Or.inl (neg_eq_zero.1 h2)) (Or.inl (neg_eq_zero.1 h3))
    · have hWle : WQ ≤ (K2Of p r : ℤ) * (E2 + (Q : ℤ)) + (Q : ℤ) * (q : ℤ) := le_of_not_gt (fun h => h2u ⟨hBlt, h⟩)
      have hE2n := hE2_neg hBlt
      have ⟨h1, h2, h3⟩ := hzero3 ((q : ℤ) + (K2Of p r : ℤ)) (p : ℤ) (r : ℤ) (-(E2 + (Q : ℤ))) (-E1) (-E3)
        (add_pos hq_z hK2_z) hp_z hr_z (neg_nonneg.2 hE2n) (neg_nonneg.2 hE1l) (neg_nonneg.2 hE3l)
        (by dsimp only [WQ] at hWle; linarith)
      exact M_val_le_F_Q_corner tf hn A B C (Or.inl (neg_eq_zero.1 h2)) (Or.inr (neg_eq_zero.1 h1)) (Or.inl (neg_eq_zero.1 h3))
    · have hWle : WQ ≤ (K3Of p q : ℤ) * (E3 + (Q : ℤ)) + (Q : ℤ) * (r : ℤ) := le_of_not_gt (fun h => h3u ⟨hClt, h⟩)
      have hE3n := hE3_neg hClt
      have ⟨h1, h2, h3⟩ := hzero3 ((r : ℤ) + (K3Of p q : ℤ)) (p : ℤ) (q : ℤ) (-(E3 + (Q : ℤ))) (-E1) (-E2)
        (add_pos hr_z hK3_z) hp_z hq_z (neg_nonneg.2 hE3n) (neg_nonneg.2 hE1l) (neg_nonneg.2 hE2l)
        (by dsimp only [WQ] at hWle; linarith)
      exact M_val_le_F_Q_corner tf hn A B C (Or.inl (neg_eq_zero.1 h2)) (Or.inl (neg_eq_zero.1 h3)) (Or.inr (neg_eq_zero.1 h1))

/-- Exact pi2 value at m0 * M0 + t for 1 <= t < a + b (and <= for t <= a + b). -/
lemma pi2_at_mul_lcm_add {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {k : ℕ} (hk : 1 ≤ k)
    {t : ℤ} (hg : (Nat.gcd a b : ℤ) ∣ t) :
    (t ≤ (a : ℤ) + (b : ℤ) → pi2 a b ((k : ℤ) * ((a * b / Nat.gcd a b : ℕ) : ℤ) + t) ≤ (k : ℤ) + 1) ∧
    (1 ≤ t → t < (a : ℤ) + (b : ℤ) → pi2 a b ((k : ℤ) * ((a * b / Nat.gcd a b : ℕ) : ℤ) + t) = (k : ℤ)) ∧
    (0 ≤ t → (k : ℤ) - 1 ≤ pi2 a b ((k : ℤ) * ((a * b / Nat.gcd a b : ℕ) : ℤ) + t)) := by
  set g := Nat.gcd a b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b ha
  set K := a * b / g
  have hK_eq : K = a * (b / g) := mul_div_gcd_eq_mul_div a b ha
  have hK_pos : 0 < K := by
    rw [hK_eq]; exact Nat.mul_pos ha (Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)) hg_pos)
  have hg_K : (g : ℤ) ∣ (K : ℤ) := by
    rw [hK_eq]; exact Int.ofNat_dvd.2 (dvd_mul_of_dvd_left (Nat.gcd_dvd_left a b) _)
  have hg_tot : (g : ℤ) ∣ ((k : ℤ) * (K : ℤ) + t) := dvd_add (dvd_mul_of_dvd_right hg_K _) hg
  have hK_z : (0 : ℤ) < (K : ℤ) := by exact_mod_cast hK_pos
  refine ⟨?_, ?_, ?_⟩
  · intro ht
    by_cases hm1 : 1 ≤ (k : ℤ) * (K : ℤ) + t
    · have hub := pi2_upper_bound a b ha hb hm1 hg_tot
      change (K : ℤ) * pi2 a b ((k : ℤ) * (K : ℤ) + t) ≤ (k : ℤ) * (K : ℤ) + t + (K : ℤ) - (a : ℤ) - (b : ℤ) at hub
      have h1 : (K : ℤ) * pi2 a b ((k : ℤ) * (K : ℤ) + t) ≤ (K : ℤ) * ((k : ℤ) + 1) := by linarith
      exact le_of_mul_le_mul_left h1 hK_z
    · rw [pi2_eq_zero_of_le a b (by omega)]; omega
  · intro ht1 htlt
    have hm1 : 1 ≤ (k : ℤ) * (K : ℤ) + t := by nlinarith
    have hlb := pi2_lower_bound a b ha hb hm1 hg_tot
    have hub := pi2_upper_bound a b ha hb hm1 hg_tot
    change (k : ℤ) * (K : ℤ) + t ≤ (K : ℤ) * (pi2 a b ((k : ℤ) * (K : ℤ) + t) + 1) at hlb
    change (K : ℤ) * pi2 a b ((k : ℤ) * (K : ℤ) + t) ≤ (k : ℤ) * (K : ℤ) + t + (K : ℤ) - (a : ℤ) - (b : ℤ) at hub
    have h1 : (K : ℤ) * (k : ℤ) < (K : ℤ) * (pi2 a b ((k : ℤ) * (K : ℤ) + t) + 1) := by linarith
    have h2 : (K : ℤ) * pi2 a b ((k : ℤ) * (K : ℤ) + t) < (K : ℤ) * ((k : ℤ) + 1) := by linarith
    have h1' := lt_of_mul_lt_mul_left h1 (le_of_lt hK_z)
    have h2' := lt_of_mul_lt_mul_left h2 (le_of_lt hK_z)
    omega
  · intro ht0
    have hm1 : 1 ≤ (k : ℤ) * (K : ℤ) + t := by nlinarith
    have hlb := pi2_lower_bound a b ha hb hm1 hg_tot
    change (k : ℤ) * (K : ℤ) + t ≤ (K : ℤ) * (pi2 a b ((k : ℤ) * (K : ℤ) + t) + 1) at hlb
    have h1 : (K : ℤ) * (k : ℤ) ≤ (K : ℤ) * (pi2 a b ((k : ℤ) * (K : ℤ) + t) + 1) := by linarith
    have h1' := le_of_mul_le_mul_left h1 hK_z
    omega

/-- Claim Q1: Exact M_val around any multiple m0 * Q within distance L = p + q + r! -/
lemma M_val_around_Q {p q r : ℕ} (tf : TripleFacts p q r) {m0 : ℕ} (hm0 : 1 ≤ m0) :
    let Q := QOf p q r
    let A0 : ℤ := ((m0 * a0Of p q r : ℕ) : ℤ)
    let B0 : ℤ := ((m0 * b0Of p q r : ℕ) : ℤ)
    let C0 : ℤ := ((m0 * c0Of p q r : ℕ) : ℤ)
    (∀ x : ℕ, 1 ≤ x → x ≤ p + q + r →
      M_val p q r (m0 * Q + x) = F_obj p q r ((m0 * Q + x : ℕ) : ℤ) A0 B0 C0) ∧
    (∀ x : ℕ, 1 ≤ x → x ≤ p + q + r →
      M_val p q r (m0 * Q - x) = F_obj p q r ((m0 * Q - x : ℕ) : ℤ) (A0 - 1) (B0 - 1) (C0 - 1)) := by
  set Q := QOf p q r
  set L := p + q + r
  set A0 : ℤ := ((m0 * a0Of p q r : ℕ) : ℤ)
  set B0 : ℤ := ((m0 * b0Of p q r : ℕ) : ℤ)
  set C0 : ℤ := ((m0 * c0Of p q r : ℕ) : ℤ)
  set M : ℤ := ((m0 * M0Of p q r : ℕ) : ℤ)
  have hp := tf.hp; have hq := tf.hq; have hr := tf.hr
  have hm_base : (m0 : ℤ) * (Q : ℤ) - (p : ℤ) * A0 - (q : ℤ) * B0 - (r : ℤ) * C0 = M := by
    dsimp only [Q, A0, B0, C0, M]; unfold QOf; push_cast; ring
  have hM_K1 : M = A0 * (K1Of q r : ℤ) := by dsimp only [M, A0]; rw [tf.hM0_1]; push_cast; ring
  have hM_K2 : M = B0 * (K2Of p r : ℤ) := by dsimp only [M, B0]; rw [tf.hM0_2]; push_cast; ring
  have hM_K3 : M = C0 * (K3Of p q : ℤ) := by dsimp only [M, C0]; rw [tf.hM0_3]; push_cast; ring
  obtain ⟨haL, hbL, hcL, _, _, _, hnotAB, hnotAC, hnotBC⟩ := L_mul_bounds tf
  constructor
  · -- Part 1: M_val (m0 * Q + x) = F(m0 * Q + x; A0, B0, C0)
    intro x hx1 hxL
    have hn_pos : 1 ≤ m0 * Q + x := by omega
    have hnd : ¬ (Q ∣ (m0 * Q + x)) := by
      rw [Nat.dvd_add_right (dvd_mul_left Q m0)]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (lt_of_le_of_lt hxL tf.hL_lt_Q)
    have hA_sh : floorA p q r (m0 * Q + x) = A0 + ((a0Of p q r * x / Q : ℕ) : ℤ) := by
      unfold floorA; dsimp only [A0, Q]
      rw [mul_add, show a0Of p q r * (m0 * QOf p q r) = QOf p q r * (m0 * a0Of p q r) by ring,
          Nat.mul_add_div tf.hQ_pos]; push_cast; ring
    have hB_sh : floorB p q r (m0 * Q + x) = B0 + ((b0Of p q r * x / Q : ℕ) : ℤ) := by
      unfold floorB; dsimp only [B0, Q]
      rw [mul_add, show b0Of p q r * (m0 * QOf p q r) = QOf p q r * (m0 * b0Of p q r) by ring,
          Nat.mul_add_div tf.hQ_pos]; push_cast; ring
    have hC_sh : floorC p q r (m0 * Q + x) = C0 + ((c0Of p q r * x / Q : ℕ) : ℤ) := by
      unfold floorC; dsimp only [C0, Q]
      rw [mul_add, show c0Of p q r * (m0 * QOf p q r) = QOf p q r * (m0 * c0Of p q r) by ring,
          Nat.mul_add_div tf.hQ_pos]; push_cast; ring
    have hdA : a0Of p q r * x / Q ≤ 1 := by
      have : a0Of p q r * x < 2 * Q := lt_of_le_of_lt (Nat.mul_le_mul_left _ hxL) haL
      exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul tf.hQ_pos).2 (by omega))
    have hdB : b0Of p q r * x / Q ≤ 1 := by
      have : b0Of p q r * x < 2 * Q := lt_of_le_of_lt (Nat.mul_le_mul_left _ hxL) hbL
      exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul tf.hQ_pos).2 (by omega))
    have hdC : c0Of p q r * x / Q ≤ 1 := by
      have : c0Of p q r * x < 2 * Q := lt_of_le_of_lt (Nat.mul_le_mul_left _ hxL) hcL
      exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul tf.hQ_pos).2 (by omega))
    have hle : M_val p q r (m0 * Q + x) ≤ F_obj p q r ((m0 * Q + x : ℕ) : ℤ) A0 B0 C0 :=
      M_val_le_F tf hn_pos A0 B0 C0
    suffices hge : F_obj p q r ((m0 * Q + x : ℕ) : ℤ) A0 B0 C0 ≤ M_val p q r (m0 * Q + x) by omega
    unfold M_val; rw [if_neg hnd, hA_sh, hB_sh, hC_sh]; simp only [sub_zero]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hdA with hA0 | hA1
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hdB with hB0 | hB1
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hdC with hC0 | hC1
        · rw [hA0, hB0, hC0]; simp
        · rw [hA0, hB0, hC1]; simp only [Nat.cast_zero, add_zero, Nat.cast_one]
          have hstep := F_step_C p q r hp hq hr ((m0 * Q + x : ℕ) : ℤ) A0 B0 C0
          have hrew : ((m0 * Q + x : ℕ) : ℤ) - (p : ℤ) * A0 - (q : ℤ) * B0 - (r : ℤ) * (C0 + 1) =
              M + ((x : ℤ) - (r : ℤ)) := by push_cast; linarith [hm_base]
          rw [hrew] at hstep
          by_cases hg : (Nat.gcd p q : ℤ) ∣ (M + ((x : ℤ) - (r : ℤ)))
          · rw [if_pos hg] at hstep
            have hgM : (Nat.gcd p q : ℤ) ∣ M := by
              rw [hM_K3]; exact dvd_mul_of_dvd_right (Int.ofNat_dvd.2 (by
                rw [show K3Of p q = p * (q / Nat.gcd p q) from mul_div_gcd_eq_mul_div p q hp]
                exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left p q) _)) _
            have hgt : (Nat.gcd p q : ℤ) ∣ ((x : ℤ) - (r : ℤ)) := (dvd_add_right hgM).1 hg
            have hub := (pi2_at_mul_lcm_add hp hq (Nat.mul_pos hm0 tf.hc0_pos) hgt).1 (by dsimp only [L] at hxL; omega)
            have hrew2 : ((m0 * c0Of p q r : ℕ) : ℤ) * ((p * q / Nat.gcd p q : ℕ) : ℤ) + ((x : ℤ) - (r : ℤ)) =
                M + ((x : ℤ) - (r : ℤ)) := by rw [hM_K3]; rfl
            rw [hrew2] at hub; linarith
          · rw [if_neg hg, pi2_eq_zero_of_not_dvd_gcd p q hp hq hg] at hstep; linarith
      · have hC0 : c0Of p q r * x / Q = 0 := by
          apply Nat.div_eq_of_lt
          have hQle0 : 1 * Q ≤ b0Of p q r * x := (Nat.le_div_iff_mul_le tf.hQ_pos).1 (by rw [hB1])
          have hQle : Q ≤ b0Of p q r * L := le_trans (by omega) (Nat.mul_le_mul_left _ hxL)
          have hlt := hnotBC.resolve_left (not_lt_of_ge hQle)
          exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hxL) hlt
        rw [hA0, hB1, hC0]; simp only [Nat.cast_zero, add_zero, Nat.cast_one]
        have hstep := F_step_B p q r hp hq hr ((m0 * Q + x : ℕ) : ℤ) A0 B0 C0
        have hrew : ((m0 * Q + x : ℕ) : ℤ) - (p : ℤ) * A0 - (q : ℤ) * (B0 + 1) - (r : ℤ) * C0 =
            M + ((x : ℤ) - (q : ℤ)) := by push_cast; linarith [hm_base]
        rw [hrew] at hstep
        by_cases hg : (Nat.gcd p r : ℤ) ∣ (M + ((x : ℤ) - (q : ℤ)))
        · rw [if_pos hg] at hstep
          have hgM : (Nat.gcd p r : ℤ) ∣ M := by
            rw [hM_K2]; exact dvd_mul_of_dvd_right (Int.ofNat_dvd.2 (by
              rw [show K2Of p r = p * (r / Nat.gcd p r) from mul_div_gcd_eq_mul_div p r hp]
              exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left p r) _)) _
          have hgt : (Nat.gcd p r : ℤ) ∣ ((x : ℤ) - (q : ℤ)) := (dvd_add_right hgM).1 hg
          have hub := (pi2_at_mul_lcm_add hp hr (Nat.mul_pos hm0 tf.hb0_pos) hgt).1 (by dsimp only [L] at hxL; omega)
          have hrew2 : ((m0 * b0Of p q r : ℕ) : ℤ) * ((p * r / Nat.gcd p r : ℕ) : ℤ) + ((x : ℤ) - (q : ℤ)) =
              M + ((x : ℤ) - (q : ℤ)) := by rw [hM_K2]; rfl
          rw [hrew2] at hub; linarith
        · rw [if_neg hg, pi2_eq_zero_of_not_dvd_gcd p r hp hr hg] at hstep; linarith
    · have hQle0 : 1 * Q ≤ a0Of p q r * x := (Nat.le_div_iff_mul_le tf.hQ_pos).1 (by rw [hA1])
      have hQle : Q ≤ a0Of p q r * L := le_trans (by omega) (Nat.mul_le_mul_left _ hxL)
      have hB0 : b0Of p q r * x / Q = 0 := by
        apply Nat.div_eq_of_lt
        exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hxL) (hnotAB.resolve_left (not_lt_of_ge hQle))
      have hC0 : c0Of p q r * x / Q = 0 := by
        apply Nat.div_eq_of_lt
        exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hxL) (hnotAC.resolve_left (not_lt_of_ge hQle))
      rw [hA1, hB0, hC0]; simp only [Nat.cast_zero, add_zero, Nat.cast_one]
      have hstep := F_step_A p q r hp hq hr ((m0 * Q + x : ℕ) : ℤ) A0 B0 C0
      have hrew : ((m0 * Q + x : ℕ) : ℤ) - (p : ℤ) * (A0 + 1) - (q : ℤ) * B0 - (r : ℤ) * C0 =
          M + ((x : ℤ) - (p : ℤ)) := by push_cast; linarith [hm_base]
      rw [hrew] at hstep
      by_cases hg : (Nat.gcd q r : ℤ) ∣ (M + ((x : ℤ) - (p : ℤ)))
      · rw [if_pos hg] at hstep
        have hgM : (Nat.gcd q r : ℤ) ∣ M := by
          rw [hM_K1]; exact dvd_mul_of_dvd_right (Int.ofNat_dvd.2 (by
            rw [show K1Of q r = q * (r / Nat.gcd q r) from mul_div_gcd_eq_mul_div q r hq]
            exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left q r) _)) _
        have hgt : (Nat.gcd q r : ℤ) ∣ ((x : ℤ) - (p : ℤ)) := (dvd_add_right hgM).1 hg
        have hub := (pi2_at_mul_lcm_add hq hr (Nat.mul_pos hm0 tf.ha0_pos) hgt).1 (by dsimp only [L] at hxL; omega)
        have hrew2 : ((m0 * a0Of p q r : ℕ) : ℤ) * ((q * r / Nat.gcd q r : ℕ) : ℤ) + ((x : ℤ) - (p : ℤ)) =
            M + ((x : ℤ) - (p : ℤ)) := by rw [hM_K1]; rfl
        rw [hrew2] at hub; linarith
      · rw [if_neg hg, pi2_eq_zero_of_not_dvd_gcd q r hq hr hg] at hstep; linarith
  · -- Part 2: M_val (m0 * Q - x) = F(m0 * Q - x; A0 - 1, B0 - 1, C0 - 1)
    intro x hx1 hxL
    have hx_lt_mQ : x < m0 * Q := by
      have : Q ≤ m0 * Q := Nat.le_mul_of_pos_left Q hm0
      have := tf.hL_lt_Q
      omega
    have hn_pos : 1 ≤ m0 * Q - x := by omega
    have hnd : ¬ (Q ∣ (m0 * Q - x)) := by
      intro hd
      have h1 : Q ∣ x := by
        have := Nat.dvd_sub (dvd_mul_left Q m0) hd
        rwa [Nat.sub_sub_self (le_of_lt hx_lt_mQ)] at this
      exact Nat.not_dvd_of_pos_of_lt (by omega) (lt_of_le_of_lt hxL tf.hL_lt_Q) h1
    have hdiv_neg : ∀ (k : ℕ), 0 < k → k * x < 2 * Q →
        ((k * (m0 * Q - x) / Q : ℕ) : ℤ) =
          if k * x ≤ Q then ((m0 * k : ℕ) : ℤ) - 1 else ((m0 * k : ℕ) : ℤ) - 2 := by
      intro k hk hkx
      have hkx_pos : 1 ≤ k * x := Nat.mul_pos hk (by omega)
      have hsub_eq : k * (m0 * Q - x) = (m0 * k) * Q - k * x := by
        rw [Nat.mul_sub_left_distrib]; congr 1; ring
      have hmkQ : 2 * Q ≤ (m0 * k) * Q ∨ k * x ≤ Q := by
        by_cases h1 : k * x ≤ Q
        · right; exact h1
        · left
          by_cases hmk1 : m0 * k = 1
          · exfalso; have hk1 : k = 1 := (mul_eq_one.1 hmk1).2
            rw [hk1, one_mul] at h1; exact h1 (le_of_lt (lt_of_le_of_lt hxL tf.hL_lt_Q))
          · have hmk2 : 2 ≤ m0 * k := by have := Nat.mul_pos hm0 hk; omega
            exact Nat.mul_le_mul_right Q hmk2
      split_ifs with hle
      · have h1 : k * (m0 * Q - x) = (Q - k * x) + (m0 * k - 1) * Q := by
          have : (m0 * k) * Q = (m0 * k - 1) * Q + Q := by
            rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left Q (Nat.mul_pos hm0 hk))]
          omega
        rw [h1, Nat.add_mul_div_right _ _ tf.hQ_pos, Nat.div_eq_of_lt (by omega : Q - k * x < Q), zero_add]
        have : 1 ≤ m0 * k := Nat.mul_pos hm0 hk
        omega
      · have hmk2 : 2 ≤ m0 * k := by
          rcases hmkQ with h | h
          · exact Nat.le_of_mul_le_mul_right h tf.hQ_pos
          · exact absurd h hle
        have h1 : k * (m0 * Q - x) = (2 * Q - k * x) + (m0 * k - 2) * Q := by
          have : (m0 * k) * Q = (m0 * k - 2) * Q + 2 * Q := by
            rw [Nat.sub_mul, Nat.sub_add_cancel (Nat.mul_le_mul_right Q hmk2)]
          omega
        rw [h1, Nat.add_mul_div_right _ _ tf.hQ_pos, Nat.div_eq_of_lt (by omega : 2 * Q - k * x < Q), zero_add]
        omega
    have hA_sh := hdiv_neg (a0Of p q r) tf.ha0_pos (lt_of_le_of_lt (Nat.mul_le_mul_left _ hxL) haL)
    have hB_sh := hdiv_neg (b0Of p q r) tf.hb0_pos (lt_of_le_of_lt (Nat.mul_le_mul_left _ hxL) hbL)
    have hC_sh := hdiv_neg (c0Of p q r) tf.hc0_pos (lt_of_le_of_lt (Nat.mul_le_mul_left _ hxL) hcL)
    have hle : M_val p q r (m0 * Q - x) ≤ F_obj p q r ((m0 * Q - x : ℕ) : ℤ) (A0 - 1) (B0 - 1) (C0 - 1) :=
      M_val_le_F tf hn_pos (A0 - 1) (B0 - 1) (C0 - 1)
    suffices hge : F_obj p q r ((m0 * Q - x : ℕ) : ℤ) (A0 - 1) (B0 - 1) (C0 - 1) ≤ M_val p q r (m0 * Q - x) by omega
    unfold M_val floorA floorB floorC
    rw [if_neg hnd, hA_sh, hB_sh, hC_sh]; simp only [sub_zero]
    change F_obj p q r ((m0 * Q - x : ℕ) : ℤ) (A0 - 1) (B0 - 1) (C0 - 1) ≤
      F_obj p q r ((m0 * Q - x : ℕ) : ℤ)
        (if a0Of p q r * x ≤ Q then A0 - 1 else A0 - 2)
        (if b0Of p q r * x ≤ Q then B0 - 1 else B0 - 2)
        (if c0Of p q r * x ≤ Q then C0 - 1 else C0 - 2)
    have hnx_cast : ((m0 * Q - x : ℕ) : ℤ) = (m0 : ℤ) * (Q : ℤ) - (x : ℤ) := by
      rw [Nat.cast_sub (le_of_lt hx_lt_mQ), Nat.cast_mul]
    by_cases hAx : a0Of p q r * x ≤ Q
    · by_cases hBx : b0Of p q r * x ≤ Q
      · by_cases hCx : c0Of p q r * x ≤ Q
        · rw [if_pos hAx, if_pos hBx, if_pos hCx]
        · rw [if_pos hAx, if_pos hBx, if_neg hCx]
          have hstep := F_step_C p q r hp hq hr ((m0 * Q - x : ℕ) : ℤ) (A0 - 1) (B0 - 1) (C0 - 2)
          rw [show C0 - 2 + 1 = C0 - 1 by ring] at hstep
          have hrew : ((m0 * Q - x : ℕ) : ℤ) - (p : ℤ) * (A0 - 1) - (q : ℤ) * (B0 - 1) - (r : ℤ) * (C0 - 1) =
              M + ((L : ℤ) - (x : ℤ)) := by rw [hnx_cast]; dsimp only [L]; push_cast; linarith [hm_base]
          rw [hrew] at hstep
          by_cases hg : (Nat.gcd p q : ℤ) ∣ (M + ((L : ℤ) - (x : ℤ)))
          · rw [if_pos hg] at hstep
            have hgM : (Nat.gcd p q : ℤ) ∣ M := by
              rw [hM_K3]; exact dvd_mul_of_dvd_right (Int.ofNat_dvd.2 (by
                rw [show K3Of p q = p * (q / Nat.gcd p q) from mul_div_gcd_eq_mul_div p q hp]
                exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left p q) _)) _
            have hgt : (Nat.gcd p q : ℤ) ∣ ((L : ℤ) - (x : ℤ)) := (dvd_add_right hgM).1 hg
            have hlb := (pi2_at_mul_lcm_add hp hq (Nat.mul_pos hm0 tf.hc0_pos) hgt).2.2 (by omega)
            have hrew2 : ((m0 * c0Of p q r : ℕ) : ℤ) * ((p * q / Nat.gcd p q : ℕ) : ℤ) + ((L : ℤ) - (x : ℤ)) =
                M + ((L : ℤ) - (x : ℤ)) := by rw [hM_K3]; rfl
            rw [hrew2] at hlb; linarith
          · rw [if_neg hg, pi2_eq_zero_of_not_dvd_gcd p q hp hq hg] at hstep; linarith
      · have hCx : c0Of p q r * x ≤ Q := by
          have hQle : Q ≤ b0Of p q r * L := le_of_lt (lt_of_lt_of_le (lt_of_not_ge hBx) (Nat.mul_le_mul_left _ hxL))
          exact le_of_lt (lt_of_le_of_lt (Nat.mul_le_mul_left _ hxL) (hnotBC.resolve_left (not_lt_of_ge hQle)))
        rw [if_pos hAx, if_neg hBx, if_pos hCx]
        have hstep := F_step_B p q r hp hq hr ((m0 * Q - x : ℕ) : ℤ) (A0 - 1) (B0 - 2) (C0 - 1)
        rw [show B0 - 2 + 1 = B0 - 1 by ring] at hstep
        have hrew : ((m0 * Q - x : ℕ) : ℤ) - (p : ℤ) * (A0 - 1) - (q : ℤ) * (B0 - 1) - (r : ℤ) * (C0 - 1) =
            M + ((L : ℤ) - (x : ℤ)) := by rw [hnx_cast]; dsimp only [L]; push_cast; linarith [hm_base]
        rw [hrew] at hstep
        by_cases hg : (Nat.gcd p r : ℤ) ∣ (M + ((L : ℤ) - (x : ℤ)))
        · rw [if_pos hg] at hstep
          have hgM : (Nat.gcd p r : ℤ) ∣ M := by
            rw [hM_K2]; exact dvd_mul_of_dvd_right (Int.ofNat_dvd.2 (by
              rw [show K2Of p r = p * (r / Nat.gcd p r) from mul_div_gcd_eq_mul_div p r hp]
              exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left p r) _)) _
          have hgt : (Nat.gcd p r : ℤ) ∣ ((L : ℤ) - (x : ℤ)) := (dvd_add_right hgM).1 hg
          have hlb := (pi2_at_mul_lcm_add hp hr (Nat.mul_pos hm0 tf.hb0_pos) hgt).2.2 (by omega)
          have hrew2 : ((m0 * b0Of p q r : ℕ) : ℤ) * ((p * r / Nat.gcd p r : ℕ) : ℤ) + ((L : ℤ) - (x : ℤ)) =
              M + ((L : ℤ) - (x : ℤ)) := by rw [hM_K2]; rfl
          rw [hrew2] at hlb; linarith
        · rw [if_neg hg, pi2_eq_zero_of_not_dvd_gcd p r hp hr hg] at hstep; linarith
    · have hQle : Q ≤ a0Of p q r * L := le_of_lt (lt_of_lt_of_le (lt_of_not_ge hAx) (Nat.mul_le_mul_left _ hxL))
      have hBx : b0Of p q r * x ≤ Q :=
        le_of_lt (lt_of_le_of_lt (Nat.mul_le_mul_left _ hxL) (hnotAB.resolve_left (not_lt_of_ge hQle)))
      have hCx : c0Of p q r * x ≤ Q :=
        le_of_lt (lt_of_le_of_lt (Nat.mul_le_mul_left _ hxL) (hnotAC.resolve_left (not_lt_of_ge hQle)))
      rw [if_neg hAx, if_pos hBx, if_pos hCx]
      have hstep := F_step_A p q r hp hq hr ((m0 * Q - x : ℕ) : ℤ) (A0 - 2) (B0 - 1) (C0 - 1)
      rw [show A0 - 2 + 1 = A0 - 1 by ring] at hstep
      have hrew : ((m0 * Q - x : ℕ) : ℤ) - (p : ℤ) * (A0 - 1) - (q : ℤ) * (B0 - 1) - (r : ℤ) * (C0 - 1) =
          M + ((L : ℤ) - (x : ℤ)) := by rw [hnx_cast]; dsimp only [L]; push_cast; linarith [hm_base]
      rw [hrew] at hstep
      by_cases hg : (Nat.gcd q r : ℤ) ∣ (M + ((L : ℤ) - (x : ℤ)))
      · rw [if_pos hg] at hstep
        have hgM : (Nat.gcd q r : ℤ) ∣ M := by
          rw [hM_K1]; exact dvd_mul_of_dvd_right (Int.ofNat_dvd.2 (by
            rw [show K1Of q r = q * (r / Nat.gcd q r) from mul_div_gcd_eq_mul_div q r hq]
            exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left q r) _)) _
        have hgt : (Nat.gcd q r : ℤ) ∣ ((L : ℤ) - (x : ℤ)) := (dvd_add_right hgM).1 hg
        have hlb := (pi2_at_mul_lcm_add hq hr (Nat.mul_pos hm0 tf.ha0_pos) hgt).2.2 (by omega)
        have hrew2 : ((m0 * a0Of p q r : ℕ) : ℤ) * ((q * r / Nat.gcd q r : ℕ) : ℤ) + ((L : ℤ) - (x : ℤ)) =
            M + ((L : ℤ) - (x : ℤ)) := by rw [hM_K1]; rfl
        rw [hrew2] at hlb; linarith
      · rw [if_neg hg, pi2_eq_zero_of_not_dvd_gcd q r hq hr hg] at hstep; linarith

/-- Quad cancellation at fixed (A, B, C) for branch p. -/
private lemma F_quad_same_p (p q r : ℕ) (x A B C : ℤ) :
    F_obj p q r (x + (p : ℤ) + (q : ℤ) + (r : ℤ)) A B C + F_obj p q r x A B C -
    F_obj p q r (x + (p : ℤ)) A B C - F_obj p q r (x + (q : ℤ) + (r : ℤ)) A B C =
    pi3 p q r (x - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C + (p : ℤ) + (q : ℤ) + (r : ℤ)) +
    pi3 p q r (x - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C) -
    pi3 p q r (x - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C + (p : ℤ)) -
    pi3 p q r (x - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C + (q : ℤ) + (r : ℤ)) := by
  unfold F_obj
  have hS1a : S_sum p (Nat.gcd q r) (x + (p : ℤ) + (q : ℤ) + (r : ℤ)) A = S_sum p (Nat.gcd q r) (x + (p : ℤ)) A := by
    rw [show x + (p : ℤ) + (q : ℤ) + (r : ℤ) = (x + (p : ℤ)) + ((q : ℤ) + (r : ℤ)) by ring]
    exact S_sum_add_dvd _ _ (dvd_add (Int.ofNat_dvd.2 (Nat.gcd_dvd_left q r)) (Int.ofNat_dvd.2 (Nat.gcd_dvd_right q r))) A
  have hS1b : S_sum p (Nat.gcd q r) (x + (q : ℤ) + (r : ℤ)) A = S_sum p (Nat.gcd q r) x A := by
    rw [show x + (q : ℤ) + (r : ℤ) = x + ((q : ℤ) + (r : ℤ)) by ring]
    exact S_sum_add_dvd _ _ (dvd_add (Int.ofNat_dvd.2 (Nat.gcd_dvd_left q r)) (Int.ofNat_dvd.2 (Nat.gcd_dvd_right q r))) A
  have hS2a : S_sum q (Nat.gcd p r) (x + (p : ℤ) + (q : ℤ) + (r : ℤ)) B = S_sum q (Nat.gcd p r) (x + (q : ℤ) + (r : ℤ)) B := by
    rw [show x + (p : ℤ) + (q : ℤ) + (r : ℤ) = (x + (q : ℤ) + (r : ℤ)) + (p : ℤ) by ring]
    exact S_sum_add_dvd _ _ (Int.ofNat_dvd.2 (Nat.gcd_dvd_left p r)) B
  have hS2b : S_sum q (Nat.gcd p r) (x + (p : ℤ)) B = S_sum q (Nat.gcd p r) x B :=
    S_sum_add_dvd _ _ (Int.ofNat_dvd.2 (Nat.gcd_dvd_left p r)) B
  have hS3a : S_sum r (Nat.gcd p q) (x + (p : ℤ) + (q : ℤ) + (r : ℤ)) C = S_sum r (Nat.gcd p q) (x + (q : ℤ) + (r : ℤ)) C := by
    rw [show x + (p : ℤ) + (q : ℤ) + (r : ℤ) = (x + (q : ℤ) + (r : ℤ)) + (p : ℤ) by ring]
    exact S_sum_add_dvd _ _ (Int.ofNat_dvd.2 (Nat.gcd_dvd_left p q)) C
  have hS3b : S_sum r (Nat.gcd p q) (x + (p : ℤ)) C = S_sum r (Nat.gcd p q) x C :=
    S_sum_add_dvd _ _ (Int.ofNat_dvd.2 (Nat.gcd_dvd_left p q)) C
  rw [hS1a, hS1b, hS2a, hS2b, hS3a, hS3b]
  have hm1 : x + (p : ℤ) + (q : ℤ) + (r : ℤ) - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C =
      x - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C + (p : ℤ) + (q : ℤ) + (r : ℤ) := by ring
  have hm2 : x + (p : ℤ) - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C =
      x - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C + (p : ℤ) := by ring
  have hm3 : x + (q : ℤ) + (r : ℤ) - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C =
      x - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C + (q : ℤ) + (r : ℤ) := by ring
  rw [hm1, hm2, hm3]; ring

/-- Quad cancellation at fixed (A, B, C) for branch q. -/
private lemma F_quad_same_q (p q r : ℕ) (x A B C : ℤ) :
    F_obj p q r (x + (p : ℤ) + (q : ℤ) + (r : ℤ)) A B C + F_obj p q r x A B C -
    F_obj p q r (x + (q : ℤ)) A B C - F_obj p q r (x + (p : ℤ) + (r : ℤ)) A B C =
    pi3 p q r (x - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C + (p : ℤ) + (q : ℤ) + (r : ℤ)) +
    pi3 p q r (x - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C) -
    pi3 p q r (x - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C + (q : ℤ)) -
    pi3 p q r (x - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C + (p : ℤ) + (r : ℤ)) := by
  unfold F_obj
  have hS1a : S_sum p (Nat.gcd q r) (x + (p : ℤ) + (q : ℤ) + (r : ℤ)) A = S_sum p (Nat.gcd q r) (x + (p : ℤ) + (r : ℤ)) A := by
    rw [show x + (p : ℤ) + (q : ℤ) + (r : ℤ) = (x + (p : ℤ) + (r : ℤ)) + (q : ℤ) by ring]
    exact S_sum_add_dvd _ _ (Int.ofNat_dvd.2 (Nat.gcd_dvd_left q r)) A
  have hS1b : S_sum p (Nat.gcd q r) (x + (q : ℤ)) A = S_sum p (Nat.gcd q r) x A :=
    S_sum_add_dvd _ _ (Int.ofNat_dvd.2 (Nat.gcd_dvd_left q r)) A
  have hS2a : S_sum q (Nat.gcd p r) (x + (p : ℤ) + (q : ℤ) + (r : ℤ)) B = S_sum q (Nat.gcd p r) (x + (q : ℤ)) B := by
    rw [show x + (p : ℤ) + (q : ℤ) + (r : ℤ) = (x + (q : ℤ)) + ((p : ℤ) + (r : ℤ)) by ring]
    exact S_sum_add_dvd _ _ (dvd_add (Int.ofNat_dvd.2 (Nat.gcd_dvd_left p r)) (Int.ofNat_dvd.2 (Nat.gcd_dvd_right p r))) B
  have hS2b : S_sum q (Nat.gcd p r) (x + (p : ℤ) + (r : ℤ)) B = S_sum q (Nat.gcd p r) x B := by
    rw [show x + (p : ℤ) + (r : ℤ) = x + ((p : ℤ) + (r : ℤ)) by ring]
    exact S_sum_add_dvd _ _ (dvd_add (Int.ofNat_dvd.2 (Nat.gcd_dvd_left p r)) (Int.ofNat_dvd.2 (Nat.gcd_dvd_right p r))) B
  have hS3a : S_sum r (Nat.gcd p q) (x + (p : ℤ) + (q : ℤ) + (r : ℤ)) C = S_sum r (Nat.gcd p q) (x + (p : ℤ) + (r : ℤ)) C := by
    rw [show x + (p : ℤ) + (q : ℤ) + (r : ℤ) = (x + (p : ℤ) + (r : ℤ)) + (q : ℤ) by ring]
    exact S_sum_add_dvd _ _ (Int.ofNat_dvd.2 (Nat.gcd_dvd_right p q)) C
  have hS3b : S_sum r (Nat.gcd p q) (x + (q : ℤ)) C = S_sum r (Nat.gcd p q) x C :=
    S_sum_add_dvd _ _ (Int.ofNat_dvd.2 (Nat.gcd_dvd_right p q)) C
  rw [hS1a, hS1b, hS2a, hS2b, hS3a, hS3b]
  have hm1 : x + (p : ℤ) + (q : ℤ) + (r : ℤ) - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C =
      x - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C + (p : ℤ) + (q : ℤ) + (r : ℤ) := by ring
  have hm2 : x + (q : ℤ) - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C =
      x - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C + (q : ℤ) := by ring
  have hm3 : x + (p : ℤ) + (r : ℤ) - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C =
      x - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C + (p : ℤ) + (r : ℤ) := by ring
  rw [hm1, hm2, hm3]; ring

/-- Quad cancellation at fixed (A, B, C) for branch r. -/
private lemma F_quad_same_r (p q r : ℕ) (x A B C : ℤ) :
    F_obj p q r (x + (p : ℤ) + (q : ℤ) + (r : ℤ)) A B C + F_obj p q r x A B C -
    F_obj p q r (x + (r : ℤ)) A B C - F_obj p q r (x + (p : ℤ) + (q : ℤ)) A B C =
    pi3 p q r (x - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C + (p : ℤ) + (q : ℤ) + (r : ℤ)) +
    pi3 p q r (x - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C) -
    pi3 p q r (x - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C + (r : ℤ)) -
    pi3 p q r (x - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C + (p : ℤ) + (q : ℤ)) := by
  unfold F_obj
  have hS1a : S_sum p (Nat.gcd q r) (x + (p : ℤ) + (q : ℤ) + (r : ℤ)) A = S_sum p (Nat.gcd q r) (x + (p : ℤ) + (q : ℤ)) A :=
    S_sum_add_dvd _ _ (Int.ofNat_dvd.2 (Nat.gcd_dvd_right q r)) A
  have hS1b : S_sum p (Nat.gcd q r) (x + (r : ℤ)) A = S_sum p (Nat.gcd q r) x A :=
    S_sum_add_dvd _ _ (Int.ofNat_dvd.2 (Nat.gcd_dvd_right q r)) A
  have hS2a : S_sum q (Nat.gcd p r) (x + (p : ℤ) + (q : ℤ) + (r : ℤ)) B = S_sum q (Nat.gcd p r) (x + (p : ℤ) + (q : ℤ)) B :=
    S_sum_add_dvd _ _ (Int.ofNat_dvd.2 (Nat.gcd_dvd_right p r)) B
  have hS2b : S_sum q (Nat.gcd p r) (x + (r : ℤ)) B = S_sum q (Nat.gcd p r) x B :=
    S_sum_add_dvd _ _ (Int.ofNat_dvd.2 (Nat.gcd_dvd_right p r)) B
  have hS3a : S_sum r (Nat.gcd p q) (x + (p : ℤ) + (q : ℤ) + (r : ℤ)) C = S_sum r (Nat.gcd p q) (x + (r : ℤ)) C := by
    rw [show x + (p : ℤ) + (q : ℤ) + (r : ℤ) = (x + (r : ℤ)) + ((p : ℤ) + (q : ℤ)) by ring]
    exact S_sum_add_dvd _ _ (dvd_add (Int.ofNat_dvd.2 (Nat.gcd_dvd_left p q)) (Int.ofNat_dvd.2 (Nat.gcd_dvd_right p q))) C
  have hS3b : S_sum r (Nat.gcd p q) (x + (p : ℤ) + (q : ℤ)) C = S_sum r (Nat.gcd p q) x C := by
    rw [show x + (p : ℤ) + (q : ℤ) = x + ((p : ℤ) + (q : ℤ)) by ring]
    exact S_sum_add_dvd _ _ (dvd_add (Int.ofNat_dvd.2 (Nat.gcd_dvd_left p q)) (Int.ofNat_dvd.2 (Nat.gcd_dvd_right p q))) C
  rw [hS1a, hS1b, hS2a, hS2b, hS3a, hS3b]
  have hm1 : x + (p : ℤ) + (q : ℤ) + (r : ℤ) - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C =
      x - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C + (p : ℤ) + (q : ℤ) + (r : ℤ) := by ring
  have hm2 : x + (r : ℤ) - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C =
      x - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C + (r : ℤ) := by ring
  have hm3 : x + (p : ℤ) + (q : ℤ) - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C =
      x - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C + (p : ℤ) + (q : ℤ) := by ring
  rw [hm1, hm2, hm3]; ring

/-- Zero-step helpers around m0 * M0 + u for 1 <= u < a + b. -/
private lemma Q_window_stepA_zero {p q r : ℕ} (tf : TripleFacts p q r) {m0 : ℕ} (hm0 : 1 ≤ m0)
    (x B C u : ℤ)
    (hm : x - (p : ℤ) * ((m0 * a0Of p q r : ℕ) : ℤ) - (q : ℤ) * B - (r : ℤ) * C =
      ((m0 * M0Of p q r : ℕ) : ℤ) + u)
    (h1 : 1 ≤ u) (h2 : u < (q : ℤ) + (r : ℤ)) :
    F_obj p q r x ((m0 * a0Of p q r : ℕ) : ℤ) B C =
      F_obj p q r x (((m0 * a0Of p q r : ℕ) : ℤ) - 1) B C := by
  set A0 : ℤ := ((m0 * a0Of p q r : ℕ) : ℤ)
  set M : ℤ := ((m0 * M0Of p q r : ℕ) : ℤ)
  have hM_K1 : M = A0 * (K1Of q r : ℤ) := by dsimp only [M, A0]; rw [tf.hM0_1]; push_cast; ring
  have hs := F_step_A p q r tf.hp tf.hq tf.hr x (A0 - 1) B C
  rw [sub_add_cancel, hm] at hs
  by_cases hg : (Nat.gcd q r : ℤ) ∣ (M + u)
  · rw [if_pos hg] at hs
    have hgM : (Nat.gcd q r : ℤ) ∣ M := by
      rw [hM_K1]; exact dvd_mul_of_dvd_right (Int.ofNat_dvd.2 (by
        rw [show K1Of q r = q * (r / Nat.gcd q r) from mul_div_gcd_eq_mul_div q r tf.hq]
        exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left q r) _)) _
    have hgu : (Nat.gcd q r : ℤ) ∣ u := (dvd_add_right hgM).1 hg
    have heq := (pi2_at_mul_lcm_add tf.hq tf.hr (Nat.mul_pos hm0 tf.ha0_pos) hgu).2.1 h1 h2
    have hrew : ((m0 * a0Of p q r : ℕ) : ℤ) * ((q * r / Nat.gcd q r : ℕ) : ℤ) + u = M + u := by rw [hM_K1]; rfl
    rw [hrew] at heq; linarith
  · rw [if_neg hg, pi2_eq_zero_of_not_dvd_gcd q r tf.hq tf.hr hg] at hs; linarith

private lemma Q_window_stepB_zero {p q r : ℕ} (tf : TripleFacts p q r) {m0 : ℕ} (hm0 : 1 ≤ m0)
    (x A C u : ℤ)
    (hm : x - (p : ℤ) * A - (q : ℤ) * ((m0 * b0Of p q r : ℕ) : ℤ) - (r : ℤ) * C =
      ((m0 * M0Of p q r : ℕ) : ℤ) + u)
    (h1 : 1 ≤ u) (h2 : u < (p : ℤ) + (r : ℤ)) :
    F_obj p q r x A ((m0 * b0Of p q r : ℕ) : ℤ) C =
      F_obj p q r x A (((m0 * b0Of p q r : ℕ) : ℤ) - 1) C := by
  set B0 : ℤ := ((m0 * b0Of p q r : ℕ) : ℤ)
  set M : ℤ := ((m0 * M0Of p q r : ℕ) : ℤ)
  have hM_K2 : M = B0 * (K2Of p r : ℤ) := by dsimp only [M, B0]; rw [tf.hM0_2]; push_cast; ring
  have hs := F_step_B p q r tf.hp tf.hq tf.hr x A (B0 - 1) C
  rw [sub_add_cancel, hm] at hs
  by_cases hg : (Nat.gcd p r : ℤ) ∣ (M + u)
  · rw [if_pos hg] at hs
    have hgM : (Nat.gcd p r : ℤ) ∣ M := by
      rw [hM_K2]; exact dvd_mul_of_dvd_right (Int.ofNat_dvd.2 (by
        rw [show K2Of p r = p * (r / Nat.gcd p r) from mul_div_gcd_eq_mul_div p r tf.hp]
        exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left p r) _)) _
    have hgu : (Nat.gcd p r : ℤ) ∣ u := (dvd_add_right hgM).1 hg
    have heq := (pi2_at_mul_lcm_add tf.hp tf.hr (Nat.mul_pos hm0 tf.hb0_pos) hgu).2.1 h1 h2
    have hrew : ((m0 * b0Of p q r : ℕ) : ℤ) * ((p * r / Nat.gcd p r : ℕ) : ℤ) + u = M + u := by rw [hM_K2]; rfl
    rw [hrew] at heq; linarith
  · rw [if_neg hg, pi2_eq_zero_of_not_dvd_gcd p r tf.hp tf.hr hg] at hs; linarith

private lemma Q_window_stepC_zero {p q r : ℕ} (tf : TripleFacts p q r) {m0 : ℕ} (hm0 : 1 ≤ m0)
    (x A B u : ℤ)
    (hm : x - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * ((m0 * c0Of p q r : ℕ) : ℤ) =
      ((m0 * M0Of p q r : ℕ) : ℤ) + u)
    (h1 : 1 ≤ u) (h2 : u < (p : ℤ) + (q : ℤ)) :
    F_obj p q r x A B ((m0 * c0Of p q r : ℕ) : ℤ) =
      F_obj p q r x A B (((m0 * c0Of p q r : ℕ) : ℤ) - 1) := by
  set C0 : ℤ := ((m0 * c0Of p q r : ℕ) : ℤ)
  set M : ℤ := ((m0 * M0Of p q r : ℕ) : ℤ)
  have hM_K3 : M = C0 * (K3Of p q : ℤ) := by dsimp only [M, C0]; rw [tf.hM0_3]; push_cast; ring
  have hs := F_step_C p q r tf.hp tf.hq tf.hr x A B (C0 - 1)
  rw [sub_add_cancel, hm] at hs
  by_cases hg : (Nat.gcd p q : ℤ) ∣ (M + u)
  · rw [if_pos hg] at hs
    have hgM : (Nat.gcd p q : ℤ) ∣ M := by
      rw [hM_K3]; exact dvd_mul_of_dvd_right (Int.ofNat_dvd.2 (by
        rw [show K3Of p q = p * (q / Nat.gcd p q) from mul_div_gcd_eq_mul_div p q tf.hp]
        exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left p q) _)) _
    have hgu : (Nat.gcd p q : ℤ) ∣ u := (dvd_add_right hgM).1 hg
    have heq := (pi2_at_mul_lcm_add tf.hp tf.hq (Nat.mul_pos hm0 tf.hc0_pos) hgu).2.1 h1 h2
    have hrew : ((m0 * c0Of p q r : ℕ) : ℤ) * ((p * q / Nat.gcd p q : ℕ) : ℤ) + u = M + u := by rw [hM_K3]; rfl
    rw [hrew] at heq; linarith
  · rw [if_neg hg, pi2_eq_zero_of_not_dvd_gcd p q tf.hp tf.hq hg] at hs; linarith

/-- Helper: M_val at m0 * Q equals F(m0 * Q; A0, B0, C0) - 1. -/
private lemma M_val_at_mul_Q {p q r : ℕ} (tf : TripleFacts p q r) (m0 : ℕ) :
    M_val p q r (m0 * QOf p q r) =
      F_obj p q r ((m0 * QOf p q r : ℕ) : ℤ)
        ((m0 * a0Of p q r : ℕ) : ℤ) ((m0 * b0Of p q r : ℕ) : ℤ) ((m0 * c0Of p q r : ℕ) : ℤ) - 1 := by
  unfold M_val floorA floorB floorC
  rw [if_pos (dvd_mul_left (QOf p q r) m0)]
  have hA : a0Of p q r * (m0 * QOf p q r) / QOf p q r = m0 * a0Of p q r := by
    rw [show a0Of p q r * (m0 * QOf p q r) = (m0 * a0Of p q r) * QOf p q r by ring,
        Nat.mul_div_cancel _ tf.hQ_pos]
  have hB : b0Of p q r * (m0 * QOf p q r) / QOf p q r = m0 * b0Of p q r := by
    rw [show b0Of p q r * (m0 * QOf p q r) = (m0 * b0Of p q r) * QOf p q r by ring,
        Nat.mul_div_cancel _ tf.hQ_pos]
  have hC : c0Of p q r * (m0 * QOf p q r) / QOf p q r = m0 * c0Of p q r := by
    rw [show c0Of p q r * (m0 * QOf p q r) = (m0 * c0Of p q r) * QOf p q r by ring,
        Nat.mul_div_cancel _ tf.hQ_pos]
  rw [hA, hB, hC]

/-- Helper: interior Q-window branch p identity. -/
private lemma M_val_Q_window_interior_p {p q r : ℕ} (tf : TripleFacts p q r) {n m0 : ℕ}
    (hm0 : 1 ≤ m0) (hlo : n < m0 * QOf p q r) (hhi : m0 * QOf p q r < n + (p + q + r)) :
    let L := p + q + r
    M_val p q r (n + L) + M_val p q r n = M_val p q r (n + p) + M_val p q r (n + (L - p)) := by
  set Q := QOf p q r; set L := p + q + r
  set A0 : ℤ := ((m0 * a0Of p q r : ℕ) : ℤ)
  set B0 : ℤ := ((m0 * b0Of p q r : ℕ) : ℤ)
  set C0 : ℤ := ((m0 * c0Of p q r : ℕ) : ℤ)
  set M : ℤ := ((m0 * M0Of p q r : ℕ) : ℤ)
  have hp := tf.hp; have hq := tf.hq; have hr := tf.hr
  have hL_def : L = p + q + r := rfl
  have hQ_ar := M_val_around_Q tf hm0
  have hcube := F_at_mul_Q_cube tf hm0
  have hm_base : (m0 : ℤ) * (Q : ℤ) - (p : ℤ) * A0 - (q : ℤ) * B0 - (r : ℤ) * C0 = M := by
    dsimp only [Q, A0, B0, C0, M]; unfold QOf; push_cast; ring
  have hM_at_mQ : M_val p q r (m0 * Q) = F_obj p q r ((m0 * Q : ℕ) : ℤ) A0 B0 C0 - 1 := M_val_at_mul_Q tf m0
  set t := m0 * Q - n
  have ht1 : 1 ≤ t := by omega
  have htL : t < L := by omega
  have ht_lt_mQ : t < m0 * Q := by
    have : Q ≤ m0 * Q := Nat.le_mul_of_pos_left Q hm0
    have := tf.hL_lt_Q; omega
  have hMn : M_val p q r n = F_obj p q r (n : ℤ) (A0 - 1) (B0 - 1) (C0 - 1) := by
    rw [show n = m0 * Q - t by omega]; exact hQ_ar.2 t ht1 (le_of_lt htL)
  have hMnL : M_val p q r (n + L) = F_obj p q r ((n + L : ℕ) : ℤ) A0 B0 C0 := by
    rw [show n + L = m0 * Q + (L - t) by omega]; exact hQ_ar.1 (L - t) (by omega) (by omega)
  have hcast_sub : ∀ d : ℕ, d ≤ m0 * Q → ((m0 * Q - d : ℕ) : ℤ) = (m0 : ℤ) * (Q : ℤ) - (d : ℤ) := by
    intro d hd; rw [Nat.cast_sub hd, Nat.cast_mul]
  have hcast_add : ∀ d : ℕ, ((m0 * Q + d : ℕ) : ℤ) = (m0 : ℤ) * (Q : ℤ) + (d : ℤ) := by
    intro d; push_cast; ring
  have htrL := F_trans_L p q r (n : ℤ) (A0 - 1) (B0 - 1) (C0 - 1)
  have htr1 := F_trans_p p q r (n : ℤ) (A0 - 1) (B0 - 1) (C0 - 1)
  have htr2 := F_trans_qr p q r (n : ℤ) (A0 - 1) (B0 - 1) (C0 - 1)
  simp only [sub_add_cancel] at htrL htr1 htr2
  have hMp : M_val p q r (n + p) = F_obj p q r ((n + p : ℕ) : ℤ) A0 (B0 - 1) (C0 - 1) := by
    rcases lt_trichotomy p t with hlt | heq | hgt
    · rw [show n + p = m0 * Q - (t - p) by omega, hQ_ar.2 (t - p) (by omega) (by omega)]
      exact (Q_window_stepA_zero tf hm0 _ _ _ ((q : ℤ) + (r : ℤ) - ((t - p : ℕ) : ℤ))
        (by rw [hcast_sub _ (by omega)]; linarith [hm_base]) (by omega) (by omega)).symm
    · rw [show n + p = m0 * Q by omega, hM_at_mQ, hcube.2.2.2.1]
    · rw [show n + p = m0 * Q + (p - t) by omega, hQ_ar.1 (p - t) (by omega) (by omega)]
      have h1 := Q_window_stepB_zero tf hm0 ((m0 * Q + (p - t) : ℕ) : ℤ) A0 C0 ((p - t : ℕ) : ℤ)
        (by rw [hcast_add]; linarith [hm_base]) (by omega) (by omega)
      have h2 := Q_window_stepC_zero tf hm0 ((m0 * Q + (p - t) : ℕ) : ℤ) A0 (B0 - 1) (((p - t : ℕ) : ℤ) + (q : ℤ))
        (by rw [hcast_add]; linarith [hm_base]) (by omega) (by omega)
      linarith
  have hMqr : M_val p q r (n + (L - p)) = F_obj p q r ((n + (L - p) : ℕ) : ℤ) (A0 - 1) B0 C0 := by
    rcases lt_trichotomy (L - p) t with hlt | heq | hgt
    · rw [show n + (L - p) = m0 * Q - (t - (L - p)) by omega, hQ_ar.2 (t - (L - p)) (by omega) (by omega)]
      have h1 := Q_window_stepB_zero tf hm0 ((m0 * Q - (t - (L - p)) : ℕ) : ℤ) (A0 - 1) (C0 - 1)
        ((p : ℤ) + (r : ℤ) - ((t - (L - p) : ℕ) : ℤ))
        (by rw [hcast_sub _ (by omega)]; linarith [hm_base]) (by omega) (by omega)
      have h2 := Q_window_stepC_zero tf hm0 ((m0 * Q - (t - (L - p)) : ℕ) : ℤ) (A0 - 1) B0
        ((p : ℤ) - ((t - (L - p) : ℕ) : ℤ))
        (by rw [hcast_sub _ (by omega)]; linarith [hm_base]) (by omega) (by omega)
      linarith
    · rw [show n + (L - p) = m0 * Q by omega, hM_at_mQ, hcube.1]
    · rw [show n + (L - p) = m0 * Q + ((L - p) - t) by omega, hQ_ar.1 ((L - p) - t) (by omega) (by omega)]
      exact Q_window_stepA_zero tf hm0 _ _ _ (((L - p) - t : ℕ) : ℤ)
        (by rw [hcast_add]; linarith [hm_base]) (by omega) (by omega)
  dsimp only
  rw [hMn, hMnL, hMp, hMqr]
  have h1 : ((n + L : ℕ) : ℤ) = (n : ℤ) + (p : ℤ) + (q : ℤ) + (r : ℤ) := by rw [hL_def]; push_cast; ring
  have h2 : ((n + p : ℕ) : ℤ) = (n : ℤ) + (p : ℤ) := by push_cast; ring
  have h3 : ((n + (L - p) : ℕ) : ℤ) = (n : ℤ) + (q : ℤ) + (r : ℤ) := by
    rw [show L - p = q + r by omega]; push_cast; ring
  rw [h1, h2, h3]; linarith

/-- Helper: interior Q-window branch q identity. -/
private lemma M_val_Q_window_interior_q {p q r : ℕ} (tf : TripleFacts p q r) {n m0 : ℕ}
    (hm0 : 1 ≤ m0) (hlo : n < m0 * QOf p q r) (hhi : m0 * QOf p q r < n + (p + q + r)) :
    let L := p + q + r
    M_val p q r (n + L) + M_val p q r n = M_val p q r (n + q) + M_val p q r (n + (L - q)) := by
  set Q := QOf p q r; set L := p + q + r
  set A0 : ℤ := ((m0 * a0Of p q r : ℕ) : ℤ)
  set B0 : ℤ := ((m0 * b0Of p q r : ℕ) : ℤ)
  set C0 : ℤ := ((m0 * c0Of p q r : ℕ) : ℤ)
  set M : ℤ := ((m0 * M0Of p q r : ℕ) : ℤ)
  have hp := tf.hp; have hq := tf.hq; have hr := tf.hr
  have hL_def : L = p + q + r := rfl
  have hQ_ar := M_val_around_Q tf hm0
  have hcube := F_at_mul_Q_cube tf hm0
  have hm_base : (m0 : ℤ) * (Q : ℤ) - (p : ℤ) * A0 - (q : ℤ) * B0 - (r : ℤ) * C0 = M := by
    dsimp only [Q, A0, B0, C0, M]; unfold QOf; push_cast; ring
  have hM_at_mQ : M_val p q r (m0 * Q) = F_obj p q r ((m0 * Q : ℕ) : ℤ) A0 B0 C0 - 1 := M_val_at_mul_Q tf m0
  set t := m0 * Q - n
  have ht1 : 1 ≤ t := by omega
  have htL : t < L := by omega
  have ht_lt_mQ : t < m0 * Q := by
    have : Q ≤ m0 * Q := Nat.le_mul_of_pos_left Q hm0
    have := tf.hL_lt_Q; omega
  have hMn : M_val p q r n = F_obj p q r (n : ℤ) (A0 - 1) (B0 - 1) (C0 - 1) := by
    rw [show n = m0 * Q - t by omega]; exact hQ_ar.2 t ht1 (le_of_lt htL)
  have hMnL : M_val p q r (n + L) = F_obj p q r ((n + L : ℕ) : ℤ) A0 B0 C0 := by
    rw [show n + L = m0 * Q + (L - t) by omega]; exact hQ_ar.1 (L - t) (by omega) (by omega)
  have hcast_sub : ∀ d : ℕ, d ≤ m0 * Q → ((m0 * Q - d : ℕ) : ℤ) = (m0 : ℤ) * (Q : ℤ) - (d : ℤ) := by
    intro d hd; rw [Nat.cast_sub hd, Nat.cast_mul]
  have hcast_add : ∀ d : ℕ, ((m0 * Q + d : ℕ) : ℤ) = (m0 : ℤ) * (Q : ℤ) + (d : ℤ) := by
    intro d; push_cast; ring
  have htrL := F_trans_L p q r (n : ℤ) (A0 - 1) (B0 - 1) (C0 - 1)
  have htrq := F_trans_q p q r (n : ℤ) (A0 - 1) (B0 - 1) (C0 - 1)
  have htrp := F_trans_p p q r (n : ℤ) (A0 - 1) (B0 - 1) (C0 - 1)
  have htrr := F_trans_r p q r ((n : ℤ) + (p : ℤ)) A0 (B0 - 1) (C0 - 1)
  have hDr := D_cnt_add_dvd r (Nat.gcd p q) (Int.ofNat_dvd.2 (Nat.gcd_dvd_left p q)) (C0 - 1) (n := (n : ℤ))
  rw [hDr] at htrr
  simp only [sub_add_cancel] at htrL htrq htrp htrr
  have hMq : M_val p q r (n + q) = F_obj p q r ((n + q : ℕ) : ℤ) (A0 - 1) B0 (C0 - 1) := by
    rcases lt_trichotomy q t with hlt | heq | hgt
    · rw [show n + q = m0 * Q - (t - q) by omega, hQ_ar.2 (t - q) (by omega) (by omega)]
      exact (Q_window_stepB_zero tf hm0 _ _ _ ((p : ℤ) + (r : ℤ) - ((t - q : ℕ) : ℤ))
        (by rw [hcast_sub _ (by omega)]; linarith [hm_base]) (by omega) (by omega)).symm
    · rw [show n + q = m0 * Q by omega, hM_at_mQ, hcube.2.2.2.2.1]
    · rw [show n + q = m0 * Q + (q - t) by omega, hQ_ar.1 (q - t) (by omega) (by omega)]
      have h1 := Q_window_stepA_zero tf hm0 ((m0 * Q + (q - t) : ℕ) : ℤ) B0 C0 ((q - t : ℕ) : ℤ)
        (by rw [hcast_add]; linarith [hm_base]) (by omega) (by omega)
      have h2 := Q_window_stepC_zero tf hm0 ((m0 * Q + (q - t) : ℕ) : ℤ) (A0 - 1) B0 (((q - t : ℕ) : ℤ) + (p : ℤ))
        (by rw [hcast_add]; linarith [hm_base]) (by omega) (by omega)
      linarith
  have hMpr : M_val p q r (n + (L - q)) = F_obj p q r ((n + (L - q) : ℕ) : ℤ) A0 (B0 - 1) C0 := by
    rcases lt_trichotomy (L - q) t with hlt | heq | hgt
    · rw [show n + (L - q) = m0 * Q - (t - (L - q)) by omega, hQ_ar.2 (t - (L - q)) (by omega) (by omega)]
      have h1 := Q_window_stepA_zero tf hm0 ((m0 * Q - (t - (L - q)) : ℕ) : ℤ) (B0 - 1) (C0 - 1)
        ((q : ℤ) + (r : ℤ) - ((t - (L - q) : ℕ) : ℤ))
        (by rw [hcast_sub _ (by omega)]; linarith [hm_base]) (by omega) (by omega)
      have h2 := Q_window_stepC_zero tf hm0 ((m0 * Q - (t - (L - q)) : ℕ) : ℤ) A0 (B0 - 1)
        ((q : ℤ) - ((t - (L - q) : ℕ) : ℤ))
        (by rw [hcast_sub _ (by omega)]; linarith [hm_base]) (by omega) (by omega)
      linarith
    · rw [show n + (L - q) = m0 * Q by omega, hM_at_mQ, hcube.2.1]
    · rw [show n + (L - q) = m0 * Q + ((L - q) - t) by omega, hQ_ar.1 ((L - q) - t) (by omega) (by omega)]
      exact Q_window_stepB_zero tf hm0 _ _ _ (((L - q) - t : ℕ) : ℤ)
        (by rw [hcast_add]; linarith [hm_base]) (by omega) (by omega)
  dsimp only
  rw [hMn, hMnL, hMq, hMpr]
  have h1 : ((n + L : ℕ) : ℤ) = (n : ℤ) + (p : ℤ) + (q : ℤ) + (r : ℤ) := by rw [hL_def]; push_cast; ring
  have h2 : ((n + q : ℕ) : ℤ) = (n : ℤ) + (q : ℤ) := by push_cast; ring
  have h3 : ((n + (L - q) : ℕ) : ℤ) = (n : ℤ) + (p : ℤ) + (r : ℤ) := by
    rw [show L - q = p + r by omega]; push_cast; ring
  rw [h1, h2, h3]; linarith

/-- Helper: interior Q-window branch r identity. -/
private lemma M_val_Q_window_interior_r {p q r : ℕ} (tf : TripleFacts p q r) {n m0 : ℕ}
    (hm0 : 1 ≤ m0) (hlo : n < m0 * QOf p q r) (hhi : m0 * QOf p q r < n + (p + q + r)) :
    let L := p + q + r
    M_val p q r (n + L) + M_val p q r n = M_val p q r (n + r) + M_val p q r (n + (L - r)) := by
  set Q := QOf p q r; set L := p + q + r
  set A0 : ℤ := ((m0 * a0Of p q r : ℕ) : ℤ)
  set B0 : ℤ := ((m0 * b0Of p q r : ℕ) : ℤ)
  set C0 : ℤ := ((m0 * c0Of p q r : ℕ) : ℤ)
  set M : ℤ := ((m0 * M0Of p q r : ℕ) : ℤ)
  have hp := tf.hp; have hq := tf.hq; have hr := tf.hr
  have hL_def : L = p + q + r := rfl
  have hQ_ar := M_val_around_Q tf hm0
  have hcube := F_at_mul_Q_cube tf hm0
  have hm_base : (m0 : ℤ) * (Q : ℤ) - (p : ℤ) * A0 - (q : ℤ) * B0 - (r : ℤ) * C0 = M := by
    dsimp only [Q, A0, B0, C0, M]; unfold QOf; push_cast; ring
  have hM_at_mQ : M_val p q r (m0 * Q) = F_obj p q r ((m0 * Q : ℕ) : ℤ) A0 B0 C0 - 1 := M_val_at_mul_Q tf m0
  set t := m0 * Q - n
  have ht1 : 1 ≤ t := by omega
  have htL : t < L := by omega
  have ht_lt_mQ : t < m0 * Q := by
    have : Q ≤ m0 * Q := Nat.le_mul_of_pos_left Q hm0
    have := tf.hL_lt_Q; omega
  have hMn : M_val p q r n = F_obj p q r (n : ℤ) (A0 - 1) (B0 - 1) (C0 - 1) := by
    rw [show n = m0 * Q - t by omega]; exact hQ_ar.2 t ht1 (le_of_lt htL)
  have hMnL : M_val p q r (n + L) = F_obj p q r ((n + L : ℕ) : ℤ) A0 B0 C0 := by
    rw [show n + L = m0 * Q + (L - t) by omega]; exact hQ_ar.1 (L - t) (by omega) (by omega)
  have hcast_sub : ∀ d : ℕ, d ≤ m0 * Q → ((m0 * Q - d : ℕ) : ℤ) = (m0 : ℤ) * (Q : ℤ) - (d : ℤ) := by
    intro d hd; rw [Nat.cast_sub hd, Nat.cast_mul]
  have hcast_add : ∀ d : ℕ, ((m0 * Q + d : ℕ) : ℤ) = (m0 : ℤ) * (Q : ℤ) + (d : ℤ) := by
    intro d; push_cast; ring
  have htrL := F_trans_L p q r (n : ℤ) (A0 - 1) (B0 - 1) (C0 - 1)
  have htrr := F_trans_r p q r (n : ℤ) (A0 - 1) (B0 - 1) (C0 - 1)
  have htrp := F_trans_p p q r (n : ℤ) (A0 - 1) (B0 - 1) (C0 - 1)
  have htrq := F_trans_q p q r ((n : ℤ) + (p : ℤ)) A0 (B0 - 1) (C0 - 1)
  have hDq := D_cnt_add_dvd q (Nat.gcd p r) (Int.ofNat_dvd.2 (Nat.gcd_dvd_left p r)) (B0 - 1) (n := (n : ℤ))
  rw [hDq] at htrq
  simp only [sub_add_cancel] at htrL htrr htrp htrq
  have hMr : M_val p q r (n + r) = F_obj p q r ((n + r : ℕ) : ℤ) (A0 - 1) (B0 - 1) C0 := by
    rcases lt_trichotomy r t with hlt | heq | hgt
    · rw [show n + r = m0 * Q - (t - r) by omega, hQ_ar.2 (t - r) (by omega) (by omega)]
      exact (Q_window_stepC_zero tf hm0 _ _ _ ((p : ℤ) + (q : ℤ) - ((t - r : ℕ) : ℤ))
        (by rw [hcast_sub _ (by omega)]; linarith [hm_base]) (by omega) (by omega)).symm
    · rw [show n + r = m0 * Q by omega, hM_at_mQ, hcube.2.2.2.2.2.1]
    · rw [show n + r = m0 * Q + (r - t) by omega, hQ_ar.1 (r - t) (by omega) (by omega)]
      have h1 := Q_window_stepA_zero tf hm0 ((m0 * Q + (r - t) : ℕ) : ℤ) B0 C0 ((r - t : ℕ) : ℤ)
        (by rw [hcast_add]; linarith [hm_base]) (by omega) (by omega)
      have h2 := Q_window_stepB_zero tf hm0 ((m0 * Q + (r - t) : ℕ) : ℤ) (A0 - 1) C0 (((r - t : ℕ) : ℤ) + (p : ℤ))
        (by rw [hcast_add]; linarith [hm_base]) (by omega) (by omega)
      linarith
  have hMpq : M_val p q r (n + (L - r)) = F_obj p q r ((n + (L - r) : ℕ) : ℤ) A0 B0 (C0 - 1) := by
    rcases lt_trichotomy (L - r) t with hlt | heq | hgt
    · rw [show n + (L - r) = m0 * Q - (t - (L - r)) by omega, hQ_ar.2 (t - (L - r)) (by omega) (by omega)]
      have h1 := Q_window_stepA_zero tf hm0 ((m0 * Q - (t - (L - r)) : ℕ) : ℤ) (B0 - 1) (C0 - 1)
        ((q : ℤ) + (r : ℤ) - ((t - (L - r) : ℕ) : ℤ))
        (by rw [hcast_sub _ (by omega)]; linarith [hm_base]) (by omega) (by omega)
      have h2 := Q_window_stepB_zero tf hm0 ((m0 * Q - (t - (L - r)) : ℕ) : ℤ) A0 (C0 - 1)
        ((r : ℤ) - ((t - (L - r) : ℕ) : ℤ))
        (by rw [hcast_sub _ (by omega)]; linarith [hm_base]) (by omega) (by omega)
      linarith
    · rw [show n + (L - r) = m0 * Q by omega, hM_at_mQ, hcube.2.2.1]
    · rw [show n + (L - r) = m0 * Q + ((L - r) - t) by omega, hQ_ar.1 ((L - r) - t) (by omega) (by omega)]
      exact Q_window_stepC_zero tf hm0 _ _ _ (((L - r) - t : ℕ) : ℤ)
        (by rw [hcast_add]; linarith [hm_base]) (by omega) (by omega)
  dsimp only
  rw [hMn, hMnL, hMr, hMpq]
  have h1 : ((n + L : ℕ) : ℤ) = (n : ℤ) + (p : ℤ) + (q : ℤ) + (r : ℤ) := by rw [hL_def]; push_cast; ring
  have h2 : ((n + r : ℕ) : ℤ) = (n : ℤ) + (r : ℤ) := by push_cast; ring
  have h3 : ((n + (L - r) : ℕ) : ℤ) = (n : ℤ) + (p : ℤ) + (q : ℤ) := by
    rw [show L - r = p + q by omega]; push_cast; ring
  rw [h1, h2, h3]; linarith

/-- Helper: pi3 quad equals 2 at M = m0 * M0 for all three branches. -/
private lemma pi3_quad_at_mul_M0 {p q r : ℕ} (tf : TripleFacts p q r) {m0 : ℕ} (hm0 : 1 ≤ m0) :
    let M : ℤ := ((m0 * M0Of p q r : ℕ) : ℤ)
    (pi3 p q r (M + (p : ℤ) + (q : ℤ) + (r : ℤ)) + pi3 p q r M - pi3 p q r (M + (p : ℤ)) - pi3 p q r (M + (q : ℤ) + (r : ℤ)) = 2) ∧
    (pi3 p q r (M + (p : ℤ) + (q : ℤ) + (r : ℤ)) + pi3 p q r M - pi3 p q r (M + (q : ℤ)) - pi3 p q r (M + (p : ℤ) + (r : ℤ)) = 2) ∧
    (pi3 p q r (M + (p : ℤ) + (q : ℤ) + (r : ℤ)) + pi3 p q r M - pi3 p q r (M + (r : ℤ)) - pi3 p q r (M + (p : ℤ) + (q : ℤ)) = 2) := by
  set M : ℤ := ((m0 * M0Of p q r : ℕ) : ℤ)
  have hp := tf.hp; have hq := tf.hq; have hr := tf.hr
  have hM_pos : 1 ≤ M := by dsimp only [M]; have := Nat.mul_pos hm0 tf.hM0_pos; omega
  have hM_K1 : M = ((m0 * a0Of p q r : ℕ) : ℤ) * (K1Of q r : ℤ) := by dsimp only [M]; rw [tf.hM0_1]; push_cast; ring
  have hM_K2 : M = ((m0 * b0Of p q r : ℕ) : ℤ) * (K2Of p r : ℤ) := by dsimp only [M]; rw [tf.hM0_2]; push_cast; ring
  have hp_M : (p : ℤ) ∣ M := by
    rw [hM_K2]; exact dvd_mul_of_dvd_right (Int.ofNat_dvd.2 (by
      rw [show K2Of p r = p * (r / Nat.gcd p r) from mul_div_gcd_eq_mul_div p r hp]; exact dvd_mul_right p _)) _
  have hq_M : (q : ℤ) ∣ M := by
    rw [hM_K1]; exact dvd_mul_of_dvd_right (Int.ofNat_dvd.2 (by
      rw [show K1Of q r = q * (r / Nat.gcd q r) from mul_div_gcd_eq_mul_div q r hq]; exact dvd_mul_right q _)) _
  have hr_M : (r : ℤ) ∣ M := by
    rw [hM_K1]; exact dvd_mul_of_dvd_right (Int.ofNat_dvd.2 (by
      rw [show K1Of q r = r * (q / Nat.gcd q r) from mul_div_gcd_eq_mul_div_left q r hq]; exact dvd_mul_right r _)) _
  refine ⟨?_, ?_, ?_⟩
  · have h1 := pi3_add_p p q r hp hq hr (M + (q : ℤ) + (r : ℤ))
    have h2 := pi3_add_p p q r hp hq hr M
    have h3 := pi2_add_left q r hq hr M
    have h4 := pi2_add_right q r hq hr (M + (q : ℤ))
    rw [if_pos ⟨hM_pos, hr_M⟩] at h3
    rw [if_pos ⟨by omega, dvd_add hq_M (dvd_refl _)⟩] at h4
    rw [show M + (q : ℤ) + (r : ℤ) + (p : ℤ) = M + (p : ℤ) + (q : ℤ) + (r : ℤ) by ring] at h1; linarith
  · have h1 := pi3_add_q p q r hp hq hr (M + (p : ℤ) + (r : ℤ))
    have h2 := pi3_add_q p q r hp hq hr M
    have h3 := pi2_add_left p r hp hr M
    have h4 := pi2_add_right p r hp hr (M + (p : ℤ))
    rw [if_pos ⟨hM_pos, hr_M⟩] at h3
    rw [if_pos ⟨by omega, dvd_add hp_M (dvd_refl _)⟩] at h4
    rw [show M + (p : ℤ) + (r : ℤ) + (q : ℤ) = M + (p : ℤ) + (q : ℤ) + (r : ℤ) by ring] at h1; linarith
  · have h1 := pi3_add_r p q r hp hq hr (M + (p : ℤ) + (q : ℤ))
    have h2 := pi3_add_r p q r hp hq hr M
    have h3 := pi2_add_left p q hp hq M
    have h4 := pi2_add_right p q hp hq (M + (p : ℤ))
    rw [if_pos ⟨hM_pos, hq_M⟩] at h3
    rw [if_pos ⟨by omega, dvd_add hp_M (dvd_refl _)⟩] at h4
    linarith

/-- Helper: Case 1 of Q-window (n = m0 * Q). -/
private lemma k_tilde_Q_window_left {p q r : ℕ} (tf : TripleFacts p q r) {m0 : ℕ} (hm0 : 1 ≤ m0) :
    let Q := QOf p q r
    let L := p + q + r
    let n := m0 * Q
    k_tilde p q r (n + L) =
      max (k_tilde p q r (n + p) + k_tilde p q r (n + (L - p)))
        (max (k_tilde p q r (n + q) + k_tilde p q r (n + (L - q)))
          (k_tilde p q r (n + r) + k_tilde p q r (n + (L - r)))) - k_tilde p q r n := by
  set Q := QOf p q r; set L := p + q + r; set n := m0 * Q
  set A0 : ℤ := ((m0 * a0Of p q r : ℕ) : ℤ)
  set B0 : ℤ := ((m0 * b0Of p q r : ℕ) : ℤ)
  set C0 : ℤ := ((m0 * c0Of p q r : ℕ) : ℤ)
  set M : ℤ := ((m0 * M0Of p q r : ℕ) : ℤ)
  have hp := tf.hp; have hq := tf.hq; have hr := tf.hr; have hL_def : L = p + q + r := rfl
  have hm_base : ((m0 * Q : ℕ) : ℤ) - (p : ℤ) * A0 - (q : ℤ) * B0 - (r : ℤ) * C0 = M := by
    dsimp only [Q, A0, B0, C0, M]; unfold QOf; push_cast; ring
  have hQ_ar := M_val_around_Q tf hm0
  have hpi := pi3_quad_at_mul_M0 tf hm0
  have hM_at_mQ : M_val p q r (m0 * Q) = F_obj p q r ((m0 * Q : ℕ) : ℤ) A0 B0 C0 - 1 := M_val_at_mul_Q tf m0
  have hnd : ∀ d : ℕ, 1 ≤ d → d ≤ L → ¬ (Q ∣ (m0 * Q + d)) := by
    intro d hd1 hdL; rw [Nat.dvd_add_right (dvd_mul_left Q m0)]
    exact Nat.not_dvd_of_pos_of_lt hd1 (lt_of_le_of_lt hdL tf.hL_lt_Q)
  have hdn : Q ∣ n := dvd_mul_left Q m0
  have heq_p : k_tilde p q r (n + L) + k_tilde p q r n = k_tilde p q r (n + p) + k_tilde p q r (n + (L - p)) := by
    unfold k_tilde
    rw [if_neg (hnd L (by omega) (le_refl _)), if_pos hdn,
        if_neg (hnd p hp (by omega)), if_neg (hnd (L - p) (by omega) (by omega)),
        hM_at_mQ, hQ_ar.1 L (by omega) (le_refl _), hQ_ar.1 p hp (by omega), hQ_ar.1 (L - p) (by omega) (by omega)]
    have hq' := F_quad_same_p p q r ((m0 * Q : ℕ) : ℤ) A0 B0 C0
    rw [hm_base, hpi.1] at hq'
    have h1 : ((m0 * Q + L : ℕ) : ℤ) = ((m0 * Q : ℕ) : ℤ) + (p : ℤ) + (q : ℤ) + (r : ℤ) := by rw [hL_def]; push_cast; ring
    have h2 : ((m0 * Q + p : ℕ) : ℤ) = ((m0 * Q : ℕ) : ℤ) + (p : ℤ) := by push_cast; ring
    have h3 : ((m0 * Q + (L - p) : ℕ) : ℤ) = ((m0 * Q : ℕ) : ℤ) + (q : ℤ) + (r : ℤ) := by
      rw [show L - p = q + r by omega]; push_cast; ring
    rw [h1, h2, h3]; linarith
  have heq_q : k_tilde p q r (n + L) + k_tilde p q r n = k_tilde p q r (n + q) + k_tilde p q r (n + (L - q)) := by
    unfold k_tilde
    rw [if_neg (hnd L (by omega) (le_refl _)), if_pos hdn,
        if_neg (hnd q hq (by omega)), if_neg (hnd (L - q) (by omega) (by omega)),
        hM_at_mQ, hQ_ar.1 L (by omega) (le_refl _), hQ_ar.1 q hq (by omega), hQ_ar.1 (L - q) (by omega) (by omega)]
    have hq' := F_quad_same_q p q r ((m0 * Q : ℕ) : ℤ) A0 B0 C0
    rw [hm_base, hpi.2.1] at hq'
    have h1 : ((m0 * Q + L : ℕ) : ℤ) = ((m0 * Q : ℕ) : ℤ) + (p : ℤ) + (q : ℤ) + (r : ℤ) := by rw [hL_def]; push_cast; ring
    have h2 : ((m0 * Q + q : ℕ) : ℤ) = ((m0 * Q : ℕ) : ℤ) + (q : ℤ) := by push_cast; ring
    have h3 : ((m0 * Q + (L - q) : ℕ) : ℤ) = ((m0 * Q : ℕ) : ℤ) + (p : ℤ) + (r : ℤ) := by
      rw [show L - q = p + r by omega]; push_cast; ring
    rw [h1, h2, h3]; linarith
  have heq_r : k_tilde p q r (n + L) + k_tilde p q r n = k_tilde p q r (n + r) + k_tilde p q r (n + (L - r)) := by
    unfold k_tilde
    rw [if_neg (hnd L (by omega) (le_refl _)), if_pos hdn,
        if_neg (hnd r hr (by omega)), if_neg (hnd (L - r) (by omega) (by omega)),
        hM_at_mQ, hQ_ar.1 L (by omega) (le_refl _), hQ_ar.1 r hr (by omega), hQ_ar.1 (L - r) (by omega) (by omega)]
    have hq' := F_quad_same_r p q r ((m0 * Q : ℕ) : ℤ) A0 B0 C0
    rw [hm_base, hpi.2.2] at hq'
    have h1 : ((m0 * Q + L : ℕ) : ℤ) = ((m0 * Q : ℕ) : ℤ) + (p : ℤ) + (q : ℤ) + (r : ℤ) := by rw [hL_def]; push_cast; ring
    have h2 : ((m0 * Q + r : ℕ) : ℤ) = ((m0 * Q : ℕ) : ℤ) + (r : ℤ) := by push_cast; ring
    have h3 : ((m0 * Q + (L - r) : ℕ) : ℤ) = ((m0 * Q : ℕ) : ℤ) + (p : ℤ) + (q : ℤ) := by
      rw [show L - r = p + q by omega]; push_cast; ring
    rw [h1, h2, h3]; linarith
  dsimp only [n] at heq_p heq_q heq_r
  dsimp only; omega

/-- Helper: Case 2 of Q-window (n + L = m0 * Q). -/
private lemma k_tilde_Q_window_right {p q r : ℕ} (tf : TripleFacts p q r) {n m0 : ℕ}
    (hm0 : 1 ≤ m0) (hright : m0 * QOf p q r = n + (p + q + r)) :
    let L := p + q + r
    k_tilde p q r (n + L) =
      max (k_tilde p q r (n + p) + k_tilde p q r (n + (L - p)))
        (max (k_tilde p q r (n + q) + k_tilde p q r (n + (L - q)))
          (k_tilde p q r (n + r) + k_tilde p q r (n + (L - r)))) - k_tilde p q r n := by
  set Q := QOf p q r; set L := p + q + r
  set A0 : ℤ := ((m0 * a0Of p q r : ℕ) : ℤ)
  set B0 : ℤ := ((m0 * b0Of p q r : ℕ) : ℤ)
  set C0 : ℤ := ((m0 * c0Of p q r : ℕ) : ℤ)
  set M : ℤ := ((m0 * M0Of p q r : ℕ) : ℤ)
  have hp := tf.hp; have hq := tf.hq; have hr := tf.hr; have hL_def : L = p + q + r := rfl
  have hm_base : ((m0 * Q : ℕ) : ℤ) - (p : ℤ) * A0 - (q : ℤ) * B0 - (r : ℤ) * C0 = M := by
    dsimp only [Q, A0, B0, C0, M]; unfold QOf; push_cast; ring
  have hQ_ar := M_val_around_Q tf hm0
  have hcube := F_at_mul_Q_cube tf hm0
  have hpi := pi3_quad_at_mul_M0 tf hm0
  have hM_mQ_sub : M_val p q r (m0 * Q) = F_obj p q r ((m0 * Q : ℕ) : ℤ) (A0 - 1) (B0 - 1) (C0 - 1) - 1 := by
    rw [M_val_at_mul_Q tf m0, hcube.2.2.2.2.2.2]
  have hn_eq : n = m0 * Q - L := by omega
  have hmn_eq : (n : ℤ) - (p : ℤ) * (A0 - 1) - (q : ℤ) * (B0 - 1) - (r : ℤ) * (C0 - 1) = M := by
    have : (n : ℤ) = ((m0 * Q : ℕ) : ℤ) - ((L : ℕ) : ℤ) := by omega
    rw [this, hL_def]; push_cast; linarith [hm_base]
  have hnd : ∀ d : ℕ, 1 ≤ d → d ≤ L → ¬ (Q ∣ (m0 * Q - d)) := by
    intro d hd1 hdL hd
    have hlt : d < m0 * Q := by
      have : Q ≤ m0 * Q := Nat.le_mul_of_pos_left Q hm0
      have := tf.hL_lt_Q; omega
    have h1 : Q ∣ d := by
      have := Nat.dvd_sub (dvd_mul_left Q m0) hd; rwa [Nat.sub_sub_self (le_of_lt hlt)] at this
    exact Nat.not_dvd_of_pos_of_lt hd1 (lt_of_le_of_lt hdL tf.hL_lt_Q) h1
  have hdL : Q ∣ (n + L) := by rw [← hright]; exact dvd_mul_left Q m0
  have heq_p : k_tilde p q r (n + L) + k_tilde p q r n = k_tilde p q r (n + p) + k_tilde p q r (n + (L - p)) := by
    unfold k_tilde
    rw [if_pos hdL, ← hright, hM_mQ_sub,
        show n = m0 * Q - L from hn_eq,
        show m0 * Q - L + p = m0 * Q - (L - p) by omega,
        show m0 * Q - L + (L - p) = m0 * Q - p by omega,
        if_neg (hnd L (by omega) (le_refl _)), if_neg (hnd (L - p) (by omega) (by omega)), if_neg (hnd p hp (by omega)),
        hQ_ar.2 L (by omega) (le_refl _), hQ_ar.2 (L - p) (by omega) (by omega), hQ_ar.2 p hp (by omega)]
    have hq' := F_quad_same_p p q r (n : ℤ) (A0 - 1) (B0 - 1) (C0 - 1)
    rw [hmn_eq, hpi.1] at hq'
    have h1 : ((m0 * Q : ℕ) : ℤ) = (n : ℤ) + (p : ℤ) + (q : ℤ) + (r : ℤ) := by omega
    have h2 : ((m0 * Q - (L - p) : ℕ) : ℤ) = (n : ℤ) + (p : ℤ) := by omega
    have h3 : ((m0 * Q - p : ℕ) : ℤ) = (n : ℤ) + (q : ℤ) + (r : ℤ) := by omega
    have h4 : ((m0 * Q - L : ℕ) : ℤ) = (n : ℤ) := by omega
    rw [h1, h2, h3, h4]; linarith
  have heq_q : k_tilde p q r (n + L) + k_tilde p q r n = k_tilde p q r (n + q) + k_tilde p q r (n + (L - q)) := by
    unfold k_tilde
    rw [if_pos hdL, ← hright, hM_mQ_sub,
        show n = m0 * Q - L from hn_eq,
        show m0 * Q - L + q = m0 * Q - (L - q) by omega,
        show m0 * Q - L + (L - q) = m0 * Q - q by omega,
        if_neg (hnd L (by omega) (le_refl _)), if_neg (hnd (L - q) (by omega) (by omega)), if_neg (hnd q hq (by omega)),
        hQ_ar.2 L (by omega) (le_refl _), hQ_ar.2 (L - q) (by omega) (by omega), hQ_ar.2 q hq (by omega)]
    have hq' := F_quad_same_q p q r (n : ℤ) (A0 - 1) (B0 - 1) (C0 - 1)
    rw [hmn_eq, hpi.2.1] at hq'
    have h1 : ((m0 * Q : ℕ) : ℤ) = (n : ℤ) + (p : ℤ) + (q : ℤ) + (r : ℤ) := by omega
    have h2 : ((m0 * Q - (L - q) : ℕ) : ℤ) = (n : ℤ) + (q : ℤ) := by omega
    have h3 : ((m0 * Q - q : ℕ) : ℤ) = (n : ℤ) + (p : ℤ) + (r : ℤ) := by omega
    have h4 : ((m0 * Q - L : ℕ) : ℤ) = (n : ℤ) := by omega
    rw [h1, h2, h3, h4]; linarith
  have heq_r : k_tilde p q r (n + L) + k_tilde p q r n = k_tilde p q r (n + r) + k_tilde p q r (n + (L - r)) := by
    unfold k_tilde
    rw [if_pos hdL, ← hright, hM_mQ_sub,
        show n = m0 * Q - L from hn_eq,
        show m0 * Q - L + r = m0 * Q - (L - r) by omega,
        show m0 * Q - L + (L - r) = m0 * Q - r by omega,
        if_neg (hnd L (by omega) (le_refl _)), if_neg (hnd (L - r) (by omega) (by omega)), if_neg (hnd r hr (by omega)),
        hQ_ar.2 L (by omega) (le_refl _), hQ_ar.2 (L - r) (by omega) (by omega), hQ_ar.2 r hr (by omega)]
    have hq' := F_quad_same_r p q r (n : ℤ) (A0 - 1) (B0 - 1) (C0 - 1)
    rw [hmn_eq, hpi.2.2] at hq'
    have h1 : ((m0 * Q : ℕ) : ℤ) = (n : ℤ) + (p : ℤ) + (q : ℤ) + (r : ℤ) := by omega
    have h2 : ((m0 * Q - (L - r) : ℕ) : ℤ) = (n : ℤ) + (r : ℤ) := by omega
    have h3 : ((m0 * Q - r : ℕ) : ℤ) = (n : ℤ) + (p : ℤ) + (q : ℤ) := by omega
    have h4 : ((m0 * Q - L : ℕ) : ℤ) = (n : ℤ) := by omega
    rw [h1, h2, h3, h4]; linarith
  dsimp only; omega

/-- Claim Q2 (The Q-Window Recurrence Theorem):
    Whenever some positive multiple m0 * Q lies in [n, n + L], k_tilde satisfies the EXACT recurrence at n! -/
lemma k_tilde_recurrence_Q_window {p q r : ℕ} (tf : TripleFacts p q r) {n m0 : ℕ}
    (hm0 : 1 ≤ m0) (hlo : n ≤ m0 * QOf p q r) (hhi : m0 * QOf p q r ≤ n + (p + q + r)) :
    let L := p + q + r
    k_tilde p q r (n + L) =
      max (k_tilde p q r (n + p) + k_tilde p q r (n + (L - p)))
        (max (k_tilde p q r (n + q) + k_tilde p q r (n + (L - q)))
          (k_tilde p q r (n + r) + k_tilde p q r (n + (L - r)))) - k_tilde p q r n := by
  set Q := QOf p q r; set L := p + q + r
  have hp := tf.hp; have hq := tf.hq; have hr := tf.hr
  have hpq := tf.hpq; have hqr := tf.hqr; have hL_lt_Q := tf.hL_lt_Q
  have hL_def : L = p + q + r := rfl
  by_cases hleft : n = m0 * Q
  · rw [hleft]; exact k_tilde_Q_window_left tf hm0
  by_cases hright : m0 * Q = n + L
  · exact k_tilde_Q_window_right tf hm0 hright
  have hMeq_p := M_val_Q_window_interior_p tf (n := n) hm0 (lt_of_le_of_ne hlo hleft) (lt_of_le_of_ne hhi hright)
  have hMeq_q := M_val_Q_window_interior_q tf (n := n) hm0 (lt_of_le_of_ne hlo hleft) (lt_of_le_of_ne hhi hright)
  have hMeq_r := M_val_Q_window_interior_r tf (n := n) hm0 (lt_of_le_of_ne hlo hleft) (lt_of_le_of_ne hhi hright)
  dsimp only at hMeq_p hMeq_q hMeq_r
  have hnd_other : ∀ x : ℕ, n ≤ x → x ≤ n + L → x ≠ m0 * Q → ¬ (Q ∣ x) := by
    intro x hx1 hx2 hne hd
    obtain ⟨m1, hm1⟩ := hd
    rcases lt_or_gt_of_ne (show m1 ≠ m0 by intro h; apply hne; rw [hm1, h, mul_comm]) with h1 | h1
    · have : Q * m1 + Q ≤ m0 * Q := by
        have := Nat.mul_le_mul_right Q (show m1 + 1 ≤ m0 by omega); linarith
      omega
    · have : m0 * Q + Q ≤ Q * m1 := by
        have := Nat.mul_le_mul_right Q (show m0 + 1 ≤ m1 by omega); linarith
      omega
  have hnd_n : ¬ (Q ∣ n) := hnd_other n (le_refl _) (by omega) hleft
  have hnd_nL : ¬ (Q ∣ (n + L)) := hnd_other (n + L) (by omega) (le_refl _) (Ne.symm hright)
  have hle_p : k_tilde p q r (n + p) + k_tilde p q r (n + (L - p)) ≤ k_tilde p q r (n + L) + k_tilde p q r n := by
    unfold k_tilde; rw [if_neg hnd_n, if_neg hnd_nL]; split_ifs <;> linarith
  have hle_q : k_tilde p q r (n + q) + k_tilde p q r (n + (L - q)) ≤ k_tilde p q r (n + L) + k_tilde p q r n := by
    unfold k_tilde; rw [if_neg hnd_n, if_neg hnd_nL]; split_ifs <;> linarith
  have hle_r : k_tilde p q r (n + r) + k_tilde p q r (n + (L - r)) ≤ k_tilde p q r (n + L) + k_tilde p q r n := by
    unfold k_tilde; rw [if_neg hnd_n, if_neg hnd_nL]; split_ifs <;> linarith
  have hwin : k_tilde p q r (n + p) + k_tilde p q r (n + (L - p)) = k_tilde p q r (n + L) + k_tilde p q r n ∨
      k_tilde p q r (n + q) + k_tilde p q r (n + (L - q)) = k_tilde p q r (n + L) + k_tilde p q r n := by
    by_cases hp_hit : n + p = m0 * Q ∨ n + (L - p) = m0 * Q
    · right
      have hq1 : ¬ (Q ∣ (n + q)) := hnd_other (n + q) (by omega) (by omega) (by omega)
      have hq2 : ¬ (Q ∣ (n + (L - q))) := hnd_other (n + (L - q)) (by omega) (by omega) (by omega)
      unfold k_tilde; rw [if_neg hnd_n, if_neg hnd_nL, if_neg hq1, if_neg hq2]; linarith
    · left
      have hp1 : ¬ (Q ∣ (n + p)) := hnd_other (n + p) (by omega) (by omega) (by tauto)
      have hp2 : ¬ (Q ∣ (n + (L - p))) := hnd_other (n + (L - p)) (by omega) (by omega) (by tauto)
      unfold k_tilde; rw [if_neg hnd_n, if_neg hnd_nL, if_neg hp1, if_neg hp2]; linarith
  dsimp only
  rcases hwin with hw | hw <;> omega

end GlobalMinimalityAndQWindow

section RecurrenceLowerBound

/-- Symmetry of F_obj under swapping the first two coordinates (p, A) <-> (q, B). -/
lemma F_obj_swap12 {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (n A B C : ℤ) :
    F_obj p q r n A B C = F_obj q p r n B A C := by
  unfold F_obj
  rw [Nat.gcd_comm p q, pi3_comm12 p q r hp hq hr]
  have hrew : n - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C = n - (q : ℤ) * B - (p : ℤ) * A - (r : ℤ) * C := by ring
  rw [hrew]; ring

/-- Symmetry of F_obj under swapping the first and third coordinates (p, A) <-> (r, C). -/
lemma F_obj_swap13 {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (n A B C : ℤ) :
    F_obj p q r n A B C = F_obj r q p n C B A := by
  unfold F_obj
  rw [Nat.gcd_comm q r, Nat.gcd_comm p r, Nat.gcd_comm p q, pi3_comm13 p q r hp hq hr]
  have hrew : n - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C = n - (r : ℤ) * C - (q : ℤ) * B - (p : ℤ) * A := by ring
  rw [hrew]; ring

/-- Symmetry of F_obj under swapping the second and third coordinates (q, B) <-> (r, C). -/
lemma F_obj_swap23 {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (n A B C : ℤ) :
    F_obj p q r n A B C = F_obj p r q n A C B := by
  rw [F_obj_swap12 hp hq hr, F_obj_swap13 hq hp hr, F_obj_swap12 hr hp hq]

/-- Helper for Case 4 of Lemma 2: D_cnt compensates pi2 drops along -k*r steps. -/
private lemma pi2_sub_mul_add_D_cnt_nonneg {p q r : ℕ} (hp : 0 < p) (hr : 0 < r)
    (n A B C : ℤ) (k : ℕ) :
    let m := n - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C
    0 ≤ (D_cnt r (Nat.gcd p q) n (C + (k : ℤ)) - D_cnt r (Nat.gcd p q) n C) +
        (pi2 p r (m + (p : ℤ) - (k : ℤ) * (r : ℤ)) - pi2 p r m) := by
  set m := n - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C
  induction k with
  | zero =>
    simp only [Nat.cast_zero, add_zero, sub_self, zero_mul, sub_zero, zero_add]
    have := pi2_mono_add_left p r hp hr m
    linarith
  | succ k ih =>
    have hD := D_cnt_step r (Nat.gcd p q) n (C + (k : ℤ))
    have hD_rew : C + ((k + 1 : ℕ) : ℤ) = C + (k : ℤ) + 1 := by push_cast; ring
    rw [hD_rew]
    have hpi := pi2_add_right p r hp hr (m + (p : ℤ) - ((k + 1 : ℕ) : ℤ) * (r : ℤ))
    have hpi_rew : m + (p : ℤ) - ((k + 1 : ℕ) : ℤ) * (r : ℤ) + (r : ℤ) =
        m + (p : ℤ) - (k : ℤ) * (r : ℤ) := by push_cast; ring
    rw [hpi_rew] at hpi
    have hstep_nn : (0 : ℤ) ≤
        (if (Nat.gcd p q : ℤ) ∣ (n - (r : ℤ) * (C + (k : ℤ) + 1)) then 1 else 0) -
        (if 1 ≤ m + (p : ℤ) - ((k + 1 : ℕ) : ℤ) * (r : ℤ) ∧
            (p : ℤ) ∣ (m + (p : ℤ) - ((k + 1 : ℕ) : ℤ) * (r : ℤ)) then 1 else 0) := by
      by_cases hp_div : 1 ≤ m + (p : ℤ) - ((k + 1 : ℕ) : ℤ) * (r : ℤ) ∧
          (p : ℤ) ∣ (m + (p : ℤ) - ((k + 1 : ℕ) : ℤ) * (r : ℤ))
      · have hg_div : (Nat.gcd p q : ℤ) ∣ (n - (r : ℤ) * (C + (k : ℤ) + 1)) := by
          have hg_p : (Nat.gcd p q : ℤ) ∣ (p : ℤ) := Int.ofNat_dvd.2 (Nat.gcd_dvd_left p q)
          have hg_q : (Nat.gcd p q : ℤ) ∣ (q : ℤ) := Int.ofNat_dvd.2 (Nat.gcd_dvd_right p q)
          have h1 : (Nat.gcd p q : ℤ) ∣ (m + (p : ℤ) - ((k + 1 : ℕ) : ℤ) * (r : ℤ)) :=
            dvd_trans hg_p hp_div.2
          have h2 : n - (r : ℤ) * (C + (k : ℤ) + 1) =
              (m + (p : ℤ) - ((k + 1 : ℕ) : ℤ) * (r : ℤ)) + (p : ℤ) * (A - 1) + (q : ℤ) * B := by
            dsimp only [m]; push_cast; ring
          rw [h2]
          exact dvd_add (dvd_add h1 (dvd_mul_of_dvd_left hg_p _)) (dvd_mul_of_dvd_left hg_q _)
        rw [if_pos hp_div, if_pos hg_div]; norm_num
      · rw [if_neg hp_div]; split_ifs <;> norm_num
    linarith

/-- Case 4a of Lemma 2: A1 = A2, B1 = B2, C2 + 1 <= C1. -/
private lemma F_lower_quad_p_case4a {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (n A B C1 C2 : ℤ) (hC : C2 + 1 ≤ C1) :
    F_obj p q r (n + (p : ℤ)) A B (C1 - 1) + F_obj p q r (n + (q : ℤ) + (r : ℤ)) A B (C2 + 1) ≤
      F_obj p q r (n + (p : ℤ) + (q : ℤ) + (r : ℤ)) A B C1 + F_obj p q r n A B C2 := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ C1 - (C2 + 1) by omega)
  have hC1_eq : C1 = C2 + 1 + (k : ℤ) := by linarith
  have hS1_L : S_sum p (Nat.gcd q r) (n + (p : ℤ) + (q : ℤ) + (r : ℤ)) A =
      S_sum p (Nat.gcd q r) (n + (p : ℤ)) A := by
    rw [show n + (p : ℤ) + (q : ℤ) + (r : ℤ) = (n + (p : ℤ)) + ((q : ℤ) + (r : ℤ)) by ring]
    exact S_sum_add_dvd _ _ (dvd_add (Int.ofNat_dvd.2 (Nat.gcd_dvd_left q r)) (Int.ofNat_dvd.2 (Nat.gcd_dvd_right q r))) A
  have hS1_qr : S_sum p (Nat.gcd q r) (n + (q : ℤ) + (r : ℤ)) A = S_sum p (Nat.gcd q r) n A := by
    rw [show n + (q : ℤ) + (r : ℤ) = n + ((q : ℤ) + (r : ℤ)) by ring]
    exact S_sum_add_dvd _ _ (dvd_add (Int.ofNat_dvd.2 (Nat.gcd_dvd_left q r)) (Int.ofNat_dvd.2 (Nat.gcd_dvd_right q r))) A
  have hS2_L : S_sum q (Nat.gcd p r) (n + (p : ℤ) + (q : ℤ) + (r : ℤ)) B =
      S_sum q (Nat.gcd p r) (n + (q : ℤ) + (r : ℤ)) B := by
    rw [show n + (p : ℤ) + (q : ℤ) + (r : ℤ) = (n + (q : ℤ) + (r : ℤ)) + (p : ℤ) by ring]
    exact S_sum_add_dvd _ _ (Int.ofNat_dvd.2 (Nat.gcd_dvd_left p r)) B
  have hS2_p : S_sum q (Nat.gcd p r) (n + (p : ℤ)) B = S_sum q (Nat.gcd p r) n B :=
    S_sum_add_dvd _ _ (Int.ofNat_dvd.2 (Nat.gcd_dvd_left p r)) B
  have hS3_L : S_sum r (Nat.gcd p q) (n + (p : ℤ) + (q : ℤ) + (r : ℤ)) C1 -
      S_sum r (Nat.gcd p q) (n + (p : ℤ)) (C1 - 1) = D_cnt r (Nat.gcd p q) n (C1 - 1) := by
    have h1 : S_sum r (Nat.gcd p q) (n + (p : ℤ) + (q : ℤ) + (r : ℤ)) C1 =
        S_sum r (Nat.gcd p q) (n + (r : ℤ)) C1 := by
      rw [show n + (p : ℤ) + (q : ℤ) + (r : ℤ) = (n + (r : ℤ)) + ((p : ℤ) + (q : ℤ)) by ring]
      exact S_sum_add_dvd _ _ (dvd_add (Int.ofNat_dvd.2 (Nat.gcd_dvd_left p q)) (Int.ofNat_dvd.2 (Nat.gcd_dvd_right p q))) C1
    have h2 : S_sum r (Nat.gcd p q) (n + (p : ℤ)) (C1 - 1) = S_sum r (Nat.gcd p q) n (C1 - 1) :=
      S_sum_add_dvd _ _ (Int.ofNat_dvd.2 (Nat.gcd_dvd_left p q)) (C1 - 1)
    rw [h1, h2]
    have ht := S_sum_translate r (Nat.gcd p q) n (C1 - 1)
    rwa [sub_add_cancel] at ht
  have hS3_qr : S_sum r (Nat.gcd p q) (n + (q : ℤ) + (r : ℤ)) (C2 + 1) -
      S_sum r (Nat.gcd p q) n C2 = D_cnt r (Nat.gcd p q) n C2 := by
    have h1 : S_sum r (Nat.gcd p q) (n + (q : ℤ) + (r : ℤ)) (C2 + 1) =
        S_sum r (Nat.gcd p q) (n + (r : ℤ)) (C2 + 1) := by
      rw [show n + (q : ℤ) + (r : ℤ) = (n + (r : ℤ)) + (q : ℤ) by ring]
      exact S_sum_add_dvd _ _ (Int.ofNat_dvd.2 (Nat.gcd_dvd_right p q)) (C2 + 1)
    rw [h1]; exact S_sum_translate r (Nat.gcd p q) n C2
  set m := n - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C2
  have hmL : n + (p : ℤ) + (q : ℤ) + (r : ℤ) - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C1 =
      (m + (p : ℤ) - (k : ℤ) * (r : ℤ)) + (q : ℤ) := by dsimp only [m]; rw [hC1_eq]; ring
  have hmp : n + (p : ℤ) - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * (C1 - 1) =
      m + (p : ℤ) - (k : ℤ) * (r : ℤ) := by dsimp only [m]; rw [hC1_eq]; ring
  have hmqr : n + (q : ℤ) + (r : ℤ) - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * (C2 + 1) = m + (q : ℤ) := by
    dsimp only [m]; ring
  have hpi1 := pi3_add_q p q r hp hq hr (m + (p : ℤ) - (k : ℤ) * (r : ℤ))
  have hpi2 := pi3_add_q p q r hp hq hr m
  have hkey := pi2_sub_mul_add_D_cnt_nonneg (q := q) hp hr n A B C2 k
  change 0 ≤ (D_cnt r (Nat.gcd p q) n (C2 + (k : ℤ)) - D_cnt r (Nat.gcd p q) n C2) +
      (pi2 p r (m + (p : ℤ) - (k : ℤ) * (r : ℤ)) - pi2 p r m) at hkey
  have hC1_sub : C1 - 1 = C2 + (k : ℤ) := by linarith
  rw [hC1_sub] at hS3_L
  unfold F_obj
  rw [hS1_L, hS1_qr, hS2_L, hS2_p, hmL, hmp, hmqr, hC1_sub]
  rw [show n - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C2 = m from rfl]
  linarith

/-- Symmetric F-quad lower bound for branch p, valid for ALL (A2, B2, C2) <= (A1, B1, C1) and positive (p, q, r). -/
lemma F_lower_quad_p {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (n A1 B1 C1 A2 B2 C2 : ℤ) (hA : A2 ≤ A1) (hB : B2 ≤ B1) (hC : C2 ≤ C1) :
    ∃ A' B' C' A'' B'' C'' : ℤ,
      F_obj p q r (n + (p : ℤ)) A' B' C' + F_obj p q r (n + (q : ℤ) + (r : ℤ)) A'' B'' C'' ≤
        F_obj p q r (n + (p : ℤ) + (q : ℤ) + (r : ℤ)) A1 B1 C1 + F_obj p q r n A2 B2 C2 := by
  by_cases hA1 : A2 + 1 ≤ A1
  · -- Case 1: A2 + 1 <= A1
    refine ⟨A2 + 1, B2, C2, A1 - 1, B1, C1, ?_⟩
    have h1 := F_trans_p p q r (n + (q : ℤ) + (r : ℤ)) (A1 - 1) B1 C1
    rw [sub_add_cancel, show n + (q : ℤ) + (r : ℤ) + (p : ℤ) = n + (p : ℤ) + (q : ℤ) + (r : ℤ) by ring] at h1
    have hD1 : D_cnt p (Nat.gcd q r) (n + (q : ℤ) + (r : ℤ)) (A1 - 1) = D_cnt p (Nat.gcd q r) n (A1 - 1) := by
      rw [show n + (q : ℤ) + (r : ℤ) = n + ((q : ℤ) + (r : ℤ)) by ring]
      exact D_cnt_add_dvd _ _ (dvd_add (Int.ofNat_dvd.2 (Nat.gcd_dvd_left q r)) (Int.ofNat_dvd.2 (Nat.gcd_dvd_right q r))) _
    have h2 := F_trans_p p q r n A2 B2 C2
    have hm := D_cnt_mono p (Nat.gcd q r) n (show A2 ≤ A1 - 1 by omega)
    linarith
  have hAeq : A1 = A2 := by omega
  subst hAeq
  by_cases hBC : B2 + 1 ≤ B1 ∧ C2 + 1 ≤ C1
  · -- Case 2: B2 + 1 <= B1 and C2 + 1 <= C1
    refine ⟨A1, B1 - 1, C1 - 1, A1, B2 + 1, C2 + 1, ?_⟩
    have h1 := F_trans_qr p q r (n + (p : ℤ)) A1 (B1 - 1) (C1 - 1)
    rw [sub_add_cancel, sub_add_cancel] at h1
    have hD2 : D_cnt q (Nat.gcd p r) (n + (p : ℤ)) (B1 - 1) = D_cnt q (Nat.gcd p r) n (B1 - 1) :=
      D_cnt_add_dvd _ _ (Int.ofNat_dvd.2 (Nat.gcd_dvd_left p r)) _
    have hD3 : D_cnt r (Nat.gcd p q) (n + (p : ℤ)) (C1 - 1) = D_cnt r (Nat.gcd p q) n (C1 - 1) :=
      D_cnt_add_dvd _ _ (Int.ofNat_dvd.2 (Nat.gcd_dvd_left p q)) _
    have h2 := F_trans_qr p q r n A1 B2 C2
    have hmB := D_cnt_mono q (Nat.gcd p r) n (show B2 ≤ B1 - 1 by omega)
    have hmC := D_cnt_mono r (Nat.gcd p q) n (show C2 ≤ C1 - 1 by omega)
    linarith
  by_cases hB1 : B2 + 1 ≤ B1
  · -- Case 4b: A1 = A2, C1 = C2, B2 + 1 <= B1 (swap q <-> r and use Case 4a!)
    have hCeq : C1 = C2 := by omega
    subst hCeq
    refine ⟨A1, B1 - 1, C1, A1, B2 + 1, C1, ?_⟩
    have h4 := F_lower_quad_p_case4a hp hr hq n A1 C1 B1 B2 hB1
    rw [show n + (p : ℤ) + (r : ℤ) + (q : ℤ) = n + (p : ℤ) + (q : ℤ) + (r : ℤ) by ring,
        show n + (r : ℤ) + (q : ℤ) = n + (q : ℤ) + (r : ℤ) by ring] at h4
    rw [F_obj_swap23 hp hq hr (n + (p : ℤ)) A1 (B1 - 1) C1,
        F_obj_swap23 hp hq hr (n + (q : ℤ) + (r : ℤ)) A1 (B2 + 1) C1,
        F_obj_swap23 hp hq hr (n + (p : ℤ) + (q : ℤ) + (r : ℤ)) A1 B1 C1,
        F_obj_swap23 hp hq hr n A1 B2 C1]
    exact h4
  have hBeq : B1 = B2 := by omega
  subst hBeq
  by_cases hC1 : C2 + 1 ≤ C1
  · -- Case 4a: A1 = A2, B1 = B2, C2 + 1 <= C1
    exact ⟨A1, B1, C1 - 1, A1, B1, C2 + 1, F_lower_quad_p_case4a hp hq hr n A1 B1 C1 C2 hC1⟩
  · -- Case 3: A1 = A2, B1 = B2, C1 = C2
    have hCeq : C1 = C2 := by omega
    subst hCeq
    refine ⟨A1, B1, C1, A1, B1, C1, ?_⟩
    have hq' := F_quad_same_p p q r n A1 B1 C1
    set m := n - (p : ℤ) * A1 - (q : ℤ) * B1 - (r : ℤ) * C1
    have hpi1 := pi3_add_p p q r hp hq hr (m + (q : ℤ) + (r : ℤ))
    rw [show m + (q : ℤ) + (r : ℤ) + (p : ℤ) = m + (p : ℤ) + (q : ℤ) + (r : ℤ) by ring] at hpi1
    have hpi2 := pi3_add_p p q r hp hq hr m
    have hm1 := pi2_mono_add_left q r hq hr m
    have hm2 : pi2 q r (m + (q : ℤ)) ≤ pi2 q r (m + (q : ℤ) + (r : ℤ)) := by
      have := pi2_add_right q r hq hr (m + (q : ℤ))
      split_ifs at this <;> linarith
    linarith

/-- Key Lemma 2 (Recurrence Lower Bound for non-Q-window):
    When no multiple of Q lies in [n, n + L], k_tilde(n + L) + k_tilde(n) >= all three branches! -/
lemma k_tilde_recurrence_lower_nonQ {p q r : ℕ} (tf : TripleFacts p q r) {n : ℕ} (hn : 1 ≤ n)
    (hnoQ : ∀ x : ℕ, n ≤ x → x ≤ n + (p + q + r) → ¬ (QOf p q r ∣ x)) :
    let L := p + q + r
    (k_tilde p q r (n + p) + k_tilde p q r (n + (L - p)) ≤ k_tilde p q r (n + L) + k_tilde p q r n) ∧
    (k_tilde p q r (n + q) + k_tilde p q r (n + (L - q)) ≤ k_tilde p q r (n + L) + k_tilde p q r n) ∧
    (k_tilde p q r (n + r) + k_tilde p q r (n + (L - r)) ≤ k_tilde p q r (n + L) + k_tilde p q r n) := by
  set L := p + q + r
  have hp := tf.hp; have hq := tf.hq; have hr := tf.hr
  have hL_def : L = p + q + r := rfl
  have hk_eq : ∀ x : ℕ, n ≤ x → x ≤ n + L → k_tilde p q r x = M_val p q r x := by
    intro x h1 h2; unfold k_tilde; rw [if_neg (hnoQ x h1 h2)]; ring
  have hM_eq : ∀ x : ℕ, n ≤ x → x ≤ n + L →
      M_val p q r x = F_obj p q r (x : ℤ) (floorA p q r x) (floorB p q r x) (floorC p q r x) := by
    intro x h1 h2; unfold M_val; rw [if_neg (hnoQ x h1 h2)]; ring
  have hA : floorA p q r n ≤ floorA p q r (n + L) := by
    unfold floorA; exact_mod_cast Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.le_add_right n L))
  have hB : floorB p q r n ≤ floorB p q r (n + L) := by
    unfold floorB; exact_mod_cast Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.le_add_right n L))
  have hC : floorC p q r n ≤ floorC p q r (n + L) := by
    unfold floorC; exact_mod_cast Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.le_add_right n L))
  have hnL_cast : ((n + L : ℕ) : ℤ) = (n : ℤ) + (p : ℤ) + (q : ℤ) + (r : ℤ) := by rw [hL_def]; push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  · -- Branch p
    rw [hk_eq (n + p) (by omega) (by omega), hk_eq (n + (L - p)) (by omega) (by omega),
        hk_eq (n + L) (by omega) (le_refl _), hk_eq n (le_refl _) (by omega),
        hM_eq (n + L) (by omega) (le_refl _), hM_eq n (le_refl _) (by omega), hnL_cast]
    obtain ⟨A', B', C', A'', B'', C'', hle⟩ :=
      F_lower_quad_p hp hq hr (n : ℤ) (floorA p q r (n + L)) (floorB p q r (n + L)) (floorC p q r (n + L))
        (floorA p q r n) (floorB p q r n) (floorC p q r n) hA hB hC
    have h1 := M_val_le_F tf (n := n + p) (by omega) A' B' C'
    have h2 := M_val_le_F tf (n := n + (L - p)) (by omega) A'' B'' C''
    have hc1 : ((n + p : ℕ) : ℤ) = (n : ℤ) + (p : ℤ) := by push_cast; ring
    have hc2 : ((n + (L - p) : ℕ) : ℤ) = (n : ℤ) + (q : ℤ) + (r : ℤ) := by
      rw [show L - p = q + r by omega]; push_cast; ring
    rw [hc1] at h1; rw [hc2] at h2; linarith
  · -- Branch q (swap p <-> q via F_obj_swap12!)
    rw [hk_eq (n + q) (by omega) (by omega), hk_eq (n + (L - q)) (by omega) (by omega),
        hk_eq (n + L) (by omega) (le_refl _), hk_eq n (le_refl _) (by omega),
        hM_eq (n + L) (by omega) (le_refl _), hM_eq n (le_refl _) (by omega), hnL_cast]
    obtain ⟨B', A', C', B'', A'', C'', hle⟩ :=
      F_lower_quad_p hq hp hr (n : ℤ) (floorB p q r (n + L)) (floorA p q r (n + L)) (floorC p q r (n + L))
        (floorB p q r n) (floorA p q r n) (floorC p q r n) hB hA hC
    have h1 := M_val_le_F tf (n := n + q) (by omega) A' B' C'
    have h2 := M_val_le_F tf (n := n + (L - q)) (by omega) A'' B'' C''
    have hc1 : ((n + q : ℕ) : ℤ) = (n : ℤ) + (q : ℤ) := by push_cast; ring
    have hc2 : ((n + (L - q) : ℕ) : ℤ) = (n : ℤ) + (p : ℤ) + (r : ℤ) := by
      rw [show L - q = p + r by omega]; push_cast; ring
    rw [hc1, F_obj_swap12 hp hq hr] at h1
    rw [hc2, F_obj_swap12 hp hq hr] at h2
    rw [F_obj_swap12 hp hq hr ((n : ℤ) + (p : ℤ) + (q : ℤ) + (r : ℤ)),
        F_obj_swap12 hp hq hr (n : ℤ),
        show (n : ℤ) + (p : ℤ) + (q : ℤ) + (r : ℤ) = (n : ℤ) + (q : ℤ) + (p : ℤ) + (r : ℤ) by ring]
    linarith
  · -- Branch r (swap p <-> r via F_obj_swap13!)
    rw [hk_eq (n + r) (by omega) (by omega), hk_eq (n + (L - r)) (by omega) (by omega),
        hk_eq (n + L) (by omega) (le_refl _), hk_eq n (le_refl _) (by omega),
        hM_eq (n + L) (by omega) (le_refl _), hM_eq n (le_refl _) (by omega), hnL_cast]
    obtain ⟨C', B', A', C'', B'', A'', hle⟩ :=
      F_lower_quad_p hr hq hp (n : ℤ) (floorC p q r (n + L)) (floorB p q r (n + L)) (floorA p q r (n + L))
        (floorC p q r n) (floorB p q r n) (floorA p q r n) hC hB hA
    have h1 := M_val_le_F tf (n := n + r) (by omega) A' B' C'
    have h2 := M_val_le_F tf (n := n + (L - r)) (by omega) A'' B'' C''
    have hc1 : ((n + r : ℕ) : ℤ) = (n : ℤ) + (r : ℤ) := by push_cast; ring
    have hc2 : ((n + (L - r) : ℕ) : ℤ) = (n : ℤ) + (q : ℤ) + (p : ℤ) := by
      rw [show L - r = p + q by omega]; push_cast; ring
    rw [hc1, F_obj_swap13 hp hq hr] at h1
    rw [hc2, F_obj_swap13 hp hq hr] at h2
    rw [F_obj_swap13 hp hq hr ((n : ℤ) + (p : ℤ) + (q : ℤ) + (r : ℤ)),
        F_obj_swap13 hp hq hr (n : ℤ),
        show (n : ℤ) + (p : ℤ) + (q : ℤ) + (r : ℤ) = (n : ℤ) + (r : ℤ) + (q : ℤ) + (p : ℤ) by ring]
    linarith

end RecurrenceLowerBound

section CubeTheorem

private def K1_ge1 (a0 b1 b2 w121 w112 : ℤ) : Prop :=
  1 ≤ a0 ∨ 1 ≤ a0 - b1 + w121 ∨ 1 ≤ a0 - b2 + w112 ∨ 1 ≤ a0 - b1 - b2 + w121 + w112

private def K6_ge1 (a1 a2 b0 w00 w120 w110 : ℤ) : Prop :=
  1 ≤ a1 ∨ 1 ≤ a2 ∨ 1 ≤ a1 + a2 - w00 ∨ 1 ≤ a1 - b0 + w120 ∨ 1 ≤ a2 - b0 + w110 ∨
    1 ≤ a1 + a2 - b0 - w00 + w120 + w110

private def K6_ge2 (a1 a2 b0 w00 w120 w110 : ℤ) : Prop :=
  2 ≤ a1 + a2 - w00 ∨ 2 ≤ a1 - b0 + w120 ∨ 2 ≤ a2 - b0 + w110 ∨
    2 ≤ a1 + a2 - b0 - w00 + w120 + w110

private structure CubeParams where
  a0 : ℤ
  a1 : ℤ
  a2 : ℤ
  b0 : ℤ
  b1 : ℤ
  b2 : ℤ
  w00 : ℤ
  w01 : ℤ
  w02 : ℤ
  w101 : ℤ
  w102 : ℤ
  w110 : ℤ
  w112 : ℤ
  w120 : ℤ
  w121 : ℤ

private structure CubeHyps (c : CubeParams) : Prop where
  ha0 : c.a0 ≤ 1
  ha1 : c.a1 ≤ 1
  ha2 : c.a2 ≤ 1
  hb0 : 0 ≤ c.b0
  hb1 : 0 ≤ c.b1
  hb2 : 0 ≤ c.b2
  hw00 : 0 ≤ c.w00 ∧ c.w00 ≤ 1
  hw01 : 0 ≤ c.w01 ∧ c.w01 ≤ 1
  hw02 : 0 ≤ c.w02 ∧ c.w02 ≤ 1
  hw101 : 0 ≤ c.w101 ∧ c.w101 ≤ 1
  hw102 : 0 ≤ c.w102 ∧ c.w102 ≤ 1
  hw110 : 0 ≤ c.w110 ∧ c.w110 ≤ 1
  hw112 : 0 ≤ c.w112 ∧ c.w112 ≤ 1
  hw120 : 0 ≤ c.w120 ∧ c.w120 ≤ 1
  hw121 : 0 ≤ c.w121 ∧ c.w121 ≤ 1
  hvw3 : c.w120 + c.w121 ≤ 1
  hQ0 : ¬(c.w00 = 1 ∧ c.w01 = 1 ∧ c.w02 = 1 ∧ c.a0 = 1 ∧ c.a1 = 1 ∧ c.a2 = 1)
  hQ1_0 : c.w00 = 1 → c.w110 = 1 → c.w120 = 1 → c.a1 = 1 → c.a2 = 1 → 2 ≤ c.b0
  hQ1_1 : c.w01 = 1 → c.w101 = 1 → c.w121 = 1 → c.a0 = 1 → c.a2 = 1 → 2 ≤ c.b1
  hQ1_2 : c.w02 = 1 → c.w102 = 1 → c.w112 = 1 → c.a0 = 1 → c.a1 = 1 → 2 ≤ c.b2
  hC8_0 : c.w00 = 1 → c.w110 = 1 → c.w120 = 1 → c.b0 = 0 → c.a1 ≤ -1 ∨ c.a2 ≤ -1
  hC8_1 : c.w01 = 1 → c.w101 = 1 → c.w121 = 1 → c.b1 = 0 → c.a0 ≤ -1 ∨ c.a2 ≤ -1
  hC8_2 : c.w02 = 1 → c.w102 = 1 → c.w112 = 1 → c.b2 = 0 → c.a0 ≤ -1 ∨ c.a1 ≤ -1
  hC3_0a : c.w112 = 1 → c.w120 = 1 → c.a0 ≤ c.b0 - 1
  hC3_0b : c.w121 = 1 → c.w110 = 1 → c.a0 ≤ c.b0 - 1
  hC3_1a : c.w102 = 1 → c.w121 = 1 → c.a1 ≤ c.b1 - 1
  hC3_1b : c.w120 = 1 → c.w101 = 1 → c.a1 ≤ c.b1 - 1
  hC3_2a : c.w101 = 1 → c.w112 = 1 → c.a2 ≤ c.b2 - 1
  hC3_2b : c.w110 = 1 → c.w102 = 1 → c.a2 ≤ c.b2 - 1
  hC4_0 : c.b1 = 0 → c.b2 = 0 → c.w121 = 1 → c.w112 = 1 → c.a0 ≤ -1
  hC4_1 : c.b0 = 0 → c.b2 = 0 → c.w120 = 1 → c.w102 = 1 → c.a1 ≤ -1
  hC4_2 : c.b0 = 0 → c.b1 = 0 → c.w110 = 1 → c.w101 = 1 → c.a2 ≤ -1
  hC5_0 : c.b0 = 0 → (c.w110 = 1 ∨ c.w120 = 1) → c.a0 ≤ 0
  hC5_1 : c.b1 = 0 → (c.w101 = 1 ∨ c.w121 = 1) → c.a1 ≤ 0
  hC5_2 : c.b2 = 0 → (c.w102 = 1 ∨ c.w112 = 1) → c.a2 ≤ 0
  hK1_t1 : c.a0 - c.b1 + c.w121 ≤ 1
  hK1_t2 : c.a0 - c.b2 + c.w112 ≤ 1
  hK2_t1 : c.a1 - c.b0 + c.w120 ≤ 1
  hK2_t2 : c.a1 - c.b2 + c.w102 ≤ 1
  hK4_t1 : c.a2 - c.b0 + c.w110 ≤ 1
  hK4_t2 : c.a2 - c.b1 + c.w101 ≤ 1
  hK6_t : c.a1 + c.a2 - c.b0 - c.w00 + c.w120 + c.w110 ≤ 2
  hK5_t : c.a0 + c.a2 - c.b1 - c.w01 + c.w121 + c.w101 ≤ 2
  hK3_t : c.a0 + c.a1 - c.b2 - c.w02 + c.w112 + c.w102 ≤ 2

private structure K1Goals (c : CubeParams) : Prop where
  h7_4 : c.a1 + c.a2 - c.w00 ≤ 1
  h7_5 : c.a0 + c.a2 - c.w01 ≤ 1
  h7_6 : c.a0 + c.a1 - c.w02 ≤ 1
  h7_e0a : c.a1 - (c.b0 + 1) + c.w120 ≤ 1
  h7_e1a : c.a0 - (c.b1 + 1) + c.w121 ≤ 1
  h7_e2a : c.a0 - (c.b2 + 1) + c.w112 ≤ 1
  hb16 : K6_ge2 c.a1 c.a2 c.b0 c.w00 c.w120 c.w110 ∨
    (K1_ge1 c.a0 c.b1 c.b2 c.w121 c.w112 ∧ K6_ge1 c.a1 c.a2 c.b0 c.w00 c.w120 c.w110)
  hb25 : K6_ge2 c.a0 c.a2 c.b1 c.w01 c.w121 c.w101 ∨
    (K1_ge1 c.a1 c.b0 c.b2 c.w120 c.w102 ∧ K6_ge1 c.a0 c.a2 c.b1 c.w01 c.w121 c.w101)
  hb43 : K6_ge2 c.a0 c.a1 c.b2 c.w02 c.w112 c.w102 ∨
    (K1_ge1 c.a2 c.b0 c.b1 c.w110 c.w101 ∧ K6_ge1 c.a0 c.a1 c.b2 c.w02 c.w112 c.w102)

private lemma cube_k2_a (c : CubeParams) (h : CubeHyps c)
    (h7_7 : c.a0 + c.a1 + c.a2 - c.w00 - c.w01 - c.w02 ≤ 2)
    (hK5 : K6_ge2 c.a0 c.a2 c.b1 c.w01 c.w121 c.w101)
    (hK3 : K6_ge2 c.a0 c.a1 c.b2 c.w02 c.w112 c.w102)
    (hK6 : 2 ≤ c.a1 + c.a2 - c.w00) : False := by
  have := h.ha0; have := h.ha1; have := h.ha2; have := h.hb0; have := h.hb1; have := h.hb2
  have := h.hw00; have := h.hw01; have := h.hw02
  have := h.hw101; have := h.hw102; have := h.hw110; have := h.hw112; have := h.hw120; have := h.hw121
  have := h.hvw3; have := h.hQ1_0; have := h.hQ1_1; have := h.hQ1_2
  have := h.hC3_0a; have := h.hC3_0b; have := h.hC3_1a; have := h.hC3_1b; have := h.hC3_2a; have := h.hC3_2b
  have := h.hC5_0; have := h.hC5_1; have := h.hC5_2
  unfold K6_ge2 at *; grind (splits := 25)

private lemma cube_k2_b (c : CubeParams) (h : CubeHyps c)
    (hK5 : K6_ge2 c.a0 c.a2 c.b1 c.w01 c.w121 c.w101)
    (hK3 : K6_ge2 c.a0 c.a1 c.b2 c.w02 c.w112 c.w102)
    (hK6 : 2 ≤ c.a1 - c.b0 + c.w120) : False := by
  have := h.ha0; have := h.ha1; have := h.ha2; have := h.hb0; have := h.hb1; have := h.hb2
  have := h.hw00; have := h.hw01; have := h.hw02
  have := h.hw101; have := h.hw102; have := h.hw110; have := h.hw112; have := h.hw120; have := h.hw121
  have := h.hvw3; have := h.hQ1_0; have := h.hQ1_1; have := h.hQ1_2
  have := h.hC3_0a; have := h.hC3_0b; have := h.hC3_1a; have := h.hC3_1b; have := h.hC3_2a; have := h.hC3_2b
  have := h.hC5_0; have := h.hC5_1; have := h.hC5_2
  unfold K6_ge2 at *; grind (splits := 25)

private lemma cube_k2_c (c : CubeParams) (h : CubeHyps c)
    (hK3 : K6_ge2 c.a0 c.a1 c.b2 c.w02 c.w112 c.w102)
    (hK6 : 2 ≤ c.a2 - c.b0 + c.w110) : False := by
  have := h.ha0; have := h.ha1; have := h.ha2; have := h.hb0; have := h.hb1; have := h.hb2
  have := h.hw00; have := h.hw01; have := h.hw02
  have := h.hw101; have := h.hw102; have := h.hw110; have := h.hw112; have := h.hw120; have := h.hw121
  have := h.hvw3; have := h.hQ1_0; have := h.hQ1_1; have := h.hQ1_2
  have := h.hC3_0a; have := h.hC3_0b; have := h.hC3_1a; have := h.hC3_1b; have := h.hC3_2a; have := h.hC3_2b
  have := h.hC5_0; have := h.hC5_1; have := h.hC5_2
  unfold K6_ge2 at *; grind (splits := 25)

private lemma cube_k2_d (c : CubeParams) (h : CubeHyps c)
    (h7_7 : c.a0 + c.a1 + c.a2 - c.w00 - c.w01 - c.w02 ≤ 2)
    (hK5 : K6_ge2 c.a0 c.a2 c.b1 c.w01 c.w121 c.w101)
    (hK3 : K6_ge2 c.a0 c.a1 c.b2 c.w02 c.w112 c.w102)
    (hK6 : 2 ≤ c.a1 + c.a2 - c.b0 - c.w00 + c.w120 + c.w110) : False := by
  have := h.ha0; have := h.ha1; have := h.ha2; have := h.hb0; have := h.hb1; have := h.hb2
  have := h.hw00; have := h.hw01; have := h.hw02
  have := h.hw101; have := h.hw102; have := h.hw110; have := h.hw112; have := h.hw120; have := h.hw121
  have := h.hvw3; have := h.hQ1_0; have := h.hQ1_1; have := h.hQ1_2
  have := h.hC3_0a; have := h.hC3_0b; have := h.hC3_1a; have := h.hC3_1b; have := h.hC3_2a; have := h.hC3_2b
  have := h.hC5_0; have := h.hC5_1; have := h.hC5_2
  unfold K6_ge2 at *; grind (splits := 25)

private lemma cube_k2 (c : CubeParams) (h : CubeHyps c)
    (h7_7 : c.a0 + c.a1 + c.a2 - c.w00 - c.w01 - c.w02 ≤ 2)
    (hK6 : K6_ge2 c.a1 c.a2 c.b0 c.w00 c.w120 c.w110)
    (hK5 : K6_ge2 c.a0 c.a2 c.b1 c.w01 c.w121 c.w101)
    (hK3 : K6_ge2 c.a0 c.a1 c.b2 c.w02 c.w112 c.w102) : False := by
  rcases hK6 with h1 | h2 | h3 | h4
  · exact cube_k2_a c h h7_7 hK5 hK3 h1
  · exact cube_k2_b c h hK5 hK3 h2
  · exact cube_k2_c c h hK3 h3
  · exact cube_k2_d c h h7_7 hK5 hK3 h4

private structure K0Goals (c : CubeParams) : Prop where
  ha0' : c.a0 ≤ 0
  ha1' : c.a1 ≤ 0
  ha2' : c.a2 ≤ 0
  h7_e0c : c.a1 + c.a2 - c.w00 - (c.b0 + 1) + c.w120 + c.w110 ≤ 0
  h7_e1c : c.a0 + c.a2 - c.w01 - (c.b1 + 1) + c.w121 + c.w101 ≤ 0
  h7_e2c : c.a0 + c.a1 - c.w02 - (c.b2 + 1) + c.w112 + c.w102 ≤ 0
  hb16 : K1_ge1 c.a0 c.b1 c.b2 c.w121 c.w112 ∨ K6_ge1 c.a1 c.a2 c.b0 c.w00 c.w120 c.w110
  hb25 : K1_ge1 c.a1 c.b0 c.b2 c.w120 c.w102 ∨ K6_ge1 c.a0 c.a2 c.b1 c.w01 c.w121 c.w101
  hb43 : K1_ge1 c.a2 c.b0 c.b1 c.w110 c.w101 ∨ K6_ge1 c.a0 c.a1 c.b2 c.w02 c.w112 c.w102

private lemma cube_k0_000 (c : CubeParams) (h : CubeHyps c) (g : K0Goals c)
    (h0 : c.b0 = 0) (h1 : c.b1 = 0) (h2 : c.b2 = 0) : False := by
  have := h.hw00; have := h.hw01; have := h.hw02
  have := h.hw101; have := h.hw102; have := h.hw110; have := h.hw112; have := h.hw120; have := h.hw121
  have := h.hvw3; have := h.hC8_0; have := h.hC8_1; have := h.hC8_2
  have := h.hC3_0a; have := h.hC3_0b; have := h.hC3_1a; have := h.hC3_1b; have := h.hC3_2a; have := h.hC3_2b
  have := h.hC4_0; have := h.hC4_1; have := h.hC4_2
  have := g.ha0'; have := g.ha1'; have := g.ha2'
  have := g.h7_e0c; have := g.h7_e1c; have := g.h7_e2c
  have := g.hb16; have := g.hb25; have := g.hb43
  unfold K1_ge1 K6_ge1 at *; grind (splits := 25)

private lemma cube_k0_001 (c : CubeParams) (h : CubeHyps c) (g : K0Goals c)
    (h0 : c.b0 = 0) (h1 : c.b1 = 0) (h2 : 1 ≤ c.b2) : False := by
  have := h.hw00; have := h.hw01; have := h.hw02
  have := h.hw101; have := h.hw102; have := h.hw110; have := h.hw112; have := h.hw120; have := h.hw121
  have := h.hvw3; have := h.hC8_0; have := h.hC8_1; have := h.hC8_2
  have := h.hC3_0a; have := h.hC3_0b; have := h.hC3_1a; have := h.hC3_1b; have := h.hC3_2a; have := h.hC3_2b
  have := h.hC4_0; have := h.hC4_1; have := h.hC4_2
  have := g.ha0'; have := g.ha1'; have := g.ha2'
  have := g.h7_e0c; have := g.h7_e1c; have := g.h7_e2c
  have := g.hb16; have := g.hb25; have := g.hb43
  unfold K1_ge1 K6_ge1 at *; grind (splits := 25)

private lemma cube_k0_010 (c : CubeParams) (h : CubeHyps c) (g : K0Goals c)
    (h0 : c.b0 = 0) (h1 : 1 ≤ c.b1) (h2 : c.b2 = 0) : False := by
  have := h.hw00; have := h.hw01; have := h.hw02
  have := h.hw101; have := h.hw102; have := h.hw110; have := h.hw112; have := h.hw120; have := h.hw121
  have := h.hvw3; have := h.hC8_0; have := h.hC8_1; have := h.hC8_2
  have := h.hC3_0a; have := h.hC3_0b; have := h.hC3_1a; have := h.hC3_1b; have := h.hC3_2a; have := h.hC3_2b
  have := h.hC4_0; have := h.hC4_1; have := h.hC4_2
  have := g.ha0'; have := g.ha1'; have := g.ha2'
  have := g.h7_e0c; have := g.h7_e1c; have := g.h7_e2c
  have := g.hb16; have := g.hb25; have := g.hb43
  unfold K1_ge1 K6_ge1 at *; grind (splits := 25)

private lemma cube_k0_100 (c : CubeParams) (h : CubeHyps c) (g : K0Goals c)
    (h0 : 1 ≤ c.b0) (h1 : c.b1 = 0) (h2 : c.b2 = 0) : False := by
  have := h.hw00; have := h.hw01; have := h.hw02
  have := h.hw101; have := h.hw102; have := h.hw110; have := h.hw112; have := h.hw120; have := h.hw121
  have := h.hvw3; have := h.hC8_0; have := h.hC8_1; have := h.hC8_2
  have := h.hC3_0a; have := h.hC3_0b; have := h.hC3_1a; have := h.hC3_1b; have := h.hC3_2a; have := h.hC3_2b
  have := h.hC4_0; have := h.hC4_1; have := h.hC4_2
  have := g.ha0'; have := g.ha1'; have := g.ha2'
  have := g.h7_e0c; have := g.h7_e1c; have := g.h7_e2c
  have := g.hb16; have := g.hb25; have := g.hb43
  unfold K1_ge1 K6_ge1 at *; grind (splits := 25)

private lemma cube_k0_011 (c : CubeParams) (h : CubeHyps c) (g : K0Goals c)
    (h0 : c.b0 = 0) (h1 : 1 ≤ c.b1) (h2 : 1 ≤ c.b2) : False := by
  have := h.hw00; have := h.hw01; have := h.hw02
  have := h.hw101; have := h.hw102; have := h.hw110; have := h.hw112; have := h.hw120; have := h.hw121
  have := h.hvw3; have := h.hC8_0; have := h.hC8_1; have := h.hC8_2
  have := h.hC3_0a; have := h.hC3_0b; have := h.hC3_1a; have := h.hC3_1b; have := h.hC3_2a; have := h.hC3_2b
  have := h.hC4_0; have := h.hC4_1; have := h.hC4_2
  have := g.ha0'; have := g.ha1'; have := g.ha2'
  have := g.h7_e0c; have := g.h7_e1c; have := g.h7_e2c
  have := g.hb16; have := g.hb25; have := g.hb43
  unfold K1_ge1 K6_ge1 at *; grind (splits := 25)

private lemma cube_k0_101 (c : CubeParams) (h : CubeHyps c) (g : K0Goals c)
    (h0 : 1 ≤ c.b0) (h1 : c.b1 = 0) (h2 : 1 ≤ c.b2) : False := by
  have := h.hw00; have := h.hw01; have := h.hw02
  have := h.hw101; have := h.hw102; have := h.hw110; have := h.hw112; have := h.hw120; have := h.hw121
  have := h.hvw3; have := h.hC8_0; have := h.hC8_1; have := h.hC8_2
  have := h.hC3_0a; have := h.hC3_0b; have := h.hC3_1a; have := h.hC3_1b; have := h.hC3_2a; have := h.hC3_2b
  have := h.hC4_0; have := h.hC4_1; have := h.hC4_2
  have := g.ha0'; have := g.ha1'; have := g.ha2'
  have := g.h7_e0c; have := g.h7_e1c; have := g.h7_e2c
  have := g.hb16; have := g.hb25; have := g.hb43
  unfold K1_ge1 K6_ge1 at *; grind (splits := 25)

private lemma cube_k0_110 (c : CubeParams) (h : CubeHyps c) (g : K0Goals c)
    (h0 : 1 ≤ c.b0) (h1 : 1 ≤ c.b1) (h2 : c.b2 = 0) : False := by
  have := h.hw00; have := h.hw01; have := h.hw02
  have := h.hw101; have := h.hw102; have := h.hw110; have := h.hw112; have := h.hw120; have := h.hw121
  have := h.hvw3; have := h.hC8_0; have := h.hC8_1; have := h.hC8_2
  have := h.hC3_0a; have := h.hC3_0b; have := h.hC3_1a; have := h.hC3_1b; have := h.hC3_2a; have := h.hC3_2b
  have := h.hC4_0; have := h.hC4_1; have := h.hC4_2
  have := g.ha0'; have := g.ha1'; have := g.ha2'
  have := g.h7_e0c; have := g.h7_e1c; have := g.h7_e2c
  have := g.hb16; have := g.hb25; have := g.hb43
  unfold K1_ge1 K6_ge1 at *; grind (splits := 25)

private lemma cube_k0_111 (c : CubeParams) (h : CubeHyps c) (g : K0Goals c)
    (h0 : 1 ≤ c.b0) (h1 : 1 ≤ c.b1) (h2 : 1 ≤ c.b2) : False := by
  have := h.hw00; have := h.hw01; have := h.hw02
  have := h.hw101; have := h.hw102; have := h.hw110; have := h.hw112; have := h.hw120; have := h.hw121
  have := h.hvw3
  have := g.ha0'; have := g.ha1'; have := g.ha2'
  have := g.h7_e0c; have := g.h7_e1c; have := g.h7_e2c
  have := g.hb16; have := g.hb25; have := g.hb43
  unfold K1_ge1 K6_ge1 at *; grind (splits := 25)

private lemma cube_k0 (c : CubeParams) (h : CubeHyps c)
    (ha0' : c.a0 ≤ 0) (ha1' : c.a1 ≤ 0) (ha2' : c.a2 ≤ 0)
    (h7_e0c : c.a1 + c.a2 - c.w00 - (c.b0 + 1) + c.w120 + c.w110 ≤ 0)
    (h7_e1c : c.a0 + c.a2 - c.w01 - (c.b1 + 1) + c.w121 + c.w101 ≤ 0)
    (h7_e2c : c.a0 + c.a1 - c.w02 - (c.b2 + 1) + c.w112 + c.w102 ≤ 0)
    (hb16 : K1_ge1 c.a0 c.b1 c.b2 c.w121 c.w112 ∨ K6_ge1 c.a1 c.a2 c.b0 c.w00 c.w120 c.w110)
    (hb25 : K1_ge1 c.a1 c.b0 c.b2 c.w120 c.w102 ∨ K6_ge1 c.a0 c.a2 c.b1 c.w01 c.w121 c.w101)
    (hb43 : K1_ge1 c.a2 c.b0 c.b1 c.w110 c.w101 ∨ K6_ge1 c.a0 c.a1 c.b2 c.w02 c.w112 c.w102) :
    False := by
  have hb0 := h.hb0; have hb1 := h.hb1; have hb2 := h.hb2
  let g : K0Goals c := ⟨ha0', ha1', ha2', h7_e0c, h7_e1c, h7_e2c, hb16, hb25, hb43⟩
  by_cases h0 : c.b0 = 0
  · by_cases h1 : c.b1 = 0
    · by_cases h2 : c.b2 = 0
      · exact cube_k0_000 c h g h0 h1 h2
      · exact cube_k0_001 c h g h0 h1 (by omega)
    · by_cases h2 : c.b2 = 0
      · exact cube_k0_010 c h g h0 (by omega) h2
      · exact cube_k0_011 c h g h0 (by omega) (by omega)
  · by_cases h1 : c.b1 = 0
    · by_cases h2 : c.b2 = 0
      · exact cube_k0_100 c h g (by omega) h1 h2
      · exact cube_k0_101 c h g (by omega) h1 (by omega)
    · by_cases h2 : c.b2 = 0
      · exact cube_k0_110 c h g (by omega) (by omega) h2
      · exact cube_k0_111 c h g (by omega) (by omega) (by omega)

private lemma cube_k1_111 (c : CubeParams) (h : CubeHyps c) (g : K1Goals c)
    (h0 : c.a0 = 1) (h1 : c.a1 = 1) (h2 : c.a2 = 1) : False := by
  have := h.hw00; have := h.hw01; have := h.hw02; have := h.hQ0
  have := g.h7_4; have := g.h7_5; have := g.h7_6; grind

private lemma cube_k1_110 (c : CubeParams) (h : CubeHyps c) (g : K1Goals c)
    (h0 : c.a0 = 1) (h1 : c.a1 = 1) (h2 : c.a2 ≤ 0) : False := by
  have := h.ha2; have := h.hb0; have := h.hb1; have := h.hw02
  have := h.hw101; have := h.hw102; have := h.hw110; have := h.hw112
  have := h.hQ1_2; have := h.hC5_0; have := h.hC5_1
  have := h.hK1_t2; have := h.hK2_t2; have := h.hK4_t1; have := h.hK4_t2; have := h.hK3_t
  have := g.h7_6; have := g.hb43
  unfold K1_ge1 K6_ge1 K6_ge2 at *; grind (splits := 25)

private lemma cube_k1_101 (c : CubeParams) (h : CubeHyps c) (g : K1Goals c)
    (h0 : c.a0 = 1) (h1 : c.a1 ≤ 0) (h2 : c.a2 = 1) : False := by
  have := h.ha1; have := h.hb0; have := h.hb2; have := h.hw01
  have := h.hw101; have := h.hw102; have := h.hw120; have := h.hw121
  have := h.hQ1_1; have := h.hC5_0; have := h.hC5_2
  have := h.hK1_t1; have := h.hK2_t1; have := h.hK2_t2; have := h.hK4_t2; have := h.hK5_t
  have := g.h7_5; have := g.hb25
  unfold K1_ge1 K6_ge1 K6_ge2 at *; grind (splits := 25)

private lemma cube_k1_011 (c : CubeParams) (h : CubeHyps c) (g : K1Goals c)
    (h0 : c.a0 ≤ 0) (h1 : c.a1 = 1) (h2 : c.a2 = 1) : False := by
  have := h.ha0; have := h.hb1; have := h.hb2; have := h.hw00
  have := h.hw110; have := h.hw112; have := h.hw120; have := h.hw121
  have := h.hQ1_0; have := h.hC5_1; have := h.hC5_2
  have := h.hK1_t1; have := h.hK1_t2; have := h.hK2_t1; have := h.hK4_t1; have := h.hK6_t
  have := g.h7_4; have := g.hb16
  unfold K1_ge1 K6_ge1 K6_ge2 at *; grind (splits := 25)

private lemma cube_k1_100 (c : CubeParams) (h : CubeHyps c) (g : K1Goals c)
    (h0 : c.a0 = 1) (h1 : c.a1 ≤ 0) (h2 : c.a2 ≤ 0) : False := by
  have := h.ha1; have := h.ha2; have := h.hb0; have := h.hb1; have := h.hb2
  have := h.hw00; have := h.hw01; have := h.hw02
  have := h.hw101; have := h.hw102; have := h.hw110; have := h.hw112; have := h.hw120; have := h.hw121
  have := h.hvw3; have := h.hC3_1b; have := h.hC3_2b; have := h.hC5_0
  have := h.hK1_t1; have := h.hK1_t2; have := h.hK2_t1; have := h.hK2_t2; have := h.hK4_t1; have := h.hK4_t2
  have := h.hK6_t; have := h.hK5_t; have := h.hK3_t
  have := g.h7_4; have := g.h7_5; have := g.h7_6; have := g.h7_e2a
  have := g.hb16; have := g.hb25; have := g.hb43
  unfold K1_ge1 K6_ge1 K6_ge2 at *; grind (splits := 25)

private lemma cube_k1_010 (c : CubeParams) (h : CubeHyps c) (g : K1Goals c)
    (h0 : c.a0 ≤ 0) (h1 : c.a1 = 1) (h2 : c.a2 ≤ 0) : False := by
  have := h.ha0; have := h.ha2; have := h.hb0; have := h.hb1; have := h.hb2
  have := h.hw00; have := h.hw01; have := h.hw02
  have := h.hw101; have := h.hw102; have := h.hw110; have := h.hw112; have := h.hw120; have := h.hw121
  have := h.hvw3; have := h.hC3_0b; have := h.hC3_2a; have := h.hC5_1
  have := h.hK1_t1; have := h.hK1_t2; have := h.hK2_t1; have := h.hK2_t2; have := h.hK4_t1; have := h.hK4_t2
  have := h.hK6_t; have := h.hK5_t; have := h.hK3_t
  have := g.h7_4; have := g.h7_5; have := g.h7_6
  have := g.hb16; have := g.hb25; have := g.hb43
  unfold K1_ge1 K6_ge1 K6_ge2 at *; grind (splits := 25)

private lemma cube_k1_001 (c : CubeParams) (h : CubeHyps c) (g : K1Goals c)
    (h0 : c.a0 ≤ 0) (h1 : c.a1 ≤ 0) (h2 : c.a2 = 1) : False := by
  have := h.ha0; have := h.ha1; have := h.hb0; have := h.hb1; have := h.hb2
  have := h.hw00; have := h.hw01; have := h.hw02
  have := h.hw101; have := h.hw102; have := h.hw110; have := h.hw112; have := h.hw120; have := h.hw121
  have := h.hvw3; have := h.hC3_0a; have := h.hC3_1a; have := h.hC5_2
  have := h.hK1_t1; have := h.hK1_t2; have := h.hK2_t1; have := h.hK2_t2; have := h.hK4_t1; have := h.hK4_t2
  have := h.hK6_t; have := h.hK5_t; have := h.hK3_t
  have := g.h7_4; have := g.h7_5; have := g.h7_6
  have := g.hb16; have := g.hb25; have := g.hb43
  unfold K1_ge1 K6_ge1 K6_ge2 at *; grind (splits := 25)

private lemma cube_k1_000 (c : CubeParams) (h : CubeHyps c) (g : K1Goals c)
    (h0 : c.a0 ≤ 0) (h1 : c.a1 ≤ 0) (h2 : c.a2 ≤ 0) : False := by
  have := h.ha0; have := h.ha1; have := h.ha2; have := h.hb0; have := h.hb1; have := h.hb2
  have := h.hw00; have := h.hw01; have := h.hw02
  have := h.hw101; have := h.hw102; have := h.hw110; have := h.hw112; have := h.hw120; have := h.hw121
  have := h.hvw3; have := h.hC3_0b; have := h.hC3_1b; have := h.hC3_2b; have := h.hC4_1; have := h.hC4_2
  have := h.hK1_t1; have := h.hK1_t2; have := h.hK2_t1; have := h.hK2_t2; have := h.hK4_t1; have := h.hK4_t2
  have := h.hK6_t; have := h.hK5_t; have := h.hK3_t
  have := g.h7_4; have := g.h7_5; have := g.h7_6; have := g.h7_e0a; have := g.h7_e1a
  have := g.hb16; have := g.hb25; have := g.hb43
  unfold K1_ge1 K6_ge1 K6_ge2 at *; grind (splits := 25)

private lemma cube_k1 (c : CubeParams) (h : CubeHyps c) (g : K1Goals c) : False := by
  have ha0 := h.ha0; have ha1 := h.ha1; have ha2 := h.ha2
  by_cases h0 : c.a0 = 1
  · by_cases h1 : c.a1 = 1
    · by_cases h2 : c.a2 = 1
      · exact cube_k1_111 c h g h0 h1 h2
      · exact cube_k1_110 c h g h0 h1 (by omega)
    · by_cases h2 : c.a2 = 1
      · exact cube_k1_101 c h g h0 (by omega) h2
      · exact cube_k1_100 c h g h0 (by omega) (by omega)
  · by_cases h1 : c.a1 = 1
    · by_cases h2 : c.a2 = 1
      · exact cube_k1_011 c h g (by omega) h1 h2
      · exact cube_k1_010 c h g (by omega) h1 (by omega)
    · by_cases h2 : c.a2 = 1
      · exact cube_k1_001 c h g (by omega) (by omega) h2
      · exact cube_k1_000 c h g (by omega) (by omega) (by omega)

/-- Symbolic Cube Master Theorem: at least one of the three recurrence branches holds. -/
private lemma cube_master (c : CubeParams) (h : CubeHyps c) (G1 G2 G4 G6 G5 G3 G7 : ℤ)
    (hG1 : 0 ≤ G1 ∧ G1 ≤ 1) (hG2 : 0 ≤ G2 ∧ G2 ≤ 1) (hG4 : 0 ≤ G4 ∧ G4 ≤ 1)
    (hG6 : 0 ≤ G6 ∧ G6 ≤ 2) (hG5 : 0 ≤ G5 ∧ G5 ≤ 2) (hG3 : 0 ≤ G3 ∧ G3 ≤ 2)
    (hG7 : 0 ≤ G7 ∧ G7 ≤ 3)
    (h7_1 : c.a0 ≤ G7) (h7_2 : c.a1 ≤ G7) (h7_3 : c.a2 ≤ G7)
    (h7_4 : c.a1 + c.a2 - c.w00 ≤ G7) (h7_5 : c.a0 + c.a2 - c.w01 ≤ G7) (h7_6 : c.a0 + c.a1 - c.w02 ≤ G7)
    (h7_7 : c.a0 + c.a1 + c.a2 - c.w00 - c.w01 - c.w02 ≤ G7)
    (h7_e0a : c.a1 - (c.b0 + 1) + c.w120 ≤ G7)
    (h7_e1a : c.a0 - (c.b1 + 1) + c.w121 ≤ G7)
    (h7_e2a : c.a0 - (c.b2 + 1) + c.w112 ≤ G7)
    (h7_e0c : c.a1 + c.a2 - c.w00 - (c.b0 + 1) + c.w120 + c.w110 ≤ G7)
    (h7_e1c : c.a0 + c.a2 - c.w01 - (c.b1 + 1) + c.w121 + c.w101 ≤ G7)
    (h7_e2c : c.a0 + c.a1 - c.w02 - (c.b2 + 1) + c.w112 + c.w102 ≤ G7)
    (h1_1 : 1 ≤ G1 → K1_ge1 c.a0 c.b1 c.b2 c.w121 c.w112)
    (h2_1 : 1 ≤ G2 → K1_ge1 c.a1 c.b0 c.b2 c.w120 c.w102)
    (h4_1 : 1 ≤ G4 → K1_ge1 c.a2 c.b0 c.b1 c.w110 c.w101)
    (h6_1 : 1 ≤ G6 → K6_ge1 c.a1 c.a2 c.b0 c.w00 c.w120 c.w110)
    (h6_2 : 2 ≤ G6 → K6_ge2 c.a1 c.a2 c.b0 c.w00 c.w120 c.w110)
    (h5_1 : 1 ≤ G5 → K6_ge1 c.a0 c.a2 c.b1 c.w01 c.w121 c.w101)
    (h5_2 : 2 ≤ G5 → K6_ge2 c.a0 c.a2 c.b1 c.w01 c.w121 c.w101)
    (h3_1 : 1 ≤ G3 → K6_ge1 c.a0 c.a1 c.b2 c.w02 c.w112 c.w102)
    (h3_2 : 2 ≤ G3 → K6_ge2 c.a0 c.a1 c.b2 c.w02 c.w112 c.w102) :
    G1 + G6 ≤ G7 ∨ G2 + G5 ≤ G7 ∨ G4 + G3 ≤ G7 := by
  by_contra hneg
  push Not at hneg
  obtain ⟨h16, h25, h43⟩ := hneg
  have hcases : G7 = 0 ∨ G7 = 1 ∨ G7 = 2 ∨ G7 = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact cube_k0 c h h7_1 h7_2 h7_3 h7_e0c h7_e1c h7_e2c
      (if h1 : 1 ≤ G1 then Or.inl (h1_1 h1) else Or.inr (h6_1 (by omega)))
      (if h2 : 1 ≤ G2 then Or.inl (h2_1 h2) else Or.inr (h5_1 (by omega)))
      (if h4 : 1 ≤ G4 then Or.inl (h4_1 h4) else Or.inr (h3_1 (by omega)))
  · refine cube_k1 c h ⟨h7_4, h7_5, h7_6, h7_e0a, h7_e1a, h7_e2a, ?_, ?_, ?_⟩
    · by_cases h6 : 2 ≤ G6
      · exact Or.inl (h6_2 h6)
      · exact Or.inr ⟨h1_1 (by omega), h6_1 (by omega)⟩
    · by_cases h5 : 2 ≤ G5
      · exact Or.inl (h5_2 h5)
      · exact Or.inr ⟨h2_1 (by omega), h5_1 (by omega)⟩
    · by_cases h3 : 2 ≤ G3
      · exact Or.inl (h3_2 h3)
      · exact Or.inr ⟨h4_1 (by omega), h3_1 (by omega)⟩
  · exact cube_k2 c h h7_7 (h6_2 (by omega)) (h5_2 (by omega)) (h3_2 (by omega))
  · omega

end CubeTheorem

section RecurrenceUpperBound

/-- Exact two-step identity for pi2 valid for every integer x and positive t, u. -/
private lemma pi2_add_both_sub (t u : ℕ) (ht : 0 < t) (hu : 0 < u) (x : ℤ) :
    pi2 t u (x + (t : ℤ) + (u : ℤ)) =
      pi2 t u x + (if 1 ≤ x ∧ (u : ℤ) ∣ x then 1 else 0) +
        (if 1 ≤ x ∧ (t : ℤ) ∣ x then 1 else 0) + (if x = 0 then 1 else 0) := by
  have h1 := pi2_add_left t u ht hu x
  have h2 := pi2_add_right t u ht hu (x + (t : ℤ))
  have hiff : (t : ℤ) ∣ (x + (t : ℤ)) ↔ (t : ℤ) ∣ x := dvd_add_left (dvd_refl (t : ℤ))
  by_cases hx0 : x = 0
  · subst hx0
    rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
    rw [if_neg (by omega)] at h1
    rw [if_pos ⟨by omega, by simp⟩] at h2
    linarith
  · rw [if_neg hx0]
    by_cases hx1 : 1 ≤ x
    · have hxt : 1 ≤ x + (t : ℤ) := by omega
      have hcond : (1 ≤ x + (t : ℤ) ∧ (t : ℤ) ∣ (x + (t : ℤ))) ↔ (1 ≤ x ∧ (t : ℤ) ∣ x) := by
        constructor
        · intro ⟨_, hd⟩; exact ⟨hx1, hiff.1 hd⟩
        · intro ⟨_, hd⟩; exact ⟨hxt, hiff.2 hd⟩
      rw [if_congr hcond rfl rfl] at h2
      linarith
    · have hnd : ¬ (1 ≤ x + (t : ℤ) ∧ (t : ℤ) ∣ (x + (t : ℤ))) := by
        intro ⟨hge, hd⟩
        have hle := Int.le_of_dvd (by omega) hd
        omega
      rw [if_neg (by omega), if_neg (by omega)]
      rw [if_neg (by omega)] at h1
      rw [if_neg hnd] at h2
      linarith

/-- Divisibility by lcm(t, u) = t * u / gcd(t, u) over Z. -/
private lemma aux_dvd_lcm (t u : ℕ) (ht : 0 < t) {x : ℤ} (htx : (t : ℤ) ∣ x) (hux : (u : ℤ) ∣ x) :
    ((t * u / Nat.gcd t u : ℕ) : ℤ) ∣ x := by
  have hlu : t * u / Nat.gcd t u = Nat.lcm t u := by
    rw [← Nat.gcd_mul_lcm t u, Nat.mul_div_cancel_left _ (Nat.gcd_pos_of_pos_left u ht)]
  rw [hlu]
  exact Int.ofNat_dvd_left.2 (Nat.lcm_dvd (Int.ofNat_dvd_left.1 htx) (Int.ofNat_dvd_left.1 hux))

/-- Sharp lower bound K * pi2(t, u, x) + u <= x whenever 1 <= x and u | x. -/
private lemma pi2_mul_lcm_add_right_le (t u : ℕ) (ht : 0 < t) (hu : 0 < u) {x : ℤ}
    (hx : 1 ≤ x) (hux : (u : ℤ) ∣ x) :
    ((t * u / Nat.gcd t u : ℕ) : ℤ) * pi2 t u x + (u : ℤ) ≤ x := by
  set K := t * u / Nat.gcd t u
  rw [pi2_eq_of_dvd t u ht hu hx (Or.inr hux)]
  set rem : ℤ := x - (K : ℤ) * (((x - 1).toNat / K : ℕ) : ℤ)
  have hrem_pos : 1 ≤ rem := by
    dsimp only [rem]
    have hnat : K * ((x - 1).toNat / K) ≤ (x - 1).toNat := Nat.mul_div_le (x - 1).toNat K
    have hz : (K : ℤ) * (((x - 1).toNat / K : ℕ) : ℤ) ≤ ((x - 1).toNat : ℤ) := by exact_mod_cast hnat
    omega
  have huK : (u : ℤ) ∣ (K : ℤ) := by
    have : K = u * (t / Nat.gcd t u) := mul_div_gcd_eq_mul_div_left t u ht
    rw [this]; exact Int.ofNat_dvd.2 (dvd_mul_right u _)
  have hurem : (u : ℤ) ∣ rem := dvd_sub hux (dvd_mul_of_dvd_left huK _)
  have hule : (u : ℤ) ≤ rem := Int.le_of_dvd (by omega) hurem
  linarith

/-- If m' >= 1 satisfies m' = A' * K1 = B' * K2 = C' * K3, then p*A' + q*B' + r*C' + m' is a positive multiple of Q. -/
private lemma aux_mul_Q_of_equal_K {p q r : ℕ} (tf : TripleFacts p q r) (A' B' C' m' : ℤ)
    (hm' : 1 ≤ m')
    (h1 : m' = A' * (K1Of q r : ℤ))
    (h2 : m' = B' * (K2Of p r : ℤ))
    (h3 : m' = C' * (K3Of p q : ℤ)) :
    ∃ m0 : ℕ, 1 ≤ m0 ∧ (p : ℤ) * A' + (q : ℤ) * B' + (r : ℤ) * C' + m' = ((m0 * QOf p q r : ℕ) : ℤ) := by
  have hK1_pos : (0 : ℤ) < (K1Of q r : ℤ) := by exact_mod_cast tf.hK1_pos
  have hA'_pos : 0 < A' := pos_of_mul_pos_left (by omega : 0 < A' * (K1Of q r : ℤ)) (le_of_lt hK1_pos)
  set G : ℕ := g1Of q r * g2Of p r * g3Of p q
  have hG_pos : (0 : ℤ) < (G : ℤ) := by
    dsimp only [G]
    have := Nat.mul_pos (Nat.mul_pos tf.hg1_pos tf.hg2_pos) tf.hg3_pos
    exact_mod_cast this
  have hK1z : (K1Of q r : ℤ) = (G : ℤ) * (b0Of p q r : ℤ) * (c0Of p q r : ℤ) := by
    dsimp only [G]; exact_mod_cast tf.hK1_eq
  have hK2z : (K2Of p r : ℤ) = (G : ℤ) * (a0Of p q r : ℤ) * (c0Of p q r : ℤ) := by
    dsimp only [G]; exact_mod_cast tf.hK2_eq
  have hK3z : (K3Of p q : ℤ) = (G : ℤ) * (a0Of p q r : ℤ) * (b0Of p q r : ℤ) := by
    dsimp only [G]; exact_mod_cast tf.hK3_eq
  have ha0_pos : (0 : ℤ) < (a0Of p q r : ℤ) := by exact_mod_cast tf.ha0_pos
  have hb0_pos : (0 : ℤ) < (b0Of p q r : ℤ) := by exact_mod_cast tf.hb0_pos
  have hc0_pos : (0 : ℤ) < (c0Of p q r : ℤ) := by exact_mod_cast tf.hc0_pos
  have hAB : A' * (b0Of p q r : ℤ) = B' * (a0Of p q r : ℤ) := by
    have heq : ((G : ℤ) * (c0Of p q r : ℤ)) * (A' * (b0Of p q r : ℤ)) =
        ((G : ℤ) * (c0Of p q r : ℤ)) * (B' * (a0Of p q r : ℤ)) := by
      have : A' * (K1Of q r : ℤ) = B' * (K2Of p r : ℤ) := by linarith
      rw [hK1z, hK2z] at this; linarith
    exact mul_left_cancel₀ (ne_of_gt (mul_pos hG_pos hc0_pos)) heq
  have hAC : A' * (c0Of p q r : ℤ) = C' * (a0Of p q r : ℤ) := by
    have heq : ((G : ℤ) * (b0Of p q r : ℤ)) * (A' * (c0Of p q r : ℤ)) =
        ((G : ℤ) * (b0Of p q r : ℤ)) * (C' * (a0Of p q r : ℤ)) := by
      have : A' * (K1Of q r : ℤ) = C' * (K3Of p q : ℤ) := by linarith
      rw [hK1z, hK3z] at this; linarith
    exact mul_left_cancel₀ (ne_of_gt (mul_pos hG_pos hb0_pos)) heq
  have hdvd : (a0Of p q r : ℤ) ∣ A' := by
    have hcop : IsCoprime (a0Of p q r : ℤ) (b0Of p q r : ℤ) := tf.hcop_ab.isCoprime
    exact hcop.dvd_of_dvd_mul_right ⟨B', by linarith⟩
  obtain ⟨m0z, hm0z⟩ := hdvd
  have hm0_pos : 0 < m0z := pos_of_mul_pos_right (by rw [← hm0z]; exact hA'_pos) (le_of_lt ha0_pos)
  refine ⟨m0z.toNat, by omega, ?_⟩
  have hm0_cast : (m0z.toNat : ℤ) = m0z := Int.toNat_of_nonneg (by omega)
  have hAeq : A' = (m0z.toNat : ℤ) * (a0Of p q r : ℤ) := by rw [hm0_cast, hm0z]; ring
  have hBeq : B' = (m0z.toNat : ℤ) * (b0Of p q r : ℤ) :=
    mul_right_cancel₀ (ne_of_gt ha0_pos) (by rw [← hAB, hAeq]; ring)
  have hCeq : C' = (m0z.toNat : ℤ) * (c0Of p q r : ℤ) :=
    mul_right_cancel₀ (ne_of_gt ha0_pos) (by rw [← hAC, hAeq]; ring)
  have hmeq : m' = (m0z.toNat : ℤ) * (M0Of p q r : ℤ) := by
    rw [h1, hAeq, tf.hM0_1]; push_cast; ring
  rw [hAeq, hBeq, hCeq, hmeq]
  unfold QOf; push_cast; ring

/-- Generic arithmetic lemma for C5_0, C5_1, C5_2. -/
private lemma aux_C5 (s t u : ℕ) (hs : 0 < s) (ht : 0 < t) (hu : 0 < u) (m A : ℤ)
    (hm : 1 ≤ m - (s : ℤ)) (hd : (t : ℤ) ∣ (m - (s : ℤ)) ∨ (u : ℤ) ∣ (m - (s : ℤ)))
    (hb : (if (Nat.gcd t u : ℤ) ∣ (m - (s : ℤ)) then A + 1 else 0) - pi2 t u (m - (s : ℤ)) = 0) :
    (if (Nat.gcd t u : ℤ) ∣ m then A + 1 else 0) - pi2 t u m ≤ 0 := by
  by_cases hgm : (Nat.gcd t u : ℤ) ∣ m
  · rw [if_pos hgm]
    have hgs : (Nat.gcd t u : ℤ) ∣ (m - (s : ℤ)) := by
      rcases hd with hdt | hdu
      · exact dvd_trans (Int.ofNat_dvd.2 (Nat.gcd_dvd_left t u)) hdt
      · exact dvd_trans (Int.ofNat_dvd.2 (Nat.gcd_dvd_right t u)) hdu
    rw [if_pos hgs] at hb
    set K := t * u / Nat.gcd t u
    have hK_pos : 0 < K := by
      have : K = t * (u / Nat.gcd t u) := mul_div_gcd_eq_mul_div t u ht
      rw [this]
      exact Nat.mul_pos ht (Nat.div_pos (Nat.le_of_dvd hu (Nat.gcd_dvd_right t u)) (Nat.gcd_pos_of_pos_left u ht))
    have hpi_eq := pi2_eq_of_dvd t u ht hu hm hd
    have h1 : (K : ℤ) * pi2 t u (m - (s : ℤ)) ≤ m - (s : ℤ) - 1 := by
      rw [hpi_eq]
      have hnat : K * ((m - (s : ℤ) - 1).toNat / K) ≤ (m - (s : ℤ) - 1).toNat :=
        Nat.mul_div_le _ K
      have hz : (K : ℤ) * (((m - (s : ℤ) - 1).toNat / K : ℕ) : ℤ) ≤ ((m - (s : ℤ) - 1).toNat : ℤ) := by
        exact_mod_cast hnat
      change (K : ℤ) * (((m - (s : ℤ) - 1).toNat / K : ℕ) : ℤ) ≤ m - (s : ℤ) - 1
      omega
    have hlb := pi2_lower_bound t u ht hu (by omega) hgm
    have hlt : (K : ℤ) * (A + 1) < (K : ℤ) * (pi2 t u m + 1) := by
      have hA1 : A + 1 = pi2 t u (m - (s : ℤ)) := by omega
      rw [hA1]; linarith
    have hlt' : A + 1 < pi2 t u m + 1 :=
      lt_of_mul_lt_mul_left hlt (Int.natCast_nonneg K)
    omega
  · rw [if_neg hgm]; linarith [pi2_nonneg t u m]

/-- Generic arithmetic lemma for all six C3 constraints. -/
private lemma aux_C3 (s t u : ℕ) (hs : 0 < s) (ht : 0 < t) (hu : 0 < u) (m A : ℤ)
    (hmu : 1 ≤ m - (u : ℤ)) (htu : (t : ℤ) ∣ (m - (u : ℤ)))
    (hms : 1 ≤ m - (s : ℤ)) (hus : (u : ℤ) ∣ (m - (s : ℤ))) :
    ((if (Nat.gcd t u : ℤ) ∣ m then A + 1 else 0) - pi2 t u m) ≤
      ((if (Nat.gcd t u : ℤ) ∣ (m - (s : ℤ)) then A + 1 else 0) - pi2 t u (m - (s : ℤ))) - 1 := by
  have hgu : (Nat.gcd t u : ℤ) ∣ (m - (u : ℤ)) :=
    dvd_trans (Int.ofNat_dvd.2 (Nat.gcd_dvd_left t u)) htu
  have hgm : (Nat.gcd t u : ℤ) ∣ m := by
    have := dvd_add hgu (Int.ofNat_dvd.2 (Nat.gcd_dvd_right t u))
    rwa [sub_add_cancel] at this
  have hgs : (Nat.gcd t u : ℤ) ∣ (m - (s : ℤ)) :=
    dvd_trans (Int.ofNat_dvd.2 (Nat.gcd_dvd_right t u)) hus
  rw [if_pos hgm, if_pos hgs]
  have hstep := pi2_add_right t u ht hu (m - (u : ℤ))
  rw [sub_add_cancel, if_pos ⟨hmu, htu⟩] at hstep
  have hsharp := pi2_mul_lcm_add_right_le t u ht hu hms hus
  have hlb := pi2_lower_bound t u ht hu hmu hgu
  set K := t * u / Nat.gcd t u
  have hlt : (K : ℤ) * pi2 t u (m - (s : ℤ)) < (K : ℤ) * (pi2 t u (m - (u : ℤ)) + 1) := by
    linarith
  have hlt' : pi2 t u (m - (s : ℤ)) < pi2 t u (m - (u : ℤ)) + 1 :=
    lt_of_mul_lt_mul_left hlt (Int.natCast_nonneg K)
  omega

/-- Generic arithmetic lemma for C4_0, C4_1, C4_2. -/
private lemma aux_C4 (s t u : ℕ) (hs : 0 < s) (ht : 0 < t) (hu : 0 < u)
    (a0 b0 Q M0 n : ℕ) (hQ : 0 < Q)
    (hM1 : M0 = a0 * (t * u / Nat.gcd t u)) (hM2 : M0 = b0 * (s * u / Nat.gcd s u))
    (A B m : ℤ) (hB_nn : 0 ≤ B)
    (hA_hi : (Q : ℤ) * A ≤ (a0 : ℤ) * (n : ℤ))
    (hB_lo : (b0 : ℤ) * (n : ℤ) < (Q : ℤ) * (B + 1))
    (hb1 : (if (Nat.gcd s u : ℤ) ∣ (m - (t : ℤ)) then B + 1 else 0) - pi2 s u (m - (t : ℤ)) = 0)
    (hmt : 1 ≤ m - (t : ℤ)) (hut : (u : ℤ) ∣ (m - (t : ℤ)))
    (htu : (t : ℤ) ∣ (m - (u : ℤ))) :
    (if (Nat.gcd t u : ℤ) ∣ m then A + 1 else 0) - pi2 t u m ≤ -1 := by
  have hgsu : (Nat.gcd s u : ℤ) ∣ (m - (t : ℤ)) :=
    dvd_trans (Int.ofNat_dvd.2 (Nat.gcd_dvd_right s u)) hut
  rw [if_pos hgsu] at hb1
  have hpi_pos : 1 ≤ pi2 s u (m - (t : ℤ)) := by omega
  have hm'_pos : 1 ≤ m - (t : ℤ) - (u : ℤ) := by
    by_contra hle
    have hlt : m - (t : ℤ) < (s : ℤ) + (u : ℤ) := by omega
    have h0 := pi2_eq_zero_of_lt s u hs hu hlt
    omega
  set m' := m - (t : ℤ) - (u : ℤ)
  have htm' : (t : ℤ) ∣ m' := by
    have : m' = (m - (u : ℤ)) - (t : ℤ) := by dsimp only [m']; ring
    rw [this]; exact dvd_sub htu (dvd_refl _)
  have hum' : (u : ℤ) ∣ m' := dvd_sub hut (dvd_refl _)
  set K_tu := t * u / Nat.gcd t u
  have hKtu_pos : 0 < K_tu := by
    have : K_tu = t * (u / Nat.gcd t u) := mul_div_gcd_eq_mul_div t u ht
    rw [this]; exact Nat.mul_pos ht (Nat.div_pos (Nat.le_of_dvd hu (Nat.gcd_dvd_right t u)) (Nat.gcd_pos_of_pos_left u ht))
  have hKm' : (K_tu : ℤ) ∣ m' := aux_dvd_lcm t u ht htm' hum'
  obtain ⟨kz, hkz⟩ := hKm'
  have hk_pos : 0 < kz := pos_of_mul_pos_right (by omega : 0 < (K_tu : ℤ) * kz) (Int.natCast_nonneg K_tu)
  have hk_cast : (kz.toNat : ℤ) = kz := Int.toNat_of_nonneg (by omega)
  have hm'_eq : m' = (kz.toNat : ℤ) * (K_tu : ℤ) := by rw [hk_cast, hkz]; ring
  have hpi_m' : pi2 t u m' = (kz.toNat : ℤ) - 1 := by
    rw [hm'_eq]; exact pi2_eq_of_dvd_lcm t u ht hu (by omega)
  have hpi_m : pi2 t u m = (kz.toNat : ℤ) + 1 := by
    have hboth := pi2_add_both_sub t u ht hu m'
    rw [show m' + (t : ℤ) + (u : ℤ) = m by dsimp only [m']; ring] at hboth
    rw [if_pos ⟨hm'_pos, hum'⟩, if_pos ⟨hm'_pos, htm'⟩, if_neg (by omega), hpi_m'] at hboth
    linarith
  have hgm : (Nat.gcd t u : ℤ) ∣ m := by
    have h1 : (Nat.gcd t u : ℤ) ∣ (m - (u : ℤ)) := dvd_trans (Int.ofNat_dvd.2 (Nat.gcd_dvd_left t u)) htu
    have := dvd_add h1 (Int.ofNat_dvd.2 (Nat.gcd_dvd_right t u))
    rwa [sub_add_cancel] at this
  rw [if_pos hgm, hpi_m]
  have hsharp := pi2_mul_lcm_add_right_le s u hs hu hmt hut
  set K_su := s * u / Nat.gcd s u
  have hKsu_pos : (0 : ℤ) < (K_su : ℤ) := by
    have : K_su = s * (u / Nat.gcd s u) := mul_div_gcd_eq_mul_div s u hs
    have hnat : 0 < K_su := by
      rw [this]; exact Nat.mul_pos hs (Nat.div_pos (Nat.le_of_dvd hu (Nat.gcd_dvd_right s u)) (Nat.gcd_pos_of_pos_left u hs))
    exact_mod_cast hnat
  have hB1_eq : pi2 s u (m - (t : ℤ)) = B + 1 := by omega
  have hKB_le : (K_su : ℤ) * (B + 1) ≤ m' := by rw [← hB1_eq]; dsimp only [m']; linarith
  have hQ_pos : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ
  have hM1z : (M0 : ℤ) = (a0 : ℤ) * (K_tu : ℤ) := by exact_mod_cast hM1
  have hM2z : (M0 : ℤ) = (b0 : ℤ) * (K_su : ℤ) := by exact_mod_cast hM2
  have hM_lt : (M0 : ℤ) * (n : ℤ) < (Q : ℤ) * m' := by
    have h1 : (K_su : ℤ) * ((b0 : ℤ) * (n : ℤ)) < (K_su : ℤ) * ((Q : ℤ) * (B + 1)) :=
      mul_lt_mul_of_pos_left hB_lo hKsu_pos
    have h2 : (Q : ℤ) * ((K_su : ℤ) * (B + 1)) ≤ (Q : ℤ) * m' :=
      mul_le_mul_of_nonneg_left hKB_le (le_of_lt hQ_pos)
    have h3 : (M0 : ℤ) * (n : ℤ) = (K_su : ℤ) * ((b0 : ℤ) * (n : ℤ)) := by rw [hM2z]; ring
    have h4 : (K_su : ℤ) * ((Q : ℤ) * (B + 1)) = (Q : ℤ) * ((K_su : ℤ) * (B + 1)) := by ring
    linarith
  by_contra hge
  have hk_le : (kz.toNat : ℤ) ≤ A := by omega
  have hQ_le : (Q : ℤ) * m' ≤ (M0 : ℤ) * (n : ℤ) := by
    have h1 : (Q : ℤ) * (kz.toNat : ℤ) ≤ (Q : ℤ) * A := mul_le_mul_of_nonneg_left hk_le (le_of_lt hQ_pos)
    have h2 : (K_tu : ℤ) * ((Q : ℤ) * (kz.toNat : ℤ)) ≤ (K_tu : ℤ) * ((a0 : ℤ) * (n : ℤ)) :=
      mul_le_mul_of_nonneg_left (le_trans h1 hA_hi) (Int.natCast_nonneg K_tu)
    have h3 : (Q : ℤ) * m' = (K_tu : ℤ) * ((Q : ℤ) * (kz.toNat : ℤ)) := by rw [hm'_eq]; ring
    have h4 : (M0 : ℤ) * (n : ℤ) = (K_tu : ℤ) * ((a0 : ℤ) * (n : ℤ)) := by rw [hM1z]; ring
    linarith
  linarith

/-- Helper: if p, q, r all divide m' >= 1, then m' = (pi2 + 1) * K for all three pairs. -/
private lemma aux_pi2_mul_K_of_dvd_all {p q r : ℕ} (tf : TripleFacts p q r) {m' : ℤ}
    (hm' : 1 ≤ m') (hp : (p : ℤ) ∣ m') (hq : (q : ℤ) ∣ m') (hr : (r : ℤ) ∣ m') :
    m' = (pi2 q r m' + 1) * (K1Of q r : ℤ) ∧
    m' = (pi2 p r m' + 1) * (K2Of p r : ℤ) ∧
    m' = (pi2 p q m' + 1) * (K3Of p q : ℤ) := by
  have haux : ∀ (t u : ℕ), 0 < t → 0 < u → (t : ℤ) ∣ m' → (u : ℤ) ∣ m' →
      m' = (pi2 t u m' + 1) * ((t * u / Nat.gcd t u : ℕ) : ℤ) := by
    intro t u ht hu htd hud
    set K := t * u / Nat.gcd t u
    have hK_pos : 0 < K := by
      have : K = t * (u / Nat.gcd t u) := mul_div_gcd_eq_mul_div t u ht
      rw [this]; exact Nat.mul_pos ht (Nat.div_pos (Nat.le_of_dvd hu (Nat.gcd_dvd_right t u)) (Nat.gcd_pos_of_pos_left u ht))
    obtain ⟨kz, hkz⟩ := aux_dvd_lcm t u ht htd hud
    change m' = (K : ℤ) * kz at hkz
    have hk_pos : 0 < kz := pos_of_mul_pos_right (by omega : 0 < (K : ℤ) * kz) (Int.natCast_nonneg K)
    have hk_cast : (kz.toNat : ℤ) = kz := Int.toNat_of_nonneg (by omega)
    have hm'_eq : m' = (kz.toNat : ℤ) * (K : ℤ) := by rw [hk_cast, hkz]; ring
    have hpi : pi2 t u m' = (kz.toNat : ℤ) - 1 := by
      rw [hm'_eq]; exact pi2_eq_of_dvd_lcm t u ht hu (by omega)
    rw [hpi]; linarith
  exact ⟨haux q r tf.hq tf.hr hq hr, haux p r tf.hp tf.hr hp hr, haux p q tf.hp tf.hq hp hq⟩

/-- Generic cube difference lemma for single-shift sites (n + p, n + q, n + r). -/
private lemma site1_generic (p q r : ℕ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (n A B C G1 : ℤ) (hG1_le : G1 ≤ 1)
    (hbound : ∀ t0 t1 t2 : ℤ,
      F_obj p q r (n + (p : ℤ)) (A + 1) B C -
        F_obj p q r (n + (p : ℤ)) (A + t0) (B + t1) (C + t2) ≤ G1) :
    let m := n - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C
    let a0 := (if (Nat.gcd q r : ℤ) ∣ m then A + 1 else 0) - pi2 q r m
    let b1 := (if (Nat.gcd p r : ℤ) ∣ (m - (q : ℤ)) then B + 1 else 0) - pi2 p r (m - (q : ℤ))
    let b2 := (if (Nat.gcd p q : ℤ) ∣ (m - (r : ℤ)) then C + 1 else 0) - pi2 p q (m - (r : ℤ))
    let w121 : ℤ := if 1 ≤ m - (q : ℤ) ∧ (r : ℤ) ∣ (m - (q : ℤ)) then 1 else 0
    let w112 : ℤ := if 1 ≤ m - (r : ℤ) ∧ (q : ℤ) ∣ (m - (r : ℤ)) then 1 else 0
    (a0 - b1 + w121 ≤ 1) ∧
    (a0 - b2 + w112 ≤ 1) ∧
    (0 ≤ b1 → 0 ≤ b2 →
      (∃ t0 t1 t2 : ℤ, (t0 = 0 ∨ t0 = 1) ∧ (t1 = 0 ∨ t1 = 1) ∧ (t2 = 0 ∨ t2 = 1) ∧
        G1 = F_obj p q r (n + (p : ℤ)) (A + 1) B C -
          F_obj p q r (n + (p : ℤ)) (A + t0) (B + t1) (C + t2)) →
      1 ≤ G1 → K1_ge1 a0 b1 b2 w121 w112) := by
  set m := n - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C
  set a0 := (if (Nat.gcd q r : ℤ) ∣ m then A + 1 else 0) - pi2 q r m
  set b1 := (if (Nat.gcd p r : ℤ) ∣ (m - (q : ℤ)) then B + 1 else 0) - pi2 p r (m - (q : ℤ))
  set b2 := (if (Nat.gcd p q : ℤ) ∣ (m - (r : ℤ)) then C + 1 else 0) - pi2 p q (m - (r : ℤ))
  set w121 : ℤ := if 1 ≤ m - (q : ℤ) ∧ (r : ℤ) ∣ (m - (q : ℤ)) then 1 else 0
  set w112 : ℤ := if 1 ≤ m - (r : ℤ) ∧ (q : ℤ) ∣ (m - (r : ℤ)) then 1 else 0
  have hd000 : F_obj p q r (n + (p : ℤ)) (A + 1) B C - F_obj p q r (n + (p : ℤ)) A B C = a0 := by
    have h := F_step_A p q r hp hq hr (n + (p : ℤ)) A B C
    have hrw : n + (p : ℤ) - (p : ℤ) * (A + 1) - (q : ℤ) * B - (r : ℤ) * C = m := by dsimp only [m]; ring
    rw [hrw] at h; exact h
  have hs110 : F_obj p q r (n + (p : ℤ)) (A + 1) (B + 1) C - F_obj p q r (n + (p : ℤ)) (A + 1) B C = b1 := by
    have h := F_step_B p q r hp hq hr (n + (p : ℤ)) (A + 1) B C
    have hrw : n + (p : ℤ) - (p : ℤ) * (A + 1) - (q : ℤ) * (B + 1) - (r : ℤ) * C = m - (q : ℤ) := by
      dsimp only [m]; ring
    rw [hrw] at h; exact h
  have hs101 : F_obj p q r (n + (p : ℤ)) (A + 1) B (C + 1) - F_obj p q r (n + (p : ℤ)) (A + 1) B C = b2 := by
    have h := F_step_C p q r hp hq hr (n + (p : ℤ)) (A + 1) B C
    have hrw : n + (p : ℤ) - (p : ℤ) * (A + 1) - (q : ℤ) * B - (r : ℤ) * (C + 1) = m - (r : ℤ) := by
      dsimp only [m]; ring
    rw [hrw] at h; exact h
  have hs111 : b2 ≤ F_obj p q r (n + (p : ℤ)) (A + 1) (B + 1) (C + 1) -
      F_obj p q r (n + (p : ℤ)) (A + 1) (B + 1) C := by
    have h := F_step_C p q r hp hq hr (n + (p : ℤ)) (A + 1) (B + 1) C
    have hrw : n + (p : ℤ) - (p : ℤ) * (A + 1) - (q : ℤ) * (B + 1) - (r : ℤ) * (C + 1) =
        m - (r : ℤ) - (q : ℤ) := by dsimp only [m]; ring
    rw [hrw] at h
    have hiff : (Nat.gcd p q : ℤ) ∣ (m - (r : ℤ) - (q : ℤ)) ↔ (Nat.gcd p q : ℤ) ∣ (m - (r : ℤ)) :=
      dvd_sub_left (Int.ofNat_dvd.2 (Nat.gcd_dvd_right p q))
    have hpi := pi2_add_right p q hp hq (m - (r : ℤ) - (q : ℤ))
    rw [sub_add_cancel] at hpi
    rw [if_congr hiff rfl rfl] at h
    dsimp only [b2]; split_ifs at hpi <;> linarith
  have hs010 : F_obj p q r (n + (p : ℤ)) A (B + 1) C - F_obj p q r (n + (p : ℤ)) A B C = b1 - w121 := by
    have h := F_step_B p q r hp hq hr (n + (p : ℤ)) A B C
    have hrw : n + (p : ℤ) - (p : ℤ) * A - (q : ℤ) * (B + 1) - (r : ℤ) * C = m - (q : ℤ) + (p : ℤ) := by
      dsimp only [m]; ring
    rw [hrw] at h
    have hiff : (Nat.gcd p r : ℤ) ∣ (m - (q : ℤ) + (p : ℤ)) ↔ (Nat.gcd p r : ℤ) ∣ (m - (q : ℤ)) :=
      dvd_add_left (Int.ofNat_dvd.2 (Nat.gcd_dvd_left p r))
    have hpi := pi2_add_left p r hp hr (m - (q : ℤ))
    rw [if_congr hiff rfl rfl] at h
    dsimp only [b1, w121]; linarith
  have hs001 : F_obj p q r (n + (p : ℤ)) A B (C + 1) - F_obj p q r (n + (p : ℤ)) A B C = b2 - w112 := by
    have h := F_step_C p q r hp hq hr (n + (p : ℤ)) A B C
    have hrw : n + (p : ℤ) - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * (C + 1) = m - (r : ℤ) + (p : ℤ) := by
      dsimp only [m]; ring
    rw [hrw] at h
    have hiff : (Nat.gcd p q : ℤ) ∣ (m - (r : ℤ) + (p : ℤ)) ↔ (Nat.gcd p q : ℤ) ∣ (m - (r : ℤ)) :=
      dvd_add_left (Int.ofNat_dvd.2 (Nat.gcd_dvd_left p q))
    have hpi := pi2_add_left p q hp hq (m - (r : ℤ))
    rw [if_congr hiff rfl rfl] at h
    dsimp only [b2, w112]; linarith
  have hs011 : b2 - w112 ≤ F_obj p q r (n + (p : ℤ)) A (B + 1) (C + 1) -
      F_obj p q r (n + (p : ℤ)) A (B + 1) C := by
    have h := F_step_C p q r hp hq hr (n + (p : ℤ)) A (B + 1) C
    have hrw : n + (p : ℤ) - (p : ℤ) * A - (q : ℤ) * (B + 1) - (r : ℤ) * (C + 1) =
        m - (q : ℤ) - (r : ℤ) + (p : ℤ) := by dsimp only [m]; ring
    rw [hrw] at h
    have hiff : (Nat.gcd p q : ℤ) ∣ (m - (q : ℤ) - (r : ℤ) + (p : ℤ)) ↔ (Nat.gcd p q : ℤ) ∣ (m - (r : ℤ)) := by
      have hrew : m - (q : ℤ) - (r : ℤ) + (p : ℤ) = (m - (r : ℤ)) + ((p : ℤ) - (q : ℤ)) := by ring
      rw [hrew]
      exact dvd_add_left (dvd_sub (Int.ofNat_dvd.2 (Nat.gcd_dvd_left p q)) (Int.ofNat_dvd.2 (Nat.gcd_dvd_right p q)))
    rw [if_congr hiff rfl rfl] at h
    have hpi1 := pi2_add_left p q hp hq (m - (q : ℤ) - (r : ℤ))
    have hpi2 := pi2_add_right p q hp hq (m - (q : ℤ) - (r : ℤ))
    rw [show m - (q : ℤ) - (r : ℤ) + (q : ℤ) = m - (r : ℤ) by ring] at hpi2
    have hle_ind : (if 1 ≤ m - (q : ℤ) - (r : ℤ) ∧ (q : ℤ) ∣ (m - (q : ℤ) - (r : ℤ)) then (1 : ℤ) else 0) ≤ w112 := by
      dsimp only [w112]
      by_cases hc : 1 ≤ m - (q : ℤ) - (r : ℤ) ∧ (q : ℤ) ∣ (m - (q : ℤ) - (r : ℤ))
      · have hc2 : 1 ≤ m - (r : ℤ) ∧ (q : ℤ) ∣ (m - (r : ℤ)) := by
          refine ⟨by omega, ?_⟩
          have := dvd_add hc.2 (dvd_refl (q : ℤ))
          rwa [show m - (q : ℤ) - (r : ℤ) + (q : ℤ) = m - (r : ℤ) by ring] at this
        rw [if_pos hc, if_pos hc2]
      · rw [if_neg hc]; split_ifs <;> norm_num
    have hpi_le : pi2 p q (m - (q : ℤ) - (r : ℤ) + (p : ℤ)) ≤ pi2 p q (m - (r : ℤ)) + w112 := by
      split_ifs at hpi2 <;> linarith
    dsimp only [b2]; linarith
  have hb010 := hbound 0 1 0
  have hb001 := hbound 0 0 1
  simp only [add_zero] at hb010 hb001
  refine ⟨by linarith, by linarith, ?_⟩
  intro hb1 hb2 ⟨t0, t1, t2, ht0, ht1, ht2, hG1_eq⟩ hG1_ge
  unfold K1_ge1
  rcases ht0 with rfl | rfl <;> rcases ht1 with rfl | rfl <;> rcases ht2 with rfl | rfl <;>
    try simp only [add_zero] at hG1_eq
  · left; linarith
  · right; right; left; linarith
  · right; left; linarith
  · right; right; right; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith

/-- Generic cube difference lemma for double-shift sites (n + q + r, n + p + r, n + p + q). -/
private lemma site6_generic (p q r : ℕ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (n A B C G6 : ℤ) (hA_nn : 0 ≤ A) (hB_nn : 0 ≤ B) (hC_nn : 0 ≤ C) (hG6_le : G6 ≤ 2)
    (hbound : ∀ t0 t1 t2 : ℤ,
      F_obj p q r (n + (q : ℤ) + (r : ℤ)) A (B + 1) (C + 1) -
        F_obj p q r (n + (q : ℤ) + (r : ℤ)) (A + t0) (B + t1) (C + t2) ≤ G6) :
    let m := n - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C
    let a1 := (if (Nat.gcd p r : ℤ) ∣ m then B + 1 else 0) - pi2 p r m
    let a2 := (if (Nat.gcd p q : ℤ) ∣ m then C + 1 else 0) - pi2 p q m
    let b0 := (if (Nat.gcd q r : ℤ) ∣ (m - (p : ℤ)) then A + 1 else 0) - pi2 q r (m - (p : ℤ))
    let w00 : ℤ := if 1 ≤ m ∧ (p : ℤ) ∣ m then 1 else 0
    let w120 : ℤ := if 1 ≤ m - (p : ℤ) ∧ (r : ℤ) ∣ (m - (p : ℤ)) then 1 else 0
    let w110 : ℤ := if 1 ≤ m - (p : ℤ) ∧ (q : ℤ) ∣ (m - (p : ℤ)) then 1 else 0
    (a1 ≤ 1 → a2 ≤ 1 → a1 + a2 - b0 - w00 + w120 + w110 ≤ 2) ∧
    (a1 ≤ 1 → a2 ≤ 1 → 0 ≤ b0 →
      (∃ t0 t1 t2 : ℤ, (t0 = 0 ∨ t0 = 1) ∧ (t1 = 0 ∨ t1 = 1) ∧ (t2 = 0 ∨ t2 = 1) ∧
        G6 = F_obj p q r (n + (q : ℤ) + (r : ℤ)) A (B + 1) (C + 1) -
          F_obj p q r (n + (q : ℤ) + (r : ℤ)) (A + t0) (B + t1) (C + t2)) →
      (1 ≤ G6 → K6_ge1 a1 a2 b0 w00 w120 w110) ∧
      (2 ≤ G6 → K6_ge2 a1 a2 b0 w00 w120 w110)) := by
  set m := n - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C
  set a1 := (if (Nat.gcd p r : ℤ) ∣ m then B + 1 else 0) - pi2 p r m
  set a2 := (if (Nat.gcd p q : ℤ) ∣ m then C + 1 else 0) - pi2 p q m
  set b0 := (if (Nat.gcd q r : ℤ) ∣ (m - (p : ℤ)) then A + 1 else 0) - pi2 q r (m - (p : ℤ))
  set w00 : ℤ := if 1 ≤ m ∧ (p : ℤ) ∣ m then 1 else 0
  set w120 : ℤ := if 1 ≤ m - (p : ℤ) ∧ (r : ℤ) ∣ (m - (p : ℤ)) then 1 else 0
  set w110 : ℤ := if 1 ≤ m - (p : ℤ) ∧ (q : ℤ) ∣ (m - (p : ℤ)) then 1 else 0
  set n6 := n + (q : ℤ) + (r : ℤ)
  have hd001 : F_obj p q r n6 A (B + 1) (C + 1) - F_obj p q r n6 A B (C + 1) = a1 := by
    have h := F_step_B p q r hp hq hr n6 A B (C + 1)
    have hrw : n6 - (p : ℤ) * A - (q : ℤ) * (B + 1) - (r : ℤ) * (C + 1) = m := by dsimp only [n6, m]; ring
    rw [hrw] at h; exact h
  have hd010 : F_obj p q r n6 A (B + 1) (C + 1) - F_obj p q r n6 A (B + 1) C = a2 := by
    have h := F_step_C p q r hp hq hr n6 A (B + 1) C
    have hrw : n6 - (p : ℤ) * A - (q : ℤ) * (B + 1) - (r : ℤ) * (C + 1) = m := by dsimp only [n6, m]; ring
    rw [hrw] at h; exact h
  have hs000 : F_obj p q r n6 A B (C + 1) - F_obj p q r n6 A B C = a2 - w00 := by
    have h := F_step_C p q r hp hq hr n6 A B C
    have hrw : n6 - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * (C + 1) = m + (q : ℤ) := by dsimp only [n6, m]; ring
    rw [hrw] at h
    have hiff : (Nat.gcd p q : ℤ) ∣ (m + (q : ℤ)) ↔ (Nat.gcd p q : ℤ) ∣ m :=
      dvd_add_left (Int.ofNat_dvd.2 (Nat.gcd_dvd_right p q))
    have hpi := pi2_add_right p q hp hq m
    rw [if_congr hiff rfl rfl] at h
    dsimp only [a2, w00]; linarith
  have hs111 : F_obj p q r n6 (A + 1) (B + 1) (C + 1) - F_obj p q r n6 A (B + 1) (C + 1) = b0 := by
    have h := F_step_A p q r hp hq hr n6 A (B + 1) (C + 1)
    have hrw : n6 - (p : ℤ) * (A + 1) - (q : ℤ) * (B + 1) - (r : ℤ) * (C + 1) = m - (p : ℤ) := by
      dsimp only [n6, m]; ring
    rw [hrw] at h; exact h
  have hs101 : F_obj p q r n6 (A + 1) B (C + 1) - F_obj p q r n6 A B (C + 1) = b0 - w120 := by
    have h := F_step_A p q r hp hq hr n6 A B (C + 1)
    have hrw : n6 - (p : ℤ) * (A + 1) - (q : ℤ) * B - (r : ℤ) * (C + 1) = m - (p : ℤ) + (q : ℤ) := by
      dsimp only [n6, m]; ring
    rw [hrw] at h
    have hiff : (Nat.gcd q r : ℤ) ∣ (m - (p : ℤ) + (q : ℤ)) ↔ (Nat.gcd q r : ℤ) ∣ (m - (p : ℤ)) :=
      dvd_add_left (Int.ofNat_dvd.2 (Nat.gcd_dvd_left q r))
    have hpi := pi2_add_left q r hq hr (m - (p : ℤ))
    rw [if_congr hiff rfl rfl] at h
    dsimp only [b0, w120]; linarith
  have hs110 : F_obj p q r n6 (A + 1) (B + 1) C - F_obj p q r n6 A (B + 1) C = b0 - w110 := by
    have h := F_step_A p q r hp hq hr n6 A (B + 1) C
    have hrw : n6 - (p : ℤ) * (A + 1) - (q : ℤ) * (B + 1) - (r : ℤ) * C = m - (p : ℤ) + (r : ℤ) := by
      dsimp only [n6, m]; ring
    rw [hrw] at h
    have hiff : (Nat.gcd q r : ℤ) ∣ (m - (p : ℤ) + (r : ℤ)) ↔ (Nat.gcd q r : ℤ) ∣ (m - (p : ℤ)) :=
      dvd_add_left (Int.ofNat_dvd.2 (Nat.gcd_dvd_right q r))
    have hpi := pi2_add_right q r hq hr (m - (p : ℤ))
    rw [if_congr hiff rfl rfl] at h
    dsimp only [b0, w110]; linarith
  have hs100 : F_obj p q r n6 (A + 1) B C - F_obj p q r n6 A B C =
      b0 - w120 - w110 - (if m = (p : ℤ) then 1 else 0) := by
    have h := F_step_A p q r hp hq hr n6 A B C
    have hrw : n6 - (p : ℤ) * (A + 1) - (q : ℤ) * B - (r : ℤ) * C = m - (p : ℤ) + (q : ℤ) + (r : ℤ) := by
      dsimp only [n6, m]; ring
    rw [hrw] at h
    have hiff : (Nat.gcd q r : ℤ) ∣ (m - (p : ℤ) + (q : ℤ) + (r : ℤ)) ↔ (Nat.gcd q r : ℤ) ∣ (m - (p : ℤ)) := by
      have hrew : m - (p : ℤ) + (q : ℤ) + (r : ℤ) = (m - (p : ℤ)) + ((q : ℤ) + (r : ℤ)) := by ring
      rw [hrew]
      exact dvd_add_left (dvd_add (Int.ofNat_dvd.2 (Nat.gcd_dvd_left q r)) (Int.ofNat_dvd.2 (Nat.gcd_dvd_right q r)))
    rw [if_congr hiff rfl rfl] at h
    have hpi := pi2_add_both_sub q r hq hr (m - (p : ℤ))
    have h0iff : (m - (p : ℤ) = 0) ↔ (m = (p : ℤ)) := by omega
    rw [if_congr h0iff rfl rfl] at hpi
    dsimp only [b0, w120, w110]; linarith
  have hmp_facts : m = (p : ℤ) → a1 ≤ 1 → a2 ≤ 1 →
      a1 = 1 ∧ a2 = 1 ∧ w00 = 1 ∧ w120 = 0 ∧ w110 = 0 ∧ 1 ≤ b0 := by
    intro hmp ha1 ha2
    have h1 : pi2 p r m = 0 := pi2_eq_zero_of_lt p r hp hr (by omega)
    have h2 : pi2 p q m = 0 := pi2_eq_zero_of_lt p q hp hq (by omega)
    have h3 : pi2 q r (m - (p : ℤ)) = 0 := pi2_eq_zero_of_le q r (by omega)
    have hg2 : (Nat.gcd p r : ℤ) ∣ m := by rw [hmp]; exact Int.ofNat_dvd.2 (Nat.gcd_dvd_left p r)
    have hg3 : (Nat.gcd p q : ℤ) ∣ m := by rw [hmp]; exact Int.ofNat_dvd.2 (Nat.gcd_dvd_left p q)
    have hg1 : (Nat.gcd q r : ℤ) ∣ (m - (p : ℤ)) := by rw [hmp, sub_self]; exact dvd_zero _
    have ha1' : a1 = B + 1 := by dsimp only [a1]; rw [if_pos hg2, h1]; ring
    have ha2' : a2 = C + 1 := by dsimp only [a2]; rw [if_pos hg3, h2]; ring
    have hb0' : b0 = A + 1 := by dsimp only [b0]; rw [if_pos hg1, h3]; ring
    have hw00' : w00 = 1 := by dsimp only [w00]; rw [hmp, if_pos ⟨by omega, dvd_refl _⟩]
    have hw120' : w120 = 0 := by dsimp only [w120]; rw [if_neg (by omega)]
    have hw110' : w110 = 0 := by dsimp only [w110]; rw [if_neg (by omega)]
    omega
  constructor
  · intro ha1 ha2
    by_cases hmp : m = (p : ℤ)
    · obtain ⟨_, _, _, _, _, _⟩ := hmp_facts hmp ha1 ha2; omega
    · have hb100 := hbound 1 0 0
      simp only [add_zero] at hb100
      rw [if_neg hmp] at hs100
      linarith
  · intro ha1 ha2 hb0 ⟨t0, t1, t2, ht0, ht1, ht2, hG6_eq⟩
    constructor
    · intro hG6_ge1
      unfold K6_ge1
      by_cases hmp : m = (p : ℤ)
      · obtain ⟨ha1_eq, _, _, _, _, _⟩ := hmp_facts hmp ha1 ha2; left; omega
      · rw [if_neg hmp] at hs100
        rcases ht0 with rfl | rfl <;> rcases ht1 with rfl | rfl <;> rcases ht2 with rfl | rfl <;>
          try simp only [add_zero] at hG6_eq
        · right; right; left; linarith
        · left; linarith
        · right; left; linarith
        · exfalso; linarith
        · right; right; right; right; right; linarith
        · right; right; right; left; linarith
        · right; right; right; right; left; linarith
        · exfalso; linarith
    · intro hG6_ge2
      unfold K6_ge2
      rcases ht0 with rfl | rfl <;> rcases ht1 with rfl | rfl <;> rcases ht2 with rfl | rfl <;>
        try simp only [add_zero] at hG6_eq
      · left; linarith
      · exfalso; linarith
      · exfalso; linarith
      · exfalso; linarith
      · by_cases hmp : m = (p : ℤ)
        · obtain ⟨_, _, _, _, _, _⟩ := hmp_facts hmp ha1 ha2
          rw [if_pos hmp] at hs100; exfalso; linarith
        · rw [if_neg hmp] at hs100; right; right; right; linarith
      · right; left; linarith
      · right; right; left; linarith
      · exfalso; linarith

/-- Generic lower-bound helper at site 7 (n + p + q + r) for the extended corners (A+2, B, C+1) and (A+2, B, C). -/
private lemma site7_ext_generic (p q r : ℕ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (n A B C G7 : ℤ)
    (hbound : ∀ t0 t1 t2 : ℤ,
      F_obj p q r (n + (p : ℤ) + (q : ℤ) + (r : ℤ)) (A + 1) (B + 1) (C + 1) -
        F_obj p q r (n + (p : ℤ) + (q : ℤ) + (r : ℤ)) (A + t0) (B + t1) (C + t2) ≤ G7) :
    let m := n - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C
    let a1 := (if (Nat.gcd p r : ℤ) ∣ m then B + 1 else 0) - pi2 p r m
    let a2 := (if (Nat.gcd p q : ℤ) ∣ m then C + 1 else 0) - pi2 p q m
    let b0 := (if (Nat.gcd q r : ℤ) ∣ (m - (p : ℤ)) then A + 1 else 0) - pi2 q r (m - (p : ℤ))
    let w00 : ℤ := if 1 ≤ m ∧ (p : ℤ) ∣ m then 1 else 0
    let w120 : ℤ := if 1 ≤ m - (p : ℤ) ∧ (r : ℤ) ∣ (m - (p : ℤ)) then 1 else 0
    let w110 : ℤ := if 1 ≤ m - (p : ℤ) ∧ (q : ℤ) ∣ (m - (p : ℤ)) then 1 else 0
    a1 ≤ G7 ∧
    a1 + a2 - w00 ≤ G7 ∧
    a1 - (b0 + 1) + w120 ≤ G7 ∧
    a1 + a2 - w00 - (b0 + 1) + w120 + w110 ≤ G7 := by
  set m := n - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C
  set a1 := (if (Nat.gcd p r : ℤ) ∣ m then B + 1 else 0) - pi2 p r m
  set a2 := (if (Nat.gcd p q : ℤ) ∣ m then C + 1 else 0) - pi2 p q m
  set b0 := (if (Nat.gcd q r : ℤ) ∣ (m - (p : ℤ)) then A + 1 else 0) - pi2 q r (m - (p : ℤ))
  set w00 : ℤ := if 1 ≤ m ∧ (p : ℤ) ∣ m then 1 else 0
  set w120 : ℤ := if 1 ≤ m - (p : ℤ) ∧ (r : ℤ) ∣ (m - (p : ℤ)) then 1 else 0
  set w110 : ℤ := if 1 ≤ m - (p : ℤ) ∧ (q : ℤ) ∣ (m - (p : ℤ)) then 1 else 0
  set n7 := n + (p : ℤ) + (q : ℤ) + (r : ℤ)
  have hd101 : F_obj p q r n7 (A + 1) (B + 1) (C + 1) - F_obj p q r n7 (A + 1) B (C + 1) = a1 := by
    have h := F_step_B p q r hp hq hr n7 (A + 1) B (C + 1)
    have hrw : n7 - (p : ℤ) * (A + 1) - (q : ℤ) * (B + 1) - (r : ℤ) * (C + 1) = m := by dsimp only [n7, m]; ring
    rw [hrw] at h; exact h
  have hs100 : F_obj p q r n7 (A + 1) B (C + 1) - F_obj p q r n7 (A + 1) B C = a2 - w00 := by
    have h := F_step_C p q r hp hq hr n7 (A + 1) B C
    have hrw : n7 - (p : ℤ) * (A + 1) - (q : ℤ) * B - (r : ℤ) * (C + 1) = m + (q : ℤ) := by dsimp only [n7, m]; ring
    rw [hrw] at h
    have hiff : (Nat.gcd p q : ℤ) ∣ (m + (q : ℤ)) ↔ (Nat.gcd p q : ℤ) ∣ m :=
      dvd_add_left (Int.ofNat_dvd.2 (Nat.gcd_dvd_right p q))
    have hpi := pi2_add_right p q hp hq m
    rw [if_congr hiff rfl rfl] at h
    dsimp only [a2, w00]; linarith
  have hshift_le : (if (Nat.gcd q r : ℤ) ∣ (m - (p : ℤ)) then A + 2 else 0) - pi2 q r (m - (p : ℤ)) ≤ b0 + 1 := by
    dsimp only [b0]
    by_cases hg : (Nat.gcd q r : ℤ) ∣ (m - (p : ℤ))
    · rw [if_pos hg, if_pos hg]; linarith
    · rw [if_neg hg, if_neg hg, pi2_eq_zero_of_not_dvd_gcd q r hq hr hg]; norm_num
  have hs201 : F_obj p q r n7 (A + 2) B (C + 1) - F_obj p q r n7 (A + 1) B (C + 1) ≤ (b0 + 1) - w120 := by
    have h := F_step_A p q r hp hq hr n7 (A + 1) B (C + 1)
    have hrw : n7 - (p : ℤ) * (A + 1 + 1) - (q : ℤ) * B - (r : ℤ) * (C + 1) = m - (p : ℤ) + (q : ℤ) := by
      dsimp only [n7, m]; ring
    rw [show A + 1 + 1 = A + 2 by ring] at h
    rw [show n7 - (p : ℤ) * (A + 2) - (q : ℤ) * B - (r : ℤ) * (C + 1) = m - (p : ℤ) + (q : ℤ) by
      dsimp only [n7, m]; ring] at h
    have hiff : (Nat.gcd q r : ℤ) ∣ (m - (p : ℤ) + (q : ℤ)) ↔ (Nat.gcd q r : ℤ) ∣ (m - (p : ℤ)) :=
      dvd_add_left (Int.ofNat_dvd.2 (Nat.gcd_dvd_left q r))
    have hpi := pi2_add_left q r hq hr (m - (p : ℤ))
    rw [if_congr hiff rfl rfl] at h
    dsimp only [w120]; linarith
  have hs200 : F_obj p q r n7 (A + 2) B C - F_obj p q r n7 (A + 1) B C ≤ (b0 + 1) - w120 - w110 := by
    have h := F_step_A p q r hp hq hr n7 (A + 1) B C
    rw [show A + 1 + 1 = A + 2 by ring] at h
    rw [show n7 - (p : ℤ) * (A + 2) - (q : ℤ) * B - (r : ℤ) * C = m - (p : ℤ) + (q : ℤ) + (r : ℤ) by
      dsimp only [n7, m]; ring] at h
    have hiff : (Nat.gcd q r : ℤ) ∣ (m - (p : ℤ) + (q : ℤ) + (r : ℤ)) ↔ (Nat.gcd q r : ℤ) ∣ (m - (p : ℤ)) := by
      have hrew : m - (p : ℤ) + (q : ℤ) + (r : ℤ) = (m - (p : ℤ)) + ((q : ℤ) + (r : ℤ)) := by ring
      rw [hrew]
      exact dvd_add_left (dvd_add (Int.ofNat_dvd.2 (Nat.gcd_dvd_left q r)) (Int.ofNat_dvd.2 (Nat.gcd_dvd_right q r)))
    rw [if_congr hiff rfl rfl] at h
    have hpi := pi2_add_both_sub q r hq hr (m - (p : ℤ))
    have hnn : (0 : ℤ) ≤ if m - (p : ℤ) = 0 then 1 else 0 := by split_ifs <;> norm_num
    dsimp only [w120, w110]; linarith
  have hb101 := hbound 1 0 1
  have hb100 := hbound 1 0 0
  have hb201 := hbound 2 0 1
  have hb200 := hbound 2 0 0
  simp only [add_zero] at hb101 hb100 hb201 hb200
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Parameter bundle constructed at base point n. -/
private noncomputable def mkCubeParams (p q r n : ℕ) : CubeParams :=
  let A := floorA p q r n
  let B := floorB p q r n
  let C := floorC p q r n
  let m := (n : ℤ) - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C
  { a0 := (if (Nat.gcd q r : ℤ) ∣ m then A + 1 else 0) - pi2 q r m
    a1 := (if (Nat.gcd p r : ℤ) ∣ m then B + 1 else 0) - pi2 p r m
    a2 := (if (Nat.gcd p q : ℤ) ∣ m then C + 1 else 0) - pi2 p q m
    b0 := (if (Nat.gcd q r : ℤ) ∣ (m - (p : ℤ)) then A + 1 else 0) - pi2 q r (m - (p : ℤ))
    b1 := (if (Nat.gcd p r : ℤ) ∣ (m - (q : ℤ)) then B + 1 else 0) - pi2 p r (m - (q : ℤ))
    b2 := (if (Nat.gcd p q : ℤ) ∣ (m - (r : ℤ)) then C + 1 else 0) - pi2 p q (m - (r : ℤ))
    w00 := if 1 ≤ m ∧ (p : ℤ) ∣ m then 1 else 0
    w01 := if 1 ≤ m ∧ (q : ℤ) ∣ m then 1 else 0
    w02 := if 1 ≤ m ∧ (r : ℤ) ∣ m then 1 else 0
    w101 := if 1 ≤ m - (q : ℤ) ∧ (p : ℤ) ∣ (m - (q : ℤ)) then 1 else 0
    w102 := if 1 ≤ m - (r : ℤ) ∧ (p : ℤ) ∣ (m - (r : ℤ)) then 1 else 0
    w110 := if 1 ≤ m - (p : ℤ) ∧ (q : ℤ) ∣ (m - (p : ℤ)) then 1 else 0
    w112 := if 1 ≤ m - (r : ℤ) ∧ (q : ℤ) ∣ (m - (r : ℤ)) then 1 else 0
    w120 := if 1 ≤ m - (p : ℤ) ∧ (r : ℤ) ∣ (m - (p : ℤ)) then 1 else 0
    w121 := if 1 ≤ m - (q : ℤ) ∧ (r : ℤ) ∣ (m - (q : ℤ)) then 1 else 0 }

/-- Defect bundle G_1, G_2, G_4, G_6, G_5, G_3, G_7 at base point n. -/
private structure CubeDefects where
  G1 : ℤ
  G2 : ℤ
  G4 : ℤ
  G6 : ℤ
  G5 : ℤ
  G3 : ℤ
  G7 : ℤ

private noncomputable def mkCubeDefects (p q r n : ℕ) : CubeDefects :=
  let A := floorA p q r n
  let B := floorB p q r n
  let C := floorC p q r n
  let F0 := F_obj p q r (n : ℤ) A B C
  let D1 := D_cnt p (Nat.gcd q r) (n : ℤ) A
  let D2 := D_cnt q (Nat.gcd p r) (n : ℤ) B
  let D3 := D_cnt r (Nat.gcd p q) (n : ℤ) C
  { G1 := F0 + D1 - M_val p q r (n + p)
    G2 := F0 + D2 - M_val p q r (n + q)
    G4 := F0 + D3 - M_val p q r (n + r)
    G6 := F0 + D2 + D3 - M_val p q r (n + q + r)
    G5 := F0 + D1 + D3 - M_val p q r (n + p + r)
    G3 := F0 + D1 + D2 - M_val p q r (n + p + q)
    G7 := F0 + D1 + D2 + D3 - M_val p q r (n + p + q + r) }

/-- Basic bounds 1 <= m and 0 <= G_S <= |S| for all 7 non-Q-window sites. -/
private lemma nonQ_G_bounds {p q r : ℕ} (tf : TripleFacts p q r) {n : ℕ} (hn : 1 ≤ n)
    (hnoQ : ∀ x : ℕ, n ≤ x → x ≤ n + (p + q + r) → ¬ (QOf p q r ∣ x)) :
    let d := mkCubeDefects p q r n
    (1 ≤ (n : ℤ) - (p : ℤ) * floorA p q r n - (q : ℤ) * floorB p q r n - (r : ℤ) * floorC p q r n) ∧
    (0 ≤ d.G1 ∧ d.G1 ≤ 1) ∧ (0 ≤ d.G2 ∧ d.G2 ≤ 1) ∧ (0 ≤ d.G4 ∧ d.G4 ≤ 1) ∧
    (0 ≤ d.G6 ∧ d.G6 ≤ 2) ∧ (0 ≤ d.G5 ∧ d.G5 ≤ 2) ∧ (0 ≤ d.G3 ∧ d.G3 ≤ 2) ∧
    (0 ≤ d.G7 ∧ d.G7 ≤ 3) := by
  set A := floorA p q r n
  set B := floorB p q r n
  set C := floorC p q r n
  have hM_eq : ∀ x : ℕ, n ≤ x → x ≤ n + (p + q + r) →
      M_val p q r x = F_obj p q r (x : ℤ) (floorA p q r x) (floorB p q r x) (floorC p q r x) := by
    intro x h1 h2; unfold M_val; rw [if_neg (hnoQ x h1 h2)]; ring
  have hm_ge1 : 1 ≤ (n : ℤ) - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C := by
    have ⟨_, hA_hi⟩ := floor_mul_bounds tf.hQ_pos (a0Of p q r) n
    have ⟨_, hB_hi⟩ := floor_mul_bounds tf.hQ_pos (b0Of p q r) n
    have ⟨_, hC_hi⟩ := floor_mul_bounds tf.hQ_pos (c0Of p q r) n
    have hQ_z : (QOf p q r : ℤ) = (p : ℤ) * (a0Of p q r : ℤ) + (q : ℤ) * (b0Of p q r : ℤ) +
        (r : ℤ) * (c0Of p q r : ℤ) + (M0Of p q r : ℤ) := by unfold QOf; push_cast; ring
    have h1 := mul_le_mul_of_nonneg_left hA_hi (Int.natCast_nonneg p)
    have h2 := mul_le_mul_of_nonneg_left hB_hi (Int.natCast_nonneg q)
    have h3 := mul_le_mul_of_nonneg_left hC_hi (Int.natCast_nonneg r)
    have hQm : (M0Of p q r : ℤ) * (n : ℤ) ≤
        (QOf p q r : ℤ) * ((n : ℤ) - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C) := by
      have hid : (QOf p q r : ℤ) * ((n : ℤ) - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C) =
          (M0Of p q r : ℤ) * (n : ℤ) -
            (p : ℤ) * ((QOf p q r : ℤ) * A - (a0Of p q r : ℤ) * (n : ℤ)) -
            (q : ℤ) * ((QOf p q r : ℤ) * B - (b0Of p q r : ℤ) * (n : ℤ)) -
            (r : ℤ) * ((QOf p q r : ℤ) * C - (c0Of p q r : ℤ) * (n : ℤ)) := by
        rw [hQ_z]; ring
      dsimp only [A, B, C] at hid ⊢; unfold floorA floorB floorC at hid ⊢; linarith
    have hpos : (0 : ℤ) < (M0Of p q r : ℤ) * (n : ℤ) :=
      mul_pos (by exact_mod_cast tf.hM0_pos) (by omega)
    have hQpos : (0 : ℤ) < (QOf p q r : ℤ) := by exact_mod_cast tf.hQ_pos
    have hgt : (0 : ℤ) < (n : ℤ) - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C :=
      pos_of_mul_pos_right (lt_of_lt_of_le hpos hQm) (le_of_lt hQpos)
    omega
  have hF0 : M_val p q r n = F_obj p q r (n : ℤ) A B C := hM_eq n (le_refl _) (by omega)
  have hD1_step : D_cnt p (Nat.gcd q r) (n : ℤ) A - D_cnt p (Nat.gcd q r) (n : ℤ) (A - 1) ≤ 1 := by
    have h := D_cnt_step p (Nat.gcd q r) (n : ℤ) (A - 1)
    rw [sub_add_cancel] at h; split_ifs at h <;> linarith
  have hD2_step : D_cnt q (Nat.gcd p r) (n : ℤ) B - D_cnt q (Nat.gcd p r) (n : ℤ) (B - 1) ≤ 1 := by
    have h := D_cnt_step q (Nat.gcd p r) (n : ℤ) (B - 1)
    rw [sub_add_cancel] at h; split_ifs at h <;> linarith
  have hD3_step : D_cnt r (Nat.gcd p q) (n : ℤ) C - D_cnt r (Nat.gcd p q) (n : ℤ) (C - 1) ≤ 1 := by
    have h := D_cnt_step r (Nat.gcd p q) (n : ℤ) (C - 1)
    rw [sub_add_cancel] at h; split_ifs at h <;> linarith
  have hmonoA : ∀ d : ℕ, A ≤ floorA p q r (n + d) := fun d => by
    dsimp only [A]; unfold floorA
    exact_mod_cast Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.le_add_right n d))
  have hmonoB : ∀ d : ℕ, B ≤ floorB p q r (n + d) := fun d => by
    dsimp only [B]; unfold floorB
    exact_mod_cast Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.le_add_right n d))
  have hmonoC : ∀ d : ℕ, C ≤ floorC p q r (n + d) := fun d => by
    dsimp only [C]; unfold floorC
    exact_mod_cast Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.le_add_right n d))
  have hG1 : 0 ≤ (mkCubeDefects p q r n).G1 ∧ (mkCubeDefects p q r n).G1 ≤ 1 := by
    dsimp only [mkCubeDefects]
    constructor
    · have ht := F_trans_p p q r (n : ℤ) A B C
      have hm := M_val_le_F tf (n := n + p) (by omega) (A + 1) B C
      rw [show ((n + p : ℕ) : ℤ) = (n : ℤ) + (p : ℤ) by push_cast; ring] at hm; linarith
    · rw [hM_eq (n + p) (by omega) (by omega), show ((n + p : ℕ) : ℤ) = (n : ℤ) + (p : ℤ) by push_cast; ring]
      have ht := F_trans_p p q r (n : ℤ) (floorA p q r (n + p) - 1) (floorB p q r (n + p)) (floorC p q r (n + p))
      rw [sub_add_cancel] at ht
      have hmin := M_val_le_F tf hn (floorA p q r (n + p) - 1) (floorB p q r (n + p)) (floorC p q r (n + p))
      have hd := D_cnt_mono p (Nat.gcd q r) (n : ℤ) (show A - 1 ≤ floorA p q r (n + p) - 1 by linarith [hmonoA p])
      linarith
  have hG2 : 0 ≤ (mkCubeDefects p q r n).G2 ∧ (mkCubeDefects p q r n).G2 ≤ 1 := by
    dsimp only [mkCubeDefects]
    constructor
    · have ht := F_trans_q p q r (n : ℤ) A B C
      have hm := M_val_le_F tf (n := n + q) (by omega) A (B + 1) C
      rw [show ((n + q : ℕ) : ℤ) = (n : ℤ) + (q : ℤ) by push_cast; ring] at hm; linarith
    · rw [hM_eq (n + q) (by omega) (by omega), show ((n + q : ℕ) : ℤ) = (n : ℤ) + (q : ℤ) by push_cast; ring]
      have ht := F_trans_q p q r (n : ℤ) (floorA p q r (n + q)) (floorB p q r (n + q) - 1) (floorC p q r (n + q))
      rw [sub_add_cancel] at ht
      have hmin := M_val_le_F tf hn (floorA p q r (n + q)) (floorB p q r (n + q) - 1) (floorC p q r (n + q))
      have hd := D_cnt_mono q (Nat.gcd p r) (n : ℤ) (show B - 1 ≤ floorB p q r (n + q) - 1 by linarith [hmonoB q])
      linarith
  have hG4 : 0 ≤ (mkCubeDefects p q r n).G4 ∧ (mkCubeDefects p q r n).G4 ≤ 1 := by
    dsimp only [mkCubeDefects]
    constructor
    · have ht := F_trans_r p q r (n : ℤ) A B C
      have hm := M_val_le_F tf (n := n + r) (by omega) A B (C + 1)
      rw [show ((n + r : ℕ) : ℤ) = (n : ℤ) + (r : ℤ) by push_cast; ring] at hm; linarith
    · rw [hM_eq (n + r) (by omega) (by omega), show ((n + r : ℕ) : ℤ) = (n : ℤ) + (r : ℤ) by push_cast; ring]
      have ht := F_trans_r p q r (n : ℤ) (floorA p q r (n + r)) (floorB p q r (n + r)) (floorC p q r (n + r) - 1)
      rw [sub_add_cancel] at ht
      have hmin := M_val_le_F tf hn (floorA p q r (n + r)) (floorB p q r (n + r)) (floorC p q r (n + r) - 1)
      have hd := D_cnt_mono r (Nat.gcd p q) (n : ℤ) (show C - 1 ≤ floorC p q r (n + r) - 1 by linarith [hmonoC r])
      linarith
  have hG6 : 0 ≤ (mkCubeDefects p q r n).G6 ∧ (mkCubeDefects p q r n).G6 ≤ 2 := by
    dsimp only [mkCubeDefects]
    constructor
    · have ht := F_trans_qr p q r (n : ℤ) A B C
      have hm := M_val_le_F tf (n := n + q + r) (by omega) A (B + 1) (C + 1)
      rw [show ((n + q + r : ℕ) : ℤ) = (n : ℤ) + (q : ℤ) + (r : ℤ) by push_cast; ring] at hm; linarith
    · rw [hM_eq (n + q + r) (by omega) (by omega),
          show ((n + q + r : ℕ) : ℤ) = (n : ℤ) + (q : ℤ) + (r : ℤ) by push_cast; ring]
      have ht := F_trans_qr p q r (n : ℤ) (floorA p q r (n + q + r))
        (floorB p q r (n + q + r) - 1) (floorC p q r (n + q + r) - 1)
      rw [sub_add_cancel, sub_add_cancel] at ht
      have hmin := M_val_le_F tf hn (floorA p q r (n + q + r))
        (floorB p q r (n + q + r) - 1) (floorC p q r (n + q + r) - 1)
      have hd2 := D_cnt_mono q (Nat.gcd p r) (n : ℤ) (show B - 1 ≤ floorB p q r (n + q + r) - 1 by
        have := hmonoB (q + r); rw [show n + (q + r) = n + q + r by omega] at this; linarith)
      have hd3 := D_cnt_mono r (Nat.gcd p q) (n : ℤ) (show C - 1 ≤ floorC p q r (n + q + r) - 1 by
        have := hmonoC (q + r); rw [show n + (q + r) = n + q + r by omega] at this; linarith)
      linarith
  have hG5 : 0 ≤ (mkCubeDefects p q r n).G5 ∧ (mkCubeDefects p q r n).G5 ≤ 2 := by
    dsimp only [mkCubeDefects]
    have htrans_pr : ∀ A' B' C' : ℤ,
        F_obj p q r ((n : ℤ) + (p : ℤ) + (r : ℤ)) (A' + 1) B' (C' + 1) - F_obj p q r (n : ℤ) A' B' C' =
          D_cnt p (Nat.gcd q r) (n : ℤ) A' + D_cnt r (Nat.gcd p q) (n : ℤ) C' := by
      intro A' B' C'
      have h1 := F_trans_p p q r (n : ℤ) A' B' C'
      have h2 := F_trans_r p q r ((n : ℤ) + (p : ℤ)) (A' + 1) B' C'
      have h3 := D_cnt_add_dvd r (Nat.gcd p q) (Int.ofNat_dvd.2 (Nat.gcd_dvd_left p q)) C' (n := (n : ℤ))
      rw [h3] at h2; linarith
    constructor
    · have ht := htrans_pr A B C
      have hm := M_val_le_F tf (n := n + p + r) (by omega) (A + 1) B (C + 1)
      rw [show ((n + p + r : ℕ) : ℤ) = (n : ℤ) + (p : ℤ) + (r : ℤ) by push_cast; ring] at hm; linarith
    · rw [hM_eq (n + p + r) (by omega) (by omega),
          show ((n + p + r : ℕ) : ℤ) = (n : ℤ) + (p : ℤ) + (r : ℤ) by push_cast; ring]
      have ht := htrans_pr (floorA p q r (n + p + r) - 1) (floorB p q r (n + p + r)) (floorC p q r (n + p + r) - 1)
      rw [sub_add_cancel, sub_add_cancel] at ht
      have hmin := M_val_le_F tf hn (floorA p q r (n + p + r) - 1)
        (floorB p q r (n + p + r)) (floorC p q r (n + p + r) - 1)
      have hd1 := D_cnt_mono p (Nat.gcd q r) (n : ℤ) (show A - 1 ≤ floorA p q r (n + p + r) - 1 by
        have := hmonoA (p + r); rw [show n + (p + r) = n + p + r by omega] at this; linarith)
      have hd3 := D_cnt_mono r (Nat.gcd p q) (n : ℤ) (show C - 1 ≤ floorC p q r (n + p + r) - 1 by
        have := hmonoC (p + r); rw [show n + (p + r) = n + p + r by omega] at this; linarith)
      linarith
  have hG3 : 0 ≤ (mkCubeDefects p q r n).G3 ∧ (mkCubeDefects p q r n).G3 ≤ 2 := by
    dsimp only [mkCubeDefects]
    have htrans_pq : ∀ A' B' C' : ℤ,
        F_obj p q r ((n : ℤ) + (p : ℤ) + (q : ℤ)) (A' + 1) (B' + 1) C' - F_obj p q r (n : ℤ) A' B' C' =
          D_cnt p (Nat.gcd q r) (n : ℤ) A' + D_cnt q (Nat.gcd p r) (n : ℤ) B' := by
      intro A' B' C'
      have h1 := F_trans_p p q r (n : ℤ) A' B' C'
      have h2 := F_trans_q p q r ((n : ℤ) + (p : ℤ)) (A' + 1) B' C'
      have h3 := D_cnt_add_dvd q (Nat.gcd p r) (Int.ofNat_dvd.2 (Nat.gcd_dvd_left p r)) B' (n := (n : ℤ))
      rw [h3] at h2; linarith
    constructor
    · have ht := htrans_pq A B C
      have hm := M_val_le_F tf (n := n + p + q) (by omega) (A + 1) (B + 1) C
      rw [show ((n + p + q : ℕ) : ℤ) = (n : ℤ) + (p : ℤ) + (q : ℤ) by push_cast; ring] at hm; linarith
    · rw [hM_eq (n + p + q) (by omega) (by omega),
          show ((n + p + q : ℕ) : ℤ) = (n : ℤ) + (p : ℤ) + (q : ℤ) by push_cast; ring]
      have ht := htrans_pq (floorA p q r (n + p + q) - 1) (floorB p q r (n + p + q) - 1) (floorC p q r (n + p + q))
      rw [sub_add_cancel, sub_add_cancel] at ht
      have hmin := M_val_le_F tf hn (floorA p q r (n + p + q) - 1)
        (floorB p q r (n + p + q) - 1) (floorC p q r (n + p + q))
      have hd1 := D_cnt_mono p (Nat.gcd q r) (n : ℤ) (show A - 1 ≤ floorA p q r (n + p + q) - 1 by
        have := hmonoA (p + q); rw [show n + (p + q) = n + p + q by omega] at this; linarith)
      have hd2 := D_cnt_mono q (Nat.gcd p r) (n : ℤ) (show B - 1 ≤ floorB p q r (n + p + q) - 1 by
        have := hmonoB (p + q); rw [show n + (p + q) = n + p + q by omega] at this; linarith)
      linarith
  have hG7 : 0 ≤ (mkCubeDefects p q r n).G7 ∧ (mkCubeDefects p q r n).G7 ≤ 3 := by
    dsimp only [mkCubeDefects]
    constructor
    · have ht := F_trans_L p q r (n : ℤ) A B C
      have hm := M_val_le_F tf (n := n + p + q + r) (by omega) (A + 1) (B + 1) (C + 1)
      rw [show ((n + p + q + r : ℕ) : ℤ) = (n : ℤ) + (p : ℤ) + (q : ℤ) + (r : ℤ) by push_cast; ring] at hm
      linarith
    · rw [hM_eq (n + p + q + r) (by omega) (by omega),
          show ((n + p + q + r : ℕ) : ℤ) = (n : ℤ) + (p : ℤ) + (q : ℤ) + (r : ℤ) by push_cast; ring]
      have ht := F_trans_L p q r (n : ℤ) (floorA p q r (n + p + q + r) - 1)
        (floorB p q r (n + p + q + r) - 1) (floorC p q r (n + p + q + r) - 1)
      rw [sub_add_cancel, sub_add_cancel, sub_add_cancel] at ht
      have hmin := M_val_le_F tf hn (floorA p q r (n + p + q + r) - 1)
        (floorB p q r (n + p + q + r) - 1) (floorC p q r (n + p + q + r) - 1)
      have hd1 := D_cnt_mono p (Nat.gcd q r) (n : ℤ) (show A - 1 ≤ floorA p q r (n + p + q + r) - 1 by
        have := hmonoA (p + q + r); rw [show n + (p + q + r) = n + p + q + r by omega] at this; linarith)
      have hd2 := D_cnt_mono q (Nat.gcd p r) (n : ℤ) (show B - 1 ≤ floorB p q r (n + p + q + r) - 1 by
        have := hmonoB (p + q + r); rw [show n + (p + q + r) = n + p + q + r by omega] at this; linarith)
      have hd3 := D_cnt_mono r (Nat.gcd p q) (n : ℤ) (show C - 1 ≤ floorC p q r (n + p + q + r) - 1 by
        have := hmonoC (p + q + r); rw [show n + (p + q + r) = n + p + q + r by omega] at this; linarith)
      linarith
  exact ⟨hm_ge1, hG1, hG2, hG4, hG6, hG5, hG3, hG7⟩

/-- Build the 43 arithmetic hypotheses of CubeHyps at any non-Q-window base point n. -/
private lemma build_CubeHyps {p q r : ℕ} (tf : TripleFacts p q r) {n : ℕ} (hn : 1 ≤ n)
    (hnoQ : ∀ x : ℕ, n ≤ x → x ≤ n + (p + q + r) → ¬ (QOf p q r ∣ x))
    (hK1_t1 : (mkCubeParams p q r n).a0 - (mkCubeParams p q r n).b1 + (mkCubeParams p q r n).w121 ≤ 1)
    (hK1_t2 : (mkCubeParams p q r n).a0 - (mkCubeParams p q r n).b2 + (mkCubeParams p q r n).w112 ≤ 1)
    (hK2_t1 : (mkCubeParams p q r n).a1 - (mkCubeParams p q r n).b0 + (mkCubeParams p q r n).w120 ≤ 1)
    (hK2_t2 : (mkCubeParams p q r n).a1 - (mkCubeParams p q r n).b2 + (mkCubeParams p q r n).w102 ≤ 1)
    (hK4_t1 : (mkCubeParams p q r n).a2 - (mkCubeParams p q r n).b0 + (mkCubeParams p q r n).w110 ≤ 1)
    (hK4_t2 : (mkCubeParams p q r n).a2 - (mkCubeParams p q r n).b1 + (mkCubeParams p q r n).w101 ≤ 1)
    (hK6_t : (mkCubeParams p q r n).a1 + (mkCubeParams p q r n).a2 - (mkCubeParams p q r n).b0 -
      (mkCubeParams p q r n).w00 + (mkCubeParams p q r n).w120 + (mkCubeParams p q r n).w110 ≤ 2)
    (hK5_t : (mkCubeParams p q r n).a0 + (mkCubeParams p q r n).a2 - (mkCubeParams p q r n).b1 -
      (mkCubeParams p q r n).w01 + (mkCubeParams p q r n).w121 + (mkCubeParams p q r n).w101 ≤ 2)
    (hK3_t : (mkCubeParams p q r n).a0 + (mkCubeParams p q r n).a1 - (mkCubeParams p q r n).b2 -
      (mkCubeParams p q r n).w02 + (mkCubeParams p q r n).w112 + (mkCubeParams p q r n).w102 ≤ 2) :
    CubeHyps (mkCubeParams p q r n) := by
  set c := mkCubeParams p q r n
  set A := floorA p q r n
  set B := floorB p q r n
  set C := floorC p q r n
  set m := (n : ℤ) - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C
  have hp := tf.hp; have hq := tf.hq; have hr := tf.hr
  have hF0 : M_val p q r n = F_obj p q r (n : ℤ) A B C := by
    unfold M_val; rw [if_neg (hnoQ n (le_refl _) (by omega))]; ring
  have hA_nn : 0 ≤ A := Int.natCast_nonneg _
  have hB_nn : 0 ≤ B := Int.natCast_nonneg _
  have hC_nn : 0 ≤ C := Int.natCast_nonneg _
  have ⟨hA_lo, hA_hi⟩ := floor_mul_bounds tf.hQ_pos (a0Of p q r) n
  have ⟨hB_lo, hB_hi⟩ := floor_mul_bounds tf.hQ_pos (b0Of p q r) n
  have ⟨hC_lo, hC_hi⟩ := floor_mul_bounds tf.hQ_pos (c0Of p q r) n
  have hA_hi' : (QOf p q r : ℤ) * A ≤ (a0Of p q r : ℤ) * (n : ℤ) := by dsimp only [A]; unfold floorA; linarith
  have hB_hi' : (QOf p q r : ℤ) * B ≤ (b0Of p q r : ℤ) * (n : ℤ) := by dsimp only [B]; unfold floorB; linarith
  have hC_hi' : (QOf p q r : ℤ) * C ≤ (c0Of p q r : ℤ) * (n : ℤ) := by dsimp only [C]; unfold floorC; linarith
  have hA_lo' : (a0Of p q r : ℤ) * (n : ℤ) < (QOf p q r : ℤ) * (A + 1) := by dsimp only [A]; unfold floorA; linarith
  have hB_lo' : (b0Of p q r : ℤ) * (n : ℤ) < (QOf p q r : ℤ) * (B + 1) := by dsimp only [B]; unfold floorB; linarith
  have hC_lo' : (c0Of p q r : ℤ) * (n : ℤ) < (QOf p q r : ℤ) * (C + 1) := by dsimp only [C]; unfold floorC; linarith
  have ha0 : c.a0 ≤ 1 := by
    have h1 := M_val_le_F tf hn (A - 1) B C
    have h2 := F_step_A p q r hp hq hr (n : ℤ) (A - 1) B C
    rw [sub_add_cancel] at h2
    dsimp only [c, mkCubeParams]; change (if (Nat.gcd q r : ℤ) ∣ m then A + 1 else 0) - pi2 q r m ≤ 1
    by_cases hg : (Nat.gcd q r : ℤ) ∣ m
    · rw [if_pos hg] at h2 ⊢; linarith
    · rw [if_neg hg, pi2_eq_zero_of_not_dvd_gcd q r hq hr hg]; norm_num
  have ha1 : c.a1 ≤ 1 := by
    have h1 := M_val_le_F tf hn A (B - 1) C
    have h2 := F_step_B p q r hp hq hr (n : ℤ) A (B - 1) C
    rw [sub_add_cancel] at h2
    dsimp only [c, mkCubeParams]; change (if (Nat.gcd p r : ℤ) ∣ m then B + 1 else 0) - pi2 p r m ≤ 1
    by_cases hg : (Nat.gcd p r : ℤ) ∣ m
    · rw [if_pos hg] at h2 ⊢; linarith
    · rw [if_neg hg, pi2_eq_zero_of_not_dvd_gcd p r hp hr hg]; norm_num
  have ha2 : c.a2 ≤ 1 := by
    have h1 := M_val_le_F tf hn A B (C - 1)
    have h2 := F_step_C p q r hp hq hr (n : ℤ) A B (C - 1)
    rw [sub_add_cancel] at h2
    dsimp only [c, mkCubeParams]; change (if (Nat.gcd p q : ℤ) ∣ m then C + 1 else 0) - pi2 p q m ≤ 1
    by_cases hg : (Nat.gcd p q : ℤ) ∣ m
    · rw [if_pos hg] at h2 ⊢; linarith
    · rw [if_neg hg, pi2_eq_zero_of_not_dvd_gcd p q hp hq hg]; norm_num
  have hb0 : 0 ≤ c.b0 := by
    have h1 := M_val_le_F tf hn (A + 1) B C
    have h2 := F_step_A p q r hp hq hr (n : ℤ) A B C
    have hrw : (n : ℤ) - (p : ℤ) * (A + 1) - (q : ℤ) * B - (r : ℤ) * C = m - (p : ℤ) := by dsimp only [m]; ring
    rw [hrw] at h2; dsimp only [c, mkCubeParams]; linarith
  have hb1 : 0 ≤ c.b1 := by
    have h1 := M_val_le_F tf hn A (B + 1) C
    have h2 := F_step_B p q r hp hq hr (n : ℤ) A B C
    have hrw : (n : ℤ) - (p : ℤ) * A - (q : ℤ) * (B + 1) - (r : ℤ) * C = m - (q : ℤ) := by dsimp only [m]; ring
    rw [hrw] at h2; dsimp only [c, mkCubeParams]; linarith
  have hb2 : 0 ≤ c.b2 := by
    have h1 := M_val_le_F tf hn A B (C + 1)
    have h2 := F_step_C p q r hp hq hr (n : ℤ) A B C
    have hrw : (n : ℤ) - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * (C + 1) = m - (r : ℤ) := by dsimp only [m]; ring
    rw [hrw] at h2; dsimp only [c, mkCubeParams]; linarith
  have hvw3 : c.w120 + c.w121 ≤ 1 := by
    dsimp only [c, mkCubeParams]
    by_cases h1 : 1 ≤ m - (p : ℤ) ∧ (r : ℤ) ∣ (m - (p : ℤ))
    · by_cases h2 : 1 ≤ m - (q : ℤ) ∧ (r : ℤ) ∣ (m - (q : ℤ))
      · exfalso
        have hd : (r : ℤ) ∣ ((q : ℤ) - (p : ℤ)) := by
          have := dvd_sub h1.2 h2.2
          rwa [show m - (p : ℤ) - (m - (q : ℤ)) = (q : ℤ) - (p : ℤ) by ring] at this
        have hle := Int.le_of_dvd (by have := tf.hpq; omega) hd
        have := tf.hqr; omega
      · rw [if_pos h1, if_neg h2]; norm_num
    · rw [if_neg h1]; split_ifs <;> norm_num
  have hnoQ_int : ∀ x : ℤ, (n : ℤ) ≤ x → x ≤ (n : ℤ) + (p : ℤ) + (q : ℤ) + (r : ℤ) →
      ∀ m0 : ℕ, 1 ≤ m0 → x ≠ ((m0 * QOf p q r : ℕ) : ℤ) := by
    intro x hx1 hx2 m0 _ heq
    have hnat : m0 * QOf p q r = x.toNat := by omega
    have hlo : n ≤ m0 * QOf p q r := by omega
    have hhi : m0 * QOf p q r ≤ n + (p + q + r) := by omega
    exact hnoQ (m0 * QOf p q r) hlo hhi (dvd_mul_left (QOf p q r) m0)
  have hQ0 : ¬ (c.w00 = 1 ∧ c.w01 = 1 ∧ c.w02 = 1 ∧ c.a0 = 1 ∧ c.a1 = 1 ∧ c.a2 = 1) := by
    rintro ⟨hw00, hw01, hw02, ha0e, ha1e, ha2e⟩
    have hpm : 1 ≤ m ∧ (p : ℤ) ∣ m := by dsimp only [c, mkCubeParams] at hw00; split_ifs at hw00 with h <;> omega
    have hqm : 1 ≤ m ∧ (q : ℤ) ∣ m := by dsimp only [c, mkCubeParams] at hw01; split_ifs at hw01 with h <;> omega
    have hrm : 1 ≤ m ∧ (r : ℤ) ∣ m := by dsimp only [c, mkCubeParams] at hw02; split_ifs at hw02 with h <;> omega
    obtain ⟨hmK1, hmK2, hmK3⟩ := aux_pi2_mul_K_of_dvd_all tf hpm.1 hpm.2 hqm.2 hrm.2
    have hg1 : (Nat.gcd q r : ℤ) ∣ m := dvd_trans (Int.ofNat_dvd.2 (Nat.gcd_dvd_left q r)) hqm.2
    have hg2 : (Nat.gcd p r : ℤ) ∣ m := dvd_trans (Int.ofNat_dvd.2 (Nat.gcd_dvd_left p r)) hpm.2
    have hg3 : (Nat.gcd p q : ℤ) ∣ m := dvd_trans (Int.ofNat_dvd.2 (Nat.gcd_dvd_left p q)) hpm.2
    change (if (Nat.gcd q r : ℤ) ∣ m then A + 1 else 0) - pi2 q r m = 1 at ha0e
    change (if (Nat.gcd p r : ℤ) ∣ m then B + 1 else 0) - pi2 p r m = 1 at ha1e
    change (if (Nat.gcd p q : ℤ) ∣ m then C + 1 else 0) - pi2 p q m = 1 at ha2e
    rw [if_pos hg1] at ha0e; rw [if_pos hg2] at ha1e; rw [if_pos hg3] at ha2e
    have hk1 : pi2 q r m + 1 = A + 1 := by omega
    have hk2 : pi2 p r m + 1 = B + 1 := by omega
    have hk3 : pi2 p q m + 1 = C + 1 := by omega
    rw [hk1] at hmK1; rw [hk2] at hmK2; rw [hk3] at hmK3
    obtain ⟨m0, hm0, heq⟩ := aux_mul_Q_of_equal_K tf (A + 1) (B + 1) (C + 1) m hpm.1 hmK1 hmK2 hmK3
    have hx : (p : ℤ) * (A + 1) + (q : ℤ) * (B + 1) + (r : ℤ) * (C + 1) + m =
        (n : ℤ) + (p : ℤ) + (q : ℤ) + (r : ℤ) := by dsimp only [m]; ring
    rw [hx] at heq
    exact hnoQ_int _ (by omega) (le_refl _) m0 hm0 heq
  have hQ1C8_0 : c.w00 = 1 → c.w110 = 1 → c.w120 = 1 →
      ∃ m0 : ℕ, 1 ≤ m0 ∧
        (n : ℤ) + (p : ℤ) * (1 - c.b0) + (q : ℤ) * (1 - c.a1) + (r : ℤ) * (1 - c.a2) =
          ((m0 * QOf p q r : ℕ) : ℤ) := by
    intro hw00 hw110 hw120
    have hpm : 1 ≤ m ∧ (p : ℤ) ∣ m := by dsimp only [c, mkCubeParams] at hw00; split_ifs at hw00 with h <;> omega
    have hqm : 1 ≤ m - (p : ℤ) ∧ (q : ℤ) ∣ (m - (p : ℤ)) := by
      dsimp only [c, mkCubeParams] at hw110; split_ifs at hw110 with h <;> omega
    have hrm : 1 ≤ m - (p : ℤ) ∧ (r : ℤ) ∣ (m - (p : ℤ)) := by
      dsimp only [c, mkCubeParams] at hw120; split_ifs at hw120 with h <;> omega
    have hpm' : (p : ℤ) ∣ (m - (p : ℤ)) := dvd_sub hpm.2 (dvd_refl _)
    obtain ⟨hmK1, hmK2, hmK3⟩ := aux_pi2_mul_K_of_dvd_all tf hqm.1 hpm' hqm.2 hrm.2
    have hg1 : (Nat.gcd q r : ℤ) ∣ (m - (p : ℤ)) := dvd_trans (Int.ofNat_dvd.2 (Nat.gcd_dvd_left q r)) hqm.2
    have hg2 : (Nat.gcd p r : ℤ) ∣ m := dvd_trans (Int.ofNat_dvd.2 (Nat.gcd_dvd_left p r)) hpm.2
    have hg3 : (Nat.gcd p q : ℤ) ∣ m := dvd_trans (Int.ofNat_dvd.2 (Nat.gcd_dvd_left p q)) hpm.2
    have hpi2 := pi2_add_left p r hp hr (m - (p : ℤ)); rw [sub_add_cancel, if_pos ⟨hrm.1, hrm.2⟩] at hpi2
    have hpi3 := pi2_add_left p q hp hq (m - (p : ℤ)); rw [sub_add_cancel, if_pos ⟨hqm.1, hqm.2⟩] at hpi3
    have hk1 : pi2 q r (m - (p : ℤ)) + 1 = A + 2 - c.b0 := by
      dsimp only [c, mkCubeParams]; rw [if_pos hg1]; ring
    have hk2 : pi2 p r (m - (p : ℤ)) + 1 = B + 1 - c.a1 := by
      dsimp only [c, mkCubeParams]; rw [if_pos hg2]; linarith
    have hk3 : pi2 p q (m - (p : ℤ)) + 1 = C + 1 - c.a2 := by
      dsimp only [c, mkCubeParams]; rw [if_pos hg3]; linarith
    rw [hk1] at hmK1; rw [hk2] at hmK2; rw [hk3] at hmK3
    obtain ⟨m0, hm0, heq⟩ := aux_mul_Q_of_equal_K tf (A + 2 - c.b0) (B + 1 - c.a1) (C + 1 - c.a2) (m - (p : ℤ))
      hqm.1 hmK1 hmK2 hmK3
    refine ⟨m0, hm0, ?_⟩
    rw [← heq]; dsimp only [m]; ring
  have hQ1C8_1 : c.w01 = 1 → c.w101 = 1 → c.w121 = 1 →
      ∃ m0 : ℕ, 1 ≤ m0 ∧
        (n : ℤ) + (p : ℤ) * (1 - c.a0) + (q : ℤ) * (1 - c.b1) + (r : ℤ) * (1 - c.a2) =
          ((m0 * QOf p q r : ℕ) : ℤ) := by
    intro hw01 hw101 hw121
    have hqm : 1 ≤ m ∧ (q : ℤ) ∣ m := by dsimp only [c, mkCubeParams] at hw01; split_ifs at hw01 with h <;> omega
    have hpm : 1 ≤ m - (q : ℤ) ∧ (p : ℤ) ∣ (m - (q : ℤ)) := by
      dsimp only [c, mkCubeParams] at hw101; split_ifs at hw101 with h <;> omega
    have hrm : 1 ≤ m - (q : ℤ) ∧ (r : ℤ) ∣ (m - (q : ℤ)) := by
      dsimp only [c, mkCubeParams] at hw121; split_ifs at hw121 with h <;> omega
    have hqm' : (q : ℤ) ∣ (m - (q : ℤ)) := dvd_sub hqm.2 (dvd_refl _)
    obtain ⟨hmK1, hmK2, hmK3⟩ := aux_pi2_mul_K_of_dvd_all tf hpm.1 hpm.2 hqm' hrm.2
    have hg1 : (Nat.gcd q r : ℤ) ∣ m := dvd_trans (Int.ofNat_dvd.2 (Nat.gcd_dvd_left q r)) hqm.2
    have hg2 : (Nat.gcd p r : ℤ) ∣ (m - (q : ℤ)) := dvd_trans (Int.ofNat_dvd.2 (Nat.gcd_dvd_left p r)) hpm.2
    have hg3 : (Nat.gcd p q : ℤ) ∣ m := dvd_trans (Int.ofNat_dvd.2 (Nat.gcd_dvd_right p q)) hqm.2
    have hpi1 := pi2_add_left q r hq hr (m - (q : ℤ)); rw [sub_add_cancel, if_pos ⟨hrm.1, hrm.2⟩] at hpi1
    have hpi3 := pi2_add_right p q hp hq (m - (q : ℤ)); rw [sub_add_cancel, if_pos ⟨hpm.1, hpm.2⟩] at hpi3
    have hk1 : pi2 q r (m - (q : ℤ)) + 1 = A + 1 - c.a0 := by
      dsimp only [c, mkCubeParams]; rw [if_pos hg1]; linarith
    have hk2 : pi2 p r (m - (q : ℤ)) + 1 = B + 2 - c.b1 := by
      dsimp only [c, mkCubeParams]; rw [if_pos hg2]; ring
    have hk3 : pi2 p q (m - (q : ℤ)) + 1 = C + 1 - c.a2 := by
      dsimp only [c, mkCubeParams]; rw [if_pos hg3]; linarith
    rw [hk1] at hmK1; rw [hk2] at hmK2; rw [hk3] at hmK3
    obtain ⟨m0, hm0, heq⟩ := aux_mul_Q_of_equal_K tf (A + 1 - c.a0) (B + 2 - c.b1) (C + 1 - c.a2) (m - (q : ℤ))
      hpm.1 hmK1 hmK2 hmK3
    refine ⟨m0, hm0, ?_⟩
    rw [← heq]; dsimp only [m]; ring
  have hQ1C8_2 : c.w02 = 1 → c.w102 = 1 → c.w112 = 1 →
      ∃ m0 : ℕ, 1 ≤ m0 ∧
        (n : ℤ) + (p : ℤ) * (1 - c.a0) + (q : ℤ) * (1 - c.a1) + (r : ℤ) * (1 - c.b2) =
          ((m0 * QOf p q r : ℕ) : ℤ) := by
    intro hw02 hw102 hw112
    have hrm : 1 ≤ m ∧ (r : ℤ) ∣ m := by dsimp only [c, mkCubeParams] at hw02; split_ifs at hw02 with h <;> omega
    have hpm : 1 ≤ m - (r : ℤ) ∧ (p : ℤ) ∣ (m - (r : ℤ)) := by
      dsimp only [c, mkCubeParams] at hw102; split_ifs at hw102 with h <;> omega
    have hqm : 1 ≤ m - (r : ℤ) ∧ (q : ℤ) ∣ (m - (r : ℤ)) := by
      dsimp only [c, mkCubeParams] at hw112; split_ifs at hw112 with h <;> omega
    have hrm' : (r : ℤ) ∣ (m - (r : ℤ)) := dvd_sub hrm.2 (dvd_refl _)
    obtain ⟨hmK1, hmK2, hmK3⟩ := aux_pi2_mul_K_of_dvd_all tf hpm.1 hpm.2 hqm.2 hrm'
    have hg1 : (Nat.gcd q r : ℤ) ∣ m := dvd_trans (Int.ofNat_dvd.2 (Nat.gcd_dvd_right q r)) hrm.2
    have hg2 : (Nat.gcd p r : ℤ) ∣ m := dvd_trans (Int.ofNat_dvd.2 (Nat.gcd_dvd_right p r)) hrm.2
    have hg3 : (Nat.gcd p q : ℤ) ∣ (m - (r : ℤ)) := dvd_trans (Int.ofNat_dvd.2 (Nat.gcd_dvd_left p q)) hpm.2
    have hpi1 := pi2_add_right q r hq hr (m - (r : ℤ)); rw [sub_add_cancel, if_pos ⟨hqm.1, hqm.2⟩] at hpi1
    have hpi2 := pi2_add_right p r hp hr (m - (r : ℤ)); rw [sub_add_cancel, if_pos ⟨hpm.1, hpm.2⟩] at hpi2
    have hk1 : pi2 q r (m - (r : ℤ)) + 1 = A + 1 - c.a0 := by
      dsimp only [c, mkCubeParams]; rw [if_pos hg1]; linarith
    have hk2 : pi2 p r (m - (r : ℤ)) + 1 = B + 1 - c.a1 := by
      dsimp only [c, mkCubeParams]; rw [if_pos hg2]; linarith
    have hk3 : pi2 p q (m - (r : ℤ)) + 1 = C + 2 - c.b2 := by
      dsimp only [c, mkCubeParams]; rw [if_pos hg3]; ring
    rw [hk1] at hmK1; rw [hk2] at hmK2; rw [hk3] at hmK3
    obtain ⟨m0, hm0, heq⟩ := aux_mul_Q_of_equal_K tf (A + 1 - c.a0) (B + 1 - c.a1) (C + 2 - c.b2) (m - (r : ℤ))
      hpm.1 hmK1 hmK2 hmK3
    refine ⟨m0, hm0, ?_⟩
    rw [← heq]; dsimp only [m]; ring
  refine
    { ha0 := ha0, ha1 := ha1, ha2 := ha2, hb0 := hb0, hb1 := hb1, hb2 := hb2
      hw00 := by dsimp only [c, mkCubeParams]; split_ifs <;> omega
      hw01 := by dsimp only [c, mkCubeParams]; split_ifs <;> omega
      hw02 := by dsimp only [c, mkCubeParams]; split_ifs <;> omega
      hw101 := by dsimp only [c, mkCubeParams]; split_ifs <;> omega
      hw102 := by dsimp only [c, mkCubeParams]; split_ifs <;> omega
      hw110 := by dsimp only [c, mkCubeParams]; split_ifs <;> omega
      hw112 := by dsimp only [c, mkCubeParams]; split_ifs <;> omega
      hw120 := by dsimp only [c, mkCubeParams]; split_ifs <;> omega
      hw121 := by dsimp only [c, mkCubeParams]; split_ifs <;> omega
      hvw3 := hvw3, hQ0 := hQ0
      hQ1_0 := by
        intro hw00 hw110 hw120 ha1e ha2e
        obtain ⟨m0, hm0, heq⟩ := hQ1C8_0 hw00 hw110 hw120
        by_contra hlt
        have hb0_c : c.b0 = 0 ∨ c.b0 = 1 := by omega
        rcases hb0_c with hb0e | hb0e <;>
          exact hnoQ_int _ (by rw [hb0e, ha1e, ha2e]; omega) (by rw [hb0e, ha1e, ha2e]; omega) m0 hm0 heq
      hQ1_1 := by
        intro hw01 hw101 hw121 ha0e ha2e
        obtain ⟨m0, hm0, heq⟩ := hQ1C8_1 hw01 hw101 hw121
        by_contra hlt
        have hb1_c : c.b1 = 0 ∨ c.b1 = 1 := by omega
        rcases hb1_c with hb1e | hb1e <;>
          exact hnoQ_int _ (by rw [hb1e, ha0e, ha2e]; omega) (by rw [hb1e, ha0e, ha2e]; omega) m0 hm0 heq
      hQ1_2 := by
        intro hw02 hw102 hw112 ha0e ha1e
        obtain ⟨m0, hm0, heq⟩ := hQ1C8_2 hw02 hw102 hw112
        by_contra hlt
        have hb2_c : c.b2 = 0 ∨ c.b2 = 1 := by omega
        rcases hb2_c with hb2e | hb2e <;>
          exact hnoQ_int _ (by rw [hb2e, ha0e, ha1e]; omega) (by rw [hb2e, ha0e, ha1e]; omega) m0 hm0 heq
      hC8_0 := by
        intro hw00 hw110 hw120 hb0e
        obtain ⟨m0, hm0, heq⟩ := hQ1C8_0 hw00 hw110 hw120
        by_contra hneg; push Not at hneg
        have h1 : c.a1 = 0 ∨ c.a1 = 1 := by omega
        have h2 : c.a2 = 0 ∨ c.a2 = 1 := by omega
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
          exact hnoQ_int _ (by rw [hb0e, h1, h2]; omega) (by rw [hb0e, h1, h2]; omega) m0 hm0 heq
      hC8_1 := by
        intro hw01 hw101 hw121 hb1e
        obtain ⟨m0, hm0, heq⟩ := hQ1C8_1 hw01 hw101 hw121
        by_contra hneg; push Not at hneg
        have h1 : c.a0 = 0 ∨ c.a0 = 1 := by omega
        have h2 : c.a2 = 0 ∨ c.a2 = 1 := by omega
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
          exact hnoQ_int _ (by rw [hb1e, h1, h2]; omega) (by rw [hb1e, h1, h2]; omega) m0 hm0 heq
      hC8_2 := by
        intro hw02 hw102 hw112 hb2e
        obtain ⟨m0, hm0, heq⟩ := hQ1C8_2 hw02 hw102 hw112
        by_contra hneg; push Not at hneg
        have h1 : c.a0 = 0 ∨ c.a0 = 1 := by omega
        have h2 : c.a1 = 0 ∨ c.a1 = 1 := by omega
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
          exact hnoQ_int _ (by rw [hb2e, h1, h2]; omega) (by rw [hb2e, h1, h2]; omega) m0 hm0 heq
      hC3_0a := by
        intro h1 h2; dsimp only [c, mkCubeParams] at h1 h2 ⊢
        split_ifs at h1 with hc1 <;> [skip; omega]; split_ifs at h2 with hc2 <;> [skip; omega]
        exact aux_C3 p q r hp hq hr m A hc1.1 hc1.2 hc2.1 hc2.2
      hC3_0b := by
        intro h1 h2; dsimp only [c, mkCubeParams] at h1 h2 ⊢
        split_ifs at h1 with hc1 <;> [skip; omega]; split_ifs at h2 with hc2 <;> [skip; omega]
        have h := aux_C3 p r q hp hr hq m A hc1.1 hc1.2 hc2.1 hc2.2
        rwa [Nat.gcd_comm r q, pi2_comm r q m, pi2_comm r q (m - (p : ℤ))] at h
      hC3_1a := by
        intro h1 h2; dsimp only [c, mkCubeParams] at h1 h2 ⊢
        split_ifs at h1 with hc1 <;> [skip; omega]; split_ifs at h2 with hc2 <;> [skip; omega]
        exact aux_C3 q p r hq hp hr m B hc1.1 hc1.2 hc2.1 hc2.2
      hC3_1b := by
        intro h1 h2; dsimp only [c, mkCubeParams] at h1 h2 ⊢
        split_ifs at h1 with hc1 <;> [skip; omega]; split_ifs at h2 with hc2 <;> [skip; omega]
        have h := aux_C3 q r p hq hr hp m B hc1.1 hc1.2 hc2.1 hc2.2
        rwa [Nat.gcd_comm r p, pi2_comm r p m, pi2_comm r p (m - (q : ℤ))] at h
      hC3_2a := by
        intro h1 h2; dsimp only [c, mkCubeParams] at h1 h2 ⊢
        split_ifs at h1 with hc1 <;> [skip; omega]; split_ifs at h2 with hc2 <;> [skip; omega]
        exact aux_C3 r p q hr hp hq m C hc1.1 hc1.2 hc2.1 hc2.2
      hC3_2b := by
        intro h1 h2; dsimp only [c, mkCubeParams] at h1 h2 ⊢
        split_ifs at h1 with hc1 <;> [skip; omega]; split_ifs at h2 with hc2 <;> [skip; omega]
        have h := aux_C3 r q p hr hq hp m C hc1.1 hc1.2 hc2.1 hc2.2
        rwa [Nat.gcd_comm q p, pi2_comm q p m, pi2_comm q p (m - (r : ℤ))] at h
      hC4_0 := by
        intro hb1e _ hw1 hw2; dsimp only [c, mkCubeParams] at hb1e hw1 hw2 ⊢
        split_ifs at hw1 with hc1 <;> [skip; omega]; split_ifs at hw2 with hc2 <;> [skip; omega]
        exact aux_C4 p q r hp hq hr (a0Of p q r) (b0Of p q r) (QOf p q r) (M0Of p q r) n tf.hQ_pos
          tf.hM0_1 tf.hM0_2 A B m hB_nn hA_hi' hB_lo' hb1e hc1.1 hc1.2 hc2.2
      hC4_1 := by
        intro hb0e _ hw1 hw2; dsimp only [c, mkCubeParams] at hb0e hw1 hw2 ⊢
        split_ifs at hw1 with hc1 <;> [skip; omega]; split_ifs at hw2 with hc2 <;> [skip; omega]
        exact aux_C4 q p r hq hp hr (b0Of p q r) (a0Of p q r) (QOf p q r) (M0Of p q r) n tf.hQ_pos
          tf.hM0_2 tf.hM0_1 B A m hA_nn hB_hi' hA_lo' hb0e hc1.1 hc1.2 hc2.2
      hC4_2 := by
        intro hb0e _ hw1 hw2; dsimp only [c, mkCubeParams] at hb0e hw1 hw2 ⊢
        split_ifs at hw1 with hc1 <;> [skip; omega]; split_ifs at hw2 with hc2 <;> [skip; omega]
        have hM2' : M0Of p q r = a0Of p q r * (r * q / Nat.gcd r q) := by
          rw [mul_comm r q, Nat.gcd_comm r q]; exact tf.hM0_1
        have hb0e' : (if (Nat.gcd r q : ℤ) ∣ (m - (p : ℤ)) then A + 1 else 0) - pi2 r q (m - (p : ℤ)) = 0 := by
          rwa [Nat.gcd_comm r q, pi2_comm r q]
        exact aux_C4 r p q hr hp hq (c0Of p q r) (a0Of p q r) (QOf p q r) (M0Of p q r) n tf.hQ_pos
          tf.hM0_3 hM2' C A m hA_nn hC_hi' hA_lo' hb0e' hc1.1 hc1.2 hc2.2
      hC5_0 := by
        intro hb0e hw; dsimp only [c, mkCubeParams] at hb0e hw ⊢
        rcases hw with hw1 | hw2
        · split_ifs at hw1 with hc <;> [skip; omega]
          exact aux_C5 p q r hp hq hr m A hc.1 (Or.inl hc.2) hb0e
        · split_ifs at hw2 with hc <;> [skip; omega]
          exact aux_C5 p q r hp hq hr m A hc.1 (Or.inr hc.2) hb0e
      hC5_1 := by
        intro hb1e hw; dsimp only [c, mkCubeParams] at hb1e hw ⊢
        rcases hw with hw1 | hw2
        · split_ifs at hw1 with hc <;> [skip; omega]
          exact aux_C5 q p r hq hp hr m B hc.1 (Or.inl hc.2) hb1e
        · split_ifs at hw2 with hc <;> [skip; omega]
          exact aux_C5 q p r hq hp hr m B hc.1 (Or.inr hc.2) hb1e
      hC5_2 := by
        intro hb2e hw; dsimp only [c, mkCubeParams] at hb2e hw ⊢
        rcases hw with hw1 | hw2
        · split_ifs at hw1 with hc <;> [skip; omega]
          exact aux_C5 r p q hr hp hq m C hc.1 (Or.inl hc.2) hb2e
        · split_ifs at hw2 with hc <;> [skip; omega]
          exact aux_C5 r p q hr hp hq m C hc.1 (Or.inr hc.2) hb2e
      hK1_t1 := hK1_t1, hK1_t2 := hK1_t2, hK2_t1 := hK2_t1, hK2_t2 := hK2_t2
      hK4_t1 := hK4_t1, hK4_t2 := hK4_t2, hK6_t := hK6_t, hK5_t := hK5_t, hK3_t := hK3_t }

/-- Cube containment bounds for the 6 middle sites n + d (d in {p, q, r, q+r, p+r, p+q}). -/
private lemma cube_containment_nonQ {p q r : ℕ} (tf : TripleFacts p q r) (n : ℕ) :
    let A := floorA p q r n
    let B := floorB p q r n
    let C := floorC p q r n
    (∀ d : ℕ, d ≤ p + r → floorA p q r (n + d) = A ∨ floorA p q r (n + d) = A + 1) ∧
    (∀ d : ℕ, d ≤ q + r → floorB p q r (n + d) = B ∨ floorB p q r (n + d) = B + 1) ∧
    (∀ d : ℕ, d ≤ q + r → floorC p q r (n + d) = C ∨ floorC p q r (n + d) = C + 1) ∧
    (floorA p q r (n + q + r) = A ∨ floorA p q r (n + q + r) = A + 1 ∨ floorA p q r (n + q + r) = A + 2) := by
  have hstep1 : ∀ (k d : ℕ), k * d < QOf p q r →
      ((k * (n + d) / QOf p q r : ℕ) : ℤ) = ((k * n / QOf p q r : ℕ) : ℤ) ∨
      ((k * (n + d) / QOf p q r : ℕ) : ℤ) = ((k * n / QOf p q r : ℕ) : ℤ) + 1 := by
    intro k d hlt
    have hlo : k * n / QOf p q r ≤ k * (n + d) / QOf p q r :=
      Nat.div_le_div_right (Nat.mul_le_mul_left k (Nat.le_add_right n d))
    have hhi : k * (n + d) / QOf p q r ≤ k * n / QOf p q r + 1 := by
      have h1 := Nat.lt_div_mul_add (a := k * n) tf.hQ_pos
      have h2 : k * (n + d) < (k * n / QOf p q r + 2) * QOf p q r := by
        have : k * (n + d) = k * n + k * d := mul_add k n d
        have : (k * n / QOf p q r + 2) * QOf p q r = (k * n / QOf p q r) * QOf p q r + QOf p q r + QOf p q r := by ring
        omega
      exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul tf.hQ_pos).2 h2)
    have : k * (n + d) / QOf p q r = k * n / QOf p q r ∨
        k * (n + d) / QOf p q r = k * n / QOf p q r + 1 := by omega
    rcases this with h | h
    · left; exact_mod_cast h
    · right; exact_mod_cast h
  have hpa : 0 < p * a0Of p q r := Nat.mul_pos tf.hp tf.ha0_pos
  have hqb : 0 < q * b0Of p q r := Nat.mul_pos tf.hq tf.hb0_pos
  have hrc : 0 < r * c0Of p q r := Nat.mul_pos tf.hr tf.hc0_pos
  have hK1_ge : r ≤ K1Of q r := by
    have : K1Of q r = r * (q / g1Of q r) := mul_div_gcd_eq_mul_div_left q r tf.hq
    rw [this]; exact Nat.le_mul_of_pos_right r (Nat.div_pos (Nat.le_of_dvd tf.hq (Nat.gcd_dvd_left q r)) tf.hg1_pos)
  have hK2_ge : r ≤ K2Of p r := by
    have : K2Of p r = r * (p / g2Of p r) := mul_div_gcd_eq_mul_div_left p r tf.hp
    rw [this]; exact Nat.le_mul_of_pos_right r (Nat.div_pos (Nat.le_of_dvd tf.hp (Nat.gcd_dvd_left p r)) tf.hg2_pos)
  have hK3_ge : q ≤ K3Of p q := by
    have : K3Of p q = q * (p / g3Of p q) := mul_div_gcd_eq_mul_div_left p q tf.hp
    rw [this]; exact Nat.le_mul_of_pos_right q (Nat.div_pos (Nat.le_of_dvd tf.hp (Nat.gcd_dvd_left p q)) tf.hg3_pos)
  have ha_lt : a0Of p q r * (p + r) < QOf p q r := by
    have hM : a0Of p q r * r ≤ M0Of p q r := by rw [tf.hM0_1]; exact Nat.mul_le_mul_left _ hK1_ge
    unfold QOf
    have : a0Of p q r * (p + r) = p * a0Of p q r + a0Of p q r * r := by ring
    omega
  have hb_lt : b0Of p q r * (q + r) < QOf p q r := by
    have hM : b0Of p q r * r ≤ M0Of p q r := by rw [tf.hM0_2]; exact Nat.mul_le_mul_left _ hK2_ge
    unfold QOf
    have : b0Of p q r * (q + r) = q * b0Of p q r + b0Of p q r * r := by ring
    omega
  have hc_lt : c0Of p q r * (q + r) < QOf p q r := by
    have hM : c0Of p q r * q ≤ M0Of p q r := by rw [tf.hM0_3]; exact Nat.mul_le_mul_left _ hK3_ge
    unfold QOf
    have : c0Of p q r * (q + r) = r * c0Of p q r + c0Of p q r * q := by ring
    omega
  refine ⟨fun d hd => hstep1 (a0Of p q r) d (lt_of_le_of_lt (Nat.mul_le_mul_left _ hd) ha_lt),
          fun d hd => hstep1 (b0Of p q r) d (lt_of_le_of_lt (Nat.mul_le_mul_left _ hd) hb_lt),
          fun d hd => hstep1 (c0Of p q r) d (lt_of_le_of_lt (Nat.mul_le_mul_left _ hd) hc_lt), ?_⟩
  have ⟨haL, _, _, _, _, _, _, _, _⟩ := L_mul_bounds tf
  have haqr : a0Of p q r * (q + r) < 2 * QOf p q r :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega : q + r ≤ p + q + r)) haL
  have hlo : a0Of p q r * n / QOf p q r ≤ a0Of p q r * (n + q + r) / QOf p q r :=
    Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))
  have hhi : a0Of p q r * (n + q + r) / QOf p q r ≤ a0Of p q r * n / QOf p q r + 2 := by
    have h1 := Nat.lt_div_mul_add (a := a0Of p q r * n) tf.hQ_pos
    have h2 : a0Of p q r * (n + q + r) < (a0Of p q r * n / QOf p q r + 3) * QOf p q r := by
      have : a0Of p q r * (n + q + r) = a0Of p q r * n + a0Of p q r * (q + r) := by ring
      have : (a0Of p q r * n / QOf p q r + 3) * QOf p q r =
          (a0Of p q r * n / QOf p q r) * QOf p q r + QOf p q r + 2 * QOf p q r := by ring
      omega
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul tf.hQ_pos).2 h2)
  unfold floorA
  have hcases : a0Of p q r * (n + q + r) / QOf p q r = a0Of p q r * n / QOf p q r ∨
      a0Of p q r * (n + q + r) / QOf p q r = a0Of p q r * n / QOf p q r + 1 ∨
      a0Of p q r * (n + q + r) / QOf p q r = a0Of p q r * n / QOf p q r + 2 := by omega
  rcases hcases with h | h | h
  · left; exact_mod_cast h
  · right; left; exact_mod_cast h
  · right; right; exact_mod_cast h

/-- Handle the unique non-cube exception floorA(n + q + r) = floorA(n) + 2:
    either M_val(n + q + r) is still attained inside v0 + {0, 1}^3, or branch q wins directly! -/
private lemma nonQ_A2_exception {p q r : ℕ} (tf : TripleFacts p q r) {n : ℕ} (hn : 1 ≤ n)
    (hnoQ : ∀ x : ℕ, n ≤ x → x ≤ n + (p + q + r) → ¬ (QOf p q r ∣ x))
    (hA2 : floorA p q r (n + q + r) = floorA p q r n + 2) :
    (∃ t0 t1 t2 : ℤ, (t0 = 0 ∨ t0 = 1) ∧ (t1 = 0 ∨ t1 = 1) ∧ (t2 = 0 ∨ t2 = 1) ∧
      M_val p q r (n + q + r) = F_obj p q r ((n + q + r : ℕ) : ℤ)
        (floorA p q r n + t0) (floorB p q r n + t1) (floorC p q r n + t2)) ∨
    (M_val p q r (n + p + q + r) + M_val p q r n ≤
      M_val p q r (n + q) + M_val p q r (n + p + r)) := by
  set Q := QOf p q r
  set a0 := a0Of p q r
  set b0 := b0Of p q r
  set c0 := c0Of p q r
  set A := floorA p q r n
  set B := floorB p q r n
  set C := floorC p q r n
  set C2 := floorC p q r (n + q + r)
  have hQ_pos : 0 < Q := tf.hQ_pos
  have hM_eq : ∀ x : ℕ, n ≤ x → x ≤ n + (p + q + r) →
      M_val p q r x = F_obj p q r (x : ℤ) (floorA p q r x) (floorB p q r x) (floorC p q r x) := by
    intro x h1 h2; unfold M_val; rw [if_neg (hnoQ x h1 h2)]; ring
  have hQaqr : Q < a0 * (q + r) := by
    have h1 := Nat.lt_div_mul_add (a := a0 * n) hQ_pos
    have h2 := Nat.mul_div_le (a0 * (n + q + r)) Q
    have hA2n : a0 * (n + q + r) / Q = a0 * n / Q + 2 := by
      dsimp only [A] at hA2; unfold floorA at hA2; exact_mod_cast hA2
    rw [hA2n] at h2
    have : a0 * (n + q + r) = a0 * n + a0 * (q + r) := by ring
    have : Q * (a0 * n / Q + 2) = (a0 * n / Q) * Q + Q + Q := by ring
    omega
  have ⟨_, _, _, hA_imp, _, _, _, _, _⟩ := L_mul_bounds tf
  have ⟨hg1_q, hK1_r⟩ := hA_imp (by
    have hQaqr' : QOf p q r < a0Of p q r * (q + r) := hQaqr
    have : a0Of p q r * (q + r) ≤ a0Of p q r * (p + q + r) := Nat.mul_le_mul_left _ (by omega)
    omega)
  have hq_dvd_r : q ∣ r := by rw [← hg1_q]; exact Nat.gcd_dvd_right q r
  have hg3_b0 : g3Of p q = 1 ∧ b0 = 1 := by
    have h := tf.hq_eq; rw [hg1_q] at h
    have h1 : q * (g3Of p q * b0) = q * 1 := by linarith
    exact mul_eq_one.1 (Nat.eq_of_mul_eq_mul_left tf.hq h1)
  have hg3_1 : g3Of p q = 1 := hg3_b0.1
  have hb0_1 : b0 = 1 := hg3_b0.2
  have hB_const : ∀ d : ℕ, d ≤ p + q + r → floorB p q r (n + d) = B := by
    intro d hd
    dsimp only [B]; unfold floorB
    change ((b0 * (n + d) / Q : ℕ) : ℤ) = ((b0 * n / Q : ℕ) : ℤ)
    rw [hb0_1, one_mul, one_mul]
    suffices h : (n + d) / Q = n / Q by exact_mod_cast h
    have hle : n / Q ≤ (n + d) / Q := Nat.div_le_div_right (Nat.le_add_right n d)
    by_contra hne
    have hlt : n / Q < (n + d) / Q := lt_of_le_of_ne hle (Ne.symm hne)
    set m0 := (n + d) / Q
    have h1 : n < m0 * Q := by
      have := Nat.lt_div_mul_add (a := n) hQ_pos
      have : (n / Q + 1) * Q ≤ m0 * Q := Nat.mul_le_mul_right Q hlt
      linarith
    have h2 : m0 * Q ≤ n + d := by rw [mul_comm]; exact Nat.mul_div_le (n + d) Q
    exact hnoQ (m0 * Q) (by omega) (by omega) (dvd_mul_left Q m0)
  have hB2 : floorB p q r (n + q + r) = B := by
    have := hB_const (q + r) (by omega); rwa [show n + (q + r) = n + q + r by omega] at this
  have hC2_cases : C2 = C ∨ C2 = C + 1 := by
    have h := (cube_containment_nonQ tf n).2.2.1 (q + r) (le_refl _)
    rwa [show n + (q + r) = n + q + r by omega] at h
  set m2 : ℤ := ((n + q + r : ℕ) : ℤ) - (p : ℤ) * (A + 2) - (q : ℤ) * B - (r : ℤ) * C2
  by_cases hsub : ¬ ((q : ℤ) ∣ m2) ∨ m2 ≤ (r : ℤ) * (A + 3)
  · left
    have hstep_ge : 0 ≤ F_obj p q r ((n + q + r : ℕ) : ℤ) (A + 2) B C2 -
        F_obj p q r ((n + q + r : ℕ) : ℤ) (A + 1) B C2 := by
      have hs := F_step_A p q r tf.hp tf.hq tf.hr ((n + q + r : ℕ) : ℤ) (A + 1) B C2
      rw [show A + 1 + 1 = A + 2 by ring] at hs
      change F_obj p q r ((n + q + r : ℕ) : ℤ) (A + 2) B C2 -
          F_obj p q r ((n + q + r : ℕ) : ℤ) (A + 1) B C2 =
        (if (g1Of q r : ℤ) ∣ m2 then A + 2 else 0) - pi2 q r m2 at hs
      rw [hs, hg1_q]
      rcases hsub with hnd | hle
      · rw [if_neg hnd, pi2_eq_zero_of_not_dvd_gcd q r tf.hq tf.hr (by change ¬ ((g1Of q r : ℤ) ∣ m2); rwa [hg1_q])]
        norm_num
      · by_cases hqdiv : (q : ℤ) ∣ m2
        · rw [if_pos hqdiv]
          by_cases hm2_pos : 1 ≤ m2
          · rw [pi2_eq_of_dvd q r tf.hq tf.hr hm2_pos (Or.inl hqdiv)]
            change 0 ≤ A + 2 - (((m2 - 1).toNat / K1Of q r : ℕ) : ℤ)
            rw [hK1_r]
            have hAnn : 0 ≤ A := Int.natCast_nonneg _
            have hlt_nat : (m2 - 1).toNat < r * (A + 3).toNat := by
              have hcast : ((r * (A + 3).toNat : ℕ) : ℤ) = (r : ℤ) * (A + 3) := by
                push_cast; rw [Int.toNat_of_nonneg (by omega)]
              omega
            have hdiv_lt : (m2 - 1).toNat / r < (A + 3).toNat :=
              (Nat.div_lt_iff_lt_mul tf.hr).2 (by rw [mul_comm]; exact hlt_nat)
            omega
          · rw [pi2_eq_zero_of_le q r (by omega)]
            have hAnn : 0 ≤ A := Int.natCast_nonneg _; omega
        · rw [if_neg hqdiv, pi2_eq_zero_of_not_dvd_gcd q r tf.hq tf.hr (by change ¬ ((g1Of q r : ℤ) ∣ m2); rwa [hg1_q])]
          norm_num
    have hM_eq2 : M_val p q r (n + q + r) = F_obj p q r ((n + q + r : ℕ) : ℤ) (A + 2) B C2 := by
      rw [hM_eq (n + q + r) (by omega) (by omega), hA2, hB2]
    have hM_le1 := M_val_le_F tf (n := n + q + r) (by omega) (A + 1) B C2
    have hM_eq1 : M_val p q r (n + q + r) = F_obj p q r ((n + q + r : ℕ) : ℤ) (A + 1) B C2 := by linarith
    rcases hC2_cases with hC0 | hC1
    · exact ⟨1, 0, 0, Or.inr rfl, Or.inl rfl, Or.inl rfl, by simpa [hC0] using hM_eq1⟩
    · exact ⟨1, 0, 1, Or.inr rfl, Or.inl rfl, Or.inr rfl, by simpa [hC1] using hM_eq1⟩
  · right
    push Not at hsub
    obtain ⟨hq_m2, hm2_gt⟩ := hsub
    have h2q_le_r : 2 * q ≤ r := by
      obtain ⟨k, hk⟩ := hq_dvd_r
      have hk2 : 2 ≤ k := by
        have := tf.hqr
        by_contra hlt
        have : k = 0 ∨ k = 1 := by omega
        rcases this with rfl | rfl <;> omega
      have := Nat.mul_le_mul_left q hk2; linarith
    have hQ_def : (Q : ℤ) = (p : ℤ) * (a0 : ℤ) + (q : ℤ) + (r : ℤ) * (c0 : ℤ) + (a0 : ℤ) * (r : ℤ) := by
      have hb0_1' : b0Of p q r = 1 := hb0_1
      dsimp only [Q, a0, c0]; unfold QOf; rw [hb0_1', tf.hM0_1, hK1_r]; push_cast; ring
    have ha0_ge2 : 2 ≤ a0 := by
      by_contra hlt
      have ha01 : a0 = 1 := by have := tf.ha0_pos; omega
      have h1 : (Q : ℤ) < (a0 : ℤ) * ((q : ℤ) + (r : ℤ)) := by exact_mod_cast hQaqr
      rw [ha01, Nat.cast_one, one_mul] at h1
      rw [hQ_def, ha01] at h1
      have : (0 : ℤ) < (r : ℤ) * (c0 : ℤ) := by exact_mod_cast Nat.mul_pos tf.hr tf.hc0_pos
      have := tf.hp; omega
    have hq_ge3 : 3 ≤ q := by
      have hp_ge2 : 2 ≤ p := by
        have h1 := tf.hp_eq
        have h2 : a0 ≤ p := by
          rw [← h1]; exact Nat.le_mul_of_pos_left a0 (Nat.mul_pos tf.hg2_pos tf.hg3_pos)
        omega
      have := tf.hpq; omega
    set E_A : ℤ := (a0 : ℤ) * ((n + q + r : ℕ) : ℤ) - (Q : ℤ) * (A + 2)
    set E_B : ℤ := ((n + q + r : ℕ) : ℤ) - (Q : ℤ) * B
    set E_C : ℤ := (c0 : ℤ) * ((n + q + r : ℕ) : ℤ) - (Q : ℤ) * C2
    have hEA_lt : E_A < (a0 : ℤ) * ((q : ℤ) + (r : ℤ)) - (Q : ℤ) := by
      have ⟨hAlo, _⟩ := floor_mul_bounds hQ_pos a0 n
      have hcast : ((n + q + r : ℕ) : ℤ) = (n : ℤ) + (q : ℤ) + (r : ℤ) := by push_cast; ring
      dsimp only [E_A, A]; unfold floorA; rw [hcast]; linarith
    have hEB_lt : E_B < (Q : ℤ) := by
      have ⟨hBlo, _⟩ := floor_mul_bounds hQ_pos b0 (n + q + r)
      have hB2' : ((b0 * (n + q + r) / Q : ℕ) : ℤ) = B := hB2
      rw [hB2', hb0_1, Nat.cast_one, one_mul] at hBlo
      dsimp only [E_B]; linarith
    have hEC_lt : E_C < (Q : ℤ) := by
      have ⟨hClo, _⟩ := floor_mul_bounds hQ_pos c0 (n + q + r)
      dsimp only [E_C, C2]; unfold floorC; linarith
    have hlin : (Q : ℤ) * (m2 - (r : ℤ) * (A + 2)) =
        ((p : ℤ) + (r : ℤ)) * E_A + (q : ℤ) * E_B + (r : ℤ) * E_C := by
      dsimp only [m2, E_A, E_B, E_C]; rw [hQ_def]; ring
    have hpr_EA : ((p : ℤ) + (r : ℤ)) * E_A <
        (Q : ℤ) * ((q : ℤ) - (p : ℤ)) - ((q : ℤ) + (r : ℤ)) * ((q : ℤ) + (r : ℤ) * (c0 : ℤ)) := by
      have hpos : (0 : ℤ) < (p : ℤ) + (r : ℤ) := by omega
      have h1 := mul_lt_mul_of_pos_left hEA_lt hpos
      have hid : ((p : ℤ) + (r : ℤ)) * ((a0 : ℤ) * ((q : ℤ) + (r : ℤ)) - (Q : ℤ)) =
          (Q : ℤ) * ((q : ℤ) - (p : ℤ)) - ((q : ℤ) + (r : ℤ)) * ((q : ℤ) + (r : ℤ) * (c0 : ℤ)) := by
        rw [hQ_def]; ring
      linarith
    have hq_EB : (q : ℤ) * E_B < (Q : ℤ) * (q : ℤ) := by
      have := mul_lt_mul_of_pos_left hEB_lt (show (0 : ℤ) < (q : ℤ) by exact_mod_cast tf.hq)
      linarith
    have hC2_eq : C2 = C := by
      rcases hC2_cases with hC0 | hC1
      · exact hC0
      · exfalso
        have hEC_lt1 : E_C < (c0 : ℤ) * ((q : ℤ) + (r : ℤ)) := by
          have ⟨hClo, _⟩ := floor_mul_bounds hQ_pos c0 n
          have hcast : ((n + q + r : ℕ) : ℤ) = (n : ℤ) + (q : ℤ) + (r : ℤ) := by push_cast; ring
          dsimp only [E_C]; rw [hC1, hcast]; dsimp only [C]; unfold floorC; linarith
        have hr_EC : (r : ℤ) * E_C < (r : ℤ) * ((c0 : ℤ) * ((q : ℤ) + (r : ℤ))) :=
          mul_lt_mul_of_pos_left hEC_lt1 (by exact_mod_cast tf.hr)
        have hQ_sum : (Q : ℤ) * (m2 - (r : ℤ) * (A + 2)) < (Q : ℤ) * (r : ℤ) := by
          have h1 : ((q : ℤ) + (r : ℤ)) * ((q : ℤ) + (r : ℤ) * (c0 : ℤ)) =
              (q : ℤ) * ((q : ℤ) + (r : ℤ)) + (r : ℤ) * ((c0 : ℤ) * ((q : ℤ) + (r : ℤ))) := by ring
          have h2 : (0 : ℤ) < (q : ℤ) * ((q : ℤ) + (r : ℤ)) :=
            mul_pos (by exact_mod_cast tf.hq) (by have := tf.hq; have := tf.hr; omega)
          have h3 : (Q : ℤ) * (2 * (q : ℤ) - (p : ℤ)) < (Q : ℤ) * (r : ℤ) :=
            mul_lt_mul_of_pos_left (by have := tf.hp; omega) (by exact_mod_cast hQ_pos)
          linarith
        have hm2_lt : m2 - (r : ℤ) * (A + 2) < (r : ℤ) :=
          lt_of_mul_lt_mul_left hQ_sum (Int.natCast_nonneg Q)
        linarith
    have hm2_eq : m2 = (r : ℤ) * (A + 3) + (q : ℤ) := by
      have hr_EC : (r : ℤ) * E_C < (Q : ℤ) * (r : ℤ) := by
        have := mul_lt_mul_of_pos_left hEC_lt (show (0 : ℤ) < (r : ℤ) by exact_mod_cast tf.hr)
        linarith
      have hpos2 : (0 : ℤ) < ((q : ℤ) + (r : ℤ)) * ((q : ℤ) + (r : ℤ) * (c0 : ℤ)) :=
        mul_pos (by have := tf.hq; have := tf.hr; omega)
          (add_pos (by exact_mod_cast tf.hq) (mul_pos (by exact_mod_cast tf.hr) (by exact_mod_cast tf.hc0_pos)))
      have hQ_lt : (Q : ℤ) * (m2 - (r : ℤ) * (A + 2)) < (Q : ℤ) * ((r : ℤ) + 2 * (q : ℤ) - (p : ℤ)) := by
        linarith
      have hm2_lt : m2 - (r : ℤ) * (A + 2) < (r : ℤ) + 2 * (q : ℤ) - (p : ℤ) :=
        lt_of_mul_lt_mul_left hQ_lt (Int.natCast_nonneg Q)
      have hqd : (q : ℤ) ∣ (m2 - (r : ℤ) * (A + 3)) :=
        dvd_sub hq_m2 (dvd_mul_of_dvd_left (Int.ofNat_dvd.2 hq_dvd_r) _)
      obtain ⟨k, hk⟩ := hqd
      have hk1 : k = 1 := by
        have hgt0 : 0 < (q : ℤ) * k := by linarith
        have hlt2 : (q : ℤ) * k < (q : ℤ) * 2 := by have := tf.hp; linarith
        have h1 : 0 < k := pos_of_mul_pos_right hgt0 (Int.natCast_nonneg q)
        have h2 : k < 2 := lt_of_mul_lt_mul_left hlt2 (Int.natCast_nonneg q)
        omega
      rw [hk1, mul_one] at hk; linarith
    set m_star : ℤ := (n : ℤ) - (p : ℤ) * (A + 1) - (q : ℤ) * B - (r : ℤ) * C
    have hm_star_eq : m_star = (r : ℤ) * (A + 2) + (p : ℤ) := by
      have hcast : ((n + q + r : ℕ) : ℤ) = (n : ℤ) + (q : ℤ) + (r : ℤ) := by push_cast; ring
      dsimp only [m2] at hm2_eq; rw [hcast, hC2_eq] at hm2_eq
      dsimp only [m_star]; linarith
    have hq_ndvd_p : ¬ ((q : ℤ) ∣ (p : ℤ)) := by
      intro hd; have := Int.le_of_dvd (by exact_mod_cast tf.hp) hd; have := tf.hpq; omega
    have hq_ndvd_2p : ¬ ((q : ℤ) ∣ (2 * (p : ℤ))) := by
      intro hd
      have hcop : IsCoprime (q : ℤ) (p : ℤ) := by
        have : Nat.Coprime q p := by rw [Nat.Coprime, Nat.gcd_comm]; exact hg3_1
        exact this.isCoprime
      have hd2 : (q : ℤ) ∣ 2 := hcop.dvd_of_dvd_mul_right hd
      have := Int.le_of_dvd (by norm_num) hd2; omega
    have hq_ndvd_mstar : ¬ ((q : ℤ) ∣ m_star) := by
      rw [hm_star_eq]; intro hd
      have h1 : (q : ℤ) ∣ (r : ℤ) * (A + 2) := dvd_mul_of_dvd_left (Int.ofNat_dvd.2 hq_dvd_r) _
      exact hq_ndvd_p ((dvd_add_right h1).1 hd)
    have hq_ndvd_mstar_q : ¬ ((q : ℤ) ∣ (m_star + (q : ℤ))) := by
      rwa [dvd_add_left (dvd_refl (q : ℤ))]
    have hq_ndvd_mstar_pr : ¬ ((q : ℤ) ∣ (m_star + (p : ℤ) + (r : ℤ))) := by
      rw [hm_star_eq]; intro hd
      have h1 : (q : ℤ) ∣ (r : ℤ) * (A + 3) := dvd_mul_of_dvd_left (Int.ofNat_dvd.2 hq_dvd_r) _
      have hrw : (r : ℤ) * (A + 2) + (p : ℤ) + (p : ℤ) + (r : ℤ) = (r : ℤ) * (A + 3) + 2 * (p : ℤ) := by ring
      rw [hrw] at hd
      exact hq_ndvd_2p ((dvd_add_right h1).1 hd)
    have hstep_zero : ∀ x : ℤ, ¬ ((q : ℤ) ∣ (x - (p : ℤ) * (A + 1) - (q : ℤ) * B - (r : ℤ) * C)) →
        F_obj p q r x (A + 1) B C = F_obj p q r x A B C := by
      intro x hnd
      have hs := F_step_A p q r tf.hp tf.hq tf.hr x A B C
      have hnd' : ¬ ((Nat.gcd q r : ℤ) ∣ (x - (p : ℤ) * (A + 1) - (q : ℤ) * B - (r : ℤ) * C)) := by
        change ¬ ((g1Of q r : ℤ) ∣ _); rwa [hg1_q]
      rw [if_neg hnd', pi2_eq_zero_of_not_dvd_gcd q r tf.hq tf.hr hnd'] at hs; linarith
    have hMn : M_val p q r n = F_obj p q r (n : ℤ) (A + 1) B C := by
      rw [hM_eq n (le_refl _) (by omega), hstep_zero (n : ℤ) hq_ndvd_mstar]
    have hC_q : floorC p q r (n + q) = C := by
      have h1 : C ≤ floorC p q r (n + q) := by
        dsimp only [C]; unfold floorC; exact_mod_cast Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))
      have h2 : floorC p q r (n + q) ≤ C2 := by
        dsimp only [C2]; unfold floorC; exact_mod_cast Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))
      omega
    have hC_pr : floorC p q r (n + p + r) = C := by
      have h1 : C ≤ floorC p q r (n + p + r) := by
        dsimp only [C]; unfold floorC; exact_mod_cast Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))
      have h2 : floorC p q r (n + p + r) ≤ C2 := by
        have := tf.hpq
        dsimp only [C2]; unfold floorC; exact_mod_cast Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))
      omega
    have hMq : M_val p q r (n + q) = F_obj p q r ((n : ℤ) + (q : ℤ)) (A + 1) B C := by
      rw [hM_eq (n + q) (by omega) (by omega), hB_const q (by omega), hC_q,
          show ((n + q : ℕ) : ℤ) = (n : ℤ) + (q : ℤ) by push_cast; ring]
      have hAq := (cube_containment_nonQ tf n).1 q (by have := tf.hqr; omega)
      rcases hAq with h0 | h1
      · rw [h0]; symm; exact hstep_zero ((n : ℤ) + (q : ℤ)) (by
          have : (n : ℤ) + (q : ℤ) - (p : ℤ) * (A + 1) - (q : ℤ) * B - (r : ℤ) * C = m_star + (q : ℤ) := by
            dsimp only [m_star]; ring
          rwa [this])
      · rw [h1]
    have hMpr : M_val p q r (n + p + r) = F_obj p q r ((n : ℤ) + (p : ℤ) + (r : ℤ)) (A + 1) B C := by
      rw [hM_eq (n + p + r) (by omega) (by omega),
          show floorB p q r (n + p + r) = B by
            have := hB_const (p + r) (by omega); rwa [show n + (p + r) = n + p + r by omega] at this,
          hC_pr, show ((n + p + r : ℕ) : ℤ) = (n : ℤ) + (p : ℤ) + (r : ℤ) by push_cast; ring]
      have hApr : floorA p q r (n + p + r) = A ∨ floorA p q r (n + p + r) = A + 1 := by
        have := (cube_containment_nonQ tf n).1 (p + r) (le_refl _)
        rwa [show n + (p + r) = n + p + r by omega] at this
      rcases hApr with h0 | h1
      · rw [h0]; symm; exact hstep_zero ((n : ℤ) + (p : ℤ) + (r : ℤ)) (by
          have : (n : ℤ) + (p : ℤ) + (r : ℤ) - (p : ℤ) * (A + 1) - (q : ℤ) * B - (r : ℤ) * C =
              m_star + (p : ℤ) + (r : ℤ) := by dsimp only [m_star]; ring
          rwa [this])
      · rw [h1]
    have hML : M_val p q r (n + p + q + r) ≤ F_obj p q r ((n : ℤ) + (p : ℤ) + (q : ℤ) + (r : ℤ)) (A + 1) B C := by
      have h := M_val_le_F tf (n := n + p + q + r) (by omega) (A + 1) B C
      rwa [show ((n + p + q + r : ℕ) : ℤ) = (n : ℤ) + (p : ℤ) + (q : ℤ) + (r : ℤ) by push_cast; ring] at h
    have hquad := F_quad_same_q p q r (n : ℤ) (A + 1) B C
    have hpi1 := pi3_add_q p q r tf.hp tf.hq tf.hr (m_star + (p : ℤ) + (r : ℤ))
    rw [show m_star + (p : ℤ) + (r : ℤ) + (q : ℤ) = m_star + (p : ℤ) + (q : ℤ) + (r : ℤ) by ring] at hpi1
    have hpi2 := pi3_add_q p q r tf.hp tf.hq tf.hr m_star
    have hpi3 := pi2_add_left p r tf.hp tf.hr m_star
    have hpi4 := pi2_add_right p r tf.hp tf.hr (m_star + (p : ℤ))
    have hr_ndvd : ¬ ((r : ℤ) ∣ m_star) := fun hd => hq_ndvd_mstar (dvd_trans (Int.ofNat_dvd.2 hq_dvd_r) hd)
    have hp_ndvd : ¬ ((p : ℤ) ∣ (m_star + (p : ℤ))) := by
      intro hd
      have hpm : (p : ℤ) ∣ ((r : ℤ) * (A + 2)) := by
        rw [hm_star_eq] at hd
        have hrw : (r : ℤ) * (A + 2) + (p : ℤ) + (p : ℤ) = (r : ℤ) * (A + 2) + (p : ℤ) * 2 := by ring
        rw [hrw] at hd
        exact (dvd_add_left (dvd_mul_right (p : ℤ) 2)).1 hd
      have hAnn : 0 ≤ A := Int.natCast_nonneg _
      have hpm_nat : p ∣ r * (A + 2).toNat := by
        have hcast : ((r * (A + 2).toNat : ℕ) : ℤ) = (r : ℤ) * (A + 2) := by
          push_cast; rw [Int.toNat_of_nonneg (by omega)]
        rw [← hcast] at hpm; exact Int.ofNat_dvd.1 hpm
      have hp_form : p = g2Of p r * a0 := by have := tf.hp_eq; rw [hg3_1, mul_one] at this; exact this.symm
      have hr_form : r = g2Of p r * (q * c0) := by have := tf.hr_eq; rw [hg1_q] at this; linarith
      have ha0_dvd : a0 ∣ (q * c0) * (A + 2).toNat := by
        obtain ⟨k, hk⟩ := hpm_nat
        refine ⟨k, Nat.eq_of_mul_eq_mul_left tf.hg2_pos ?_⟩
        calc g2Of p r * ((q * c0) * (A + 2).toNat)
            = (g2Of p r * (q * c0)) * (A + 2).toNat := by ring
          _ = r * (A + 2).toNat := congrArg (· * (A + 2).toNat) hr_form.symm
          _ = p * k := hk
          _ = (g2Of p r * a0) * k := congrArg (· * k) hp_form
          _ = g2Of p r * (a0 * k) := by ring
      have hcop_a0_q : Nat.Coprime a0 q := by
        have h1 : Nat.Coprime p q := hg3_1
        exact h1.coprime_dvd_left ⟨g2Of p r, hp_form.trans (mul_comm _ _)⟩
      have hcop_a0_qc : Nat.Coprime a0 (q * c0) := hcop_a0_q.mul_right tf.hcop_ac
      have ha0_A2 : a0 ∣ (A + 2).toNat := hcop_a0_qc.dvd_of_dvd_mul_left ha0_dvd
      obtain ⟨m0, hm0_eq⟩ := ha0_A2
      rw [mul_comm a0 m0] at hm0_eq
      have hm0_pos : 1 ≤ m0 := by
        by_contra h0; have : m0 = 0 := by omega
        rw [this, zero_mul] at hm0_eq; omega
      have hA2_nat_eq : (A + 2).toNat = a0 * n / Q + 2 := by
        have hcast : A + 2 = ((a0 * n / Q + 2 : ℕ) : ℤ) := by
          dsimp only [A, a0, Q]; unfold floorA; push_cast; ring
        rw [hcast, Int.toNat_natCast]
      have hA2_nat : a0 * (n + q + r) / Q = m0 * a0 := by
        have h1 : a0 * (n + q + r) / Q = a0 * n / Q + 2 := by
          dsimp only [A] at hA2; unfold floorA at hA2; exact_mod_cast hA2
        omega
      have hlo_Q : n < m0 * Q := by
        have h1 := Nat.lt_div_mul_add (a := a0 * n) hQ_pos
        have h2 : a0 * n / Q + 2 = m0 * a0 := by omega
        have h3 : a0 * n < a0 * (m0 * Q) := by
          have hlt1 : (a0 * n / Q + 1) * Q < (m0 * a0) * Q :=
            Nat.mul_lt_mul_of_pos_right (show a0 * n / Q + 1 < m0 * a0 by omega) hQ_pos
          have hrew1 : (a0 * n / Q + 1) * Q = a0 * n / Q * Q + Q := by ring
          have hrew2 : (m0 * a0) * Q = a0 * (m0 * Q) := by ring
          omega
        exact (Nat.mul_lt_mul_left tf.ha0_pos).1 h3
      have hhi_Q : m0 * Q ≤ n + q + r := by
        have h1 := Nat.mul_div_le (a0 * (n + q + r)) Q
        rw [hA2_nat] at h1
        have h2 : a0 * (m0 * Q) ≤ a0 * (n + q + r) := by linarith
        exact Nat.le_of_mul_le_mul_left h2 tf.ha0_pos
      exact hnoQ (m0 * Q) (by omega) (by omega) (dvd_mul_left Q m0)
    rw [if_neg (fun h => hr_ndvd h.2)] at hpi3
    rw [if_neg (fun h => hp_ndvd h.2)] at hpi4
    rw [hMn, hMq, hMpr]
    change M_val p q r (n + p + q + r) + F_obj p q r (n : ℤ) (A + 1) B C ≤
      F_obj p q r ((n : ℤ) + (q : ℤ)) (A + 1) B C + F_obj p q r ((n : ℤ) + (p : ℤ) + (r : ℤ)) (A + 1) B C
    have hq' : F_obj p q r ((n : ℤ) + (p : ℤ) + (q : ℤ) + (r : ℤ)) (A + 1) B C + F_obj p q r (n : ℤ) (A + 1) B C -
        F_obj p q r ((n : ℤ) + (q : ℤ)) (A + 1) B C - F_obj p q r ((n : ℤ) + (p : ℤ) + (r : ℤ)) (A + 1) B C =
        pi3 p q r (m_star + (p : ℤ) + (q : ℤ) + (r : ℤ)) + pi3 p q r m_star -
        pi3 p q r (m_star + (q : ℤ)) - pi3 p q r (m_star + (p : ℤ) + (r : ℤ)) := hquad
    linarith

/-- All 13 lower bounds on G7 at any non-Q-window base point n. -/
private lemma nonQ_site7_bounds {p q r : ℕ} (tf : TripleFacts p q r) {n : ℕ} (hn : 1 ≤ n)
    (hm_ge1 : 1 ≤ (n : ℤ) - (p : ℤ) * floorA p q r n - (q : ℤ) * floorB p q r n - (r : ℤ) * floorC p q r n) :
    let c := mkCubeParams p q r n
    let G7 := (mkCubeDefects p q r n).G7
    c.a0 ≤ G7 ∧ c.a1 ≤ G7 ∧ c.a2 ≤ G7 ∧
    c.a1 + c.a2 - c.w00 ≤ G7 ∧ c.a0 + c.a2 - c.w01 ≤ G7 ∧ c.a0 + c.a1 - c.w02 ≤ G7 ∧
    c.a0 + c.a1 + c.a2 - c.w00 - c.w01 - c.w02 ≤ G7 ∧
    c.a1 - (c.b0 + 1) + c.w120 ≤ G7 ∧
    c.a0 - (c.b1 + 1) + c.w121 ≤ G7 ∧
    c.a0 - (c.b2 + 1) + c.w112 ≤ G7 ∧
    c.a1 + c.a2 - c.w00 - (c.b0 + 1) + c.w120 + c.w110 ≤ G7 ∧
    c.a0 + c.a2 - c.w01 - (c.b1 + 1) + c.w121 + c.w101 ≤ G7 ∧
    c.a0 + c.a1 - c.w02 - (c.b2 + 1) + c.w112 + c.w102 ≤ G7 := by
  have hp := tf.hp; have hq := tf.hq; have hr := tf.hr
  set A := floorA p q r n
  set B := floorB p q r n
  set C := floorC p q r n
  set c := mkCubeParams p q r n
  set G7 := (mkCubeDefects p q r n).G7
  have hbnd7 : ∀ t0 t1 t2 : ℤ,
      F_obj p q r ((n : ℤ) + (p : ℤ) + (q : ℤ) + (r : ℤ)) (A + 1) (B + 1) (C + 1) -
        F_obj p q r ((n : ℤ) + (p : ℤ) + (q : ℤ) + (r : ℤ)) (A + t0) (B + t1) (C + t2) ≤ G7 := by
    intro t0 t1 t2; dsimp only [G7, mkCubeDefects]
    have ht := F_trans_L p q r (n : ℤ) A B C
    have hm := M_val_le_F tf (n := n + p + q + r) (by omega) (A + t0) (B + t1) (C + t2)
    rw [show ((n + p + q + r : ℕ) : ℤ) = (n : ℤ) + (p : ℤ) + (q : ℤ) + (r : ℤ) by push_cast; ring] at hm
    linarith
  have hs7_0 := site7_ext_generic p q r hp hq hr (n : ℤ) A B C G7 hbnd7
  have hbnd7_1 : ∀ t0 t1 t2 : ℤ,
      F_obj q p r ((n : ℤ) + (q : ℤ) + (p : ℤ) + (r : ℤ)) (B + 1) (A + 1) (C + 1) -
        F_obj q p r ((n : ℤ) + (q : ℤ) + (p : ℤ) + (r : ℤ)) (B + t0) (A + t1) (C + t2) ≤ G7 := by
    intro t0 t1 t2
    rw [show (n : ℤ) + (q : ℤ) + (p : ℤ) + (r : ℤ) = (n : ℤ) + (p : ℤ) + (q : ℤ) + (r : ℤ) by ring,
        ← F_obj_swap12 hp hq hr, ← F_obj_swap12 hp hq hr]
    exact hbnd7 t1 t0 t2
  have hs7_1 := site7_ext_generic q p r hq hp hr (n : ℤ) B A C G7 hbnd7_1
  have hbnd7_2 : ∀ t0 t1 t2 : ℤ,
      F_obj r p q ((n : ℤ) + (r : ℤ) + (p : ℤ) + (q : ℤ)) (C + 1) (A + 1) (B + 1) -
        F_obj r p q ((n : ℤ) + (r : ℤ) + (p : ℤ) + (q : ℤ)) (C + t0) (A + t1) (B + t2) ≤ G7 := by
    intro t0 t1 t2
    rw [show (n : ℤ) + (r : ℤ) + (p : ℤ) + (q : ℤ) = (n : ℤ) + (p : ℤ) + (q : ℤ) + (r : ℤ) by ring,
        ← F_obj_swap23 hr hq hp, ← F_obj_swap23 hr hq hp,
        ← F_obj_swap13 hp hq hr, ← F_obj_swap13 hp hq hr]
    exact hbnd7 t1 t2 t0
  have hs7_2 := site7_ext_generic r p q hr hp hq (n : ℤ) C A B G7 hbnd7_2
  have hm_rew12 : (n : ℤ) - (q : ℤ) * B - (p : ℤ) * A - (r : ℤ) * C =
      (n : ℤ) - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C := by ring
  have hm_rew_rpq : (n : ℤ) - (r : ℤ) * C - (p : ℤ) * A - (q : ℤ) * B =
      (n : ℤ) - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C := by ring
  dsimp only at hs7_0 hs7_1 hs7_2
  rw [hm_rew12, Nat.gcd_comm q p, pi2_comm q p] at hs7_1
  rw [hm_rew_rpq, Nat.gcd_comm r q, Nat.gcd_comm r p, pi2_comm r q, pi2_comm r p] at hs7_2
  have h7_3 : c.a2 ≤ G7 := by
    have h := F_step_C p q r hp hq hr ((n : ℤ) + (p : ℤ) + (q : ℤ) + (r : ℤ)) (A + 1) (B + 1) C
    have hrw : (n : ℤ) + (p : ℤ) + (q : ℤ) + (r : ℤ) - (p : ℤ) * (A + 1) - (q : ℤ) * (B + 1) - (r : ℤ) * (C + 1) =
        (n : ℤ) - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C := by ring
    rw [hrw] at h
    have hb := hbnd7 1 1 0; simp only [add_zero] at hb
    dsimp only [c, mkCubeParams]; linarith
  have h7_7 : c.a0 + c.a1 + c.a2 - c.w00 - c.w01 - c.w02 ≤ G7 := by
    set n7 := (n : ℤ) + (p : ℤ) + (q : ℤ) + (r : ℤ)
    set m := (n : ℤ) - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C
    have h1 := F_step_B p q r hp hq hr n7 (A + 1) B (C + 1)
    rw [show n7 - (p : ℤ) * (A + 1) - (q : ℤ) * (B + 1) - (r : ℤ) * (C + 1) = m by dsimp only [n7, m]; ring] at h1
    have h2 := F_step_C p q r hp hq hr n7 (A + 1) B C
    rw [show n7 - (p : ℤ) * (A + 1) - (q : ℤ) * B - (r : ℤ) * (C + 1) = m + (q : ℤ) by dsimp only [n7, m]; ring] at h2
    rw [if_congr (dvd_add_left (Int.ofNat_dvd.2 (Nat.gcd_dvd_right p q))) rfl rfl] at h2
    have hpi_q := pi2_add_right p q hp hq m
    have h3 := F_step_A p q r hp hq hr n7 A B C
    rw [show n7 - (p : ℤ) * (A + 1) - (q : ℤ) * B - (r : ℤ) * C = m + (q : ℤ) + (r : ℤ) by dsimp only [n7, m]; ring] at h3
    have hiff3 : (Nat.gcd q r : ℤ) ∣ (m + (q : ℤ) + (r : ℤ)) ↔ (Nat.gcd q r : ℤ) ∣ m := by
      rw [show m + (q : ℤ) + (r : ℤ) = m + ((q : ℤ) + (r : ℤ)) by ring]
      exact dvd_add_left (dvd_add (Int.ofNat_dvd.2 (Nat.gcd_dvd_left q r)) (Int.ofNat_dvd.2 (Nat.gcd_dvd_right q r)))
    rw [if_congr hiff3 rfl rfl] at h3
    have hpi_qr := pi2_add_both_sub q r hq hr m
    rw [if_neg (by omega : m ≠ 0)] at hpi_qr
    have hb000 := hbnd7 0 0 0; simp only [add_zero] at hb000
    dsimp only [c, mkCubeParams]; linarith
  exact ⟨hs7_1.1, hs7_0.1, h7_3, hs7_0.2.1, hs7_1.2.1, hs7_2.2.1, h7_7,
    hs7_0.2.2.1, hs7_1.2.2.1, hs7_2.2.2.1, hs7_0.2.2.2, hs7_1.2.2.2, hs7_2.2.2.2⟩

/-- Key Lemma 3 (Recurrence Upper Bound for non-Q-window):
    When no multiple of Q lies in [n, n + L], at least one of the three branches attains equality! -/
lemma k_tilde_recurrence_upper_nonQ {p q r : ℕ} (tf : TripleFacts p q r) {n : ℕ} (hn : 1 ≤ n)
    (hnoQ : ∀ x : ℕ, n ≤ x → x ≤ n + (p + q + r) → ¬ (QOf p q r ∣ x)) :
    let L := p + q + r
    (k_tilde p q r (n + L) + k_tilde p q r n ≤ k_tilde p q r (n + p) + k_tilde p q r (n + (L - p))) ∨
    (k_tilde p q r (n + L) + k_tilde p q r n ≤ k_tilde p q r (n + q) + k_tilde p q r (n + (L - q))) ∨
    (k_tilde p q r (n + L) + k_tilde p q r n ≤ k_tilde p q r (n + r) + k_tilde p q r (n + (L - r))) := by
  set L := p + q + r
  have hp := tf.hp; have hq := tf.hq; have hr := tf.hr
  have hk_eq : ∀ x : ℕ, n ≤ x → x ≤ n + L → k_tilde p q r x = M_val p q r x := by
    intro x h1 h2; unfold k_tilde; rw [if_neg (hnoQ x h1 h2)]; ring
  have hM_eq : ∀ x : ℕ, n ≤ x → x ≤ n + L →
      M_val p q r x = F_obj p q r (x : ℤ) (floorA p q r x) (floorB p q r x) (floorC p q r x) := by
    intro x h1 h2; unfold M_val; rw [if_neg (hnoQ x h1 h2)]; ring
  have hLp : n + (L - p) = n + q + r := by omega
  have hLq : n + (L - q) = n + p + r := by omega
  have hLr : n + (L - r) = n + p + q := by omega
  have hLn : n + L = n + p + q + r := by omega
  dsimp only
  rw [hk_eq (n + L) (by omega) (le_refl _), hk_eq n (le_refl _) (by omega),
      hk_eq (n + p) (by omega) (by omega), hk_eq (n + (L - p)) (by omega) (by omega),
      hk_eq (n + q) (by omega) (by omega), hk_eq (n + (L - q)) (by omega) (by omega),
      hk_eq (n + r) (by omega) (by omega), hk_eq (n + (L - r)) (by omega) (by omega),
      hLp, hLq, hLr, hLn]
  set A := floorA p q r n
  set B := floorB p q r n
  set C := floorC p q r n
  set c := mkCubeParams p q r n
  set d := mkCubeDefects p q r n
  have hA_nn : 0 ≤ A := Int.natCast_nonneg _
  have hB_nn : 0 ≤ B := Int.natCast_nonneg _
  have hC_nn : 0 ≤ C := Int.natCast_nonneg _
  obtain ⟨hm_ge1, hG1, hG2, hG4, hG6, hG5, hG3, hG7⟩ := nonQ_G_bounds tf hn hnoQ
  obtain ⟨hcontA, hcontB, hcontC, hcontA6⟩ := cube_containment_nonQ tf n
  -- First settle the A2 = A + 2 branch if branch q wins directly; otherwise obtain cube attainment at site 6!
  have h6_or_win :
      (∃ t0 t1 t2 : ℤ, (t0 = 0 ∨ t0 = 1) ∧ (t1 = 0 ∨ t1 = 1) ∧ (t2 = 0 ∨ t2 = 1) ∧
        M_val p q r (n + q + r) = F_obj p q r ((n + q + r : ℕ) : ℤ) (A + t0) (B + t1) (C + t2)) ∨
      (M_val p q r (n + p + q + r) + M_val p q r n ≤ M_val p q r (n + q) + M_val p q r (n + p + r)) := by
    rcases hcontA6 with hA0 | hA1 | hA2
    · left
      have hB6 := hcontB (q + r) (le_refl _); rw [show n + (q + r) = n + q + r by omega] at hB6
      have hC6 := hcontC (q + r) (le_refl _); rw [show n + (q + r) = n + q + r by omega] at hC6
      refine ⟨floorA p q r (n + q + r) - A, floorB p q r (n + q + r) - B, floorC p q r (n + q + r) - C,
        by omega, by omega, by omega, ?_⟩
      rw [hM_eq (n + q + r) (by omega) (by omega)]; congr 1 <;> ring
    · left
      have hB6 := hcontB (q + r) (le_refl _); rw [show n + (q + r) = n + q + r by omega] at hB6
      have hC6 := hcontC (q + r) (le_refl _); rw [show n + (q + r) = n + q + r by omega] at hC6
      refine ⟨floorA p q r (n + q + r) - A, floorB p q r (n + q + r) - B, floorC p q r (n + q + r) - C,
        by omega, by omega, by omega, ?_⟩
      rw [hM_eq (n + q + r) (by omega) (by omega)]; congr 1 <;> ring
    · exact nonQ_A2_exception tf hn hnoQ hA2
  rcases h6_or_win with h6_att_M | hq_win
  swap
  · exact Or.inr (Or.inl hq_win)
  -- Helper: F(n + s; v_S) - F(n + s; v0 + t) <= G_S for each of the 6 middle sites
  have hbnd1 : ∀ t0 t1 t2 : ℤ,
      F_obj p q r ((n : ℤ) + (p : ℤ)) (A + 1) B C -
        F_obj p q r ((n : ℤ) + (p : ℤ)) (A + t0) (B + t1) (C + t2) ≤ d.G1 := by
    intro t0 t1 t2; dsimp only [d, mkCubeDefects]
    have ht := F_trans_p p q r (n : ℤ) A B C
    have hm := M_val_le_F tf (n := n + p) (by omega) (A + t0) (B + t1) (C + t2)
    rw [show ((n + p : ℕ) : ℤ) = (n : ℤ) + (p : ℤ) by push_cast; ring] at hm; linarith
  have hbnd2 : ∀ t0 t1 t2 : ℤ,
      F_obj q p r ((n : ℤ) + (q : ℤ)) (B + 1) A C -
        F_obj q p r ((n : ℤ) + (q : ℤ)) (B + t0) (A + t1) (C + t2) ≤ d.G2 := by
    intro t0 t1 t2; dsimp only [d, mkCubeDefects]
    rw [← F_obj_swap12 hp hq hr, ← F_obj_swap12 hp hq hr]
    have ht := F_trans_q p q r (n : ℤ) A B C
    have hm := M_val_le_F tf (n := n + q) (by omega) (A + t1) (B + t0) (C + t2)
    rw [show ((n + q : ℕ) : ℤ) = (n : ℤ) + (q : ℤ) by push_cast; ring] at hm; linarith
  have hbnd4 : ∀ t0 t1 t2 : ℤ,
      F_obj r q p ((n : ℤ) + (r : ℤ)) (C + 1) B A -
        F_obj r q p ((n : ℤ) + (r : ℤ)) (C + t0) (B + t1) (A + t2) ≤ d.G4 := by
    intro t0 t1 t2; dsimp only [d, mkCubeDefects]
    rw [← F_obj_swap13 hp hq hr, ← F_obj_swap13 hp hq hr]
    have ht := F_trans_r p q r (n : ℤ) A B C
    have hm := M_val_le_F tf (n := n + r) (by omega) (A + t2) (B + t1) (C + t0)
    rw [show ((n + r : ℕ) : ℤ) = (n : ℤ) + (r : ℤ) by push_cast; ring] at hm; linarith
  have hbnd6 : ∀ t0 t1 t2 : ℤ,
      F_obj p q r ((n : ℤ) + (q : ℤ) + (r : ℤ)) A (B + 1) (C + 1) -
        F_obj p q r ((n : ℤ) + (q : ℤ) + (r : ℤ)) (A + t0) (B + t1) (C + t2) ≤ d.G6 := by
    intro t0 t1 t2; dsimp only [d, mkCubeDefects]
    have ht := F_trans_qr p q r (n : ℤ) A B C
    have hm := M_val_le_F tf (n := n + q + r) (by omega) (A + t0) (B + t1) (C + t2)
    rw [show ((n + q + r : ℕ) : ℤ) = (n : ℤ) + (q : ℤ) + (r : ℤ) by push_cast; ring] at hm; linarith
  have hbnd5 : ∀ t0 t1 t2 : ℤ,
      F_obj q p r ((n : ℤ) + (p : ℤ) + (r : ℤ)) B (A + 1) (C + 1) -
        F_obj q p r ((n : ℤ) + (p : ℤ) + (r : ℤ)) (B + t0) (A + t1) (C + t2) ≤ d.G5 := by
    intro t0 t1 t2; dsimp only [d, mkCubeDefects]
    rw [← F_obj_swap12 hp hq hr, ← F_obj_swap12 hp hq hr]
    have h1 := F_trans_p p q r (n : ℤ) A B C
    have h2 := F_trans_r p q r ((n : ℤ) + (p : ℤ)) (A + 1) B C
    have h3 := D_cnt_add_dvd r (Nat.gcd p q) (Int.ofNat_dvd.2 (Nat.gcd_dvd_left p q)) C (n := (n : ℤ))
    rw [h3] at h2
    have hm := M_val_le_F tf (n := n + p + r) (by omega) (A + t1) (B + t0) (C + t2)
    rw [show ((n + p + r : ℕ) : ℤ) = (n : ℤ) + (p : ℤ) + (r : ℤ) by push_cast; ring] at hm; linarith
  have hbnd3 : ∀ t0 t1 t2 : ℤ,
      F_obj r q p ((n : ℤ) + (q : ℤ) + (p : ℤ)) C (B + 1) (A + 1) -
        F_obj r q p ((n : ℤ) + (q : ℤ) + (p : ℤ)) (C + t0) (B + t1) (A + t2) ≤ d.G3 := by
    intro t0 t1 t2; dsimp only [d, mkCubeDefects]
    rw [← F_obj_swap13 hp hq hr, ← F_obj_swap13 hp hq hr]
    have h1 := F_trans_p p q r (n : ℤ) A B C
    have h2 := F_trans_q p q r ((n : ℤ) + (p : ℤ)) (A + 1) B C
    have h3 := D_cnt_add_dvd q (Nat.gcd p r) (Int.ofNat_dvd.2 (Nat.gcd_dvd_left p r)) B (n := (n : ℤ))
    rw [h3] at h2
    have hm := M_val_le_F tf (n := n + p + q) (by omega) (A + t2) (B + t1) (C + t0)
    rw [show ((n + p + q : ℕ) : ℤ) = (n : ℤ) + (q : ℤ) + (p : ℤ) by push_cast; ring] at hm
    rw [show (n : ℤ) + (q : ℤ) + (p : ℤ) = (n : ℤ) + (p : ℤ) + (q : ℤ) by ring] at hm ⊢
    linarith
  -- Apply site1_generic and site6_generic to all 6 middle sites!
  have hs1 := site1_generic p q r hp hq hr (n : ℤ) A B C d.G1 hG1.2 hbnd1
  have hs2 := site1_generic q p r hq hp hr (n : ℤ) B A C d.G2 hG2.2 hbnd2
  have hs4 := site1_generic r q p hr hq hp (n : ℤ) C B A d.G4 hG4.2 hbnd4
  have hs6 := site6_generic p q r hp hq hr (n : ℤ) A B C d.G6 hA_nn hB_nn hC_nn hG6.2 hbnd6
  have hs5 := site6_generic q p r hq hp hr (n : ℤ) B A C d.G5 hB_nn hA_nn hC_nn hG5.2 hbnd5
  have hs3 := site6_generic r q p hr hq hp (n : ℤ) C B A d.G3 hC_nn hB_nn hA_nn hG3.2 hbnd3
  have hm_rew12 : (n : ℤ) - (q : ℤ) * B - (p : ℤ) * A - (r : ℤ) * C =
      (n : ℤ) - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C := by ring
  have hm_rew13 : (n : ℤ) - (r : ℤ) * C - (q : ℤ) * B - (p : ℤ) * A =
      (n : ℤ) - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C := by ring
  dsimp only at hs1 hs2 hs4 hs6 hs5 hs3
  rw [hm_rew12, Nat.gcd_comm q p, pi2_comm q p] at hs2 hs5
  rw [hm_rew13, Nat.gcd_comm r q, Nat.gcd_comm r p, Nat.gcd_comm q p, pi2_comm q p, pi2_comm r q, pi2_comm r p] at hs4 hs3
  have hF0 : M_val p q r n = F_obj p q r (n : ℤ) A B C := hM_eq n (le_refl _) (by omega)
  have ha0_le : c.a0 ≤ 1 := by
    have h1 := M_val_le_F tf hn (A - 1) B C
    have h2 := F_step_A p q r hp hq hr (n : ℤ) (A - 1) B C; rw [sub_add_cancel] at h2
    dsimp only [c, mkCubeParams]
    by_cases hg : (Nat.gcd q r : ℤ) ∣ ((n : ℤ) - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C)
    · rw [if_pos hg] at h2 ⊢; linarith
    · rw [if_neg hg, pi2_eq_zero_of_not_dvd_gcd q r hq hr hg]; norm_num
  have ha1_le : c.a1 ≤ 1 := by
    have h1 := M_val_le_F tf hn A (B - 1) C
    have h2 := F_step_B p q r hp hq hr (n : ℤ) A (B - 1) C; rw [sub_add_cancel] at h2
    dsimp only [c, mkCubeParams]
    by_cases hg : (Nat.gcd p r : ℤ) ∣ ((n : ℤ) - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C)
    · rw [if_pos hg] at h2 ⊢; linarith
    · rw [if_neg hg, pi2_eq_zero_of_not_dvd_gcd p r hp hr hg]; norm_num
  have ha2_le : c.a2 ≤ 1 := by
    have h1 := M_val_le_F tf hn A B (C - 1)
    have h2 := F_step_C p q r hp hq hr (n : ℤ) A B (C - 1); rw [sub_add_cancel] at h2
    dsimp only [c, mkCubeParams]
    by_cases hg : (Nat.gcd p q : ℤ) ∣ ((n : ℤ) - (p : ℤ) * A - (q : ℤ) * B - (r : ℤ) * C)
    · rw [if_pos hg] at h2 ⊢; linarith
    · rw [if_neg hg, pi2_eq_zero_of_not_dvd_gcd p q hp hq hg]; norm_num
  have hHyps : CubeHyps c :=
    build_CubeHyps tf hn hnoQ hs1.1 hs1.2.1 hs2.1 hs2.2.1 hs4.2.1 hs4.1
      (hs6.1 ha1_le ha2_le) (hs5.1 ha0_le ha2_le)
      (by have := hs3.1 ha1_le ha0_le; dsimp only [mkCubeParams]; linarith)
  have hatt_of : ∀ (s : ℕ), s ≤ p + r →
      ∃ t0 t1 t2 : ℤ, (t0 = 0 ∨ t0 = 1) ∧ (t1 = 0 ∨ t1 = 1) ∧ (t2 = 0 ∨ t2 = 1) ∧
        M_val p q r (n + s) = F_obj p q r ((n + s : ℕ) : ℤ) (A + t0) (B + t1) (C + t2) := by
    intro s hs
    have hA' := hcontA s hs
    have hB' := hcontB s (by have := tf.hpq; omega)
    have hC' := hcontC s (by have := tf.hpq; omega)
    refine ⟨floorA p q r (n + s) - A, floorB p q r (n + s) - B, floorC p q r (n + s) - C,
      by omega, by omega, by omega, ?_⟩
    rw [hM_eq (n + s) (by omega) (by omega)]; congr 1 <;> ring
  have hatt1 : ∃ t0 t1 t2 : ℤ, (t0 = 0 ∨ t0 = 1) ∧ (t1 = 0 ∨ t1 = 1) ∧ (t2 = 0 ∨ t2 = 1) ∧
      d.G1 = F_obj p q r ((n : ℤ) + (p : ℤ)) (A + 1) B C -
        F_obj p q r ((n : ℤ) + (p : ℤ)) (A + t0) (B + t1) (C + t2) := by
    obtain ⟨t0, t1, t2, h0, h1, h2, hM⟩ := hatt_of p (by omega)
    refine ⟨t0, t1, t2, h0, h1, h2, ?_⟩
    dsimp only [d, mkCubeDefects]; rw [hM, show ((n + p : ℕ) : ℤ) = (n : ℤ) + (p : ℤ) by push_cast; ring]
    linarith [F_trans_p p q r (n : ℤ) A B C]
  have hatt2 : ∃ t0 t1 t2 : ℤ, (t0 = 0 ∨ t0 = 1) ∧ (t1 = 0 ∨ t1 = 1) ∧ (t2 = 0 ∨ t2 = 1) ∧
      d.G2 = F_obj q p r ((n : ℤ) + (q : ℤ)) (B + 1) A C -
        F_obj q p r ((n : ℤ) + (q : ℤ)) (B + t0) (A + t1) (C + t2) := by
    obtain ⟨t0, t1, t2, h0, h1, h2, hM⟩ := hatt_of q (by have := tf.hqr; omega)
    refine ⟨t1, t0, t2, h1, h0, h2, ?_⟩
    dsimp only [d, mkCubeDefects]
    rw [hM, show ((n + q : ℕ) : ℤ) = (n : ℤ) + (q : ℤ) by push_cast; ring,
        ← F_obj_swap12 hp hq hr, ← F_obj_swap12 hp hq hr]
    linarith [F_trans_q p q r (n : ℤ) A B C]
  have hatt4 : ∃ t0 t1 t2 : ℤ, (t0 = 0 ∨ t0 = 1) ∧ (t1 = 0 ∨ t1 = 1) ∧ (t2 = 0 ∨ t2 = 1) ∧
      d.G4 = F_obj r q p ((n : ℤ) + (r : ℤ)) (C + 1) B A -
        F_obj r q p ((n : ℤ) + (r : ℤ)) (C + t0) (B + t1) (A + t2) := by
    obtain ⟨t0, t1, t2, h0, h1, h2, hM⟩ := hatt_of r (by omega)
    refine ⟨t2, t1, t0, h2, h1, h0, ?_⟩
    dsimp only [d, mkCubeDefects]
    rw [hM, show ((n + r : ℕ) : ℤ) = (n : ℤ) + (r : ℤ) by push_cast; ring,
        ← F_obj_swap13 hp hq hr, ← F_obj_swap13 hp hq hr]
    linarith [F_trans_r p q r (n : ℤ) A B C]
  have hatt6 : ∃ t0 t1 t2 : ℤ, (t0 = 0 ∨ t0 = 1) ∧ (t1 = 0 ∨ t1 = 1) ∧ (t2 = 0 ∨ t2 = 1) ∧
      d.G6 = F_obj p q r ((n : ℤ) + (q : ℤ) + (r : ℤ)) A (B + 1) (C + 1) -
        F_obj p q r ((n : ℤ) + (q : ℤ) + (r : ℤ)) (A + t0) (B + t1) (C + t2) := by
    obtain ⟨t0, t1, t2, h0, h1, h2, hM⟩ := h6_att_M
    refine ⟨t0, t1, t2, h0, h1, h2, ?_⟩
    dsimp only [d, mkCubeDefects]; rw [hM, show ((n + q + r : ℕ) : ℤ) = (n : ℤ) + (q : ℤ) + (r : ℤ) by push_cast; ring]
    linarith [F_trans_qr p q r (n : ℤ) A B C]
  have hatt5 : ∃ t0 t1 t2 : ℤ, (t0 = 0 ∨ t0 = 1) ∧ (t1 = 0 ∨ t1 = 1) ∧ (t2 = 0 ∨ t2 = 1) ∧
      d.G5 = F_obj q p r ((n : ℤ) + (p : ℤ) + (r : ℤ)) B (A + 1) (C + 1) -
        F_obj q p r ((n : ℤ) + (p : ℤ) + (r : ℤ)) (B + t0) (A + t1) (C + t2) := by
    obtain ⟨t0, t1, t2, h0, h1, h2, hM⟩ := hatt_of (p + r) (le_refl _)
    rw [show n + (p + r) = n + p + r by omega] at hM
    refine ⟨t1, t0, t2, h1, h0, h2, ?_⟩
    dsimp only [d, mkCubeDefects]
    rw [hM, show ((n + p + r : ℕ) : ℤ) = (n : ℤ) + (p : ℤ) + (r : ℤ) by push_cast; ring,
        ← F_obj_swap12 hp hq hr, ← F_obj_swap12 hp hq hr]
    have h1' := F_trans_p p q r (n : ℤ) A B C
    have h2' := F_trans_r p q r ((n : ℤ) + (p : ℤ)) (A + 1) B C
    have h3' := D_cnt_add_dvd r (Nat.gcd p q) (Int.ofNat_dvd.2 (Nat.gcd_dvd_left p q)) C (n := (n : ℤ))
    rw [h3'] at h2'; linarith
  have hatt3 : ∃ t0 t1 t2 : ℤ, (t0 = 0 ∨ t0 = 1) ∧ (t1 = 0 ∨ t1 = 1) ∧ (t2 = 0 ∨ t2 = 1) ∧
      d.G3 = F_obj r q p ((n : ℤ) + (q : ℤ) + (p : ℤ)) C (B + 1) (A + 1) -
        F_obj r q p ((n : ℤ) + (q : ℤ) + (p : ℤ)) (C + t0) (B + t1) (A + t2) := by
    obtain ⟨t0, t1, t2, h0, h1, h2, hM⟩ := hatt_of (p + q) (by have := tf.hqr; omega)
    rw [show n + (p + q) = n + p + q by omega] at hM
    refine ⟨t2, t1, t0, h2, h1, h0, ?_⟩
    dsimp only [d, mkCubeDefects]
    rw [hM, show ((n + p + q : ℕ) : ℤ) = (n : ℤ) + (q : ℤ) + (p : ℤ) by push_cast; ring,
        ← F_obj_swap13 hp hq hr, ← F_obj_swap13 hp hq hr,
        show (n : ℤ) + (q : ℤ) + (p : ℤ) = (n : ℤ) + (p : ℤ) + (q : ℤ) by ring]
    have h1' := F_trans_p p q r (n : ℤ) A B C
    have h2' := F_trans_q p q r ((n : ℤ) + (p : ℤ)) (A + 1) B C
    have h3' := D_cnt_add_dvd q (Nat.gcd p r) (Int.ofNat_dvd.2 (Nat.gcd_dvd_left p r)) B (n := (n : ℤ))
    rw [h3'] at h2'; linarith
  obtain ⟨h7_1, h7_2, h7_3, h7_4, h7_5, h7_6, h7_7, h7_e0a, h7_e1a, h7_e2a, h7_e0c, h7_e1c, h7_e2c⟩ :=
    nonQ_site7_bounds tf hn hm_ge1
  have h4_imp : 1 ≤ d.G4 → K1_ge1 c.a2 c.b0 c.b1 c.w110 c.w101 := by
    intro h
    have h' := hs4.2.2 hHyps.hb1 hHyps.hb0 hatt4 h
    dsimp only [c, mkCubeParams]; unfold K1_ge1 at h' ⊢
    rcases h' with h1 | h1 | h1 | h1
    · left; exact h1
    · right; right; left; exact h1
    · right; left; exact h1
    · right; right; right; linarith
  have h3_imp1 : 1 ≤ d.G3 → K6_ge1 c.a0 c.a1 c.b2 c.w02 c.w112 c.w102 := by
    intro h
    have h' := (hs3.2 ha1_le ha0_le hHyps.hb2 hatt3).1 h
    dsimp only [c, mkCubeParams]; unfold K6_ge1 at h' ⊢
    rcases h' with h1 | h1 | h1 | h1 | h1 | h1
    · right; left; exact h1
    · left; exact h1
    · right; right; left; linarith
    · right; right; right; right; left; exact h1
    · right; right; right; left; exact h1
    · right; right; right; right; right; linarith
  have h3_imp2 : 2 ≤ d.G3 → K6_ge2 c.a0 c.a1 c.b2 c.w02 c.w112 c.w102 := by
    intro h
    have h' := (hs3.2 ha1_le ha0_le hHyps.hb2 hatt3).2 h
    dsimp only [c, mkCubeParams]; unfold K6_ge2 at h' ⊢
    rcases h' with h1 | h1 | h1 | h1
    · left; linarith
    · right; right; left; exact h1
    · right; left; exact h1
    · right; right; right; linarith
  have hmaster := cube_master c hHyps d.G1 d.G2 d.G4 d.G6 d.G5 d.G3 d.G7
    hG1 hG2 hG4 hG6 hG5 hG3 hG7
    h7_1 h7_2 h7_3 h7_4 h7_5 h7_6 h7_7
    h7_e0a h7_e1a h7_e2a h7_e0c h7_e1c h7_e2c
    (hs1.2.2 hHyps.hb1 hHyps.hb2 hatt1)
    (hs2.2.2 hHyps.hb0 hHyps.hb2 hatt2)
    h4_imp
    (hs6.2 ha1_le ha2_le hHyps.hb0 hatt6).1
    (hs6.2 ha1_le ha2_le hHyps.hb0 hatt6).2
    (hs5.2 ha0_le ha2_le hHyps.hb1 hatt5).1
    (hs5.2 ha0_le ha2_le hHyps.hb1 hatt5).2
    h3_imp1 h3_imp2
  dsimp only [d, mkCubeDefects] at hmaster
  rcases hmaster with h | h | h
  · left; linarith
  · right; left; linarith
  · right; right; linarith

end RecurrenceUpperBound

section MainTheorem

/-- k_tilde satisfies GrowthSequence p q r for every coprime triple 1 <= p < q < r. -/
lemma k_tilde_is_GrowthSequence {p q r : ℕ} (hp1 : 1 ≤ p) (hpq : p < q) (hqr : q < r)
    (hcop : Nat.gcd (Nat.gcd p q) r = 1) :
    OMA.S_arxiv_2610_21627.GrowthSequence p q r (k_tilde p q r) := by
  have tf := mkTripleFacts hp1 hpq hqr hcop
  have hinit := k_tilde_init tf
  refine ⟨hinit.1, hinit.2, ?_⟩
  intro n hn
  by_cases hQ : ∃ x : ℕ, n ≤ x ∧ x ≤ n + (p + q + r) ∧ QOf p q r ∣ x
  · obtain ⟨x, hx1, hx2, ⟨m0, hm0_eq⟩⟩ := hQ
    have hm0_pos : 1 ≤ m0 := by
      by_contra h0; have : m0 = 0 := by omega
      rw [this, mul_zero] at hm0_eq; omega
    have hx_eq : x = m0 * QOf p q r := by rw [hm0_eq, mul_comm]
    rw [hx_eq] at hx1 hx2
    exact k_tilde_recurrence_Q_window tf hm0_pos hx1 hx2
  · push Not at hQ
    have hlow := k_tilde_recurrence_lower_nonQ tf hn hQ
    have hup := k_tilde_recurrence_upper_nonQ tf hn hQ
    dsimp only at hlow hup ⊢
    rcases hup with h | h | h <;> omega

/-- Uniqueness of GrowthSequence on all positive integers n >= 1. -/
lemma GrowthSequence_unique {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    {k1 k2 : ℕ → ℤ}
    (h1 : OMA.S_arxiv_2610_21627.GrowthSequence p q r k1)
    (h2 : OMA.S_arxiv_2610_21627.GrowthSequence p q r k2) :
    ∀ n : ℕ, 1 ≤ n → k1 n = k2 n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    set L := p + q + r
    by_cases hlt : n < L
    · rw [h1.1 n hn hlt, h2.1 n hn hlt]
    · by_cases heq : n = L
      · subst heq; rw [h1.2.1, h2.2.1]
      · set m := n - L
        have hm1 : 1 ≤ m := by omega
        have hn_eq : n = m + L := by omega
        rw [hn_eq, h1.2.2 m hm1, h2.2.2 m hm1]
        have heq_m : k1 m = k2 m := ih m (by omega) hm1
        have heq_p : k1 (m + p) = k2 (m + p) := ih (m + p) (by omega) (by omega)
        have heq_Lp : k1 (m + (L - p)) = k2 (m + (L - p)) := ih (m + (L - p)) (by omega) (by omega)
        have heq_q : k1 (m + q) = k2 (m + q) := ih (m + q) (by omega) (by omega)
        have heq_Lq : k1 (m + (L - q)) = k2 (m + (L - q)) := ih (m + (L - q)) (by omega) (by omega)
        have heq_r : k1 (m + r) = k2 (m + r) := ih (m + r) (by omega) (by omega)
        have heq_Lr : k1 (m + (L - r)) = k2 (m + (L - r)) := ih (m + (L - r)) (by omega) (by omega)
        rw [heq_m, heq_p, heq_Lp, heq_q, heq_Lq, heq_r, heq_Lr]

end MainTheorem

end OMA_2610_21627

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_21627.main := by
  intro p q r hp1 hpq hqr hcop k hk period n hn
  have tf := OMA_2610_21627.mkTripleFacts hp1 hpq hqr hcop
  have hkt := OMA_2610_21627.k_tilde_is_GrowthSequence hp1 hpq hqr hcop
  have huniq := OMA_2610_21627.GrowthSequence_unique tf.hp tf.hq tf.hr hk hkt
  have hkn : k n = OMA_2610_21627.k_tilde p q r n := huniq n hn
  have hknP : k (n + period) = OMA_2610_21627.k_tilde p q r (n + period) := huniq (n + period) (by omega)
  have hsh := OMA_2610_21627.k_tilde_shift_P tf hcop hn
  dsimp only [period] at hknP ⊢
  dsimp only at hsh
  rw [hkn, hknP]
  set P := OMA.S_arxiv_2610_21627.growthPeriod p q r
  have hmul : (P : ℤ) * (2 * (OMA_2610_21627.k_tilde p q r (n + P) - OMA_2610_21627.k_tilde p q r n)) =
      (P : ℤ) * (2 * (n : ℤ) + (P : ℤ)) := congrArg ((P : ℤ) * ·) hsh
  push_cast at hmul ⊢
  linarith
