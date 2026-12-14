import OMAStatements.S_arxiv_2210_16783
import Mathlib

namespace OMA.S_arxiv_2210_16783

noncomputable def deltaL (m : ℕ) : Chains m →ₗ[R m] Chains m where
  toFun := delta
  map_add' p q := by
    funext s
    simp only [delta, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  map_smul' r p := by
    funext s
    simp only [delta, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring

lemma koszulSign_insert {m : ℕ} (i x : Fin (m + 1)) (t : Finset (Fin (m + 1))) (hx : x ∉ t) :
    koszulSign i (insert x t) = if x < i then - koszulSign i t else koszulSign i t := by
  unfold koszulSign
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp [hx]), pow_succ]
    simp
  · rfl

lemma koszulSign_mul_self {m : ℕ} (j : Fin (m + 1)) (t : Finset (Fin (m + 1))) :
    koszulSign j t * koszulSign j t = (1 : R m) := by
  unfold koszulSign
  rw [← MvPolynomial.C_mul, ← mul_pow]
  simp

lemma koszulSign_swap {m : ℕ} (i j : Fin (m + 1)) (t : Finset (Fin (m + 1)))
    (hi : i ∉ t) (hj : j ∉ t) (hij : i ≠ j) :
    koszulSign i (insert j t) * koszulSign j (insert i t)
      = - (koszulSign j t * koszulSign i t) := by
  rw [koszulSign_insert i j t hj, koszulSign_insert j i t hi]
  rcases lt_or_gt_of_ne hij with h | h
  · rw [if_neg (not_lt.mpr h.le), if_pos h]; ring
  · rw [if_pos h, if_neg (not_lt.mpr h.le)]; ring

noncomputable def hmt {m : ℕ} (j : Fin (m + 1)) (z : Chains m) : Chains m :=
  fun s => if j ∈ s then koszulSign j (s.erase j) * z (s.erase j) else 0

lemma delta_hmt {m : ℕ} (j : Fin (m + 1)) (z : Chains m) (hz : delta z = 0) :
    delta (hmt j z) = relation m j • z := by
  funext s
  by_cases hj : j ∈ s
  · obtain ⟨t, hjt, rfl⟩ : ∃ t, j ∉ t ∧ s = insert j t :=
      ⟨s.erase j, by simp, (Finset.insert_erase hj).symm⟩
    have h0 := congrFun hz t
    simp only [delta, Pi.zero_apply] at h0
    have key : ∀ i : Fin (m + 1),
        (if i ∈ insert j t then 0
          else koszulSign i (insert j t) * relation m i * hmt j z (insert i (insert j t)))
        = (if i = j then relation m j * z (insert j t) else 0)
          - koszulSign j t *
            (if i ∈ t then 0 else koszulSign i t * relation m i * z (insert i t)) := by
      intro i
      by_cases hij : i = j
      · subst hij
        simp only [Finset.mem_insert, true_or, if_true, if_neg hjt]
        have := koszulSign_mul_self i t
        linear_combination (relation m i * z (insert i t)) * this
      · by_cases hit : i ∈ t
        · simp [hit, hij]
        · have h1 : i ∉ insert j t := by simp [hij, hit]
          have h2 : (insert i (insert j t)).erase j = insert i t := by
            rw [Finset.erase_insert_of_ne hij, Finset.erase_insert hjt]
          have h3 : j ∈ insert i (insert j t) := by simp
          rw [if_neg h1, if_neg hij, if_neg hit]
          simp only [hmt, if_pos h3, h2]
          have := koszulSign_swap i j t hit hjt hij
          linear_combination (relation m i * z (insert i t)) * this
    simp only [delta, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_congr rfl fun i _ => key i, Finset.sum_sub_distrib, ← Finset.mul_sum, h0]
    simp
  · simp only [delta, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · have h3 : j ∈ insert j s := by simp
      simp only [if_neg hj, hmt, if_pos h3, Finset.erase_insert hj]
      have := koszulSign_mul_self j s
      linear_combination (relation m j * z s) * this
    · intro i _ hij
      split_ifs with his
      · rfl
      · have : j ∉ insert i s := by simp [hj, Ne.symm hij]
        simp [hmt, this]
    · simp

noncomputable def relIdeal (m : ℕ) : Ideal (R m) := Ideal.span (Set.range (relation m))

lemma smul_ker_le_range (m : ℕ) :
    relIdeal m • LinearMap.ker (deltaL m) ≤ LinearMap.range (deltaL m) := by
  rw [Submodule.smul_le]
  intro r hr z hz
  have hz' : delta z = 0 := LinearMap.mem_ker.mp hz
  unfold relIdeal at hr
  induction hr using Submodule.span_induction with
  | mem r hr =>
    obtain ⟨j, rfl⟩ := hr
    exact ⟨hmt j z, delta_hmt j z hz'⟩
  | zero => simp
  | add x y _ _ hx hy => rw [add_smul]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [smul_eq_mul, mul_smul]; exact Submodule.smul_mem _ a hx

lemma X_mem_radical (m : ℕ) (i : Fin (m + 1)) (hi : (m + 1) / 2 ≤ i.val) :
    (MvPolynomial.X i : R m) ∈ (relIdeal m).radical := by
  induction' hn : m - i.val using Nat.strong_induction_on with n ih generalizing i
  have hj : 2 * i.val - m < m + 1 := by omega
  have hrel : relation m ⟨2 * i.val - m, hj⟩ ∈ (relIdeal m).radical :=
    Ideal.le_radical (Ideal.subset_span ⟨_, rfl⟩)
  have hsplit : relation m ⟨2 * i.val - m, hj⟩
      = (MvPolynomial.X i : R m) * MvPolynomial.X i
        + ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
            if a.val + b.val = 2 * i.val ∧ ¬ (a = i ∧ b = i)
              then (MvPolynomial.X a : R m) * MvPolynomial.X b else 0 := by
    have h1 : (MvPolynomial.X i : R m) * MvPolynomial.X i
        = ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
            if a = i then (if b = i then (MvPolynomial.X a : R m) * MvPolynomial.X b else 0)
              else 0 := by
      simp
    rw [h1, relation, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    have e1 : m + (2 * i.val - m) = 2 * i.val := by omega
    simp only [e1]
    by_cases hab : a.val + b.val = 2 * i.val
    · by_cases ha : a = i
      · by_cases hb : b = i
        · simp [ha, hb]
          omega
        · simp [ha, hb]
      · simp [hab, ha]
    · have : ¬ (a = i ∧ b = i) := by
        rintro ⟨rfl, rfl⟩
        omega
      by_cases ha : a = i
      · by_cases hb : b = i
        · exact absurd ⟨ha, hb⟩ this
        · simp [ha, hb]
      · simp [hab, ha]
  rw [hsplit] at hrel
  have hrest : (∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
            if a.val + b.val = 2 * i.val ∧ ¬ (a = i ∧ b = i)
              then (MvPolynomial.X a : R m) * MvPolynomial.X b else 0)
      ∈ (relIdeal m).radical := by
    refine Ideal.sum_mem _ fun a _ => Ideal.sum_mem _ fun b _ => ?_
    split_ifs with hab
    · obtain ⟨hab1, hab2⟩ := hab
      rcases lt_or_ge i.val a.val with h | h
      · exact Ideal.mul_mem_right _ _ (ih (m - a.val) (by omega) a (by omega) rfl)
      · have hb : i.val < b.val := by
          by_contra hcon
          apply hab2
          constructor <;> apply Fin.ext <;> omega
        exact Ideal.mul_mem_left _ _ (ih (m - b.val) (by omega) b (by omega) rfl)
    · exact Ideal.zero_mem _
  have key : (MvPolynomial.X i : R m) * MvPolynomial.X i ∈ (relIdeal m).radical :=
    (Ideal.add_mem_iff_left _ hrest).mp hrel
  exact Ideal.mem_radical_of_pow_mem (by rw [pow_two]; exact key)

noncomputable def highIdeal (m : ℕ) : Ideal (R m) :=
  Ideal.span {f | ∃ i : Fin (m + 1), (m + 1) / 2 ≤ i.val ∧ f = MvPolynomial.X i}

lemma exists_highIdeal_pow_le (m : ℕ) : ∃ N : ℕ, highIdeal m ^ N ≤ relIdeal m := by
  have h : highIdeal m ≤ (relIdeal m).radical := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨i, hi, rfl⟩
    exact X_mem_radical m i hi
  exact Ideal.exists_pow_le_of_le_radical_of_fg h (IsNoetherian.noetherian _)

def highSum {m : ℕ} (e : Fin (m + 1) →₀ ℕ) : ℕ :=
  ∑ i : Fin (m + 1), if (m + 1) / 2 ≤ i.val then e i else 0

lemma monomial_mem (m : ℕ) (e : Fin (m + 1) →₀ ℕ) (c : ℚ) :
    (MvPolynomial.monomial e c : R m) ∈ highIdeal m ^ highSum e := by
  rw [MvPolynomial.monomial_eq]
  apply Ideal.mul_mem_left
  rw [Finsupp.prod_fintype _ _ (by simp)]
  unfold highSum
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Ideal.prod_mem_prod
  intro i _
  split_ifs with h
  · have hX : (MvPolynomial.X i : R m) ∈ highIdeal m := Ideal.subset_span ⟨i, h, rfl⟩
    exact Ideal.pow_mem_pow hX _
  · simp

lemma mem_pow_of_support (m M : ℕ) (f : R m)
    (h : ∀ e, MvPolynomial.coeff e f ≠ 0 → M ≤ highSum e) : f ∈ highIdeal m ^ M := by
  rw [MvPolynomial.as_sum f]
  refine Ideal.sum_mem _ fun e he => ?_
  exact Ideal.pow_le_pow_right (h e (MvPolynomial.mem_support_iff.mp he)) (monomial_mem m e _)

lemma mem_smul_top_of_forall (m : ℕ) (I : Ideal (R m)) (p : Chains m) (h : ∀ s, p s ∈ I) :
    p ∈ I • (⊤ : Submodule (R m) (Chains m)) := by
  have hp : p = ∑ s, p s • (Pi.single s 1 : Chains m) := by
    funext t
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hp]
  exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem_smul (h s) Submodule.mem_top

lemma count_bound (m a k : ℕ) (hm : 4 ≤ m) (ha : 2 * ((m + 1) / 2) ≤ a) (hk : 3 ≤ k)
    (s : Finset (Fin (m + 1))) (e : Fin (m + 1) →₀ ℕ)
    (hw : weight s e = k) (hd : degree s e = a * (k - 3) + 4 * m - 1) :
    2 * k ≤ 2 * m * highSum e + 4 * m * (m + 1) + 6 * ((m + 1) / 2) := by
  unfold weight at hw
  unfold degree at hd
  have h1 : (∑ j ∈ s, (2 * (m + j.val) - 1)) ≤ (m + 1) * (4 * m) := by
    have := Finset.sum_le_card_nsmul s (fun j : Fin (m + 1) => 2 * (m + j.val) - 1) (4 * m)
      (fun j _ => by have := j.isLt; omega)
    have hc : s.card ≤ m + 1 := by simpa using Finset.card_le_univ s
    calc (∑ j ∈ s, (2 * (m + j.val) - 1)) ≤ s.card • (4 * m) := this
      _ = s.card * (4 * m) := by simp
      _ ≤ (m + 1) * (4 * m) := Nat.mul_le_mul_right _ hc
  have h2 : (∑ i : Fin (m + 1), 2 * i.val * e i)
      ≤ 2 * ((m + 1) / 2 - 1) * (∑ i : Fin (m + 1), e i) + 2 * m * highSum e := by
    unfold highSum
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with h
    · have : 2 * i.val * e i ≤ 2 * m * e i := Nat.mul_le_mul_right _ (by have := i.isLt; omega)
      omega
    · have : 2 * i.val * e i ≤ 2 * ((m + 1) / 2 - 1) * e i := Nat.mul_le_mul_right _ (by omega)
      omega
  have h3 : (∑ i : Fin (m + 1), e i) ≤ k := by omega
  have h4 : 2 * ((m + 1) / 2 - 1) * (∑ i : Fin (m + 1), e i) ≤ 2 * ((m + 1) / 2 - 1) * k :=
    Nat.mul_le_mul_left _ h3
  have h5 : 2 * ((m + 1) / 2) * (k - 3) ≤ a * (k - 3) := Nat.mul_le_mul_right _ ha
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨h', hh'⟩ : ∃ h', (m + 1) / 2 = h' + 1 := ⟨(m + 1) / 2 - 1, by omega⟩
  rw [hh'] at h4 h5 h2 ⊢
  simp only [Nat.add_sub_cancel, Nat.add_sub_cancel_left] at h4 h5 hd h2
  have e1 : 2 * (h' + 1) * k' = 2 * (h' * k') + 2 * k' := by ring
  have e2 : 2 * h' * (3 + k') = 2 * (h' * k') + 6 * h' := by ring
  have e3 : (m + 1) * (4 * m) = 4 * m * (m + 1) := by ring
  rw [e1] at h5
  rw [e2] at h4
  rw [e3] at h1
  generalize h' * k' = P at h4 h5
  generalize 2 * m * highSum e = Q at h2 ⊢
  generalize 4 * m * (m + 1) = S at h1 ⊢
  omega

end OMA.S_arxiv_2210_16783

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_16783.main := by
  intro m hm a ha _ _
  obtain ⟨c, hc⟩ := Ideal.exists_pow_inf_eq_pow_smul (OMA.S_arxiv_2210_16783.relIdeal m) (LinearMap.ker (OMA.S_arxiv_2210_16783.deltaL m))
  obtain ⟨N, hN⟩ := OMA.S_arxiv_2210_16783.exists_highIdeal_pow_le m
  refine ⟨m * (N * (c + 1)) + 2 * m * (m + 1) + 3 * ((m + 1) / 2) + 3, fun k hk p hp hdp => ?_⟩
  have hcoord : ∀ s, p s ∈ OMA.S_arxiv_2210_16783.relIdeal m ^ (c + 1) := by
    intro s
    have h1 : p s ∈ OMA.S_arxiv_2210_16783.highIdeal m ^ (N * (c + 1)) := by
      apply OMA.S_arxiv_2210_16783.mem_pow_of_support
      intro e he
      obtain ⟨hw, hd⟩ := hp s e he
      have hb := OMA.S_arxiv_2210_16783.count_bound m a k hm ha (by omega) s e hw hd
      have h3 : m * (N * (c + 1)) ≤ m * OMA.S_arxiv_2210_16783.highSum e := by linarith
      exact Nat.le_of_mul_le_mul_left h3 (by omega)
    rw [pow_mul] at h1
    exact Ideal.pow_right_mono hN _ h1
  have hmem : p ∈ OMA.S_arxiv_2210_16783.relIdeal m ^ (c + 1) • (⊤ : Submodule (OMA.S_arxiv_2210_16783.R m) (OMA.S_arxiv_2210_16783.Chains m))
      ⊓ LinearMap.ker (OMA.S_arxiv_2210_16783.deltaL m) :=
    ⟨OMA.S_arxiv_2210_16783.mem_smul_top_of_forall m _ p hcoord, LinearMap.mem_ker.mpr hdp⟩
  rw [hc (c + 1) (Nat.le_succ c)] at hmem
  have h2 : OMA.S_arxiv_2210_16783.relIdeal m ^ (c + 1 - c) •
      (OMA.S_arxiv_2210_16783.relIdeal m ^ c • (⊤ : Submodule (OMA.S_arxiv_2210_16783.R m) (OMA.S_arxiv_2210_16783.Chains m)) ⊓ LinearMap.ker (OMA.S_arxiv_2210_16783.deltaL m))
      ≤ OMA.S_arxiv_2210_16783.relIdeal m • LinearMap.ker (OMA.S_arxiv_2210_16783.deltaL m) := by
    rw [Nat.add_sub_cancel_left, pow_one]
    exact Submodule.smul_mono le_rfl inf_le_right
  obtain ⟨q, hq⟩ := OMA.S_arxiv_2210_16783.smul_ker_le_range m (h2 hmem)
  exact ⟨q, hq⟩
