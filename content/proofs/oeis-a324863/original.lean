import OMAStatements.S_oeis_a324863
import Mathlib.Tactic.NormNum.Prime

namespace DisproofA324863

open OMA.S_oeis_a324863

private lemma sum_le_of_nodup_subset : ∀ (l1 l2 : List Nat),
    l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.sum ≤ l2.sum
  | [], _, _, _ => Nat.zero_le _
  | a :: t, l2, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l2 := hsub a (by simp)
    rcases List.append_of_mem ha with ⟨pre, post, rfl⟩
    have hsub' : ∀ x ∈ t, x ∈ pre ++ post := by
      intro x hx
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      have hmem : x ∈ pre ++ a :: post := hsub x (by simp [hx])
      simp only [List.mem_append, List.mem_cons] at hmem ⊢
      rcases hmem with h | rfl | h
      · exact Or.inl h
      · exact absurd rfl hne
      · exact Or.inr h
    have ih := sum_le_of_nodup_subset t (pre ++ post) hnd.2 hsub'
    simp only [List.sum_cons, List.sum_append] at ih ⊢
    omega

private lemma le_foldl_max_init (l : List Nat) (acc : Nat) : acc ≤ l.foldl max acc := by
  induction l generalizing acc with
  | nil => exact Nat.le_refl acc
  | cons x xs ih =>
    exact Nat.le_trans (Nat.le_max_left acc x) (ih (max acc x))

private lemma mem_le_foldl_max (l : List Nat) (acc x : Nat) (hx : x ∈ l) :
    x ≤ l.foldl max acc := by
  induction l generalizing acc with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Nat.le_trans (Nat.le_max_right acc x) (le_foldl_max_init ys (max acc x))
    · exact ih (max acc y) hx

private lemma pf_eq_of_list (n : Nat) (l : List Nat)
    (hprod : l.prod = n) (hpr : ∀ p ∈ l, p.Prime) (hs : l.Pairwise (· ≤ ·)) :
    n.primeFactorsList = l := by
  have h := Nat.primeFactorsList_unique hprod hpr
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ => Nat.le_antisymm)
    (Nat.primeFactorsList_sorted n).pairwise hs h.symm

private lemma prime_2 : Nat.Prime 2 := by norm_num
private lemma prime_7 : Nat.Prime 7 := by norm_num
private lemma prime_13 : Nat.Prime 13 := by norm_num
private lemma prime_31 : Nat.Prime 31 := by norm_num

private lemma pf_1 : (1 : Nat).primeFactorsList = [] := Nat.primeFactorsList_one

private lemma pf_13 : (13 : Nat).primeFactorsList = [13] :=
  pf_eq_of_list 13 [13] rfl (by simp [prime_13]) (by simp)

private lemma pf_169 : (169 : Nat).primeFactorsList = [13, 13] :=
  pf_eq_of_list 169 [13, 13] rfl (by simp [prime_13]) (by simp)

private lemma pf_2197 : (2197 : Nat).primeFactorsList = [13, 13, 13] :=
  pf_eq_of_list 2197 [13, 13, 13] rfl (by simp [prime_13]) (by simp)

private lemma pf_28561 : (28561 : Nat).primeFactorsList = [13, 13, 13, 13] :=
  pf_eq_of_list 28561 [13, 13, 13, 13] rfl (by simp [prime_13]) (by simp)

private lemma pf_57122 : (57122 : Nat).primeFactorsList = [2, 13, 13, 13, 13] :=
  pf_eq_of_list 57122 [2, 13, 13, 13, 13] rfl (by simp [prime_2, prime_13]) (by simp)

private lemma filter_prime_cons_true {p : Nat} {l : List Nat} (hp : p.Prime) :
    ((p :: l).filter fun k => decide k.Prime) = p :: (l.filter fun k => decide k.Prime) := by
  simp [hp]

private lemma filter_prime_cons_false {p : Nat} {l : List Nat} (hp : ¬ p.Prime) :
    ((p :: l).filter fun k => decide k.Prime) = (l.filter fun k => decide k.Prime) := by
  simp [hp]

private lemma primeIndex_2 : primeIndex 2 = 0 := by
  unfold primeIndex
  change (([0, 1] : List Nat).filter fun k => decide k.Prime).length = 0
  rw [filter_prime_cons_false (by norm_num), filter_prime_cons_false (by norm_num)]
  rfl

private lemma primeIndex_13 : primeIndex 13 = 5 := by
  unfold primeIndex
  change (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] : List Nat).filter
    fun k => decide k.Prime).length = 5
  rw [filter_prime_cons_false (by norm_num),
      filter_prime_cons_false (by norm_num),
      filter_prime_cons_true (by norm_num),
      filter_prime_cons_true (by norm_num),
      filter_prime_cons_false (by norm_num),
      filter_prime_cons_true (by norm_num),
      filter_prime_cons_false (by norm_num),
      filter_prime_cons_true (by norm_num),
      filter_prime_cons_false (by norm_num),
      filter_prime_cons_false (by norm_num),
      filter_prime_cons_false (by norm_num),
      filter_prime_cons_true (by norm_num),
      filter_prime_cons_false (by norm_num)]
  rfl

private lemma encode_2197 : encodeFactors (2197 : Nat).primeFactorsList = 224 := by
  rw [pf_2197]
  simp only [encodeFactors, primeIndex_13]
  rfl

private lemma encode_28561 : encodeFactors (28561 : Nat).primeFactorsList = 480 := by
  rw [pf_28561]
  simp only [encodeFactors, primeIndex_13]
  rfl

private lemma encode_57122 : encodeFactors (57122 : Nat).primeFactorsList = 961 := by
  rw [pf_57122]
  simp only [encodeFactors, primeIndex_2, primeIndex_13]
  rfl

private lemma properSum_961_lt :
    ((List.range 961).filter fun d => d != 0 && 961 % d == 0).sum < 1024 := by
  have hnd : ((List.range 961).filter fun d => d != 0 && 961 % d == 0).Nodup :=
    List.Nodup.filter _ List.nodup_range
  have hsub : ∀ d ∈ (List.range 961).filter (fun d => d != 0 && 961 % d == 0), d ∈ [1, 31] := by
    intro d hd
    simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, bne_iff_ne, ne_eq,
      beq_iff_eq] at hd
    rcases hd with ⟨hlt, hne, hmod⟩
    have hdvd : d ∣ 31 ^ 2 := by
      have : 31 ^ 2 = 961 := rfl
      rw [this]
      exact Nat.dvd_of_mod_eq_zero hmod
    rw [Nat.dvd_prime_pow prime_31] at hdvd
    rcases hdvd with ⟨i, hi, rfl⟩
    have : i = 0 ∨ i = 1 := by
      by_cases h2 : i = 2
      · subst h2; omega
      · omega
    rcases this with rfl | rfl <;> simp
  have hle := sum_le_of_nodup_subset _ [1, 31] hnd hsub
  simp only [List.sum_cons, List.sum_nil] at hle
  omega

private lemma properSum_224_lt :
    ((List.range 224).filter fun d => d != 0 && 224 % d == 0).sum < 1024 := by
  have hnd : ((List.range 224).filter fun d => d != 0 && 224 % d == 0).Nodup :=
    List.Nodup.filter _ List.nodup_range
  let L : List Nat := [1, 2, 4, 8, 16, 32, 7, 14, 28, 56, 112]
  have hsub : ∀ d ∈ (List.range 224).filter (fun d => d != 0 && 224 % d == 0), d ∈ L := by
    intro d hd
    simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, bne_iff_ne, ne_eq,
      beq_iff_eq] at hd
    rcases hd with ⟨hlt, hne, hmod⟩
    have hdvd : d ∣ 2 ^ 5 * 7 := by
      have : 2 ^ 5 * 7 = 224 := rfl
      rw [this]
      exact Nat.dvd_of_mod_eq_zero hmod
    by_cases h7 : 7 ∣ d
    · rcases h7 with ⟨e, rfl⟩
      have he : e ∣ 2 ^ 5 := by
        have hmul : 7 * e ∣ 7 * 2 ^ 5 := by rwa [Nat.mul_comm 7 (2 ^ 5)]
        exact (Nat.mul_dvd_mul_iff_left (by omega)).mp hmul
      rw [Nat.dvd_prime_pow prime_2] at he
      rcases he with ⟨i, hi, rfl⟩
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
        by_cases h5 : i = 5
        · subst h5; omega
        · omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [L]
    · have hcop : Nat.Coprime d 7 := (prime_7.coprime_iff_not_dvd.mpr h7).symm
      have hd32 : d ∣ 2 ^ 5 := hcop.dvd_of_dvd_mul_right hdvd
      rw [Nat.dvd_prime_pow prime_2] at hd32
      rcases hd32 with ⟨i, hi, rfl⟩
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [L]
  have hle := sum_le_of_nodup_subset _ L hnd hsub
  have hL : L.sum = 280 := rfl
  omega

private lemma properSum_480_ge :
    1024 ≤ ((List.range 480).filter fun d => d != 0 && 480 % d == 0).sum := by
  let L : List Nat := [240, 160, 120, 96, 80, 60, 48, 40, 32, 30, 24, 20, 16, 15, 12, 10, 8, 6, 5, 4]
  have hnd : L.Nodup := by simp [L]
  have hsub : ∀ d ∈ L, d ∈ (List.range 480).filter (fun d => d != 0 && 480 % d == 0) := by
    intro d hd
    simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, bne_iff_ne, ne_eq,
      beq_iff_eq]
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hle := sum_le_of_nodup_subset L _ hnd hsub
  have hL : L.sum = 1026 := rfl
  omega

private lemma mask_57122_lt : mask 57122 < 1024 := by
  unfold mask
  dsimp only
  rw [encode_57122]
  exact Nat.or_lt_two_pow (n := 10) (by omega) properSum_961_lt

private lemma mask_2197_lt : mask 2197 < 1024 := by
  unfold mask
  dsimp only
  rw [encode_2197]
  exact Nat.or_lt_two_pow (n := 10) (by omega) properSum_224_lt

private lemma mask_28561_ge : 1024 ≤ mask 28561 := by
  unfold mask
  dsimp only
  rw [encode_28561]
  exact Nat.le_trans properSum_480_ge Nat.right_le_or

private lemma xor_ge_two_pow {a b k : Nat} (ha : a < 2 ^ k) (hb : 2 ^ k ≤ b) :
    2 ^ k ≤ a ^^^ b := by
  have hb0 : b ≠ 0 := by
    have : 0 < 2 ^ k := Nat.two_pow_pos k
    omega
  have hk_le : k ≤ b.log2 := (Nat.le_log2 hb0).mpr hb
  have hbt : b.testBit b.log2 = true := Nat.testBit_log2 hb0
  have hat : a.testBit b.log2 = false := by
    apply Nat.testBit_lt_two_pow
    exact Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) hk_le)
  have hxt : (a ^^^ b).testBit b.log2 = true := by
    rw [Nat.testBit_xor, hat, hbt]
    rfl
  have hpow_le : 2 ^ b.log2 ≤ a ^^^ b := Nat.ge_two_pow_of_testBit hxt
  exact Nat.le_trans (Nat.pow_le_pow_right (by omega) hk_le) hpow_le

private lemma transform_28561_eq : transform 28561 = mask 2197 ^^^ mask 28561 := by
  unfold transform divisorList
  rw [pf_28561]
  have hdl : (factorProducts [13, 13, 13, 13]).eraseDups = [1, 13, 169, 2197, 28561] := rfl
  rw [hdl]
  have hq1 : (28561 / 1 : Nat) = 28561 := rfl
  have hq13 : (28561 / 13 : Nat) = 2197 := rfl
  have hq169 : (28561 / 169 : Nat) = 169 := rfl
  have hq2197 : (28561 / 2197 : Nat) = 13 := rfl
  have hq28561 : (28561 / 28561 : Nat) = 1 := rfl
  have hn1 : decide (28561 / 1 : Nat).primeFactorsList.Nodup = false := by
    rw [hq1, pf_28561]; simp
  have hn13 : decide (28561 / 13 : Nat).primeFactorsList.Nodup = false := by
    rw [hq13, pf_2197]; simp
  have hn169 : decide (28561 / 169 : Nat).primeFactorsList.Nodup = false := by
    rw [hq169, pf_169]; simp
  have hn2197 : decide (28561 / 2197 : Nat).primeFactorsList.Nodup = true := by
    rw [hq2197, pf_13]; simp
  have hn28561 : decide (28561 / 28561 : Nat).primeFactorsList.Nodup = true := by
    rw [hq28561, pf_1]; simp
  simp only [List.filter_cons, List.filter_nil, hn1, hn13, hn169, hn2197, hn28561,
    Bool.false_eq_true, ↓reduceIte, List.foldl_cons, List.foldl_nil, Nat.zero_xor]

private lemma transform_28561_ge : 1024 ≤ transform 28561 := by
  rw [transform_28561_eq]
  exact xor_ge_two_pow (k := 10) mask_2197_lt mask_28561_ge

private lemma bitLength_57122_le : bitLength (mask 57122) ≤ 10 := by
  unfold bitLength
  split
  · omega
  · next hne =>
    have hlt : (mask 57122).log2 < 10 := (Nat.log2_lt hne).mpr mask_57122_lt
    omega

private lemma bitLength_transform_28561_ge : 11 ≤ bitLength (transform 28561) := by
  unfold bitLength
  have hge := transform_28561_ge
  have hne : transform 28561 ≠ 0 := by omega
  rw [if_neg hne]
  have hlog : 10 ≤ (transform 28561).log2 := (Nat.le_log2 hne).mpr hge
  omega

private lemma mem_divisorList_57122 : 28561 ∈ divisorList 57122 := by
  unfold divisorList
  rw [pf_57122, List.mem_eraseDups]
  simp [factorProducts]

end DisproofA324863

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a324863.main) := by
  intro h
  have h57122 := h 57122 (by omega)
  have hmem : OMA.S_oeis_a324863.bitLength (OMA.S_oeis_a324863.transform 28561) ∈
      (OMA.S_oeis_a324863.divisorList 57122).map
        (fun d => OMA.S_oeis_a324863.bitLength (OMA.S_oeis_a324863.transform d)) :=
    List.mem_map_of_mem DisproofA324863.mem_divisorList_57122
  have hle := DisproofA324863.mem_le_foldl_max _ 0 _ hmem
  have h1 := DisproofA324863.bitLength_57122_le
  have h2 := DisproofA324863.bitLength_transform_28561_ge
  omega
