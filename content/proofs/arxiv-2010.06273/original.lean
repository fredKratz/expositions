import OMAStatements.S_arxiv_2010_06273

namespace OMA.P_arxiv_2010_06273

open Filter
open scoped Topology

/-! ### Section 0: Exact local copies of private definitions from `OMA.S_arxiv_2010_06273` -/

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

def sameRelativeOrder {k n : ℕ} (pattern : Perm k) (host : Perm n)
    (positions : Fin k → Fin n) : Prop :=
  ∀ i j, pattern i < pattern j ↔ host (positions i) < host (positions j)

def avoids (B : (n : ℕ) → Set (Perm n)) {n : ℕ} (host : Perm n) : Prop :=
  ∀ k, ∀ pattern ∈ B k,
    ¬ ∃ positions : Fin k ↪o Fin n, sameRelativeOrder pattern host positions

def blockSum (skew : Bool) {m n : ℕ} (left : Perm m) (right : Perm n) :
    Perm (m + n) :=
  let split := (finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m + n)).symm
  let blocks := Equiv.sumCongr left right
  if skew then
    (split.trans blocks).trans ((Equiv.sumComm (Fin m) (Fin n)).trans
      (finSumFinEquiv.trans (Equiv.cast (congrArg Fin (Nat.add_comm n m)))))
  else
    (split.trans blocks).trans split.symm

def closedUnder (B : (n : ℕ) → Set (Perm n)) (skew : Bool) : Prop :=
  ∀ {m n : ℕ} (left : Perm m) (right : Perm n),
    avoids B left → avoids B right → avoids B (blockSum skew left right)

def window {k n : ℕ} (start : ℕ) (fits : start + k ≤ n) :
    Fin k → Fin n :=
  fun i => ⟨start + i.val, by have hi := i.isLt; omega⟩

noncomputable def frequency {k n : ℕ} (pattern : Perm k) (host : Perm n) : ℝ :=
  ({start : ℕ | ∃ fits : start + k ≤ n,
    sameRelativeOrder pattern host (window start fits)}.ncard : ℝ) / n

def feasibleRegion (B : (n : ℕ) → Set (Perm n)) (k : ℕ) :
    Set (Perm k → ℝ) :=
  {v | (∀ pattern, v pattern ∈ Set.Icc 0 1) ∧
    ∃ (sizes : ℕ → ℕ) (hosts : (t : ℕ) → Perm (sizes t)),
      (∀ t, avoids B (hosts t)) ∧ Tendsto sizes atTop atTop ∧
        ∀ pattern : Perm k,
          Tendsto (fun t => frequency pattern (hosts t)) atTop (𝓝 (v pattern))}

/-! ### Section 1: Standardization, `blockSum false`, cuts, and hereditary `⊕`-closure -/

def rankFun {n : ℕ} (f : Fin n → ℤ) (i : Fin n) : Fin n :=
  ⟨(Finset.univ.filter (fun j : Fin n => f j < f i)).card, by
    have hss : Finset.univ.filter (fun j : Fin n => f j < f i) ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, fun hEq => ?_⟩
      have hi : i ∈ Finset.univ.filter (fun j : Fin n => f j < f i) := by
        rw [hEq]; exact Finset.mem_univ i
      exact lt_irrefl (f i) (Finset.mem_filter.mp hi).2
    simpa using Finset.card_lt_card hss⟩

lemma rankFun_lt_iff {n : ℕ} {f : Fin n → ℤ} (_hf : Function.Injective f) (i j : Fin n) :
    rankFun f i < rankFun f j ↔ f i < f j := by
  constructor
  · intro hlt
    by_contra hge
    have hle : f j ≤ f i := le_of_not_gt hge
    have hsub : Finset.univ.filter (fun k : Fin n => f k < f j) ⊆
        Finset.univ.filter (fun k : Fin n => f k < f i) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact lt_of_lt_of_le hk hle
    have hcard := Finset.card_le_card hsub
    exact not_lt_of_ge hcard hlt
  · intro hlt
    have hss : Finset.univ.filter (fun k : Fin n => f k < f i) ⊂
        Finset.univ.filter (fun k : Fin n => f k < f j) := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
          fun hi => lt_irrefl _ (Finset.mem_filter.mp hi).2⟩
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact lt_trans hk hlt
    exact Finset.card_lt_card hss

lemma rankFun_injective {n : ℕ} {f : Fin n → ℤ} (hf : Function.Injective f) :
    Function.Injective (rankFun f) := by
  intro i j hEq
  by_contra hne
  rcases lt_or_gt_of_ne (fun h => hne (hf h)) with hlt | hgt
  · exact lt_irrefl _ (hEq ▸ (rankFun_lt_iff hf i j).mpr hlt)
  · exact lt_irrefl _ (hEq ▸ (rankFun_lt_iff hf j i).mpr hgt)

noncomputable def std {n : ℕ} (f : Fin n → ℤ) (hf : Function.Injective f) : Perm n :=
  Equiv.ofBijective (rankFun f) (Finite.injective_iff_bijective.mp (rankFun_injective hf))

lemma std_lt_iff {n : ℕ} {f : Fin n → ℤ} (hf : Function.Injective f) (i j : Fin n) :
    std f hf i < std f hf j ↔ f i < f j :=
  rankFun_lt_iff hf i j

lemma perm_val_eq_card_lt {n : ℕ} (σ : Perm n) (i : Fin n) :
    (σ i).val = (Finset.univ.filter (fun j : Fin n => σ j < σ i)).card := by
  have himg : (Finset.univ.filter (fun j : Fin n => σ j < σ i)).image σ =
      Finset.univ.filter (fun k : Fin n => k < σ i) := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact hj
    · intro hk; exact ⟨σ.symm k, by simpa using hk, by simp⟩
  have hcard1 : (Finset.univ.filter (fun j : Fin n => σ j < σ i)).card =
      (Finset.univ.filter (fun k : Fin n => k < σ i)).card := by
    rw [← himg, Finset.card_image_of_injective _ σ.injective]
  have hval : (Finset.univ.filter (fun k : Fin n => k < σ i)).image Fin.val =
      Finset.range (σ i).val := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact hk
    · intro hx; exact ⟨⟨x, lt_trans hx (σ i).isLt⟩, hx, rfl⟩
  rw [hcard1, ← Finset.card_image_of_injective _ Fin.val_injective, hval, Finset.card_range]

lemma perm_eq_of_lt_iff {n : ℕ} {σ τ : Perm n}
    (h : ∀ i j : Fin n, σ i < σ j ↔ τ i < τ j) : σ = τ := by
  ext i
  rw [perm_val_eq_card_lt σ i, perm_val_eq_card_lt τ i]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact h j i

lemma blockSum_false_castAdd {m n : ℕ} (left : Perm m) (right : Perm n) (i : Fin m) :
    blockSum false left right (Fin.castAdd n i) = Fin.castAdd n (left i) := by
  simp [blockSum, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_apply_left]

lemma blockSum_false_natAdd {m n : ℕ} (left : Perm m) (right : Perm n) (j : Fin n) :
    blockSum false left right (Fin.natAdd m j) = Fin.natAdd m (right j) := by
  simp [blockSum, finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_apply_right]

lemma blockSum_false_apply_lt {m n : ℕ} (left : Perm m) (right : Perm n)
    (i : Fin (m + n)) (hi : i.val < m) :
    (blockSum false left right i).val = (left ⟨i.val, hi⟩).val := by
  have hcast : i = Fin.castAdd n ⟨i.val, hi⟩ := Fin.ext rfl
  conv_lhs => rw [hcast, blockSum_false_castAdd]
  rfl

lemma blockSum_false_apply_ge {m n : ℕ} (left : Perm m) (right : Perm n)
    (i : Fin (m + n)) (hi : m ≤ i.val) :
    (blockSum false left right i).val = m + (right ⟨i.val - m, by omega⟩).val := by
  have hnat : i = Fin.natAdd m ⟨i.val - m, by omega⟩ := Fin.ext (by simp [Fin.natAdd]; omega)
  conv_lhs => rw [hnat, blockSum_false_natAdd]
  rfl

lemma blockSum_false_lt_left {m n : ℕ} (left : Perm m) (right : Perm n)
    {i j : Fin (m + n)} (hi : i.val < m) (hj : j.val < m) :
    blockSum false left right i < blockSum false left right j ↔
      left ⟨i.val, hi⟩ < left ⟨j.val, hj⟩ := by
  change (blockSum false left right i).val < (blockSum false left right j).val ↔ _
  rw [blockSum_false_apply_lt left right i hi, blockSum_false_apply_lt left right j hj]
  rfl

lemma blockSum_false_lt_right {m n : ℕ} (left : Perm m) (right : Perm n)
    {i j : Fin (m + n)} (hi : m ≤ i.val) (hj : m ≤ j.val) :
    blockSum false left right i < blockSum false left right j ↔
      right ⟨i.val - m, by omega⟩ < right ⟨j.val - m, by omega⟩ := by
  change (blockSum false left right i).val < (blockSum false left right j).val ↔ _
  rw [blockSum_false_apply_ge left right i hi, blockSum_false_apply_ge left right j hj]
  exact Nat.add_lt_add_iff_left

lemma blockSum_false_lt_cross {m n : ℕ} (left : Perm m) (right : Perm n)
    {i j : Fin (m + n)} (hi : i.val < m) (hj : m ≤ j.val) :
    blockSum false left right i < blockSum false left right j := by
  change (blockSum false left right i).val < (blockSum false left right j).val
  rw [blockSum_false_apply_lt left right i hi, blockSum_false_apply_ge left right j hj]
  have hlt := (left ⟨i.val, hi⟩).isLt
  omega

noncomputable def slicePerm {n : ℕ} (π : Perm n) (lo hi : ℕ) (hhi : hi ≤ n) : Perm (hi - lo) :=
  std (fun i : Fin (hi - lo) => ((π ⟨lo + i.val, by omega⟩).val : ℤ)) (by
    intro a b hab
    have hval : (π ⟨lo + a.val, by omega⟩).val = (π ⟨lo + b.val, by omega⟩).val :=
      Int.ofNat.inj hab
    have hinj := π.injective (Fin.ext hval)
    exact Fin.ext (by have := congrArg Fin.val hinj; dsimp at this; omega))

lemma slicePerm_lt_iff {n : ℕ} (π : Perm n) (lo hi : ℕ) (hhi : hi ≤ n)
    (i j : Fin (hi - lo)) :
    slicePerm π lo hi hhi i < slicePerm π lo hi hhi j ↔
      π ⟨lo + i.val, by omega⟩ < π ⟨lo + j.val, by omega⟩ := by
  unfold slicePerm
  exact (std_lt_iff _ i j).trans Int.ofNat_lt

lemma slicePerm_zero_self {n : ℕ} (π : Perm n) :
    slicePerm π 0 n le_rfl = π := by
  apply perm_eq_of_lt_iff
  intro i j
  rw [slicePerm_lt_iff]
  have hi : (⟨0 + i.val, by omega⟩ : Fin n) = i := Fin.ext (by simp)
  have hj : (⟨0 + j.val, by omega⟩ : Fin n) = j := Fin.ext (by simp)
  rw [hi, hj]

def IsCut {n : ℕ} (π : Perm n) (c : ℕ) : Prop :=
  ∀ (i j : Fin n), i.val < c → c ≤ j.val → π i < π j

def IsIndec {n : ℕ} (π : Perm n) : Prop :=
  0 < n ∧ ∀ c : ℕ, 0 < c → c < n → ¬ IsCut π c

def HasIndecDecomp (I₀ : (n : ℕ) → Set (Perm n)) {n : ℕ} (π : Perm n) : Prop :=
  ∃ (r : ℕ) (c : Fin (r + 1) → ℕ),
    c 0 = 0 ∧ c ⟨r, Nat.lt_succ_self r⟩ = n ∧ StrictMono c ∧
      (∀ j : Fin (r + 1), IsCut π (c j)) ∧
      (∀ j : Fin r, ∃ hhi : c j.succ ≤ n,
        slicePerm π (c j.castSucc) (c j.succ) hhi ∈ I₀ (c j.succ - c j.castSucc))

lemma isCut_zero {n : ℕ} (π : Perm n) : IsCut π 0 := by
  intro i _ hi
  omega

lemma isCut_self {n : ℕ} (π : Perm n) : IsCut π n := by
  intro _ j _ hj
  omega

lemma fin_cast_val {k₁ k₂ : ℕ} (hk : k₁ = k₂) (x : Fin k₁) :
    (cast (congrArg Fin hk) x).val = x.val := by
  subst hk; rfl

lemma fin_cast_lt_iff {k₁ k₂ : ℕ} (hk : k₁ = k₂) (a b : Fin k₁) :
    (cast (congrArg Fin hk) a : Fin k₂) < cast (congrArg Fin hk) b ↔ a < b := by
  subst hk; rfl

lemma hasIndecDecomp_of_mem {I₀ : (n : ℕ) → Set (Perm n)} {n : ℕ} {τ : Perm n}
    (hpos : 0 < n) (hmem : τ ∈ I₀ n) : HasIndecDecomp I₀ τ := by
  refine ⟨1, fun j => if j.val = 0 then 0 else n, rfl, rfl, ?_, ?_, ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  · intro j
    fin_cases j
    · exact isCut_zero τ
    · exact isCut_self τ
  · intro j
    fin_cases j
    refine ⟨le_rfl, ?_⟩
    simpa [slicePerm_zero_self] using hmem

lemma hasIndecDecomp_glue {I₀ : (n : ℕ) → Set (Perm n)} {n d : ℕ} {π : Perm n}
    (hd : d ≤ n) (hcut : IsCut π d)
    (hL : HasIndecDecomp I₀ (slicePerm π 0 d hd))
    (hR : HasIndecDecomp I₀ (slicePerm π d n le_rfl)) :
    HasIndecDecomp I₀ π := by
  obtain ⟨r₁, c₁, hc₁0, hc₁r, hsm₁, hcut₁, hmem₁⟩ := hL
  obtain ⟨r₂, c₂, hc₂0, hc₂r, hsm₂, hcut₂, hmem₂⟩ := hR
  have hc₁_le : ∀ j : Fin (r₁ + 1), c₁ j ≤ d := fun j => by
    have hle : c₁ j ≤ c₁ ⟨r₁, Nat.lt_succ_self r₁⟩ := hsm₁.monotone (Fin.le_last j)
    omega
  have hc₂_le : ∀ j : Fin (r₂ + 1), c₂ j ≤ n - d := fun j => by
    have hle : c₂ j ≤ c₂ ⟨r₂, Nat.lt_succ_self r₂⟩ := hsm₂.monotone (Fin.le_last j)
    omega
  let c : Fin (r₁ + r₂ + 1) → ℕ := fun j =>
    if hj : j.val ≤ r₁ then c₁ ⟨j.val, by omega⟩
    else d + c₂ ⟨j.val - r₁, by omega⟩
  have hc_at_r₁ : c ⟨r₁, by omega⟩ = d := by
    simp only [c, le_refl, ↓reduceDIte]
    simpa using hc₁r
  refine ⟨r₁ + r₂, c, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [c, Fin.val_zero, Nat.zero_le, ↓reduceDIte]
    exact hc₁0
  · dsimp only [c]
    by_cases h2 : r₁ + r₂ ≤ r₁
    · have hr₂ : r₂ = 0 := by omega
      subst hr₂
      simp only [add_zero, le_refl, ↓reduceDIte]
      have hd_eq : n - d = 0 := by
        have := hc₂0.symm.trans hc₂r
        omega
      have : d = n := by omega
      simpa [this] using hc₁r
    · rw [dif_neg h2]
      have hidx : (⟨r₁ + r₂ - r₁, by omega⟩ : Fin (r₂ + 1)) = ⟨r₂, Nat.lt_succ_self r₂⟩ :=
        Fin.ext (by simp)
      rw [hidx, hc₂r]
      omega
  · intro a b hab
    dsimp only [c]
    split_ifs with ha hb hb
    · exact hsm₁ (show (⟨a.val, by omega⟩ : Fin (r₁ + 1)) < ⟨b.val, by omega⟩ from hab)
    · have h1 : c₁ ⟨a.val, by omega⟩ ≤ d := hc₁_le _
      have h2 : 0 < c₂ ⟨b.val - r₁, by omega⟩ := by
        have hlt : (⟨0, Nat.zero_lt_succ r₂⟩ : Fin (r₂ + 1)) < ⟨b.val - r₁, by omega⟩ := by
          change 0 < b.val - r₁; omega
        have := hsm₂ hlt
        omega
      omega
    · omega
    · have hlt : (⟨a.val - r₁, by omega⟩ : Fin (r₂ + 1)) < ⟨b.val - r₁, by omega⟩ := by
        change a.val - r₁ < b.val - r₁; omega
      have := hsm₂ hlt
      omega
  · intro j
    dsimp only [c]
    split_ifs with hj
    · intro x y hx hy
      by_cases hy_d : y.val < d
      · have h1 := hcut₁ ⟨j.val, by omega⟩ ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ hx hy
        rw [slicePerm_lt_iff] at h1
        have hx' : (⟨0 + x.val, by omega⟩ : Fin n) = x := Fin.ext (by simp)
        have hy' : (⟨0 + y.val, by omega⟩ : Fin n) = y := Fin.ext (by simp)
        rwa [hx', hy'] at h1
      · exact hcut x y (lt_of_lt_of_le hx (hc₁_le _)) (Nat.le_of_not_lt hy_d)
    · intro x y hx hy
      by_cases hx_d : x.val < d
      · exact hcut x y hx_d (by omega)
      · have h1 := hcut₂ ⟨j.val - r₁, by omega⟩ ⟨x.val - d, by omega⟩ ⟨y.val - d, by omega⟩
          (by dsimp; omega) (by dsimp; omega)
        rw [slicePerm_lt_iff] at h1
        have hx' : (⟨d + (x.val - d), by omega⟩ : Fin n) = x := Fin.ext (by dsimp; omega)
        have hy' : (⟨d + (y.val - d), by omega⟩ : Fin n) = y := Fin.ext (by dsimp; omega)
        rwa [hx', hy'] at h1
  · intro j
    by_cases hj : j.val < r₁
    · have hlo : c j.castSucc = c₁ ⟨j.val, by omega⟩ := by
        dsimp only [c]
        rw [dif_pos (by simp only [Fin.val_castSucc]; omega)]
        congr 1
      have hhi_eq : c j.succ = c₁ ⟨j.val + 1, by omega⟩ := by
        dsimp only [c]
        rw [dif_pos (by simp only [Fin.val_succ]; omega)]
        congr 1
      have hhi_le : c j.succ ≤ n := le_trans (hhi_eq ▸ hc₁_le _) hd
      refine ⟨hhi_le, ?_⟩
      obtain ⟨h1_le, h1_mem⟩ := hmem₁ ⟨j.val, hj⟩
      have hlen : c j.succ - c j.castSucc =
          c₁ (⟨j.val, hj⟩ : Fin r₁).succ - c₁ (⟨j.val, hj⟩ : Fin r₁).castSucc := by
        rw [hlo, hhi_eq]; rfl
      have hEq : slicePerm π (c j.castSucc) (c j.succ) hhi_le =
          (Equiv.cast (congrArg Fin hlen)).trans
            ((slicePerm (slicePerm π 0 d hd) (c₁ (⟨j.val, hj⟩ : Fin r₁).castSucc)
              (c₁ (⟨j.val, hj⟩ : Fin r₁).succ) h1_le).trans
              (Equiv.cast (congrArg Fin hlen.symm))) := by
        apply perm_eq_of_lt_iff
        intro a b
        rw [slicePerm_lt_iff]
        simp only [Equiv.trans_apply, Equiv.cast_apply]
        rw [fin_cast_lt_iff hlen.symm, slicePerm_lt_iff, slicePerm_lt_iff]
        have ha : (⟨0 + (c₁ (⟨j.val, hj⟩ : Fin r₁).castSucc + (cast (congrArg Fin hlen) a).val), by omega⟩ : Fin n) =
            ⟨c j.castSucc + a.val, by omega⟩ :=
          Fin.ext (by dsimp; rw [fin_cast_val hlen, Nat.zero_add]; exact congrArg (· + a.val) hlo.symm)
        have hb : (⟨0 + (c₁ (⟨j.val, hj⟩ : Fin r₁).castSucc + (cast (congrArg Fin hlen) b).val), by omega⟩ : Fin n) =
            ⟨c j.castSucc + b.val, by omega⟩ :=
          Fin.ext (by dsimp; rw [fin_cast_val hlen, Nat.zero_add]; exact congrArg (· + b.val) hlo.symm)
        rw [ha, hb]
      have hmem' : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) (σ : Perm k₁), σ ∈ I₀ k₁ →
          (Equiv.cast (congrArg Fin hk.symm)).trans (σ.trans (Equiv.cast (congrArg Fin hk))) ∈ I₀ k₂ := by
        rintro k₁ k₂ rfl σ hσ
        simpa using hσ
      rw [hEq]
      exact hmem' hlen.symm _ h1_mem
    · have hlo : c j.castSucc = d + c₂ ⟨j.val - r₁, by omega⟩ := by
        dsimp only [c]
        by_cases heq : j.val = r₁
        · rw [dif_pos (by simp only [Fin.val_castSucc]; omega)]
          have h1 : c₁ ⟨j.castSucc.val, by simp only [Fin.val_castSucc]; omega⟩ = d := by
            have : (⟨j.castSucc.val, by simp only [Fin.val_castSucc]; omega⟩ : Fin (r₁ + 1)) =
                ⟨r₁, Nat.lt_succ_self r₁⟩ := Fin.ext (by simp [heq])
            rw [this]; simpa using hc₁r
          have h2 : c₂ ⟨j.val - r₁, by omega⟩ = 0 := by
            have : (⟨j.val - r₁, by omega⟩ : Fin (r₂ + 1)) = 0 := Fin.ext (by dsimp; omega)
            rw [this]; exact hc₂0
          omega
        · rw [dif_neg (by simp only [Fin.val_castSucc]; omega)]
          rfl
      have hhi_eq : c j.succ = d + c₂ ⟨j.val - r₁ + 1, by omega⟩ := by
        dsimp only [c]
        rw [dif_neg (by simp only [Fin.val_succ]; omega)]
        congr 1; congr 1; apply Fin.ext; simp only [Fin.val_succ]; omega
      have hhi_le : c j.succ ≤ n := by
        have := hc₂_le ⟨j.val - r₁ + 1, by omega⟩
        omega
      refine ⟨hhi_le, ?_⟩
      obtain ⟨h2_le, h2_mem⟩ := hmem₂ ⟨j.val - r₁, by omega⟩
      have hlen : c j.succ - c j.castSucc =
          c₂ (⟨j.val - r₁, by omega⟩ : Fin r₂).succ - c₂ (⟨j.val - r₁, by omega⟩ : Fin r₂).castSucc := by
        rw [hlo, hhi_eq]
        simp only [Fin.succ, Fin.castSucc, Fin.castAdd_mk]
        omega
      have hEq : slicePerm π (c j.castSucc) (c j.succ) hhi_le =
          (Equiv.cast (congrArg Fin hlen)).trans
            ((slicePerm (slicePerm π d n le_rfl) (c₂ (⟨j.val - r₁, by omega⟩ : Fin r₂).castSucc)
              (c₂ (⟨j.val - r₁, by omega⟩ : Fin r₂).succ) h2_le).trans
              (Equiv.cast (congrArg Fin hlen.symm))) := by
        apply perm_eq_of_lt_iff
        intro a b
        rw [slicePerm_lt_iff]
        simp only [Equiv.trans_apply, Equiv.cast_apply]
        rw [fin_cast_lt_iff hlen.symm, slicePerm_lt_iff, slicePerm_lt_iff]
        have ha : (⟨d + (c₂ (⟨j.val - r₁, by omega⟩ : Fin r₂).castSucc + (cast (congrArg Fin hlen) a).val), by omega⟩ : Fin n) =
            ⟨c j.castSucc + a.val, by omega⟩ :=
          Fin.ext (by dsimp; rw [fin_cast_val hlen, ← Nat.add_assoc]; exact congrArg (· + a.val) hlo.symm)
        have hb : (⟨d + (c₂ (⟨j.val - r₁, by omega⟩ : Fin r₂).castSucc + (cast (congrArg Fin hlen) b).val), by omega⟩ : Fin n) =
            ⟨c j.castSucc + b.val, by omega⟩ :=
          Fin.ext (by dsimp; rw [fin_cast_val hlen, ← Nat.add_assoc]; exact congrArg (· + b.val) hlo.symm)
        rw [ha, hb]
      have hmem' : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) (σ : Perm k₁), σ ∈ I₀ k₁ →
          (Equiv.cast (congrArg Fin hk.symm)).trans (σ.trans (Equiv.cast (congrArg Fin hk))) ∈ I₀ k₂ := by
        rintro k₁ k₂ rfl σ hσ
        simpa using hσ
      rw [hEq]
      exact hmem' hlen.symm _ h2_mem

lemma hasIndecDecomp_blockSum {I₀ : (n : ℕ) → Set (Perm n)} {m n : ℕ}
    {left : Perm m} {right : Perm n}
    (hL : HasIndecDecomp I₀ left) (hR : HasIndecDecomp I₀ right) :
    HasIndecDecomp I₀ (blockSum false left right) := by
  have hcut : IsCut (blockSum false left right) m := fun i j hi hj =>
    blockSum_false_lt_cross left right hi hj
  have hsliceL : slicePerm (blockSum false left right) 0 m (Nat.le_add_right m n) = left := by
    apply perm_eq_of_lt_iff
    intro a b
    rw [slicePerm_lt_iff, blockSum_false_lt_left left right (by dsimp; omega) (by dsimp; omega)]
    have ha : (⟨0 + a.val, by omega⟩ : Fin m) = a := Fin.ext (by simp)
    have hb : (⟨0 + b.val, by omega⟩ : Fin m) = b := Fin.ext (by simp)
    rw [ha, hb]
  have hsliceR : slicePerm (blockSum false left right) m (m + n) le_rfl =
      (Equiv.cast (congrArg Fin (Nat.add_sub_cancel_left m n))).trans
        (right.trans (Equiv.cast (congrArg Fin (Nat.add_sub_cancel_left m n).symm))) := by
    apply perm_eq_of_lt_iff
    intro a b
    rw [slicePerm_lt_iff, blockSum_false_lt_right left right (by dsimp; omega) (by dsimp; omega)]
    simp only [Equiv.trans_apply, Equiv.cast_apply]
    rw [fin_cast_lt_iff (Nat.add_sub_cancel_left m n).symm]
    have ha : (⟨m + a.val - m, by omega⟩ : Fin n) = cast (congrArg Fin (Nat.add_sub_cancel_left m n)) a :=
      Fin.ext (by simp [fin_cast_val])
    have hb : (⟨m + b.val - m, by omega⟩ : Fin n) = cast (congrArg Fin (Nat.add_sub_cancel_left m n)) b :=
      Fin.ext (by simp [fin_cast_val])
    rw [ha, hb]
  refine hasIndecDecomp_glue (Nat.le_add_right m n) hcut ?_ ?_
  · rwa [hsliceL]
  · have hcast : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) (σ : Perm k₁), HasIndecDecomp I₀ σ →
        HasIndecDecomp I₀ ((Equiv.cast (congrArg Fin hk.symm)).trans
          (σ.trans (Equiv.cast (congrArg Fin hk)))) := by
      rintro k₁ k₂ rfl σ hσ
      simpa using hσ
    rw [hsliceR]
    exact hcast (Nat.add_sub_cancel_left m n).symm right hR

lemma exists_indecDecomp_all :
    ∀ (n : ℕ) (π : Perm n), HasIndecDecomp (fun m => {τ : Perm m | IsIndec τ}) π := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro π
    by_cases hn : n = 0
    · subst hn
      refine ⟨0, fun _ => 0, rfl, rfl, ?_, fun _ => isCut_zero π, fun j => Fin.elim0 j⟩
      intro a b hab
      fin_cases a; fin_cases b; exact (lt_irrefl _ hab).elim
    · by_cases hind : IsIndec π
      · exact hasIndecDecomp_of_mem (Nat.pos_of_ne_zero hn) hind
      · unfold IsIndec at hind
        push Not at hind
        obtain ⟨d, hd0, hdn, hcut⟩ := hind (Nat.pos_of_ne_zero hn)
        have hL := ih d hdn (slicePerm π 0 d (le_of_lt hdn))
        have hR := ih (n - d) (by omega) (slicePerm π d n le_rfl)
        exact hasIndecDecomp_glue (le_of_lt hdn) hcut hL hR

lemma hasIndecDecomp_of_subpattern {I₀ : (n : ℕ) → Set (Perm n)}
    (hclosed : ∀ {k m : ℕ} (α : Perm k) (β : Perm m),
      IsIndec α → β ∈ I₀ m → (∃ e : Fin k ↪o Fin m, sameRelativeOrder α β e) → α ∈ I₀ k)
    {k n : ℕ} {α : Perm k} {π : Perm n}
    (hπ : HasIndecDecomp I₀ π) (hsub : ∃ e : Fin k ↪o Fin n, sameRelativeOrder α π e) :
    HasIndecDecomp I₀ α := by
  obtain ⟨e, he⟩ := hsub
  obtain ⟨rπ, cπ, hcπ0, hcπn, hsmπ, hcutπ, hmemπ⟩ := hπ
  obtain ⟨rα, cα, hcα0, hcαk, hsmα, hcutα, hindα⟩ := exists_indecDecomp_all k α
  refine ⟨rα, cα, hcα0, hcαk, hsmα, hcutα, fun j => ?_⟩
  obtain ⟨hhiα, hj_ind⟩ := hindα j
  refine ⟨hhiα, ?_⟩
  let lo := cα j.castSucc
  let hi := cα j.succ
  have hlo_lt_hi : lo < hi := hsmα (@Fin.castSucc_lt_succ _ j)
  -- The image of `[lo, hi)` under `e` must lie inside a single block `[cπ q, cπ (q+1))`
  let lo_img := e ⟨lo, lt_of_lt_of_le hlo_lt_hi hhiα⟩
  have hlo_img_lt_n : lo_img.val < n := lo_img.isLt
  have hq_exists : ∃ q : Fin rπ, cπ q.castSucc ≤ lo_img.val ∧ lo_img.val < cπ q.succ := by
    let S := Finset.univ.filter (fun q : Fin (rπ + 1) => cπ q ≤ lo_img.val)
    have h0S : (0 : Fin (rπ + 1)) ∈ S := by
      simp [S, hcπ0]
    let qmax := S.max' ⟨0, h0S⟩
    have hqmax_mem : qmax ∈ S := Finset.max'_mem S ⟨0, h0S⟩
    have hqmax_le : cπ qmax ≤ lo_img.val := (Finset.mem_filter.mp hqmax_mem).2
    have hqmax_lt : qmax.val < rπ := by
      by_contra hge
      have hqis := qmax.isLt
      have hEq : qmax = ⟨rπ, Nat.lt_succ_self rπ⟩ := Fin.ext (by dsimp; omega)
      rw [hEq, hcπn] at hqmax_le
      omega
    refine ⟨⟨qmax.val, hqmax_lt⟩, hqmax_le, ?_⟩
    by_contra hge
    have hnext_mem : (⟨qmax.val + 1, by omega⟩ : Fin (rπ + 1)) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_not_lt hge⟩
    have hle := Finset.le_max' S ⟨qmax.val + 1, by omega⟩ hnext_mem
    have : qmax.val + 1 ≤ qmax.val := hle
    omega
  obtain ⟨q, hq_lo, hq_hi⟩ := hq_exists
  -- Every index `i ∈ [lo, hi)` must have `e i < cπ q.succ` (otherwise `cπ q.succ` splits `slicePerm α lo hi`)
  have hall_in : ∀ i : Fin (hi - lo),
      cπ q.castSucc ≤ (e ⟨lo + i.val, by omega⟩).val ∧ (e ⟨lo + i.val, by omega⟩).val < cπ q.succ := by
    intro i
    refine ⟨le_trans hq_lo (e.monotone (show (⟨lo, lt_of_lt_of_le hlo_lt_hi hhiα⟩ : Fin k) ≤
      ⟨lo + i.val, by omega⟩ from Nat.le_add_right lo i.val)), ?_⟩
    by_contra hge
    let T := Finset.univ.filter (fun t : Fin (hi - lo) => cπ q.succ ≤ (e ⟨lo + t.val, by omega⟩).val)
    have hT_ne : T.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_not_lt hge⟩⟩
    let t₀ := T.min' hT_ne
    have ht₀_mem : t₀ ∈ T := Finset.min'_mem T hT_ne
    have ht₀_ge : cπ q.succ ≤ (e ⟨lo + t₀.val, by omega⟩).val := (Finset.mem_filter.mp ht₀_mem).2
    have ht₀_pos : 0 < t₀.val := by
      by_contra h0
      have ht0 : t₀.val = 0 := by omega
      have hEq : (⟨lo + t₀.val, by omega⟩ : Fin k) = ⟨lo, lt_of_lt_of_le hlo_lt_hi hhiα⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hEq] at ht₀_ge
      omega
    have hcut_slice : IsCut (slicePerm α lo hi hhiα) t₀.val := by
      intro a b ha hb
      rw [slicePerm_lt_iff, he]
      have ha_lt : (e ⟨lo + a.val, by omega⟩).val < cπ q.succ := by
        by_contra hge_a
        have haT : a ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_not_lt hge_a⟩
        have hle := Finset.min'_le T a haT
        exact not_lt_of_ge hle ha
      have hb_ge : cπ q.succ ≤ (e ⟨lo + b.val, by omega⟩).val :=
        le_trans ht₀_ge (e.monotone (show (⟨lo + t₀.val, by omega⟩ : Fin k) ≤
          ⟨lo + b.val, by omega⟩ from Nat.add_le_add_left hb lo))
      exact hcutπ q.succ _ _ ha_lt hb_ge
    exact hj_ind.2 t₀.val ht₀_pos t₀.isLt hcut_slice
  obtain ⟨hhiπ, hq_mem⟩ := hmemπ q
  refine hclosed (slicePerm α lo hi hhiα) (slicePerm π (cπ q.castSucc) (cπ q.succ) hhiπ)
    hj_ind hq_mem ?_
  let e' : Fin (hi - lo) ↪o Fin (cπ q.succ - cπ q.castSucc) :=
    OrderEmbedding.ofStrictMono
      (fun i => ⟨(e ⟨lo + i.val, by omega⟩).val - cπ q.castSucc, by
        have := (hall_in i).2; omega⟩)
      (by
        intro a b hab
        have hlt : (e ⟨lo + a.val, by omega⟩).val < (e ⟨lo + b.val, by omega⟩).val :=
          e.strictMono (show (⟨lo + a.val, by omega⟩ : Fin k) < ⟨lo + b.val, by omega⟩ from
            Nat.add_lt_add_left hab lo)
        have hlo_a := (hall_in a).1
        change (e ⟨lo + a.val, by omega⟩).val - cπ q.castSucc <
          (e ⟨lo + b.val, by omega⟩).val - cπ q.castSucc
        omega)
  refine ⟨e', fun a b => ?_⟩
  rw [slicePerm_lt_iff, slicePerm_lt_iff, he]
  have ha1 := (hall_in a).1
  have ha2 := (hall_in a).2
  have hb1 := (hall_in b).1
  have hb2 := (hall_in b).2
  have ha_lt := (e ⟨lo + a.val, by omega⟩).isLt
  have hb_lt := (e ⟨lo + b.val, by omega⟩).isLt
  have he'a : (e' a).val = (e ⟨lo + a.val, by omega⟩).val - cπ q.castSucc := rfl
  have he'b : (e' b).val = (e ⟨lo + b.val, by omega⟩).val - cπ q.castSucc := rfl
  have ha : (⟨cπ q.castSucc + (e' a).val, by omega⟩ : Fin n) = e ⟨lo + a.val, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  have hb : (⟨cπ q.castSucc + (e' b).val, by omega⟩ : Fin n) = e ⟨lo + b.val, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [ha, hb]

/-! ### Section 2: Nested Sturmian words with exact prefix counts and uniform discrepancy `≤ 2` -/

noncomputable def nonZeroCount (t : ℝ) (n : ℕ) : ℕ :=
  n - ⌊(n : ℝ) * t⌋₊

noncomputable def sturmWord (t : ℝ) (n : ℕ) : Fin 3 :=
  if ⌊((n + 1 : ℕ) : ℝ) * t⌋₊ ≠ ⌊(n : ℝ) * t⌋₊ then 0
  else if ⌊((nonZeroCount t n + 1 : ℕ) : ℝ) * (t / 2)⌋₊ ≠
      ⌊(nonZeroCount t n : ℝ) * (t / 2)⌋₊ then 1
  else 2

lemma floor_mul_step {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (n : ℕ) :
    ⌊(n : ℝ) * r⌋₊ ≤ ⌊((n + 1 : ℕ) : ℝ) * r⌋₊ ∧
      ⌊((n + 1 : ℕ) : ℝ) * r⌋₊ ≤ ⌊(n : ℝ) * r⌋₊ + 1 := by
  constructor
  · apply Nat.floor_mono
    push_cast
    nlinarith
  · rw [← Nat.lt_add_one_iff, Nat.floor_lt (by positivity)]
    have hlt : (n : ℝ) * r < (⌊(n : ℝ) * r⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    push_cast
    linarith

lemma floor_mul_le_self {r : ℝ} (hr1 : r ≤ 1) (n : ℕ) :
    ⌊(n : ℝ) * r⌋₊ ≤ n := by
  by_cases hn : (n : ℝ) * r < 0
  · rw [Nat.floor_eq_zero.mpr (lt_trans hn zero_lt_one)]; exact Nat.zero_le n
  · push Not at hn
    exact Nat.floor_le_of_le (by nlinarith)

lemma sturmWord_eq_zero_iff {t : ℝ} (n : ℕ) :
    sturmWord t n = 0 ↔ ⌊((n + 1 : ℕ) : ℝ) * t⌋₊ ≠ ⌊(n : ℝ) * t⌋₊ := by
  unfold sturmWord
  split_ifs with h1 h2
  · exact iff_of_true rfl h1
  · exact iff_of_false (by decide) h1
  · exact iff_of_false (by decide) h1

lemma sturmWord_eq_one_iff {t : ℝ} (n : ℕ) :
    sturmWord t n = 1 ↔
      ⌊((n + 1 : ℕ) : ℝ) * t⌋₊ = ⌊(n : ℝ) * t⌋₊ ∧
      ⌊((nonZeroCount t n + 1 : ℕ) : ℝ) * (t / 2)⌋₊ ≠ ⌊(nonZeroCount t n : ℝ) * (t / 2)⌋₊ := by
  unfold sturmWord
  split_ifs with h1 h2
  · exact iff_of_false (by decide) (fun h => h1 h.1)
  · exact iff_of_true rfl ⟨not_ne_iff.mp h1, h2⟩
  · exact iff_of_false (by decide) (fun h => h2 h.2)

lemma nonZeroCount_succ {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (n : ℕ) :
    nonZeroCount t (n + 1) =
      if sturmWord t n = 0 then nonZeroCount t n else nonZeroCount t n + 1 := by
  have hstep := floor_mul_step ht0 ht1 n
  have hle_n := floor_mul_le_self ht1 n
  unfold nonZeroCount
  split_ifs with h
  · have hne := (sturmWord_eq_zero_iff n).mp h
    have hsucc : ⌊((n + 1 : ℕ) : ℝ) * t⌋₊ = ⌊(n : ℝ) * t⌋₊ + 1 := by omega
    omega
  · have heq : ⌊((n + 1 : ℕ) : ℝ) * t⌋₊ = ⌊(n : ℝ) * t⌋₊ :=
      not_ne_iff.mp (mt (sturmWord_eq_zero_iff n).mpr h)
    omega

lemma sturmWord_count_zero_range {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (n : ℕ) :
    ((Finset.range n).filter (fun i => sturmWord t i = 0)).card = ⌊(n : ℝ) * t⌋₊ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    have hnot : n ∉ (Finset.range n).filter (fun i => sturmWord t i = 0) := by
      simp
    have hstep := floor_mul_step ht0 ht1 n
    split_ifs with h0
    · rw [Finset.card_insert_of_notMem hnot, ih]
      have hne := (sturmWord_eq_zero_iff n).mp h0
      omega
    · rw [ih]
      have heq : ⌊((n + 1 : ℕ) : ℝ) * t⌋₊ = ⌊(n : ℝ) * t⌋₊ :=
        not_ne_iff.mp (mt (sturmWord_eq_zero_iff n).mpr h0)
      omega

lemma sturmWord_count_one_range {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (n : ℕ) :
    ((Finset.range n).filter (fun i => sturmWord t i = 1)).card =
      ⌊(nonZeroCount t n : ℝ) * (t / 2)⌋₊ := by
  induction n with
  | zero => simp [nonZeroCount]
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert, nonZeroCount_succ ht0 ht1 n]
    have hnot : n ∉ (Finset.range n).filter (fun i => sturmWord t i = 1) := by
      simp
    have hstep := floor_mul_step (by linarith : 0 ≤ t / 2) (by linarith : t / 2 ≤ 1) (nonZeroCount t n)
    by_cases h0 : sturmWord t n = 0
    · have hnot1 : sturmWord t n ≠ 1 := by rw [h0]; decide
      rw [if_neg hnot1, if_pos h0, ih]
    · rw [if_neg h0]
      split_ifs with h1
      · rw [Finset.card_insert_of_notMem hnot, ih]
        have hne := ((sturmWord_eq_one_iff n).mp h1).2
        omega
      · rw [ih]
        have heq0 : ⌊((n + 1 : ℕ) : ℝ) * t⌋₊ = ⌊(n : ℝ) * t⌋₊ :=
          not_ne_iff.mp (mt (sturmWord_eq_zero_iff n).mpr h0)
        have heq1 : ⌊((nonZeroCount t n + 1 : ℕ) : ℝ) * (t / 2)⌋₊ =
            ⌊(nonZeroCount t n : ℝ) * (t / 2)⌋₊ := by
          by_contra hne
          exact h1 ((sturmWord_eq_one_iff n).mpr ⟨heq0, hne⟩)
        omega

lemma card_filter_Ico_eq_sub {p : ℕ → Prop} [DecidablePred p] {a b : ℕ} (hab : a ≤ b) :
    ((Finset.Ico a b).filter p).card + ((Finset.range a).filter p).card =
      ((Finset.range b).filter p).card := by
  have hunion : Finset.range a ∪ Finset.Ico a b = Finset.range b := by
    ext x
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    omega
  have hdisj : Disjoint ((Finset.range a).filter p) ((Finset.Ico a b).filter p) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hx1 hx2
    omega
  rw [add_comm, ← Finset.card_union_of_disjoint hdisj, ← Finset.filter_union, hunion]

lemma sturmWord_count_zero_Ico {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {a b : ℕ} (hab : a ≤ b) :
    |(((Finset.Ico a b).filter (fun i => sturmWord t i = 0)).card : ℝ) - ((b - a : ℕ) : ℝ) * t| ≤ 1 := by
  have hsub := card_filter_Ico_eq_sub (p := fun i => sturmWord t i = 0) hab
  rw [sturmWord_count_zero_range ht0 ht1 a, sturmWord_count_zero_range ht0 ht1 b] at hsub
  have hc_real : (((Finset.Ico a b).filter (fun i => sturmWord t i = 0)).card : ℝ) =
      (⌊(b : ℝ) * t⌋₊ : ℝ) - (⌊(a : ℝ) * t⌋₊ : ℝ) := by
    have : (((Finset.Ico a b).filter (fun i => sturmWord t i = 0)).card : ℝ) +
        (⌊(a : ℝ) * t⌋₊ : ℝ) = (⌊(b : ℝ) * t⌋₊ : ℝ) := by exact_mod_cast hsub
    linarith
  have ha1 : (⌊(a : ℝ) * t⌋₊ : ℝ) ≤ (a : ℝ) * t := Nat.floor_le (by positivity)
  have ha2 : (a : ℝ) * t < (⌊(a : ℝ) * t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hb1 : (⌊(b : ℝ) * t⌋₊ : ℝ) ≤ (b : ℝ) * t := Nat.floor_le (by positivity)
  have hb2 : (b : ℝ) * t < (⌊(b : ℝ) * t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hba : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := Nat.cast_sub hab
  rw [hc_real, hba, abs_le]
  constructor <;> linarith

lemma sturmWord_count_one_Ico {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {a b : ℕ} (hab : a ≤ b) :
    |(((Finset.Ico a b).filter (fun i => sturmWord t i = 1)).card : ℝ) -
      ((b - a : ℕ) : ℝ) * (t * (1 - t) / 2)| ≤ 2 := by
  have hsub1 := card_filter_Ico_eq_sub (p := fun i => sturmWord t i = 1) hab
  rw [sturmWord_count_one_range ht0 ht1 a, sturmWord_count_one_range ht0 ht1 b] at hsub1
  have hc1_real : (((Finset.Ico a b).filter (fun i => sturmWord t i = 1)).card : ℝ) =
      (⌊(nonZeroCount t b : ℝ) * (t / 2)⌋₊ : ℝ) - (⌊(nonZeroCount t a : ℝ) * (t / 2)⌋₊ : ℝ) := by
    have : (((Finset.Ico a b).filter (fun i => sturmWord t i = 1)).card : ℝ) +
        (⌊(nonZeroCount t a : ℝ) * (t / 2)⌋₊ : ℝ) =
        (⌊(nonZeroCount t b : ℝ) * (t / 2)⌋₊ : ℝ) := by exact_mod_cast hsub1
    linarith
  have hma : (nonZeroCount t a : ℝ) = (a : ℝ) - (⌊(a : ℝ) * t⌋₊ : ℝ) := by
    unfold nonZeroCount
    exact Nat.cast_sub (floor_mul_le_self ht1 a)
  have hmb : (nonZeroCount t b : ℝ) = (b : ℝ) - (⌊(b : ℝ) * t⌋₊ : ℝ) := by
    unfold nonZeroCount
    exact Nat.cast_sub (floor_mul_le_self ht1 b)
  have ha1 : (⌊(a : ℝ) * t⌋₊ : ℝ) ≤ (a : ℝ) * t := Nat.floor_le (by positivity)
  have ha2 : (a : ℝ) * t < (⌊(a : ℝ) * t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hb1 : (⌊(b : ℝ) * t⌋₊ : ℝ) ≤ (b : ℝ) * t := Nat.floor_le (by positivity)
  have hb2 : (b : ℝ) * t < (⌊(b : ℝ) * t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hqa1 : (⌊(nonZeroCount t a : ℝ) * (t / 2)⌋₊ : ℝ) ≤ (nonZeroCount t a : ℝ) * (t / 2) :=
    Nat.floor_le (by positivity)
  have hqa2 : (nonZeroCount t a : ℝ) * (t / 2) < (⌊(nonZeroCount t a : ℝ) * (t / 2)⌋₊ : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hqb1 : (⌊(nonZeroCount t b : ℝ) * (t / 2)⌋₊ : ℝ) ≤ (nonZeroCount t b : ℝ) * (t / 2) :=
    Nat.floor_le (by positivity)
  have hqb2 : (nonZeroCount t b : ℝ) * (t / 2) < (⌊(nonZeroCount t b : ℝ) * (t / 2)⌋₊ : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hba : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := Nat.cast_sub hab
  rw [hc1_real, hba, abs_le]
  constructor <;> nlinarith

/-! ### Section 3: The 3-gadget chain `phiVal`, signatures `pi0, pi1`, and universal skip rigidity -/

def gadgetVal (a : Fin 3) (r : Fin 5) : ℤ :=
  match a.val, r.val with
  | 0, 0 => 5
  | 0, 1 => 8
  | 0, 2 => -1
  | 0, 3 => 13
  | 0, _ => 2
  | 1, 0 => 8
  | 1, 1 => 2
  | 1, 2 => -1
  | 1, 3 => 13
  | 1, _ => 5
  | _, 0 => 8
  | _, 1 => 5
  | _, 2 => -1
  | _, 3 => 13
  | _, _ => 2

lemma gadgetVal_bounds (a : Fin 3) (r : Fin 5) :
    -1 ≤ gadgetVal a r ∧ gadgetVal a r ≤ 13 := by
  fin_cases a <;> fin_cases r <;> decide

lemma gadgetVal_injective (a : Fin 3) : Function.Injective (gadgetVal a) := by
  intro r₁ r₂ h
  fin_cases a <;> fin_cases r₁ <;> fin_cases r₂ <;> simp_all [gadgetVal]

lemma gadgetVal_ne_add_twelve (a b : Fin 3) (r₁ r₂ : Fin 5) :
    gadgetVal a r₁ ≠ 12 + gadgetVal b r₂ := by
  fin_cases a <;> fin_cases b <;> fin_cases r₁ <;> fin_cases r₂ <;> decide

lemma gadgetVal_lt_add_twelve_of_le (a b : Fin 3) (r₁ r₂ : Fin 5) (hle : r₁.val ≤ r₂.val) :
    gadgetVal a r₁ < 12 + gadgetVal b r₂ := by
  fin_cases a <;> fin_cases b <;> fin_cases r₁ <;> fin_cases r₂ <;> simp_all [gadgetVal]

def phiVal (u : ℕ → Fin 3) (p : ℕ) : ℤ :=
  12 * ((p / 5 : ℕ) : ℤ) + gadgetVal (u (p / 5)) ⟨p % 5, Nat.mod_lt p (by omega)⟩

lemma phiVal_injective (u : ℕ → Fin 3) : Function.Injective (phiVal u) := by
  intro p q hpq
  unfold phiVal at hpq
  have hp_div : p = 5 * (p / 5) + p % 5 := (Nat.div_add_mod p 5).symm
  have hq_div : q = 5 * (q / 5) + q % 5 := (Nat.div_add_mod q 5).symm
  have hp_bnd := gadgetVal_bounds (u (p / 5)) ⟨p % 5, Nat.mod_lt p (by omega)⟩
  have hq_bnd := gadgetVal_bounds (u (q / 5)) ⟨q % 5, Nat.mod_lt q (by omega)⟩
  rcases lt_trichotomy (p / 5) (q / 5) with hlt | heq | hgt
  · by_cases h1 : q / 5 = p / 5 + 1
    · have hne := gadgetVal_ne_add_twelve (u (p / 5)) (u (q / 5))
        ⟨p % 5, Nat.mod_lt p (by omega)⟩ ⟨q % 5, Nat.mod_lt q (by omega)⟩
      have hEq : gadgetVal (u (p / 5)) ⟨p % 5, Nat.mod_lt p (by omega)⟩ =
          12 + gadgetVal (u (q / 5)) ⟨q % 5, Nat.mod_lt q (by omega)⟩ := by omega
      exact (hne hEq).elim
    · omega
  · have hge : gadgetVal (u (p / 5)) ⟨p % 5, Nat.mod_lt p (by omega)⟩ =
        gadgetVal (u (p / 5)) ⟨q % 5, Nat.mod_lt q (by omega)⟩ := by
      rw [heq] at hpq ⊢
      omega
    have hrem := gadgetVal_injective (u (p / 5)) hge
    have hrem_val : p % 5 = q % 5 := congrArg Fin.val hrem
    omega
  · by_cases h1 : p / 5 = q / 5 + 1
    · have hne := gadgetVal_ne_add_twelve (u (q / 5)) (u (p / 5))
        ⟨q % 5, Nat.mod_lt q (by omega)⟩ ⟨p % 5, Nat.mod_lt p (by omega)⟩
      have hEq : gadgetVal (u (q / 5)) ⟨q % 5, Nat.mod_lt q (by omega)⟩ =
          12 + gadgetVal (u (p / 5)) ⟨p % 5, Nat.mod_lt p (by omega)⟩ := by omega
      exact (hne hEq).elim
    · omega

/-- Inversion span `B = 4`: `p + 5 ≤ q` always forces `phiVal u p < phiVal u q`. -/
lemma phiVal_span_four (u : ℕ → Fin 3) {p q : ℕ} (hpq : p + 5 ≤ q) :
    phiVal u p < phiVal u q := by
  unfold phiVal
  have hp_bnd := gadgetVal_bounds (u (p / 5)) ⟨p % 5, Nat.mod_lt p (by omega)⟩
  have hq_bnd := gadgetVal_bounds (u (q / 5)) ⟨q % 5, Nat.mod_lt q (by omega)⟩
  have hp_div : p = 5 * (p / 5) + p % 5 := (Nat.div_add_mod p 5).symm
  have hq_div : q = 5 * (q / 5) + q % 5 := (Nat.div_add_mod q 5).symm
  have hmodp : p % 5 < 5 := Nat.mod_lt p (by omega)
  have hmodq : q % 5 < 5 := Nat.mod_lt q (by omega)
  by_cases h2 : p / 5 + 2 ≤ q / 5
  · omega
  · have h1 : q / 5 = p / 5 + 1 := by omega
    have hrem : p % 5 ≤ q % 5 := by omega
    have hlt := gadgetVal_lt_add_twelve_of_le (u (p / 5)) (u (q / 5))
      ⟨p % 5, hmodp⟩ ⟨q % 5, hmodq⟩ hrem
    omega

lemma phiVal_block_eval (u : ℕ → Fin 3) (b : ℕ) (r : Fin 5) :
    phiVal u (5 * b + r.val) = 12 * (b : ℤ) + gadgetVal (u b) r := by
  unfold phiVal
  have hr : r.val < 5 := r.isLt
  have hdiv : (5 * b + r.val) / 5 = b := by omega
  have hmod : (5 * b + r.val) % 5 = r.val := by omega
  simp only [hdiv]
  have hfin : (⟨(5 * b + r.val) % 5, Nat.mod_lt (5 * b + r.val) (by omega)⟩ : Fin 5) = r :=
    Fin.ext hmod
  rw [hfin]

/-- Any prefix of `m ≥ 1` full blocks of `phiVal u` is `⊕`-indecomposable. -/
lemma phiVal_prefix_indec (u : ℕ → Fin 3) {m : ℕ} (hm : 1 ≤ m) :
    IsIndec (std (fun i : Fin (5 * m) => phiVal u i.val)
      (fun _ _ hab => Fin.ext (phiVal_injective u hab))) := by
  refine ⟨by omega, fun c hc0 hcn hcut => ?_⟩
  let b := c / 5
  let r := c % 5
  have hc_eq : c = 5 * b + r := (Nat.div_add_mod c 5).symm
  have hr_lt : r < 5 := Nat.mod_lt c (by omega)
  have hb_lt : b < m := by omega
  have hcontra : ∀ (p q : ℕ) (hp : p < 5 * m) (hq : q < 5 * m),
      p < c → c ≤ q → phiVal u q < phiVal u p → False := by
    intro p q hp hq hpc hcq hinv
    have hlt := hcut ⟨p, hp⟩ ⟨q, hq⟩ hpc hcq
    have hlt' : phiVal u p < phiVal u q := (std_lt_iff _ ⟨p, hp⟩ ⟨q, hq⟩).mp hlt
    exact not_lt_of_gt hinv hlt'
  have h_r : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases h_r with h0 | h1 | h2 | h3 | h4
  · have hb1 : 1 ≤ b := by omega
    refine hcontra (5 * (b - 1) + 3) (5 * b + 2) (by omega) (by omega) (by omega) (by omega) ?_
    have hp := phiVal_block_eval u (b - 1) ⟨3, by decide⟩
    have hq := phiVal_block_eval u b ⟨2, by decide⟩
    dsimp only at hp hq
    have h13 : gadgetVal (u (b - 1)) ⟨3, by decide⟩ = 13 := by
      generalize u (b - 1) = a; fin_cases a <;> rfl
    have hm1 : gadgetVal (u b) ⟨2, by decide⟩ = -1 := by
      generalize u b = a; fin_cases a <;> rfl
    rw [hp, hq, h13, hm1]
    omega
  · refine hcontra (5 * b + 0) (5 * b + 2) (by omega) (by omega) (by omega) (by omega) ?_
    have hp := phiVal_block_eval u b ⟨0, by decide⟩
    have hq := phiVal_block_eval u b ⟨2, by decide⟩
    dsimp only at hp hq
    have h0_ge : 5 ≤ gadgetVal (u b) ⟨0, by decide⟩ := by
      generalize u b = a; fin_cases a <;> decide
    have hm1 : gadgetVal (u b) ⟨2, by decide⟩ = -1 := by
      generalize u b = a; fin_cases a <;> rfl
    rw [hp, hq, hm1]
    omega
  · refine hcontra (5 * b + 1) (5 * b + 2) (by omega) (by omega) (by omega) (by omega) ?_
    have hp := phiVal_block_eval u b ⟨1, by decide⟩
    have hq := phiVal_block_eval u b ⟨2, by decide⟩
    dsimp only at hp hq
    have h1_ge : 2 ≤ gadgetVal (u b) ⟨1, by decide⟩ := by
      generalize u b = a; fin_cases a <;> decide
    have hm1 : gadgetVal (u b) ⟨2, by decide⟩ = -1 := by
      generalize u b = a; fin_cases a <;> rfl
    rw [hp, hq, hm1]
    omega
  · refine hcontra (5 * b + 0) (5 * b + 4) (by omega) (by omega) (by omega) (by omega) ?_
    have hp := phiVal_block_eval u b ⟨0, by decide⟩
    have hq := phiVal_block_eval u b ⟨4, by decide⟩
    dsimp only at hp hq
    have hgt : gadgetVal (u b) ⟨4, by decide⟩ < gadgetVal (u b) ⟨0, by decide⟩ := by
      generalize u b = a; fin_cases a <;> decide
    rw [hp, hq]
    omega
  · refine hcontra (5 * b + 3) (5 * b + 4) (by omega) (by omega) (by omega) (by omega) ?_
    have hp := phiVal_block_eval u b ⟨3, by decide⟩
    have hq := phiVal_block_eval u b ⟨4, by decide⟩
    dsimp only at hp hq
    have h13 : gadgetVal (u b) ⟨3, by decide⟩ = 13 := by
      generalize u b = a; fin_cases a <;> rfl
    have h4_le : gadgetVal (u b) ⟨4, by decide⟩ ≤ 5 := by
      generalize u b = a; fin_cases a <;> decide
    rw [hp, hq, h13]
    omega

/-- Signature pattern `pi0 = (2, 3, 0, 4, 1, 5)` for gadget `0`. -/
def pi0 : Perm 6 where
  toFun
    | ⟨0, _⟩ => ⟨2, by decide⟩
    | ⟨1, _⟩ => ⟨3, by decide⟩
    | ⟨2, _⟩ => ⟨0, by decide⟩
    | ⟨3, _⟩ => ⟨4, by decide⟩
    | ⟨4, _⟩ => ⟨1, by decide⟩
    | ⟨5, _⟩ => ⟨5, by decide⟩
  invFun
    | ⟨0, _⟩ => ⟨2, by decide⟩
    | ⟨1, _⟩ => ⟨4, by decide⟩
    | ⟨2, _⟩ => ⟨0, by decide⟩
    | ⟨3, _⟩ => ⟨1, by decide⟩
    | ⟨4, _⟩ => ⟨3, by decide⟩
    | ⟨5, _⟩ => ⟨5, by decide⟩
  left_inv := by intro x; fin_cases x <;> rfl
  right_inv := by intro x; fin_cases x <;> rfl

/-- Signature pattern `pi1 = (3, 1, 0, 4, 2, 5)` for gadget `1`. -/
def pi1 : Perm 6 where
  toFun
    | ⟨0, _⟩ => ⟨3, by decide⟩
    | ⟨1, _⟩ => ⟨1, by decide⟩
    | ⟨2, _⟩ => ⟨0, by decide⟩
    | ⟨3, _⟩ => ⟨4, by decide⟩
    | ⟨4, _⟩ => ⟨2, by decide⟩
    | ⟨5, _⟩ => ⟨5, by decide⟩
  invFun
    | ⟨0, _⟩ => ⟨2, by decide⟩
    | ⟨1, _⟩ => ⟨1, by decide⟩
    | ⟨2, _⟩ => ⟨4, by decide⟩
    | ⟨3, _⟩ => ⟨0, by decide⟩
    | ⟨4, _⟩ => ⟨3, by decide⟩
    | ⟨5, _⟩ => ⟨5, by decide⟩
  left_inv := by intro x; fin_cases x <;> rfl
  right_inv := by intro x; fin_cases x <;> rfl

/-- Decomposability at cut `j = 3` in `Perm 6`. -/
def isDecomp3 (π : Perm 6) : Prop :=
  ∀ a b : Fin 6, a.val < 3 → 3 ≤ b.val → π a < π b

instance (π : Perm 6) : Decidable (isDecomp3 π) := by
  unfold isDecomp3
  infer_instance

/-- Supporting-face predicate `F_good ⊆ Perm 6`. -/
def isGoodPat (π : Perm 6) : Prop :=
  ¬ isDecomp3 π ∧
    (π ⟨4, by decide⟩ < π ⟨0, by decide⟩ ∨
     π ⟨5, by decide⟩ < π ⟨1, by decide⟩ ∨
     (π ⟨1, by decide⟩ < π ⟨0, by decide⟩ ∧ π ⟨1, by decide⟩ < π ⟨2, by decide⟩))

instance (π : Perm 6) : Decidable (isGoodPat π) := by
  unfold isGoodPat
  infer_instance

/-- The same good-window predicate evaluated directly on a 6-window of `host`. -/
def isGoodWindow {n : ℕ} (host : Perm n) (s : ℕ) (fits : s + 6 ≤ n) : Prop :=
  (¬ ∀ a b : Fin 6, a.val < 3 → 3 ≤ b.val → host (window s fits a) < host (window s fits b)) ∧
    (host (window s fits ⟨4, by decide⟩) < host (window s fits ⟨0, by decide⟩) ∨
     host (window s fits ⟨5, by decide⟩) < host (window s fits ⟨1, by decide⟩) ∨
     (host (window s fits ⟨1, by decide⟩) < host (window s fits ⟨0, by decide⟩) ∧
      host (window s fits ⟨1, by decide⟩) < host (window s fits ⟨2, by decide⟩)))

lemma isGoodPat_iff_isGoodWindow {n : ℕ} {π : Perm 6} {host : Perm n} {s : ℕ} {fits : s + 6 ≤ n}
    (hrel : sameRelativeOrder π host (window s fits)) :
    isGoodPat π ↔ isGoodWindow host s fits := by
  unfold isGoodPat isDecomp3 isGoodWindow
  have h40 := hrel ⟨4, by decide⟩ ⟨0, by decide⟩
  have h51 := hrel ⟨5, by decide⟩ ⟨1, by decide⟩
  have h10 := hrel ⟨1, by decide⟩ ⟨0, by decide⟩
  have h12 := hrel ⟨1, by decide⟩ ⟨2, by decide⟩
  have hall : (∀ a b : Fin 6, a.val < 3 → 3 ≤ b.val → π a < π b) ↔
      (∀ a b : Fin 6, a.val < 3 → 3 ≤ b.val → host (window s fits a) < host (window s fits b)) :=
    forall₂_congr fun a b => imp_congr_right fun _ => imp_congr_right fun _ => hrel a b
  rw [hall, h40, h51, h10, h12]

/-- Every consecutive 6-window of `phiVal u` satisfies `isGoodPat`. -/
lemma phiVal_window_good (u : ℕ → Fin 3) (s : ℕ) (π : Perm 6)
    (hrel : ∀ i j : Fin 6, π i < π j ↔ phiVal u (s + i.val) < phiVal u (s + j.val)) :
    isGoodPat π := by
  unfold isGoodPat isDecomp3
  simp only [hrel]
  let b := s / 5
  let r := s % 5
  have hs : s = 5 * b + r := (Nat.div_add_mod s 5).symm
  have hr : r < 5 := Nat.mod_lt s (by omega)
  have h_r : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases h_r with h0 | h1 | h2 | h3 | h4
  · have h40 : phiVal u (s + 4) < phiVal u (s + 0) := by
      have hs0 : s + 0 = 5 * b + 0 := by omega
      have hs4 : s + 4 = 5 * b + 4 := by omega
      rw [hs0, hs4, phiVal_block_eval u b ⟨0, by decide⟩, phiVal_block_eval u b ⟨4, by decide⟩]
      have hgt : gadgetVal (u b) ⟨4, by decide⟩ < gadgetVal (u b) ⟨0, by decide⟩ := by
        generalize u b = a; fin_cases a <;> decide
      omega
    refine ⟨fun hdec => not_lt_of_gt h40 (hdec ⟨0, by decide⟩ ⟨4, by decide⟩ (by decide) (by decide)),
      Or.inl h40⟩
  · have h32 : phiVal u (s + 3) < phiVal u (s + 2) := by
      have hs2 : s + 2 = 5 * b + 3 := by omega
      have hs3 : s + 3 = 5 * b + 4 := by omega
      rw [hs2, hs3, phiVal_block_eval u b ⟨3, by decide⟩, phiVal_block_eval u b ⟨4, by decide⟩]
      have hgt : gadgetVal (u b) ⟨4, by decide⟩ < gadgetVal (u b) ⟨3, by decide⟩ := by
        generalize u b = a; fin_cases a <;> decide
      omega
    have h10 : phiVal u (s + 1) < phiVal u (s + 0) := by
      have hs0 : s + 0 = 5 * b + 1 := by omega
      have hs1 : s + 1 = 5 * b + 2 := by omega
      rw [hs0, hs1, phiVal_block_eval u b ⟨1, by decide⟩, phiVal_block_eval u b ⟨2, by decide⟩]
      have hgt : gadgetVal (u b) ⟨2, by decide⟩ < gadgetVal (u b) ⟨1, by decide⟩ := by
        generalize u b = a; fin_cases a <;> decide
      omega
    have h12 : phiVal u (s + 1) < phiVal u (s + 2) := by
      have hs1 : s + 1 = 5 * b + 2 := by omega
      have hs2 : s + 2 = 5 * b + 3 := by omega
      rw [hs1, hs2, phiVal_block_eval u b ⟨2, by decide⟩, phiVal_block_eval u b ⟨3, by decide⟩]
      have hlt : gadgetVal (u b) ⟨2, by decide⟩ < gadgetVal (u b) ⟨3, by decide⟩ := by
        generalize u b = a; fin_cases a <;> decide
      omega
    refine ⟨fun hdec => not_lt_of_gt h32 (hdec ⟨2, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide)),
      Or.inr (Or.inr ⟨h10, h12⟩)⟩
  · have h51 : phiVal u (s + 5) < phiVal u (s + 1) := by
      have hs1 : s + 1 = 5 * b + 3 := by omega
      have hs5 : s + 5 = 5 * (b + 1) + 2 := by omega
      rw [hs1, hs5, phiVal_block_eval u b ⟨3, by decide⟩, phiVal_block_eval u (b + 1) ⟨2, by decide⟩]
      have h13 : gadgetVal (u b) ⟨3, by decide⟩ = 13 := by
        generalize u b = a; fin_cases a <;> rfl
      have hm1 : gadgetVal (u (b + 1)) ⟨2, by decide⟩ = -1 := by
        generalize u (b + 1) = a; fin_cases a <;> rfl
      omega
    refine ⟨fun hdec => not_lt_of_gt h51 (hdec ⟨1, by decide⟩ ⟨5, by decide⟩ (by decide) (by decide)),
      Or.inr (Or.inl h51)⟩
  · have h40 : phiVal u (s + 4) < phiVal u (s + 0) := by
      have hs0 : s + 0 = 5 * b + 3 := by omega
      have hs4 : s + 4 = 5 * (b + 1) + 2 := by omega
      rw [hs0, hs4, phiVal_block_eval u b ⟨3, by decide⟩, phiVal_block_eval u (b + 1) ⟨2, by decide⟩]
      have h13 : gadgetVal (u b) ⟨3, by decide⟩ = 13 := by
        generalize u b = a; fin_cases a <;> rfl
      have hm1 : gadgetVal (u (b + 1)) ⟨2, by decide⟩ = -1 := by
        generalize u (b + 1) = a; fin_cases a <;> rfl
      omega
    refine ⟨fun hdec => not_lt_of_gt h40 (hdec ⟨0, by decide⟩ ⟨4, by decide⟩ (by decide) (by decide)),
      Or.inl h40⟩
  · have h51 : phiVal u (s + 5) < phiVal u (s + 1) := by
      have hs1 : s + 1 = 5 * (b + 1) + 0 := by omega
      have hs5 : s + 5 = 5 * (b + 1) + 4 := by omega
      rw [hs1, hs5, phiVal_block_eval u (b + 1) ⟨0, by decide⟩,
        phiVal_block_eval u (b + 1) ⟨4, by decide⟩]
      have hgt : gadgetVal (u (b + 1)) ⟨4, by decide⟩ < gadgetVal (u (b + 1)) ⟨0, by decide⟩ := by
        generalize u (b + 1) = a; fin_cases a <;> decide
      omega
    refine ⟨fun hdec => not_lt_of_gt h51 (hdec ⟨1, by decide⟩ ⟨5, by decide⟩ (by decide) (by decide)),
      Or.inr (Or.inl h51)⟩

/-- Exact characterization of `pi0` windows in `phiVal u`. -/
lemma phiVal_window_pi0_iff (u : ℕ → Fin 3) (s : ℕ) :
    (∀ i j : Fin 6, pi0 i < pi0 j ↔ phiVal u (s + i.val) < phiVal u (s + j.val)) ↔
      s % 5 = 0 ∧ u (s / 5) = 0 := by
  let b := s / 5
  let r := s % 5
  have hs : s = 5 * b + r := (Nat.div_add_mod s 5).symm
  have hr : r < 5 := Nat.mod_lt s (by omega)
  constructor
  · intro hrel
    have h20 : phiVal u (s + 2) < phiVal u (s + 0) :=
      (hrel ⟨2, by decide⟩ ⟨0, by decide⟩).mp (by decide)
    have h21 : phiVal u (s + 2) < phiVal u (s + 1) :=
      (hrel ⟨2, by decide⟩ ⟨1, by decide⟩).mp (by decide)
    have hr0 : r = 0 := by
      have h_r : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
      rcases h_r with h0 | h1 | h2 | h3 | h4
      · exact h0
      · exfalso
        have hs1 : s + 1 = 5 * b + 2 := by omega
        have hs2 : s + 2 = 5 * b + 3 := by omega
        rw [hs1, hs2, phiVal_block_eval u b ⟨2, by decide⟩, phiVal_block_eval u b ⟨3, by decide⟩] at h21
        have hlt : gadgetVal (u b) ⟨2, by decide⟩ < gadgetVal (u b) ⟨3, by decide⟩ := by
          generalize u b = a; fin_cases a <;> decide
        omega
      · exfalso
        have hs0 : s + 0 = 5 * b + 2 := by omega
        have hs2 : s + 2 = 5 * b + 4 := by omega
        rw [hs0, hs2, phiVal_block_eval u b ⟨2, by decide⟩, phiVal_block_eval u b ⟨4, by decide⟩] at h20
        have hlt : gadgetVal (u b) ⟨2, by decide⟩ < gadgetVal (u b) ⟨4, by decide⟩ := by
          generalize u b = a; fin_cases a <;> decide
        omega
      · exfalso
        have hs1 : s + 1 = 5 * b + 4 := by omega
        have hs2 : s + 2 = 5 * (b + 1) + 0 := by omega
        rw [hs1, hs2, phiVal_block_eval u b ⟨4, by decide⟩, phiVal_block_eval u (b + 1) ⟨0, by decide⟩] at h21
        have h0' : 5 ≤ gadgetVal (u (b + 1)) ⟨0, by decide⟩ := by
          generalize u (b + 1) = a; fin_cases a <;> decide
        have h4' : gadgetVal (u b) ⟨4, by decide⟩ ≤ 5 := by
          generalize u b = a; fin_cases a <;> decide
        omega
      · exfalso
        have hs0 : s + 0 = 5 * b + 4 := by omega
        have hs2 : s + 2 = 5 * (b + 1) + 1 := by omega
        rw [hs0, hs2, phiVal_block_eval u b ⟨4, by decide⟩, phiVal_block_eval u (b + 1) ⟨1, by decide⟩] at h20
        have h1' : 2 ≤ gadgetVal (u (b + 1)) ⟨1, by decide⟩ := by
          generalize u (b + 1) = a; fin_cases a <;> decide
        have h4' : gadgetVal (u b) ⟨4, by decide⟩ ≤ 5 := by
          generalize u b = a; fin_cases a <;> decide
        omega
    refine ⟨hr0, ?_⟩
    have h01 : phiVal u (s + 0) < phiVal u (s + 1) :=
      (hrel ⟨0, by decide⟩ ⟨1, by decide⟩).mp (by decide)
    have hs0 : s + 0 = 5 * b + 0 := by omega
    have hs1 : s + 1 = 5 * b + 1 := by omega
    rw [hs0, hs1, phiVal_block_eval u b ⟨0, by decide⟩, phiVal_block_eval u b ⟨1, by decide⟩] at h01
    generalize h_ub : u b = a
    rw [h_ub] at h01
    fin_cases a
    · rfl
    · exfalso; simp [gadgetVal] at h01
    · exfalso; simp [gadgetVal] at h01
  · rintro ⟨hr0, hu0⟩ i j
    have eval_i : ∀ t : Fin 6, phiVal u (s + t.val) =
        12 * (b : ℤ) + if h : t.val < 5 then gadgetVal 0 ⟨t.val, h⟩ else 12 + gadgetVal (u (b + 1)) ⟨0, by decide⟩ := by
      intro t
      by_cases ht : t.val < 5
      · have hst : s + t.val = 5 * b + t.val := by omega
        rw [hst, dif_pos ht, phiVal_block_eval u b ⟨t.val, ht⟩, hu0]
      · have ht5 : t.val = 5 := by omega
        have hst : s + t.val = 5 * (b + 1) + 0 := by omega
        rw [hst, dif_neg ht, phiVal_block_eval u (b + 1) ⟨0, by decide⟩]
        push_cast; ring
    rw [eval_i i, eval_i j]
    have hnext : u (b + 1) = 0 ∨ u (b + 1) = 1 ∨ u (b + 1) = 2 := by
      generalize u (b + 1) = a; fin_cases a <;> simp
    rcases hnext with hn | hn | hn <;> rw [hn] <;>
      (fin_cases i <;> fin_cases j <;> simp [pi0, gadgetVal] <;> omega)

/-- Exact characterization of `pi1` windows in `phiVal u`. -/
lemma phiVal_window_pi1_iff (u : ℕ → Fin 3) (s : ℕ) :
    (∀ i j : Fin 6, pi1 i < pi1 j ↔ phiVal u (s + i.val) < phiVal u (s + j.val)) ↔
      s % 5 = 0 ∧ u (s / 5) = 1 := by
  let b := s / 5
  let r := s % 5
  have hs : s = 5 * b + r := (Nat.div_add_mod s 5).symm
  have hr : r < 5 := Nat.mod_lt s (by omega)
  constructor
  · intro hrel
    have h20 : phiVal u (s + 2) < phiVal u (s + 0) :=
      (hrel ⟨2, by decide⟩ ⟨0, by decide⟩).mp (by decide)
    have h21 : phiVal u (s + 2) < phiVal u (s + 1) :=
      (hrel ⟨2, by decide⟩ ⟨1, by decide⟩).mp (by decide)
    have hr0 : r = 0 := by
      have h_r : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
      rcases h_r with h0 | h1 | h2 | h3 | h4
      · exact h0
      · exfalso
        have hs1 : s + 1 = 5 * b + 2 := by omega
        have hs2 : s + 2 = 5 * b + 3 := by omega
        rw [hs1, hs2, phiVal_block_eval u b ⟨2, by decide⟩, phiVal_block_eval u b ⟨3, by decide⟩] at h21
        have hlt : gadgetVal (u b) ⟨2, by decide⟩ < gadgetVal (u b) ⟨3, by decide⟩ := by
          generalize u b = a; fin_cases a <;> decide
        omega
      · exfalso
        have hs0 : s + 0 = 5 * b + 2 := by omega
        have hs2 : s + 2 = 5 * b + 4 := by omega
        rw [hs0, hs2, phiVal_block_eval u b ⟨2, by decide⟩, phiVal_block_eval u b ⟨4, by decide⟩] at h20
        have hlt : gadgetVal (u b) ⟨2, by decide⟩ < gadgetVal (u b) ⟨4, by decide⟩ := by
          generalize u b = a; fin_cases a <;> decide
        omega
      · exfalso
        have hs1 : s + 1 = 5 * b + 4 := by omega
        have hs2 : s + 2 = 5 * (b + 1) + 0 := by omega
        rw [hs1, hs2, phiVal_block_eval u b ⟨4, by decide⟩, phiVal_block_eval u (b + 1) ⟨0, by decide⟩] at h21
        have h0' : 5 ≤ gadgetVal (u (b + 1)) ⟨0, by decide⟩ := by
          generalize u (b + 1) = a; fin_cases a <;> decide
        have h4' : gadgetVal (u b) ⟨4, by decide⟩ ≤ 5 := by
          generalize u b = a; fin_cases a <;> decide
        omega
      · exfalso
        have hs0 : s + 0 = 5 * b + 4 := by omega
        have hs2 : s + 2 = 5 * (b + 1) + 1 := by omega
        rw [hs0, hs2, phiVal_block_eval u b ⟨4, by decide⟩, phiVal_block_eval u (b + 1) ⟨1, by decide⟩] at h20
        have h1' : 2 ≤ gadgetVal (u (b + 1)) ⟨1, by decide⟩ := by
          generalize u (b + 1) = a; fin_cases a <;> decide
        have h4' : gadgetVal (u b) ⟨4, by decide⟩ ≤ 5 := by
          generalize u b = a; fin_cases a <;> decide
        omega
    refine ⟨hr0, ?_⟩
    have h14 : phiVal u (s + 1) < phiVal u (s + 4) :=
      (hrel ⟨1, by decide⟩ ⟨4, by decide⟩).mp (by decide)
    have hs1 : s + 1 = 5 * b + 1 := by omega
    have hs4 : s + 4 = 5 * b + 4 := by omega
    rw [hs1, hs4, phiVal_block_eval u b ⟨1, by decide⟩, phiVal_block_eval u b ⟨4, by decide⟩] at h14
    generalize h_ub : u b = a
    rw [h_ub] at h14
    fin_cases a
    · exfalso; simp [gadgetVal] at h14
    · rfl
    · exfalso; simp [gadgetVal] at h14
  · rintro ⟨hr0, hu1⟩ i j
    have eval_i : ∀ t : Fin 6, phiVal u (s + t.val) =
        12 * (b : ℤ) + if h : t.val < 5 then gadgetVal 1 ⟨t.val, h⟩ else 12 + gadgetVal (u (b + 1)) ⟨0, by decide⟩ := by
      intro t
      by_cases ht : t.val < 5
      · have hst : s + t.val = 5 * b + t.val := by omega
        rw [hst, dif_pos ht, phiVal_block_eval u b ⟨t.val, ht⟩, hu1]
      · have ht5 : t.val = 5 := by omega
        have hst : s + t.val = 5 * (b + 1) + 0 := by omega
        rw [hst, dif_neg ht, phiVal_block_eval u (b + 1) ⟨0, by decide⟩]
        push_cast; ring
    rw [eval_i i, eval_i j]
    have hnext : u (b + 1) = 0 ∨ u (b + 1) = 1 ∨ u (b + 1) = 2 := by
      generalize u (b + 1) = a; fin_cases a <;> simp
    rcases hnext with hn | hn | hn <;> rw [hn] <;>
      (fin_cases i <;> fin_cases j <;> simp [pi1, gadgetVal] <;> omega)

/-- Universal Skip Rigidity (15 lines!): if `τ` embeds into `phiVal u` via `e : Fin n ↪o ℕ`,
    and `e i + 1 < e (i + 1)` with `2 ≤ i` and `i + 5 ≤ n`, then at least one of the two
    windows `[i - 2, i + 4)` or `[i - 1, i + 5)` fails `isGoodWindow`. -/
lemma skip_forces_bad_window {n : ℕ} {τ : Perm n} {u : ℕ → Fin 3} (e : Fin n ↪o ℕ)
    (he : ∀ a b : Fin n, τ a < τ b ↔ phiVal u (e a) < phiVal u (e b))
    {i : ℕ} (hi2 : 2 ≤ i) (hi5 : i + 5 ≤ n)
    (hskip : e ⟨i, by omega⟩ + 1 < e ⟨i + 1, by omega⟩) :
    ¬ isGoodWindow τ (i - 2) (by omega) ∨ ¬ isGoodWindow τ (i - 1) (by omega) := by
  by_contra hboth
  push Not at hboth
  obtain ⟨hg0, hg1⟩ := hboth
  have hdisj0 := hg0.2
  have hdisj1 := hg1.2
  -- Helper: any inversion of distance 4 in `τ` forces zero skip between its endpoints!
  have hinv4 : ∀ (p q : ℕ) (hp : p < n) (hq : q < n),
      p + 4 = q → p ≤ i → i + 1 ≤ q →
      τ ⟨q, hq⟩ < τ ⟨p, hp⟩ → False := by
    intro p q hp hq hpq hpi hiq hlt
    rw [he] at hlt
    have hspan : e ⟨q, hq⟩ < e ⟨p, hp⟩ + 5 := by
      by_contra hge
      exact not_lt_of_gt hlt (phiVal_span_four u (Nat.le_of_not_lt hge))
    -- Monotonicity gives `e i ≥ e p + (i - p)` and `e q ≥ e (i + 1) + (q - (i + 1))`
    have hstep : ∀ (a b : ℕ) (ha : a < n) (hb : b < n), a ≤ b →
        e ⟨a, ha⟩ + (b - a) ≤ e ⟨b, hb⟩ := by
      intro a b ha hb hab
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      clear hab
      induction d with
      | zero => simp
      | succ d ih =>
        have hlt_step : e ⟨a + d, by omega⟩ < e ⟨a + (d + 1), hb⟩ :=
          e.strictMono (show (⟨a + d, by omega⟩ : Fin n) < ⟨a + (d + 1), hb⟩ by
            change a + d < a + (d + 1); omega)
        have hprev := ih (by omega)
        omega
    have h1 := hstep p i hp (by omega) hpi
    have h2 := hstep (i + 1) q (by omega) hq hiq
    omega
  -- Helper to rewrite `window s fits k` to `⟨s + k.val, _⟩`
  have hw : ∀ (s : ℕ) (fits : s + 6 ≤ n) (k : Fin 6),
      window s fits k = ⟨s + k.val, by have := k.isLt; omega⟩ := fun _ _ _ => rfl
  simp only [hw] at hdisj0 hdisj1
  rcases hdisj0 with h0a | h0b | ⟨_, h0c⟩
  · exact hinv4 (i - 2 + 0) (i - 2 + 4) (by omega) (by omega) (by omega) (by omega) (by omega) h0a
  · exact hinv4 (i - 2 + 1) (i - 2 + 5) (by omega) (by omega) (by omega) (by omega) (by omega) h0b
  · rcases hdisj1 with h1a | h1b | ⟨h1c, _⟩
    · exact hinv4 (i - 1 + 0) (i - 1 + 4) (by omega) (by omega) (by omega) (by omega) (by omega) h1a
    · exact hinv4 (i - 1 + 1) (i - 1 + 5) (by omega) (by omega) (by omega) (by omega) (by omega) h1b
    · -- `h0c` says `τ (i - 1) < τ i`, while `h1c` says `τ i < τ (i - 1)`!
      have heq1 : (⟨i - 2 + 1, by omega⟩ : Fin n) = ⟨i - 1 + 0, by omega⟩ := Fin.ext (by dsimp; omega)
      have heq2 : (⟨i - 2 + 2, by omega⟩ : Fin n) = ⟨i - 1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq1, heq2] at h0c
      exact lt_asymm h0c h1c

/-! ### Section 4: Occurrence counts, boundary detection, and the linear tangent bound -/

def windowMatches {n : ℕ} (π : Perm 6) (host : Perm n) (s : ℕ) : Prop :=
  ∃ fits : s + 6 ≤ n, sameRelativeOrder π host (window s fits)

def windowIsBad {n : ℕ} (host : Perm n) (s : ℕ) : Prop :=
  ∃ fits : s + 6 ≤ n, ¬ isGoodWindow host s fits

noncomputable def occFinset {n : ℕ} (π : Perm 6) (host : Perm n) : Finset ℕ := by
  classical
  exact (Finset.range n).filter (windowMatches π host)

noncomputable def badStartFinset {n : ℕ} (host : Perm n) : Finset ℕ := by
  classical
  exact (Finset.range n).filter (windowIsBad host)

def badPatFinset : Finset (Perm 6) :=
  Finset.univ.filter (fun π : Perm 6 => ¬ isGoodPat π)

lemma mem_occFinset {n : ℕ} {π : Perm 6} {host : Perm n} {s : ℕ} :
    s ∈ occFinset π host ↔ windowMatches π host s := by
  classical
  unfold occFinset
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨by obtain ⟨fits, _⟩ := h; omega, h⟩⟩

lemma mem_badStartFinset {n : ℕ} {host : Perm n} {s : ℕ} :
    s ∈ badStartFinset host ↔ windowIsBad host s := by
  classical
  unfold badStartFinset
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨by obtain ⟨fits, _⟩ := h; omega, h⟩⟩

lemma frequency_eq_occFinset_card {n : ℕ} (π : Perm 6) (host : Perm n) :
    frequency π host = ((occFinset π host).card : ℝ) / (n : ℝ) := by
  unfold frequency
  have hset : {start : ℕ | ∃ fits : start + 6 ≤ n, sameRelativeOrder π host (window start fits)} =
      (occFinset π host : Set ℕ) := by
    ext s
    simp only [Set.mem_ofPred, Finset.mem_coe, mem_occFinset, windowMatches]
  rw [hset, Set.ncard_coe_finset]

lemma frequency_mem_Icc {n : ℕ} (π : Perm 6) (host : Perm n) :
    frequency π host ∈ Set.Icc (0 : ℝ) 1 := by
  rw [frequency_eq_occFinset_card]
  constructor
  · positivity
  · by_cases hn : n = 0
    · subst hn; simp
    · have hle : (occFinset π host).card ≤ n := by
        have hsub : occFinset π host ⊆ Finset.range n := by
          intro s hs
          rw [mem_occFinset] at hs
          obtain ⟨fits, _⟩ := hs
          exact Finset.mem_range.mpr (by omega)
        exact le_trans (Finset.card_le_card hsub) (by simp)
      have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [div_le_one hpos]
      exact_mod_cast hle

noncomputable def windowPat {n : ℕ} (host : Perm n) (s : ℕ) (fits : s + 6 ≤ n) : Perm 6 :=
  std (fun i : Fin 6 => ((host (window s fits i)).val : ℤ)) (by
    intro a b hab
    have hval : (host (window s fits a)).val = (host (window s fits b)).val := Int.ofNat.inj hab
    have hinj := host.injective (Fin.ext hval)
    have hv := congrArg Fin.val hinj
    dsimp [window] at hv
    exact Fin.ext (by omega))

lemma windowPat_sameRelativeOrder {n : ℕ} (host : Perm n) (s : ℕ) (fits : s + 6 ≤ n) :
    sameRelativeOrder (windowPat host s fits) host (window s fits) := by
  intro i j
  unfold windowPat
  exact (std_lt_iff _ i j).trans Int.ofNat_lt

lemma sameRelativeOrder_window_iff_eq {n : ℕ} {π : Perm 6} {host : Perm n} {s : ℕ}
    (fits : s + 6 ≤ n) :
    sameRelativeOrder π host (window s fits) ↔ π = windowPat host s fits := by
  constructor
  · intro h
    apply perm_eq_of_lt_iff
    intro i j
    rw [h i j, ← windowPat_sameRelativeOrder host s fits i j]
  · rintro rfl
    exact windowPat_sameRelativeOrder host s fits

lemma sum_badPat_occ_eq_badStart {n : ℕ} (host : Perm n) :
    (∑ π ∈ badPatFinset, (occFinset π host).card) = (badStartFinset host).card := by
  have hunion : badPatFinset.biUnion (fun π => occFinset π host) = badStartFinset host := by
    ext s
    simp only [Finset.mem_biUnion, mem_occFinset, mem_badStartFinset, badPatFinset,
      Finset.mem_filter, Finset.mem_univ, true_and, windowMatches, windowIsBad]
    constructor
    · rintro ⟨π, hbad, fits, hrel⟩
      exact ⟨fits, mt (isGoodPat_iff_isGoodWindow hrel).mpr hbad⟩
    · rintro ⟨fits, hbad⟩
      refine ⟨windowPat host s fits, ?_, fits, windowPat_sameRelativeOrder host s fits⟩
      exact mt (isGoodPat_iff_isGoodWindow (windowPat_sameRelativeOrder host s fits)).mp hbad
  have hdisj : Set.PairwiseDisjoint (badPatFinset : Set (Perm 6)) (fun π => occFinset π host) := by
    intro π₁ _ π₂ _ hne
    change Disjoint (occFinset π₁ host) (occFinset π₂ host)
    rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    rw [mem_occFinset] at hs₁ hs₂
    obtain ⟨fits, h1⟩ := hs₁
    obtain ⟨_, h2⟩ := hs₂
    have e1 := (sameRelativeOrder_window_iff_eq fits).mp h1
    have e2 := (sameRelativeOrder_window_iff_eq fits).mp h2
    exact hne (e1.trans e2.symm)
  rw [← hunion, Finset.card_biUnion hdisj]

lemma sum_badPat_frequency_eq {n : ℕ} (host : Perm n) :
    (∑ π ∈ badPatFinset, frequency π host) = ((badStartFinset host).card : ℝ) / (n : ℝ) := by
  simp_rw [frequency_eq_occFinset_card, ← Finset.sum_div]
  congr 1
  exact_mod_cast sum_badPat_occ_eq_badStart host

/-- Helper for Step A: span bound and window-count comparison for any `⊕`-indecomposable subpattern of `phiVal u`. -/
lemma indec_occ_diff {n : ℕ} {τ : Perm n} (hind : IsIndec τ)
    {u : ℕ → Fin 3} (hn7 : 7 ≤ n) (e : Fin n ↪o ℕ)
    (he : ∀ i j : Fin n, τ i < τ j ↔ phiVal u (e i) < phiVal u (e j)) :
    let e0 := e ⟨0, by omega⟩
    let eLast := e ⟨n - 1, by omega⟩
    let phiOcc : Perm 6 → Finset ℕ := fun π =>
      (Finset.Icc e0 (eLast - 5)).filter
        (fun p => ∀ i j : Fin 6, π i < π j ↔ phiVal u (p + i.val) < phiVal u (p + j.val))
    ∃ S : ℕ, S ≤ 5 + 2 * (badStartFinset τ).card ∧
      e0 + (n - 1) ≤ eLast ∧
      eLast ≤ e0 + (n - 1) + 3 * S ∧
      ∀ π : Perm 6,
        ((occFinset π τ).card : ℝ) ≤ ((phiOcc π).card : ℝ) + 5 * (S : ℝ) ∧
        ((phiOcc π).card : ℝ) ≤ ((occFinset π τ).card : ℝ) + 18 * (S : ℝ) := by
  classical
  intro e0 eLast phiOcc
  -- 1. Indecomposability + inversion span `B = 4` forces `e (i + 1) ≤ e i + 4`
  have hstep_le : ∀ (i : ℕ) (hi : i + 1 < n), e ⟨i + 1, hi⟩ ≤ e ⟨i, by omega⟩ + 4 := by
    intro i hi
    by_contra hgt
    have hcut : IsCut τ (i + 1) := by
      intro x y hx hy
      rw [he]
      have hx_le : e x ≤ e ⟨i, by omega⟩ :=
        e.monotone (show x ≤ ⟨i, by omega⟩ from Nat.le_of_lt_succ hx)
      have hy_ge : e ⟨i + 1, hi⟩ ≤ e y :=
        e.monotone (show ⟨i + 1, hi⟩ ≤ y from hy)
      exact phiVal_span_four u (by omega)
    exact hind.2 (i + 1) (by omega) hi hcut
  -- 2. Define skip indices `Skips` and prove `Skips.card ≤ 5 + 2 * D`
  let isSkip : ℕ → Prop := fun i => ∃ hi : i + 1 < n, e ⟨i, by omega⟩ + 1 < e ⟨i + 1, hi⟩
  let Skips : Finset ℕ := (Finset.range (n - 1)).filter isSkip
  have hSkips_le : Skips.card ≤ 5 + 2 * (badStartFinset τ).card := by
    let edge : Finset ℕ := {0, 1, n - 4, n - 3, n - 2}
    have hedge_card : edge.card ≤ 5 := by
      have h0 := Finset.card_insert_le 0 ({1, n - 4, n - 3, n - 2} : Finset ℕ)
      have h1 := Finset.card_insert_le 1 ({n - 4, n - 3, n - 2} : Finset ℕ)
      have h2 := Finset.card_insert_le (n - 4) ({n - 3, n - 2} : Finset ℕ)
      have h3 := Finset.card_insert_le (n - 3) ({n - 2} : Finset ℕ)
      simp only [Finset.card_singleton] at h3
      change (insert 0 ({1, n - 4, n - 3, n - 2} : Finset ℕ)).card ≤ 5
      omega
    have hsub : Skips ⊆ edge ∪ ((badStartFinset τ).image (· + 2) ∪
        (badStartFinset τ).image (· + 1)) := by
      intro i hi
      rw [Finset.mem_filter, Finset.mem_range] at hi
      obtain ⟨hi_lt, ⟨hi1, hskip⟩⟩ := hi
      by_cases hmid : 2 ≤ i ∧ i + 5 ≤ n
      · apply Finset.mem_union_right
        rcases skip_forces_bad_window e he hmid.1 hmid.2 hskip with hb0 | hb1
        · apply Finset.mem_union_left
          rw [Finset.mem_image]
          exact ⟨i - 2, mem_badStartFinset.mpr ⟨by omega, hb0⟩, by omega⟩
        · apply Finset.mem_union_right
          rw [Finset.mem_image]
          exact ⟨i - 1, mem_badStartFinset.mpr ⟨by omega, hb1⟩, by omega⟩
      · apply Finset.mem_union_left
        simp only [edge, Finset.mem_insert, Finset.mem_singleton]
        omega
    have hcard := Finset.card_le_card hsub
    have hu1 := Finset.card_union_le edge
      ((badStartFinset τ).image (· + 2) ∪ (badStartFinset τ).image (· + 1))
    have hu2 := Finset.card_union_le
      ((badStartFinset τ).image (· + 2)) ((badStartFinset τ).image (· + 1))
    have hi1 := Finset.card_image_le (s := badStartFinset τ) (f := (· + 2))
    have hi2 := Finset.card_image_le (s := badStartFinset τ) (f := (· + 1))
    omega
  -- 3. Span bound: `e k ≤ e 0 + k + 3 * skipsBefore k` and `e 0 + k ≤ e k`
  have hmon_add : ∀ (k : ℕ) (hk : k < n), e ⟨0, by omega⟩ + k ≤ e ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hlt : e ⟨k, by omega⟩ < e ⟨k + 1, hk⟩ :=
        e.strictMono (show (⟨k, by omega⟩ : Fin n) < ⟨k + 1, hk⟩ from Nat.lt_succ_self k)
      have := ih (by omega)
      omega
  have hspan_upper : ∀ (k : ℕ) (hk : k < n),
      e ⟨k, hk⟩ ≤ e ⟨0, by omega⟩ + k + 3 * ((Finset.range k).filter isSkip).card := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Finset.range_add_one, Finset.filter_insert]
      have hnot : k ∉ (Finset.range k).filter isSkip := by simp
      have hprev := ih (by omega)
      have hle4 := hstep_le k hk
      have hlt_step : e ⟨k, by omega⟩ < e ⟨k + 1, hk⟩ :=
        e.strictMono (show (⟨k, by omega⟩ : Fin n) < ⟨k + 1, hk⟩ from Nat.lt_succ_self k)
      split_ifs with hs
      · rw [Finset.card_insert_of_notMem hnot]
        omega
      · have heq1 : e ⟨k + 1, hk⟩ = e ⟨k, by omega⟩ + 1 := by
          by_contra hne
          exact hs ⟨hk, by omega⟩
        omega
  have htot_span : eLast ≤ e0 + (n - 1) + 3 * Skips.card :=
    hspan_upper (n - 1) (by omega)
  have hmin_span : e0 + (n - 1) ≤ eLast :=
    hmon_add (n - 1) (by omega)
  refine ⟨Skips.card, hSkips_le, hmin_span, htot_span, ?_⟩
  intro π
  let contig : Finset ℕ :=
    (Finset.range (n - 5)).filter (fun s => ∀ d : Fin 5, s + d.val ∉ Skips)
  have hcontig_eq : ∀ (s : ℕ) (hs : s ∈ contig), ∀ d : ℕ, d ≤ 5 →
      ∃ hsd : s + d < n, e ⟨s + d, hsd⟩ = e ⟨s, by
        have := (Finset.mem_filter.mp hs).1
        rw [Finset.mem_range] at this; omega⟩ + d := by
    intro s hs d hd
    have hs_lt : s < n - 5 := Finset.mem_range.mp (Finset.mem_filter.mp hs).1
    have hns := (Finset.mem_filter.mp hs).2
    refine ⟨by omega, ?_⟩
    induction d with
    | zero => simp
    | succ d ihd =>
      have hprev := ihd (by omega)
      have hnot_skip : s + d ∉ Skips := hns ⟨d, by omega⟩
      have hlt_step : e ⟨s + d, by omega⟩ < e ⟨s + d + 1, by omega⟩ :=
        e.strictMono (show (⟨s + d, by omega⟩ : Fin n) < ⟨s + d + 1, by omega⟩ from
          Nat.lt_succ_self _)
      have hstep1 : e ⟨s + d + 1, by omega⟩ = e ⟨s + d, by omega⟩ + 1 := by
        by_contra hne
        apply hnot_skip
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨by omega, by omega⟩⟩
      have hidx : (⟨s + (d + 1), by omega⟩ : Fin n) = ⟨s + d + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx]
      omega
  -- Bijection between `occFinset π τ ∩ contig` and `phiOcc π ∩ contig.image (fun s => e ⟨s, _⟩)`
  let eNat : ℕ → ℕ := fun s => if hs : s < n then e ⟨s, hs⟩ else 0
  have heNat_inj : Set.InjOn eNat (contig : Set ℕ) := by
    intro s₁ hs₁ s₂ hs₂ hEq
    have h1 : s₁ < n := by
      have := Finset.mem_range.mp (Finset.mem_filter.mp hs₁).1; omega
    have h2 : s₂ < n := by
      have := Finset.mem_range.mp (Finset.mem_filter.mp hs₂).1; omega
    simp only [eNat, dif_pos h1, dif_pos h2] at hEq
    exact congrArg Fin.val (e.injective hEq)
  have hbij : (occFinset π τ ∩ contig).image eNat = phiOcc π ∩ contig.image eNat := by
    ext p
    simp only [Finset.mem_image, Finset.mem_inter, mem_occFinset, windowMatches]
    constructor
    · rintro ⟨s, ⟨⟨fits, hrel⟩, hsc⟩, rfl⟩
      have hs_lt : s < n - 5 := Finset.mem_range.mp (Finset.mem_filter.mp hsc).1
      have h5 := (hcontig_eq s hsc 5 le_rfl).2
      have he0_le : e0 ≤ e ⟨s, by omega⟩ :=
        e.monotone (show (⟨0, by omega⟩ : Fin n) ≤ ⟨s, by omega⟩ from Nat.zero_le s)
      have he5_le : e ⟨s + 5, by omega⟩ ≤ eLast :=
        e.monotone (show (⟨s + 5, by omega⟩ : Fin n) ≤ ⟨n - 1, by omega⟩ by
          change s + 5 ≤ n - 1; omega)
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩, ⟨s, hsc, rfl⟩⟩
      · dsimp only [eNat]; rw [dif_pos (by omega)]; exact he0_le
      · dsimp only [eNat]; rw [dif_pos (by omega)]; omega
      · intro i j
        dsimp only [eNat]; rw [dif_pos (by omega)]
        have hi := (hcontig_eq s hsc i.val (by have := i.isLt; omega)).2
        have hj := (hcontig_eq s hsc j.val (by have := j.isLt; omega)).2
        rw [← hi, ← hj, ← he]
        exact hrel i j
    · rintro ⟨hp_phi, ⟨s, hsc, rfl⟩⟩
      have hs_lt : s < n - 5 := Finset.mem_range.mp (Finset.mem_filter.mp hsc).1
      have hrel_phi := (Finset.mem_filter.mp hp_phi).2
      dsimp only [eNat] at hrel_phi
      rw [dif_pos (by omega)] at hrel_phi
      have hfits : s + 6 ≤ n := by omega
      refine ⟨s, ⟨⟨hfits, fun i j => ?_⟩, hsc⟩, rfl⟩
      have hi := (hcontig_eq s hsc i.val (by have := i.isLt; omega)).2
      have hj := (hcontig_eq s hsc j.val (by have := j.isLt; omega)).2
      rw [he]
      have hwi : window s hfits i = (⟨s + i.val, by have := i.isLt; omega⟩ : Fin n) := rfl
      have hwj : window s hfits j = (⟨s + j.val, by have := j.isLt; omega⟩ : Fin n) := rfl
      rw [hwi, hwj, hi, hj]
      exact hrel_phi i j
  have hcard_inter : (occFinset π τ ∩ contig).card = (phiOcc π ∩ contig.image eNat).card := by
    rw [← hbij, Finset.card_image_of_injOn (heNat_inj.mono (by
      intro x hx; exact (Finset.mem_inter.mp hx).2))]
  -- Upper bound 1: `(occFinset π τ \ contig).card ≤ 5 * Skips.card`
  have hdiff1 : (occFinset π τ \ contig).card ≤ 5 * Skips.card := by
    have hsub : occFinset π τ \ contig ⊆
        (Skips ×ˢ (Finset.univ : Finset (Fin 5))).image (fun x => x.1 - x.2.val) := by
      intro s hs
      rw [Finset.mem_sdiff, mem_occFinset] at hs
      obtain ⟨⟨fits, _⟩, hnotc⟩ := hs
      have hs_range : s ∈ Finset.range (n - 5) := Finset.mem_range.mpr (by omega)
      have hex : ∃ d : Fin 5, s + d.val ∈ Skips := by
        by_contra hall
        push Not at hall
        exact hnotc (Finset.mem_filter.mpr ⟨hs_range, hall⟩)
      obtain ⟨d, hd⟩ := hex
      rw [Finset.mem_image]
      exact ⟨(s + d.val, d), Finset.mem_product.mpr ⟨hd, Finset.mem_univ d⟩, by dsimp; omega⟩
    calc (occFinset π τ \ contig).card
        ≤ ((Skips ×ˢ (Finset.univ : Finset (Fin 5))).image (fun x => x.1 - x.2.val)).card :=
          Finset.card_le_card hsub
      _ ≤ (Skips ×ˢ (Finset.univ : Finset (Fin 5))).card := Finset.card_image_le
      _ = 5 * Skips.card := by simp [Finset.card_product, mul_comm]
  -- Upper bound 2: `(phiOcc π \ contig.image eNat).card ≤ 18 * Skips.card`
  let ImgE : Finset ℕ := Finset.univ.image (fun j : Fin n => e j)
  let Missing : Finset ℕ := Finset.Icc e0 eLast \ ImgE
  have hImgE_sub : ImgE ⊆ Finset.Icc e0 eLast := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨j, _, rfl⟩ := hx
    exact Finset.mem_Icc.mpr ⟨e.monotone (show (⟨0, by omega⟩ : Fin n) ≤ j from Nat.zero_le _),
      e.monotone (show j ≤ ⟨n - 1, by omega⟩ by change j.val ≤ n - 1; omega)⟩
  have hImgE_card : ImgE.card = n := by
    rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin]
  have hMissing_card : Missing.card ≤ 3 * Skips.card := by
    have hsd := Finset.card_sdiff_add_card_eq_card hImgE_sub
    rw [Nat.card_Icc, hImgE_card] at hsd
    change (Finset.Icc e0 eLast \ ImgE).card ≤ 3 * Skips.card
    omega
  have hdiff2 : (phiOcc π \ contig.image eNat).card ≤ 18 * Skips.card := by
    have hsub : phiOcc π \ contig.image eNat ⊆
        (Missing ×ˢ (Finset.univ : Finset (Fin 6))).image (fun x => x.1 - x.2.val) := by
      intro p hp
      rw [Finset.mem_sdiff] at hp
      obtain ⟨hp_phi, hnot_img⟩ := hp
      have hp_icc : p ∈ Finset.Icc e0 (eLast - 5) := (Finset.mem_filter.mp hp_phi).1
      rw [Finset.mem_Icc] at hp_icc
      have hex : ∃ d : Fin 6, p + d.val ∈ Missing := by
        by_contra hall
        push Not at hall
        have hall_img : ∀ d : Fin 6, ∃ j : Fin n, e j = p + d.val := by
          intro d
          have hmem_icc : p + d.val ∈ Finset.Icc e0 eLast :=
            Finset.mem_Icc.mpr ⟨by omega, by have := d.isLt; omega⟩
          have hnot_miss := hall d
          have hmem_img : p + d.val ∈ ImgE := by
            by_contra hni
            exact hnot_miss (Finset.mem_sdiff.mpr ⟨hmem_icc, hni⟩)
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem_img
          exact ⟨j, hj⟩
        obtain ⟨j₀, hj₀⟩ := hall_img ⟨0, by decide⟩
        have hconsec : ∀ (d : ℕ) (hd : d < 6), ∃ hjd : j₀.val + d < n, e ⟨j₀.val + d, hjd⟩ = p + d := by
          intro d
          induction d with
          | zero =>
            intro _; exact ⟨by omega, by simpa using hj₀⟩
          | succ d ihd =>
            intro hd
            obtain ⟨hjd, hejd⟩ := ihd (by omega)
            obtain ⟨j', hj'⟩ := hall_img ⟨d + 1, hd⟩
            dsimp only at hj'
            have hlt_j : j₀.val + d < j'.val := by
              have hlt_fin : (⟨j₀.val + d, hjd⟩ : Fin n) < j' :=
                e.strictMono.lt_iff_lt.mp (by rw [hejd, hj']; omega)
              exact hlt_fin
            have hj'_lt : j'.val < n := j'.isLt
            have hle_next : j₀.val + d + 1 ≤ j'.val := hlt_j
            have hlt1 : e ⟨j₀.val + d, hjd⟩ < e ⟨j₀.val + d + 1, by omega⟩ :=
              e.strictMono (show (⟨j₀.val + d, hjd⟩ : Fin n) < ⟨j₀.val + d + 1, by omega⟩ from
                Nat.lt_succ_self _)
            have hle2 : e ⟨j₀.val + d + 1, by omega⟩ ≤ e j' :=
              e.monotone (show (⟨j₀.val + d + 1, by omega⟩ : Fin n) ≤ j' from hle_next)
            have hidx : (⟨j₀.val + (d + 1), by omega⟩ : Fin n) = ⟨j₀.val + d + 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            refine ⟨by omega, ?_⟩
            rw [hidx]
            omega
        obtain ⟨hj5, _⟩ := hconsec 5 (by omega)
        have hj₀_contig : j₀.val ∈ contig := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun d => ?_⟩
          intro hsk
          rw [Finset.mem_filter] at hsk
          obtain ⟨_, ⟨h1, hlt_sk⟩⟩ := hsk
          obtain ⟨hda_lt, hda⟩ := hconsec d.val (by have := d.isLt; omega)
          obtain ⟨hdb_lt, hdb⟩ := hconsec (d.val + 1) (by have := d.isLt; omega)
          have hda' : e ⟨j₀.val + d.val, by omega⟩ = p + d.val := hda
          have hdb' : e ⟨j₀.val + d.val + 1, h1⟩ = p + (d.val + 1) := hdb
          rw [hda', hdb'] at hlt_sk
          omega
        apply hnot_img
        rw [Finset.mem_image]
        exact ⟨j₀.val, hj₀_contig, by dsimp only [eNat]; rw [dif_pos j₀.isLt]; simpa using hj₀⟩
      obtain ⟨d, hd⟩ := hex
      rw [Finset.mem_image]
      exact ⟨(p + d.val, d), Finset.mem_product.mpr ⟨hd, Finset.mem_univ d⟩, by dsimp; omega⟩
    calc (phiOcc π \ contig.image eNat).card
        ≤ ((Missing ×ˢ (Finset.univ : Finset (Fin 6))).image (fun x => x.1 - x.2.val)).card :=
          Finset.card_le_card hsub
      _ ≤ (Missing ×ˢ (Finset.univ : Finset (Fin 6))).card := Finset.card_image_le
      _ = 6 * Missing.card := by simp [Finset.card_product, mul_comm]
      _ ≤ 18 * Skips.card := by omega
  have hsplit1 : (occFinset π τ).card = (occFinset π τ ∩ contig).card + (occFinset π τ \ contig).card := by
    rw [add_comm, Finset.card_sdiff_add_card_inter]
  have hsplit2 : (phiOcc π).card = (phiOcc π ∩ contig.image eNat).card +
      (phiOcc π \ contig.image eNat).card := by
    rw [add_comm, Finset.card_sdiff_add_card_inter]
  constructor <;> exact_mod_cast (by omega : _)

/-- Step A: Quantitative linear tangent bound for any `⊕`-indecomposable subpattern of `phiVal`. -/
lemma indec_tangent_bound {n : ℕ} {τ : Perm n} (hind : IsIndec τ)
    {t : ℝ} (ht : t ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) (a : ℕ) (e : Fin n ↪o ℕ)
    (he : ∀ i j : Fin n, τ i < τ j ↔
      phiVal (fun k => sturmWord t (a + k)) (e i) < phiVal (fun k => sturmWord t (a + k)) (e j))
    (t₀ : ℝ) :
    let C₀ : ℝ := 5 + (5 / 2) * |1 - 2 * t₀|
    let K₁ : ℝ := 93 * C₀ + 9 * t₀ ^ 2
    5 * ((occFinset pi1 τ).card : ℝ) - (5 / 2) * (1 - 2 * t₀) * ((occFinset pi0 τ).card : ℝ) ≤
      (1 / 2) * t₀ ^ 2 * (n : ℝ) + K₁ * (1 + ((badStartFinset τ).card : ℝ)) := by
  classical
  intro C₀ K₁
  have hC0_nonneg : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hK1_ge_C0 : C₀ ≤ K₁ := by dsimp only [K₁]; nlinarith
  have hD_nonneg : (0 : ℝ) ≤ ((badStartFinset τ).card : ℝ) := Nat.cast_nonneg _
  by_cases hn7 : n < 7
  · -- Small case `n < 7`: at most 1 six-window exists (`s = 0`), so both counts are `≤ 1`
    have hcard_le_one : ∀ π : Perm 6, (occFinset π τ).card ≤ 1 := by
      intro π
      have hsub : occFinset π τ ⊆ {0} := by
        intro s hs
        rw [mem_occFinset] at hs
        obtain ⟨fits, _⟩ := hs
        exact Finset.mem_singleton.mpr (by omega)
      exact le_trans (Finset.card_le_card hsub) (by simp)
    have h0 : ((occFinset pi0 τ).card : ℝ) ≤ 1 := by exact_mod_cast hcard_le_one pi0
    have h1 : ((occFinset pi1 τ).card : ℝ) ≤ 1 := by exact_mod_cast hcard_le_one pi1
    have h0_nn : (0 : ℝ) ≤ ((occFinset pi0 τ).card : ℝ) := Nat.cast_nonneg _
    have habs : -(5 / 2) * (1 - 2 * t₀) * ((occFinset pi0 τ).card : ℝ) ≤
        (5 / 2) * |1 - 2 * t₀| := by
      have hle1 : -(1 - 2 * t₀) ≤ |1 - 2 * t₀| := neg_le_abs _
      nlinarith [abs_nonneg (1 - 2 * t₀)]
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
    have hK1_nn : 0 ≤ K₁ := by linarith
    have h1 : 5 * ((occFinset pi1 τ).card : ℝ) - (5 / 2) * (1 - 2 * t₀) * ((occFinset pi0 τ).card : ℝ) ≤ C₀ := by
      dsimp only [C₀]; linarith
    have h2 : C₀ ≤ K₁ * (1 + ((badStartFinset τ).card : ℝ)) := by nlinarith
    have h3 : (0 : ℝ) ≤ (1 / 2) * t₀ ^ 2 * (n : ℝ) := by positivity
    linarith
  · -- Main case `n ≥ 7`
    push Not at hn7
    let u : ℕ → Fin 3 := fun k => sturmWord t (a + k)
    have ht0 : (0 : ℝ) ≤ t := by linarith [ht.1]
    have ht1 : t ≤ (1 : ℝ) := by linarith [ht.2]
    let e0 := e ⟨0, by omega⟩
    let eLast := e ⟨n - 1, by omega⟩
    let phiOcc : Perm 6 → Finset ℕ := fun π =>
      (Finset.Icc e0 (eLast - 5)).filter
        (fun p => ∀ i j : Fin 6, π i < π j ↔ phiVal u (p + i.val) < phiVal u (p + j.val))
    obtain ⟨S, hSkips_le, hmin_span, htot_span, hocc_diff⟩ := indec_occ_diff hind hn7 e he
    -- 5. Compare `phiOcc pi0` / `phiOcc pi1` with `word0` / `word1` on `Ico bi0 bi1`
    let bi0 := e0 / 5
    let bi1 := eLast / 5
    have hbi_le : bi0 ≤ bi1 := Nat.div_le_div_right (by omega)
    let word0 : Finset ℕ := (Finset.Ico bi0 bi1).filter (fun b => u b = 0)
    let word1 : Finset ℕ := (Finset.Ico bi0 bi1).filter (fun b => u b = 1)
    have hphi_word0 : ((phiOcc pi0).card : ℝ) ≤ (word0.card : ℝ) ∧
        (word0.card : ℝ) ≤ ((phiOcc pi0).card : ℝ) + 1 := by
      have hsub1 : (phiOcc pi0).image (· / 5) ⊆ word0 := by
        intro b hb
        rw [Finset.mem_image] at hb
        obtain ⟨p, hp, rfl⟩ := hb
        rw [Finset.mem_filter, Finset.mem_Icc] at hp
        obtain ⟨⟨hp1, hp2⟩, hrel⟩ := hp
        obtain ⟨hmod, hu0⟩ := (phiVal_window_pi0_iff u p).mp hrel
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hu0⟩
      have hinj1 : Set.InjOn (· / 5) (phiOcc pi0 : Set ℕ) := by
        intro p₁ hp₁ p₂ hp₂ hEq
        dsimp only at hEq
        have h1 := ((phiVal_window_pi0_iff u p₁).mp (Finset.mem_filter.mp hp₁).2).1
        have h2 := ((phiVal_window_pi0_iff u p₂).mp (Finset.mem_filter.mp hp₂).2).1
        omega
      have hle1 : (phiOcc pi0).card ≤ word0.card := by
        rw [← Finset.card_image_of_injOn hinj1]
        exact Finset.card_le_card hsub1
      have hsub2 : (word0.erase bi0).image (5 * ·) ⊆ phiOcc pi0 := by
        intro p hp
        rw [Finset.mem_image] at hp
        obtain ⟨b, hb, rfl⟩ := hp
        rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_Ico] at hb
        obtain ⟨hne, ⟨hb1, hb2⟩, hu0⟩ := hb
        have hmin' : e0 + 6 ≤ eLast := by
          have : e0 + (n - 1) ≤ eLast := hmin_span; omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        exact (phiVal_window_pi0_iff u (5 * b)).mpr ⟨by omega, by simpa [Nat.mul_div_right _ (by omega : 0 < 5)] using hu0⟩
      have hinj2 : Function.Injective (fun b : ℕ => 5 * b) := fun _ _ h => by dsimp only at h; omega
      have hle2 : word0.card ≤ (phiOcc pi0).card + 1 := by
        have hce : word0.card ≤ (word0.erase bi0).card + 1 := by
          by_cases hmem : bi0 ∈ word0
          · rw [Finset.card_erase_of_mem hmem]; have := Finset.card_pos.mpr ⟨bi0, hmem⟩; omega
          · rw [Finset.erase_eq_of_notMem hmem]; omega
        have hci : (word0.erase bi0).card ≤ (phiOcc pi0).card := by
          rw [← Finset.card_image_of_injective _ hinj2]
          exact Finset.card_le_card hsub2
        omega
      exact ⟨by exact_mod_cast hle1, by exact_mod_cast hle2⟩
    have hphi_word1 : ((phiOcc pi1).card : ℝ) ≤ (word1.card : ℝ) ∧
        (word1.card : ℝ) ≤ ((phiOcc pi1).card : ℝ) + 1 := by
      have hsub1 : (phiOcc pi1).image (· / 5) ⊆ word1 := by
        intro b hb
        rw [Finset.mem_image] at hb
        obtain ⟨p, hp, rfl⟩ := hb
        rw [Finset.mem_filter, Finset.mem_Icc] at hp
        obtain ⟨⟨hp1, hp2⟩, hrel⟩ := hp
        obtain ⟨hmod, hu1⟩ := (phiVal_window_pi1_iff u p).mp hrel
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hu1⟩
      have hinj1 : Set.InjOn (· / 5) (phiOcc pi1 : Set ℕ) := by
        intro p₁ hp₁ p₂ hp₂ hEq
        dsimp only at hEq
        have h1 := ((phiVal_window_pi1_iff u p₁).mp (Finset.mem_filter.mp hp₁).2).1
        have h2 := ((phiVal_window_pi1_iff u p₂).mp (Finset.mem_filter.mp hp₂).2).1
        omega
      have hle1 : (phiOcc pi1).card ≤ word1.card := by
        rw [← Finset.card_image_of_injOn hinj1]
        exact Finset.card_le_card hsub1
      have hsub2 : (word1.erase bi0).image (5 * ·) ⊆ phiOcc pi1 := by
        intro p hp
        rw [Finset.mem_image] at hp
        obtain ⟨b, hb, rfl⟩ := hp
        rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_Ico] at hb
        obtain ⟨hne, ⟨hb1, hb2⟩, hu1⟩ := hb
        have hmin' : e0 + 6 ≤ eLast := by
          have : e0 + (n - 1) ≤ eLast := hmin_span; omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        exact (phiVal_window_pi1_iff u (5 * b)).mpr ⟨by omega, by simpa [Nat.mul_div_right _ (by omega : 0 < 5)] using hu1⟩
      have hinj2 : Function.Injective (fun b : ℕ => 5 * b) := fun _ _ h => by dsimp only at h; omega
      have hle2 : word1.card ≤ (phiOcc pi1).card + 1 := by
        have hce : word1.card ≤ (word1.erase bi0).card + 1 := by
          by_cases hmem : bi0 ∈ word1
          · rw [Finset.card_erase_of_mem hmem]; have := Finset.card_pos.mpr ⟨bi0, hmem⟩; omega
          · rw [Finset.erase_eq_of_notMem hmem]; omega
        have hci : (word1.erase bi0).card ≤ (phiOcc pi1).card := by
          rw [← Finset.card_image_of_injective _ hinj2]
          exact Finset.card_le_card hsub2
        omega
      exact ⟨by exact_mod_cast hle1, by exact_mod_cast hle2⟩
    -- 6. Shift `word0` and `word1` by `+ a` to invoke Nested Sturmian discrepancy bounds
    have hshift : ∀ c : Fin 3,
        ((Finset.Ico bi0 bi1).filter (fun b => u b = c)).card =
        ((Finset.Ico (a + bi0) (a + bi1)).filter (fun i => sturmWord t i = c)).card := by
      intro c
      have himg : ((Finset.Ico bi0 bi1).filter (fun b => u b = c)).image (a + ·) =
          (Finset.Ico (a + bi0) (a + bi1)).filter (fun i => sturmWord t i = c) := by
        ext x
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Ico, u]
        constructor
        · rintro ⟨b, ⟨⟨h1, h2⟩, huc⟩, rfl⟩
          exact ⟨⟨by omega, by omega⟩, huc⟩
        · rintro ⟨⟨h1, h2⟩, huc⟩
          exact ⟨x - a, ⟨⟨by omega, by omega⟩, by simpa [Nat.add_sub_cancel' (by omega : a ≤ x)] using huc⟩,
            by omega⟩
      rw [← himg, Finset.card_image_of_injective _ (fun _ _ h => by omega)]
    have hst0 := sturmWord_count_zero_Ico ht0 ht1 (Nat.add_le_add_left hbi_le a)
    have hst1 := sturmWord_count_one_Ico ht0 ht1 (Nat.add_le_add_left hbi_le a)
    have hlen_eq : (a + bi1) - (a + bi0) = bi1 - bi0 := by omega
    rw [← hshift 0, hlen_eq] at hst0
    rw [← hshift 1, hlen_eq] at hst1
    rw [abs_le] at hst0 hst1
    -- 7. Combine all bounds into the linear tangent inequality (pure `ring` + `positivity` + `linarith`)
    have hLw_le : 5 * ((bi1 - bi0 : ℕ) : ℝ) ≤ (n : ℝ) + 3 * (S : ℝ) + 3 := by
      have hnat : 5 * (bi1 - bi0) ≤ n + 3 * S + 3 := by omega
      exact_mod_cast hnat
    have hS_le : (S : ℝ) ≤ 5 + 2 * ((badStartFinset τ).card : ℝ) := by
      exact_mod_cast hSkips_le
    have hS_nn : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg _
    have hLw_nn : (0 : ℝ) ≤ ((bi1 - bi0 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hd0 := hocc_diff pi0
    have hd1 := hocc_diff pi1
    have hocc0_err : |((occFinset pi0 τ).card : ℝ) - ((bi1 - bi0 : ℕ) : ℝ) * t| ≤
        18 * (S : ℝ) + 2 := by
      rw [abs_le]
      constructor <;> linarith
    have hocc1_err : ((occFinset pi1 τ).card : ℝ) ≤
        ((bi1 - bi0 : ℕ) : ℝ) * (t * (1 - t) / 2) + 5 * (S : ℝ) + 2 := by
      linarith
    have hlin_err : -(5 / 2) * (1 - 2 * t₀) *
        (((occFinset pi0 τ).card : ℝ) - ((bi1 - bi0 : ℕ) : ℝ) * t) ≤
        (5 / 2) * |1 - 2 * t₀| * (18 * (S : ℝ) + 2) := by
      have h1 := le_abs_self (-(5 / 2) * (1 - 2 * t₀) *
        (((occFinset pi0 τ).card : ℝ) - ((bi1 - bi0 : ℕ) : ℝ) * t))
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 2)] at h1
      have h2 : (5 / 2) * |1 - 2 * t₀| *
          |((occFinset pi0 τ).card : ℝ) - ((bi1 - bi0 : ℕ) : ℝ) * t| ≤
          (5 / 2) * |1 - 2 * t₀| * (18 * (S : ℝ) + 2) :=
        mul_le_mul_of_nonneg_left hocc0_err (by positivity)
      linarith
    have hparab : 5 * (((bi1 - bi0 : ℕ) : ℝ) * (t * (1 - t) / 2)) -
        (5 / 2) * (1 - 2 * t₀) * (((bi1 - bi0 : ℕ) : ℝ) * t) ≤
        (1 / 2) * t₀ ^ 2 * (5 * ((bi1 - bi0 : ℕ) : ℝ)) := by
      have hid : 5 * (((bi1 - bi0 : ℕ) : ℝ) * (t * (1 - t) / 2)) -
          (5 / 2) * (1 - 2 * t₀) * (((bi1 - bi0 : ℕ) : ℝ) * t) =
          (1 / 2) * t₀ ^ 2 * (5 * ((bi1 - bi0 : ℕ) : ℝ)) -
          (5 / 2) * ((bi1 - bi0 : ℕ) : ℝ) * (t - t₀) ^ 2 := by ring
      have hsq : 0 ≤ (5 / 2 : ℝ) * ((bi1 - bi0 : ℕ) : ℝ) * (t - t₀) ^ 2 := by positivity
      linarith
    have hmain_t : (1 / 2) * t₀ ^ 2 * (5 * ((bi1 - bi0 : ℕ) : ℝ)) ≤
        (1 / 2) * t₀ ^ 2 * ((n : ℝ) + 3 * (S : ℝ) + 3) :=
      mul_le_mul_of_nonneg_left hLw_le (by positivity)
    have hstep1 : 5 * ((occFinset pi1 τ).card : ℝ) -
        (5 / 2) * (1 - 2 * t₀) * ((occFinset pi0 τ).card : ℝ) ≤
        (1 / 2) * t₀ ^ 2 * ((n : ℝ) + 3 * (S : ℝ) + 3) +
        5 * (5 * (S : ℝ) + 2) +
        (5 / 2) * |1 - 2 * t₀| * (18 * (S : ℝ) + 2) := by
      linarith [hocc1_err, hlin_err, hparab, hmain_t]
    have hcoeff_S : (18 * C₀ + (3 / 2) * t₀ ^ 2) * (S : ℝ) ≤
        (18 * C₀ + (3 / 2) * t₀ ^ 2) * (5 + 2 * ((badStartFinset τ).card : ℝ)) :=
      mul_le_mul_of_nonneg_left hS_le (by positivity)
    have habs_nn : 0 ≤ |1 - 2 * t₀| := abs_nonneg _
    have hstep2 : (1 / 2) * t₀ ^ 2 * ((n : ℝ) + 3 * (S : ℝ) + 3) +
        5 * (5 * (S : ℝ) + 2) +
        (5 / 2) * |1 - 2 * t₀| * (18 * (S : ℝ) + 2) ≤
        (1 / 2) * t₀ ^ 2 * (n : ℝ) + (18 * C₀ + (3 / 2) * t₀ ^ 2) * (S : ℝ) +
        (3 * C₀ + (3 / 2) * t₀ ^ 2) := by
      have hid2 : ((1 / 2) * t₀ ^ 2 * (n : ℝ) + (18 * C₀ + (3 / 2) * t₀ ^ 2) * (S : ℝ) +
          (3 * C₀ + (3 / 2) * t₀ ^ 2)) -
          ((1 / 2) * t₀ ^ 2 * ((n : ℝ) + 3 * (S : ℝ) + 3) +
            5 * (5 * (S : ℝ) + 2) +
            (5 / 2) * |1 - 2 * t₀| * (18 * (S : ℝ) + 2)) =
          65 * (S : ℝ) + 5 + (5 / 2) * |1 - 2 * t₀| := by dsimp only [C₀]; ring
      linarith [hid2, hS_nn, habs_nn]
    have hstep3 : (18 * C₀ + (3 / 2) * t₀ ^ 2) * (5 + 2 * ((badStartFinset τ).card : ℝ)) +
        (3 * C₀ + (3 / 2) * t₀ ^ 2) ≤ K₁ * (1 + ((badStartFinset τ).card : ℝ)) := by
      have hid3 : K₁ * (1 + ((badStartFinset τ).card : ℝ)) -
          ((18 * C₀ + (3 / 2) * t₀ ^ 2) * (5 + 2 * ((badStartFinset τ).card : ℝ)) +
            (3 * C₀ + (3 / 2) * t₀ ^ 2)) =
          (57 * C₀ + 6 * t₀ ^ 2) * ((badStartFinset τ).card : ℝ) := by dsimp only [K₁]; ring
      have hnn3 : 0 ≤ (57 * C₀ + 6 * t₀ ^ 2) * ((badStartFinset τ).card : ℝ) := by positivity
      linarith [hid3, hnn3]
    linarith

/-- The indecomposable generator family `I₀`: `⊕`-indecomposable subpatterns of `phiVal (sturmWord t)`
    for `t ∈ [1/4, 3/4]`. -/
def GenI0 (n : ℕ) : Set (Perm n) :=
  {τ : Perm n | IsIndec τ ∧
    ∃ t ∈ Set.Icc (1 / 4 : ℝ) (3 / 4), ∃ (a : ℕ) (e : Fin n ↪o ℕ),
      ∀ i j : Fin n, τ i < τ j ↔
        phiVal (fun k => sturmWord t (a + k)) (e i) <
          phiVal (fun k => sturmWord t (a + k)) (e j)}

/-- Step B: Quantitative linear tangent bound for EVERY permutation in `HasIndecDecomp GenI0`. -/
lemma class_tangent_bound {N : ℕ} {π : Perm N} (hπ : HasIndecDecomp GenI0 π) (t₀ : ℝ) :
    let C₀ : ℝ := 5 + (5 / 2) * |1 - 2 * t₀|
    let K₁ : ℝ := 93 * C₀ + 9 * t₀ ^ 2
    let K₂ : ℝ := 5 * (K₁ + 5 * C₀)
    5 * ((occFinset pi1 π).card : ℝ) - (5 / 2) * (1 - 2 * t₀) * ((occFinset pi0 π).card : ℝ) ≤
      (1 / 2) * t₀ ^ 2 * (N : ℝ) + K₂ * (1 + ((badStartFinset π).card : ℝ)) := by
  classical
  intro C₀ K₁ K₂
  have hC0_nn : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hK1_nn : 0 ≤ K₁ := by dsimp only [K₁]; nlinarith [sq_nonneg t₀]
  have hK2_nn : 0 ≤ K₂ := by dsimp only [K₂]; linarith
  obtain ⟨r, c, hc0, hcr, hsm, hcut, hmem⟩ := hπ
  have hc_le : ∀ j : Fin (r + 1), c j ≤ N := fun j => by
    have hle : c j ≤ c (Fin.last r) := hsm.monotone (Fin.le_last j)
    have hlast : Fin.last r = ⟨r, Nat.lt_succ_self r⟩ := rfl
    rw [hlast, hcr] at hle
    exact hle
  by_cases hr0 : r = 0
  · subst hr0
    have hN0 : N = 0 := hcr.symm.trans hc0
    subst hN0
    have hocc0 : occFinset pi0 π = ∅ := by
      ext s; simp only [mem_occFinset, windowMatches, Finset.notMem_empty, iff_false]
      rintro ⟨fits, _⟩; omega
    have hocc1 : occFinset pi1 π = ∅ := by
      ext s; simp only [mem_occFinset, windowMatches, Finset.notMem_empty, iff_false]
      rintro ⟨fits, _⟩; omega
    rw [hocc0, hocc1]
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero, sub_zero, zero_add]
    nlinarith [Nat.cast_nonneg (α := ℝ) (badStartFinset π).card]
  · -- `r ≥ 1`
    have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    let comp : (j : Fin r) → Perm (c j.succ - c j.castSucc) :=
      fun j => slicePerm π (c j.castSucc) (c j.succ) (hc_le j.succ)
    -- Sum of component lengths equals `N`
    have hsum_len : (∑ j : Fin r, (c j.succ - c j.castSucc)) = N := by
      have htel : ∀ (k : ℕ) (hk : k ≤ r),
          (∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < k),
            (c j.succ - c j.castSucc)) = c ⟨k, by omega⟩ := by
        intro k
        induction k with
        | zero =>
          intro _
          have hemp : Finset.univ.filter (fun j : Fin r => j.val < 0) = ∅ := by
            ext j; simp
          rw [hemp, Finset.sum_empty]
          exact hc0.symm
        | succ k ih =>
          intro hk
          have hins : Finset.univ.filter (fun j : Fin r => j.val < k + 1) =
              insert ⟨k, by omega⟩ (Finset.univ.filter (fun j : Fin r => j.val < k)) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
            omega
          have hnot : (⟨k, by omega⟩ : Fin r) ∉
              Finset.univ.filter (fun j : Fin r => j.val < k) := by simp
          rw [hins, Finset.sum_insert hnot, ih (by omega)]
          have hlt : c (⟨k, by omega⟩ : Fin r).castSucc < c (⟨k, by omega⟩ : Fin r).succ :=
            hsm (@Fin.castSucc_lt_succ _ ⟨k, by omega⟩)
          have hcast : (⟨k, by omega⟩ : Fin r).castSucc = ⟨k, by omega⟩ := Fin.ext rfl
          have hsucc : (⟨k, by omega⟩ : Fin r).succ = ⟨k + 1, by omega⟩ := Fin.ext rfl
          rw [hcast, hsucc] at hlt ⊢
          omega
      have hall : Finset.univ.filter (fun j : Fin r => j.val < r) = Finset.univ := by
        ext j; simp
      have h := htel r le_rfl
      rw [hall, hcr] at h
      exact h
    -- Internal windows of `comp j` map bijectively to windows of `π` inside `[c j, c (j+1))`
    let inComp : Fin r → Finset ℕ := fun j =>
      (Finset.range N).filter (fun s => c j.castSucc ≤ s ∧ s + 6 ≤ c j.succ)
    have hinComp_disj : Set.PairwiseDisjoint (Set.univ : Set (Fin r)) inComp := by
      intro j₁ _ j₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro s hs₁ hs₂
      rw [Finset.mem_filter] at hs₁ hs₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : c j₁.succ ≤ c j₂.castSucc :=
          hsm.monotone (show j₁.succ ≤ j₂.castSucc from hlt)
        omega
      · have hle : c j₂.succ ≤ c j₁.castSucc :=
          hsm.monotone (show j₂.succ ≤ j₁.castSucc from hgt)
        omega
    -- Crossing windows: windows `s` (`s + 6 ≤ N`) NOT inside any `inComp j` must cross some interior cut
    let crossSet : Finset ℕ :=
      (Finset.range N).filter (fun s => s + 6 ≤ N ∧ ∀ j : Fin r, s ∉ inComp j)
    have hcross_card : crossSet.card ≤ 5 * (r - 1) := by
      let intCuts : Finset (Fin (r + 1)) :=
        Finset.univ.filter (fun q : Fin (r + 1) => 0 < q.val ∧ q.val < r)
      have hintCuts_card : intCuts.card = r - 1 := by
        have himg : intCuts.image Fin.val = Finset.Ico 1 r := by
          ext x
          simp only [intCuts, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and, Finset.mem_Ico]
          constructor
          · rintro ⟨q, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨⟨x, by omega⟩, ⟨h1, h2⟩, rfl⟩
        rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]
      have hsub : crossSet ⊆
          (intCuts ×ˢ (Finset.univ : Finset (Fin 5))).image (fun x => c x.1 - (x.2.val + 1)) := by
        intro s hs
        rw [Finset.mem_filter, Finset.mem_range] at hs
        obtain ⟨_, hs6, hnot_in⟩ := hs
        -- Find the unique `j : Fin r` with `c j.castSucc ≤ s < c j.succ`
        let S := Finset.univ.filter (fun q : Fin (r + 1) => c q ≤ s)
        have h0S : (0 : Fin (r + 1)) ∈ S := by simp [S, hc0]
        let qmax := S.max' ⟨0, h0S⟩
        have hq_le : c qmax ≤ s := (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0S⟩)).2
        have hq_lt_r : qmax.val < r := by
          by_contra hge
          have hq_isLt : qmax.val < r + 1 := qmax.isLt
          have hEq : qmax = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext (by change qmax.val = r; omega)
          rw [hEq, hcr] at hq_le
          omega
        let j : Fin r := ⟨qmax.val, hq_lt_r⟩
        have hj_lo : c j.castSucc ≤ s := hq_le
        have hj_hi : s < c j.succ := by
          by_contra hge
          have hmem' : j.succ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_not_lt hge⟩
          have hle := Finset.le_max' S j.succ hmem'
          have : qmax.val + 1 ≤ qmax.val := hle
          omega
        have hcross_j : c j.succ < s + 6 := by
          by_contra hle
          apply hnot_in j
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hj_lo, Nat.le_of_not_lt hle⟩
        have hq_int : j.succ ∈ intCuts := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [Fin.succ]; omega, ?_⟩
          by_contra hge
          have hj_val : j.succ.val = qmax.val + 1 := rfl
          have hEq : j.succ = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext (by change j.succ.val = r; omega)
          rw [hEq, hcr] at hcross_j
          omega
        rw [Finset.mem_image]
        exact ⟨(j.succ, ⟨c j.succ - s - 1, by omega⟩),
          Finset.mem_product.mpr ⟨hq_int, Finset.mem_univ _⟩, by dsimp; omega⟩
      calc crossSet.card
          ≤ ((intCuts ×ˢ (Finset.univ : Finset (Fin 5))).image
              (fun x => c x.1 - (x.2.val + 1))).card := Finset.card_le_card hsub
        _ ≤ (intCuts ×ˢ (Finset.univ : Finset (Fin 5))).card := Finset.card_image_le
        _ = 5 * (r - 1) := by simp [Finset.card_product, hintCuts_card, mul_comm]
    -- Relate `occFinset pat π` to `∑ j, occFinset pat (comp j)` + crossing windows
    have hocc_split : ∀ pat : Perm 6,
        (∑ j : Fin r, (occFinset pat (comp j)).card) ≤ (occFinset pat π).card ∧
        (occFinset pat π).card ≤ (∑ j : Fin r, (occFinset pat (comp j)).card) + crossSet.card := by
      intro pat
      have himg_eq : ∀ j : Fin r,
          (occFinset pat (comp j)).image (c j.castSucc + ·) = occFinset pat π ∩ inComp j := by
        intro j
        ext s
        simp only [Finset.mem_image, Finset.mem_inter, mem_occFinset, windowMatches,
          inComp, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨s', ⟨fits', hrel'⟩, rfl⟩
          have hhi_j : c j.succ ≤ N := hc_le j.succ
          refine ⟨⟨by omega, fun a b => ?_⟩, by omega, by omega, by omega⟩
          rw [hrel' a b, slicePerm_lt_iff]
          have ha : (⟨c j.castSucc + (window s' fits' a).val, by omega⟩ : Fin N) =
              window (c j.castSucc + s') (by omega) a := Fin.ext (by dsimp [window]; omega)
          have hb : (⟨c j.castSucc + (window s' fits' b).val, by omega⟩ : Fin N) =
              window (c j.castSucc + s') (by omega) b := Fin.ext (by dsimp [window]; omega)
          rw [ha, hb]
        · rintro ⟨⟨fits, hrel⟩, _, hs_lo, hs_hi⟩
          have hhi_j : c j.succ ≤ N := hc_le j.succ
          have hfits' : s - c j.castSucc + 6 ≤ c j.succ - c j.castSucc := by omega
          refine ⟨s - c j.castSucc, ⟨hfits', fun a b => ?_⟩, by omega⟩
          rw [slicePerm_lt_iff, hrel a b]
          have ha : (⟨c j.castSucc + (window (s - c j.castSucc) hfits' a).val, by omega⟩ : Fin N) =
              window s fits a := Fin.ext (by dsimp [window]; omega)
          have hb : (⟨c j.castSucc + (window (s - c j.castSucc) hfits' b).val, by omega⟩ : Fin N) =
              window s fits b := Fin.ext (by dsimp [window]; omega)
          rw [ha, hb]
      let inner := Finset.univ.biUnion (fun j : Fin r => occFinset pat π ∩ inComp j)
      have hinner_card : inner.card = ∑ j : Fin r, (occFinset pat (comp j)).card := by
        rw [Finset.card_biUnion (fun j₁ _ j₂ _ hne =>
          (hinComp_disj (Set.mem_univ j₁) (Set.mem_univ j₂) hne).mono
            Finset.inter_subset_right Finset.inter_subset_right)]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← himg_eq j, Finset.card_image_of_injective _ (fun _ _ h => by omega)]
      have hinner_sub : inner ⊆ occFinset pat π := by
        intro s hs
        rw [Finset.mem_biUnion] at hs
        obtain ⟨j, _, hj⟩ := hs
        exact (Finset.mem_inter.mp hj).1
      have hdiff_sub : occFinset pat π \ inner ⊆ crossSet := by
        intro s hs
        rw [Finset.mem_sdiff, mem_occFinset] at hs
        obtain ⟨⟨fits, hrel⟩, hnot_in⟩ := hs
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fits, fun j hj => ?_⟩
        apply hnot_in
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
          Finset.mem_inter.mpr ⟨mem_occFinset.mpr ⟨fits, hrel⟩, hj⟩⟩
      have hle1 : inner.card ≤ (occFinset pat π).card := Finset.card_le_card hinner_sub
      have hle2 : (occFinset pat π).card ≤ inner.card + crossSet.card := by
        have hsd := Finset.card_sdiff_add_card_eq_card hinner_sub
        have hd := Finset.card_le_card hdiff_sub
        omega
      rw [hinner_card] at hle1 hle2
      exact ⟨hle1, hle2⟩
    -- Key boundary-detector bound: `r + ∑ j, D(comp j) ≤ 5 + D(π)`!
    have hbad_bound : r + (∑ j : Fin r, (badStartFinset (comp j)).card) ≤
        5 + (badStartFinset π).card := by
      -- Internal bad windows (inside `inComp j`)
      have hbad_img : ∀ j : Fin r,
          (badStartFinset (comp j)).image (c j.castSucc + ·) ⊆ badStartFinset π ∩ inComp j := by
        intro j s hs
        rw [Finset.mem_image] at hs
        obtain ⟨s', hs', rfl⟩ := hs
        rw [mem_badStartFinset] at hs'
        obtain ⟨fits', hbad'⟩ := hs'
        have hhi_j : c j.succ ≤ N := hc_le j.succ
        refine Finset.mem_inter.mpr ⟨mem_badStartFinset.mpr ⟨by omega, ?_⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩⟩
        intro hgood
        apply hbad'
        have hrel_win : ∀ a b : Fin 6,
            comp j (window s' fits' a) < comp j (window s' fits' b) ↔
            π (window (c j.castSucc + s') (by omega) a) < π (window (c j.castSucc + s') (by omega) b) := by
          intro a b
          rw [slicePerm_lt_iff]
          have ha : (⟨c j.castSucc + (window s' fits' a).val, by omega⟩ : Fin N) =
              window (c j.castSucc + s') (by omega) a := Fin.ext (by dsimp [window]; omega)
          have hb : (⟨c j.castSucc + (window s' fits' b).val, by omega⟩ : Fin N) =
              window (c j.castSucc + s') (by omega) b := Fin.ext (by dsimp [window]; omega)
          rw [ha, hb]
        unfold isGoodWindow at hgood ⊢
        simpa only [hrel_win] using hgood
      let badInner : Finset ℕ := Finset.univ.biUnion (fun j : Fin r =>
        (badStartFinset (comp j)).image (c j.castSucc + ·))
      have hbadInner_card : badInner.card = ∑ j : Fin r, (badStartFinset (comp j)).card := by
        rw [Finset.card_biUnion (fun j₁ _ j₂ _ hne =>
          (hinComp_disj (Set.mem_univ j₁) (Set.mem_univ j₂) hne).mono
            ((hbad_img j₁).trans Finset.inter_subset_right)
            ((hbad_img j₂).trans Finset.inter_subset_right))]
        refine Finset.sum_congr rfl fun j _ =>
          Finset.card_image_of_injective _ (fun _ _ h => by omega)
      -- Cut-detector bad windows `c q - 3` for interior cuts `q` with `3 ≤ c q ∧ c q + 3 ≤ N`
      let goodCuts : Finset (Fin (r + 1)) :=
        Finset.univ.filter (fun q : Fin (r + 1) => 3 ≤ c q ∧ c q + 3 ≤ N)
      let badCuts : Finset ℕ := goodCuts.image (fun q => c q - 3)
      have hbadCuts_sub : badCuts ⊆ badStartFinset π := by
        intro s hs
        rw [Finset.mem_image] at hs
        obtain ⟨q, hq, rfl⟩ := hs
        rw [Finset.mem_filter] at hq
        obtain ⟨_, hq3, hqN⟩ := hq
        refine mem_badStartFinset.mpr ⟨by omega, fun hgood => ?_⟩
        apply hgood.1
        intro a b ha hb
        exact hcut q (window (c q - 3) (by omega) a) (window (c q - 3) (by omega) b)
          (by dsimp [window]; omega) (by dsimp [window]; omega)
      have hbadInner_sub : badInner ⊆ badStartFinset π := by
        intro s hs
        rw [Finset.mem_biUnion] at hs
        obtain ⟨j, _, hj⟩ := hs
        exact (Finset.mem_inter.mp (hbad_img j hj)).1
      -- `badInner` and `badCuts` are DISJOINT: every `s ∈ badInner` lies inside some `[c j, c (j+1))`,
      -- whereas `s = c q - 3 ∈ badCuts` has `s < c q < s + 6`!
      have hdisj_ib : Disjoint badInner badCuts := by
        rw [Finset.disjoint_left]
        intro s hs1 hs2
        rw [Finset.mem_biUnion] at hs1
        obtain ⟨j, _, hj⟩ := hs1
        have hs_in := (Finset.mem_inter.mp (hbad_img j hj)).2
        rw [Finset.mem_filter] at hs_in
        obtain ⟨_, hs_lo, hs_hi⟩ := hs_in
        rw [Finset.mem_image] at hs2
        obtain ⟨q, hq, rfl⟩ := hs2
        rw [Finset.mem_filter] at hq
        obtain ⟨_, hq3, _⟩ := hq
        rcases le_or_gt q j.castSucc with hle | hgt
        · have := hsm.monotone hle; omega
        · have hle2 : j.succ ≤ q := hgt
          have := hsm.monotone hle2; omega
      have hbadCuts_card : badCuts.card = goodCuts.card := by
        refine Finset.card_image_of_injOn fun q₁ hq₁ q₂ hq₂ hEq => ?_
        have h1 := (Finset.mem_filter.mp hq₁).2.1
        have h2 := (Finset.mem_filter.mp hq₂).2.1
        exact hsm.injective (by omega)
      -- Count how many `q : Fin (r + 1)` are NOT in `goodCuts`:
      -- `c q ∈ {0, 1, 2}` (at most 3) or `c q ∈ {N - 2, N - 1, N}` (at most 3), total `≤ 6`!
      have hnotGood_le : (Finset.univ \ goodCuts).card ≤ 6 := by
        let small : Finset ℕ := {0, 1, 2, N - 2, N - 1, N}
        have hsmall_card : small.card ≤ 6 := by
          have h1 := Finset.card_insert_le 0 ({1, 2, N - 2, N - 1, N} : Finset ℕ)
          have h2 := Finset.card_insert_le 1 ({2, N - 2, N - 1, N} : Finset ℕ)
          have h3 := Finset.card_insert_le 2 ({N - 2, N - 1, N} : Finset ℕ)
          have h4 := Finset.card_insert_le (N - 2) ({N - 1, N} : Finset ℕ)
          have h5 := Finset.card_insert_le (N - 1) ({N} : Finset ℕ)
          simp only [Finset.card_singleton] at h5
          change (insert 0 ({1, 2, N - 2, N - 1, N} : Finset ℕ)).card ≤ 6
          omega
        have himg_sub : (Finset.univ \ goodCuts).image c ⊆ small := by
          intro x hx
          rw [Finset.mem_image] at hx
          obtain ⟨q, hq, rfl⟩ := hx
          rw [Finset.mem_sdiff, Finset.mem_filter] at hq
          have hqn := hc_le q
          simp only [small, Finset.mem_insert, Finset.mem_singleton]
          by_contra hall
          push Not at hall
          apply hq.2
          exact ⟨Finset.mem_univ q, by omega, by omega⟩
        rw [← Finset.card_image_of_injective _ hsm.injective]
        exact le_trans (Finset.card_le_card himg_sub) hsmall_card
      have hgood_ge : r + 1 ≤ goodCuts.card + 6 := by
        have hsd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ goodCuts)
        simp only [Finset.card_univ, Fintype.card_fin] at hsd
        omega
      have hunion_sub : badInner ∪ badCuts ⊆ badStartFinset π :=
        Finset.union_subset hbadInner_sub hbadCuts_sub
      have hunion_card := Finset.card_le_card hunion_sub
      rw [Finset.card_union_of_disjoint hdisj_ib, hbadInner_card, hbadCuts_card] at hunion_card
      omega
    -- Sum `indec_tangent_bound` over all `j : Fin r`
    have hcomp_bound : ∀ j : Fin r,
        5 * ((occFinset pi1 (comp j)).card : ℝ) -
          (5 / 2) * (1 - 2 * t₀) * ((occFinset pi0 (comp j)).card : ℝ) ≤
        (1 / 2) * t₀ ^ 2 * ((c j.succ - c j.castSucc : ℕ) : ℝ) +
          K₁ * (1 + ((badStartFinset (comp j)).card : ℝ)) := by
      intro j
      obtain ⟨_, hj_mem⟩ := hmem j
      obtain ⟨hj_ind, t, ht, a, e, he⟩ := hj_mem
      exact indec_tangent_bound hj_ind ht a e he t₀
    have hsum_comp := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hcomp_bound j)
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum_comp
    have hsum_len_real : (∑ j : Fin r, ((c j.succ - c j.castSucc : ℕ) : ℝ)) = (N : ℝ) := by
      exact_mod_cast hsum_len
    rw [hsum_len_real] at hsum_comp
    -- Apply `hocc_split` for `pi0` and `pi1`
    obtain ⟨h0_lo, h0_hi⟩ := hocc_split pi0
    obtain ⟨_, h1_hi⟩ := hocc_split pi1
    have h1_real : ((occFinset pi1 π).card : ℝ) ≤
        (∑ j : Fin r, ((occFinset pi1 (comp j)).card : ℝ)) + (crossSet.card : ℝ) := by
      exact_mod_cast h1_hi
    have h0_lo_real : (∑ j : Fin r, ((occFinset pi0 (comp j)).card : ℝ)) ≤
        ((occFinset pi0 π).card : ℝ) := by exact_mod_cast h0_lo
    have h0_hi_real : ((occFinset pi0 π).card : ℝ) ≤
        (∑ j : Fin r, ((occFinset pi0 (comp j)).card : ℝ)) + (crossSet.card : ℝ) := by
      exact_mod_cast h0_hi
    have h0_err : -(5 / 2) * (1 - 2 * t₀) *
        (((occFinset pi0 π).card : ℝ) - ∑ j : Fin r, ((occFinset pi0 (comp j)).card : ℝ)) ≤
        (5 / 2) * |1 - 2 * t₀| * (crossSet.card : ℝ) := by
      have hd_nn : 0 ≤ ((occFinset pi0 π).card : ℝ) -
          ∑ j : Fin r, ((occFinset pi0 (comp j)).card : ℝ) := by linarith
      have hd_le : ((occFinset pi0 π).card : ℝ) -
          ∑ j : Fin r, ((occFinset pi0 (comp j)).card : ℝ) ≤ (crossSet.card : ℝ) := by linarith
      have habs : -(1 - 2 * t₀) ≤ |1 - 2 * t₀| := neg_le_abs _
      nlinarith [abs_nonneg (1 - 2 * t₀)]
    have hcross_real : (crossSet.card : ℝ) ≤ 5 * (r : ℝ) := by
      have hle : crossSet.card ≤ 5 * r := le_trans hcross_card (by omega)
      exact_mod_cast hle
    have hbad_real : (r : ℝ) + (∑ j : Fin r, ((badStartFinset (comp j)).card : ℝ)) ≤
        5 + ((badStartFinset π).card : ℝ) := by exact_mod_cast hbad_bound
    have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
    have hD_sum_nn : (0 : ℝ) ≤ ∑ j : Fin r, ((badStartFinset (comp j)).card : ℝ) :=
      Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
    dsimp only [C₀, K₁, K₂] at *
    nlinarith [abs_nonneg (1 - 2 * t₀), sq_nonneg t₀]

/-! ### Section 5: Class definition, parabola points on the face, and disproof of Conjecture 1.13 -/

lemma genI0_subpattern_closed {k m : ℕ} (α : Perm k) (β : Perm m)
    (hind : IsIndec α) (hβ : β ∈ GenI0 m)
    (hsub : ∃ e : Fin k ↪o Fin m, sameRelativeOrder α β e) : α ∈ GenI0 k := by
  obtain ⟨e, he⟩ := hsub
  obtain ⟨_, t, ht, a, eβ, heβ⟩ := hβ
  refine ⟨hind, t, ht, a, e.trans eβ, fun i j => ?_⟩
  rw [he i j, heβ (e i) (e j)]
  rfl

def ClassC (n : ℕ) : Set (Perm n) :=
  {π : Perm n | HasIndecDecomp GenI0 π}

def ForbB (n : ℕ) : Set (Perm n) :=
  (ClassC n)ᶜ

lemma avoids_ForbB_iff {n : ℕ} (π : Perm n) : avoids ForbB π ↔ π ∈ ClassC n := by
  constructor
  · intro hav
    by_contra hnot
    exact hav n π hnot ⟨OrderEmbedding.ofStrictMono id strictMono_id, fun _ _ => Iff.rfl⟩
  · intro hC k σ hσ hsub
    exact hσ (hasIndecDecomp_of_subpattern genI0_subpattern_closed hC hsub)

lemma closedUnder_ForbB_false : closedUnder ForbB false := by
  intro m n left right hL hR
  rw [avoids_ForbB_iff] at hL hR ⊢
  exact hasIndecDecomp_blockSum hL hR

/-- Every point `v` in the supporting face `F ∩ H` satisfies `5 * v pi1 ≤ (1/2) * (5 * v pi0) * (1 - 5 * v pi0)`. -/
lemma feasible_upper_bound {v : Perm 6 → ℝ} (hv : v ∈ feasibleRegion ForbB 6)
    (hface : ∀ τ ∈ badPatFinset, v τ = 0) :
    5 * v pi1 ≤ (1 / 2) * (5 * v pi0) * (1 - 5 * v pi0) := by
  have htan : ∀ t₀ : ℝ, 5 * v pi1 - (5 / 2) * (1 - 2 * t₀) * v pi0 ≤ (1 / 2) * t₀ ^ 2 := by
    intro t₀
    obtain ⟨_, sizes, hosts, havoids, hsizes, hlim⟩ := hv
    let C₀ : ℝ := 5 + (5 / 2) * |1 - 2 * t₀|
    let K₁ : ℝ := 93 * C₀ + 9 * t₀ ^ 2
    let K₂ : ℝ := 5 * (K₁ + 5 * C₀)
    have hK2_nn : 0 ≤ K₂ := by dsimp only [K₂, K₁, C₀]; positivity
    have h_ev_pos : ∀ᶠ m in atTop, 1 ≤ sizes m := hsizes (Filter.Ici_mem_atTop 1)
    have h_ev_le : ∀ᶠ m in atTop,
        5 * frequency pi1 (hosts m) - (5 / 2) * (1 - 2 * t₀) * frequency pi0 (hosts m) ≤
        (1 / 2) * t₀ ^ 2 + K₂ * (((sizes m : ℝ))⁻¹ + ∑ τ ∈ badPatFinset, frequency τ (hosts m)) := by
      filter_upwards [h_ev_pos] with m hm
      have hpos : (0 : ℝ) < (sizes m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hC : hosts m ∈ ClassC (sizes m) := (avoids_ForbB_iff (hosts m)).mp (havoids m)
      have hbd := class_tangent_bound hC t₀
      have hdiv := div_le_div_of_nonneg_right hbd hpos.le
      have h1div : (1 : ℝ) / (sizes m : ℝ) = ((sizes m : ℝ))⁻¹ := one_div _
      rw [sub_div, mul_div_assoc, mul_div_assoc, ← frequency_eq_occFinset_card,
        ← frequency_eq_occFinset_card, add_div, mul_div_cancel_right₀ _ hpos.ne',
        mul_div_assoc, add_div, h1div, ← sum_badPat_frequency_eq] at hdiv
      exact hdiv
    have hLHS_lim : Tendsto (fun m => 5 * frequency pi1 (hosts m) -
        (5 / 2) * (1 - 2 * t₀) * frequency pi0 (hosts m)) atTop
        (𝓝 (5 * v pi1 - (5 / 2) * (1 - 2 * t₀) * v pi0)) :=
      ((hlim pi1).const_mul 5).sub ((hlim pi0).const_mul ((5 / 2) * (1 - 2 * t₀)))
    have hinv_lim : Tendsto (fun m => ((sizes m : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hsizes)
    have hbad_lim : Tendsto (fun m => ∑ τ ∈ badPatFinset, frequency τ (hosts m)) atTop (𝓝 0) := by
      have hsum := tendsto_finsetSum badPatFinset (fun τ _ => hlim τ)
      simpa [Finset.sum_eq_zero hface] using hsum
    have hRHS_lim : Tendsto (fun m => (1 / 2) * t₀ ^ 2 +
        K₂ * (((sizes m : ℝ))⁻¹ + ∑ τ ∈ badPatFinset, frequency τ (hosts m))) atTop
        (𝓝 ((1 / 2) * t₀ ^ 2)) := by
      have h1 := (tendsto_const_nhds (x := (1 / 2) * t₀ ^ 2)).add
        ((hinv_lim.add hbad_lim).const_mul K₂)
      simpa using h1
    exact le_of_tendsto_of_tendsto hLHS_lim hRHS_lim h_ev_le
  have hspec := htan (5 * v pi0)
  linarith

/-- For every `t ∈ [1/4, 3/4]`, there exists a limiting feasible vector `v` on the supporting face
    with `5 * v pi0 = t` and `5 * v pi1 = t * (1 - t) / 2`. -/
lemma exists_parabola_point {t : ℝ} (ht : t ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) :
    ∃ v ∈ feasibleRegion ForbB 6,
      (∀ τ ∈ badPatFinset, v τ = 0) ∧
      5 * v pi0 = t ∧
      5 * v pi1 = t * (1 - t) / 2 := by
  have ht0 : (0 : ℝ) ≤ t := by linarith [ht.1]
  have ht1 : t ≤ (1 : ℝ) := by linarith [ht.2]
  let hosts : (m : ℕ) → Perm (5 * (m + 1)) := fun m =>
    std (fun i : Fin (5 * (m + 1)) => phiVal (sturmWord t) i.val)
      (fun a b hab => Fin.ext (phiVal_injective (sturmWord t) hab))
  have hhosts_lt : ∀ (m : ℕ) (a b : Fin (5 * (m + 1))),
      hosts m a < hosts m b ↔ phiVal (sturmWord t) a.val < phiVal (sturmWord t) b.val :=
    fun m a b => std_lt_iff _ a b
  have hhosts_avoids : ∀ m : ℕ, avoids ForbB (hosts m) := by
    intro m
    rw [avoids_ForbB_iff]
    refine hasIndecDecomp_of_mem (by omega) ?_
    refine ⟨phiVal_prefix_indec (sturmWord t) (by omega), t, ht, 0,
      OrderEmbedding.ofStrictMono (fun i : Fin (5 * (m + 1)) => i.val)
        (fun a b hab => hab), fun i j => ?_⟩
    rw [hhosts_lt m]
    simp only [Nat.zero_add]
    rfl
  -- Every bad pattern has frequency 0 on `hosts m`
  have hhosts_bad_zero : ∀ m : ℕ, ∀ τ ∈ badPatFinset, frequency τ (hosts m) = 0 := by
    intro m τ hτ
    rw [frequency_eq_occFinset_card]
    have hemp : occFinset τ (hosts m) = ∅ := by
      ext s
      simp only [mem_occFinset, windowMatches, Finset.notMem_empty, iff_false]
      rintro ⟨fits, hrel⟩
      have hgood : isGoodPat τ := phiVal_window_good (sturmWord t) s τ (fun i j => by
        rw [hrel i j, hhosts_lt m]
        rfl)
      exact (Finset.mem_filter.mp hτ).2 hgood
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
  -- Exact count of `pi0` and `pi1` in `hosts m`
  have hcount0 : ∀ m : ℕ, (occFinset pi0 (hosts m)).card = ⌊(m : ℝ) * t⌋₊ := by
    intro m
    rw [← sturmWord_count_zero_range ht0 ht1 m]
    have himg : ((Finset.range m).filter (fun b => sturmWord t b = 0)).image (5 * ·) =
        occFinset pi0 (hosts m) := by
      ext s
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, mem_occFinset, windowMatches]
      constructor
      · rintro ⟨b, ⟨hbm, hb0⟩, rfl⟩
        refine ⟨by omega, fun i j => ?_⟩
        rw [hhosts_lt m]
        exact (phiVal_window_pi0_iff (sturmWord t) (5 * b)).mpr
          ⟨by omega, by simpa [Nat.mul_div_right _ (by omega : 0 < 5)] using hb0⟩ i j
      · rintro ⟨fits, hrel⟩
        have hrel' : ∀ i j : Fin 6,
            pi0 i < pi0 j ↔ phiVal (sturmWord t) (s + i.val) < phiVal (sturmWord t) (s + j.val) := by
          intro i j
          rw [hrel i j, hhosts_lt m]
          rfl
        obtain ⟨hmod, hu0⟩ := (phiVal_window_pi0_iff (sturmWord t) s).mp hrel'
        exact ⟨s / 5, ⟨by omega, hu0⟩, by omega⟩
    rw [← himg, Finset.card_image_of_injective _ (fun _ _ h => by omega)]
  have hcount1 : ∀ m : ℕ, (occFinset pi1 (hosts m)).card =
      ⌊(nonZeroCount t m : ℝ) * (t / 2)⌋₊ := by
    intro m
    rw [← sturmWord_count_one_range ht0 ht1 m]
    have himg : ((Finset.range m).filter (fun b => sturmWord t b = 1)).image (5 * ·) =
        occFinset pi1 (hosts m) := by
      ext s
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, mem_occFinset, windowMatches]
      constructor
      · rintro ⟨b, ⟨hbm, hb1⟩, rfl⟩
        refine ⟨by omega, fun i j => ?_⟩
        rw [hhosts_lt m]
        exact (phiVal_window_pi1_iff (sturmWord t) (5 * b)).mpr
          ⟨by omega, by simpa [Nat.mul_div_right _ (by omega : 0 < 5)] using hb1⟩ i j
      · rintro ⟨fits, hrel⟩
        have hrel' : ∀ i j : Fin 6,
            pi1 i < pi1 j ↔ phiVal (sturmWord t) (s + i.val) < phiVal (sturmWord t) (s + j.val) := by
          intro i j
          rw [hrel i j, hhosts_lt m]
          rfl
        obtain ⟨hmod, hu1⟩ := (phiVal_window_pi1_iff (sturmWord t) s).mp hrel'
        exact ⟨s / 5, ⟨by omega, hu1⟩, by omega⟩
    rw [← himg, Finset.card_image_of_injective _ (fun _ _ h => by omega)]
  -- Limits of `frequency pi0 (hosts m)` and `frequency pi1 (hosts m)`
  have hinv_m : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hlim0 : Tendsto (fun m : ℕ => frequency pi0 (hosts m)) atTop (𝓝 (t / 5)) := by
    have hlo : Tendsto (fun m : ℕ => t / 5 - (t + 1) / 5 * ((m + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 (t / 5)) := by
      simpa using tendsto_const_nhds.sub (hinv_m.const_mul ((t + 1) / 5))
    have hhi : Tendsto (fun m : ℕ => t / 5 + (0 : ℝ) * ((m + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 (t / 5)) := by
      simp only [zero_mul, add_zero]
      exact tendsto_const_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi (fun m => ?_) (fun m => ?_)
    · rw [frequency_eq_occFinset_card, hcount0 m]
      have hpos : (0 : ℝ) < ((5 * (m + 1) : ℕ) : ℝ) := by positivity
      have hfl : (m : ℝ) * t - 1 < (⌊(m : ℝ) * t⌋₊ : ℝ) := by
        linarith [Nat.lt_floor_add_one ((m : ℝ) * t)]
      have heq : t / 5 - (t + 1) / 5 * ((m + 1 : ℕ) : ℝ)⁻¹ =
          ((m : ℝ) * t - 1) / ((5 * (m + 1) : ℕ) : ℝ) := by
        push_cast
        have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
        field_simp
        ring
      rw [heq]
      exact div_le_div_of_nonneg_right hfl.le hpos.le
    · rw [frequency_eq_occFinset_card, hcount0 m]
      have hpos : (0 : ℝ) < ((5 * (m + 1) : ℕ) : ℝ) := by positivity
      have hfl : (⌊(m : ℝ) * t⌋₊ : ℝ) ≤ (m : ℝ) * t := Nat.floor_le (by positivity)
      simp only [zero_mul, add_zero]
      rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 5)]
      push_cast
      nlinarith
  have hlim1 : Tendsto (fun m : ℕ => frequency pi1 (hosts m)) atTop (𝓝 (t * (1 - t) / 10)) := by
    have hlo : Tendsto (fun m : ℕ => t * (1 - t) / 10 - (t * (1 - t) / 2 + 2) / 5 *
        ((m + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 (t * (1 - t) / 10)) := by
      simpa using tendsto_const_nhds.sub (hinv_m.const_mul ((t * (1 - t) / 2 + 2) / 5))
    have hhi : Tendsto (fun m : ℕ => t * (1 - t) / 10 + (2 / 5) *
        ((m + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 (t * (1 - t) / 10)) := by
      simpa using tendsto_const_nhds.add (hinv_m.const_mul (2 / 5))
    have herr : ∀ m : ℕ, |(⌊(nonZeroCount t m : ℝ) * (t / 2)⌋₊ : ℝ) -
        (m : ℝ) * (t * (1 - t) / 2)| ≤ 2 := by
      intro m
      have h := sturmWord_count_one_Ico ht0 ht1 (Nat.zero_le m)
      have hico : Finset.Ico 0 m = Finset.range m := Nat.Ico_zero_eq_range m
      rw [hico, sturmWord_count_one_range ht0 ht1 m, Nat.sub_zero] at h
      exact h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi (fun m => ?_) (fun m => ?_)
    · rw [frequency_eq_occFinset_card, hcount1 m]
      have hpos : (0 : ℝ) < ((5 * (m + 1) : ℕ) : ℝ) := by positivity
      have hfl := (abs_le.mp (herr m)).1
      have heq : t * (1 - t) / 10 - (t * (1 - t) / 2 + 2) / 5 * ((m + 1 : ℕ) : ℝ)⁻¹ =
          ((m : ℝ) * (t * (1 - t) / 2) - 2) / ((5 * (m + 1) : ℕ) : ℝ) := by
        push_cast
        have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
        field_simp
        ring
      rw [heq]
      exact div_le_div_of_nonneg_right (by linarith) hpos.le
    · rw [frequency_eq_occFinset_card, hcount1 m]
      have hpos : (0 : ℝ) < ((5 * (m + 1) : ℕ) : ℝ) := by positivity
      have hfl := (abs_le.mp (herr m)).2
      have hle_num : (⌊(nonZeroCount t m : ℝ) * (t / 2)⌋₊ : ℝ) ≤
          ((m + 1 : ℕ) : ℝ) * (t * (1 - t) / 2) + 2 := by
        push_cast
        nlinarith
      have heq : t * (1 - t) / 10 + (2 / 5) * ((m + 1 : ℕ) : ℝ)⁻¹ =
          (((m + 1 : ℕ) : ℝ) * (t * (1 - t) / 2) + 2) / ((5 * (m + 1) : ℕ) : ℝ) := by
        push_cast
        have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
        field_simp
        ring
      rw [heq]
      exact div_le_div_of_nonneg_right hle_num hpos.le
  -- Extract a convergent subsequence on the compact cube `[0, 1]^{Perm 6}`
  let cube : Set (Perm 6 → ℝ) := Set.pi Set.univ (fun _ : Perm 6 => Set.Icc (0 : ℝ) 1)
  have hcomp : IsCompact cube := isCompact_univ_pi (fun _ => isCompact_Icc)
  let seq : ℕ → (Perm 6 → ℝ) := fun m π => frequency π (hosts m)
  have hseq_mem : ∀ m, seq m ∈ cube := fun m π _ => frequency_mem_Icc π (hosts m)
  obtain ⟨v, hv_cube, φ, hφ_mono, hφ_lim⟩ := hcomp.tendsto_subseq hseq_mem
  have hφ_atTop : Tendsto φ atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun N => ⟨N, fun k hk => le_trans hk (hφ_mono.id_le k)⟩
  have hv_coord : ∀ π : Perm 6, Tendsto (fun k => frequency π (hosts (φ k))) atTop (𝓝 (v π)) :=
    tendsto_pi_nhds.mp hφ_lim
  have hv_feas : v ∈ feasibleRegion ForbB 6 := by
    refine ⟨fun π => hv_cube π (Set.mem_univ π),
      fun k => 5 * (φ k + 1), fun k => hosts (φ k),
      fun k => hhosts_avoids (φ k), ?_, hv_coord⟩
    exact Filter.tendsto_atTop_atTop.mpr fun N => ⟨N, fun k hk => by
      have hle := hφ_mono.id_le k
      dsimp only [id] at hle
      omega⟩
  refine ⟨v, hv_feas, ?_, ?_, ?_⟩
  · intro τ hτ
    have h0 : Tendsto (fun k => frequency τ (hosts (φ k))) atTop (𝓝 0) := by
      simp_rw [hhosts_bad_zero _ τ hτ]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique (hv_coord τ) h0
  · have hv0 : v pi0 = t / 5 := tendsto_nhds_unique (hv_coord pi0) (hlim0.comp hφ_atTop)
    linarith
  · have hv1 : v pi1 = t * (1 - t) / 10 := tendsto_nhds_unique (hv_coord pi1) (hlim1.comp hφ_atTop)
    linarith

/-- No finite set `P : Finset (Perm 6 → ℝ)` has `feasibleRegion ForbB 6 = convexHull ℝ P`. -/
lemma not_convexHull_finset (P : Finset (Perm 6 → ℝ)) :
    feasibleRegion ForbB 6 ≠ convexHull ℝ (P : Set (Perm 6 → ℝ)) := by
  intro hEq
  have hinf : (Set.Icc (1 / 4 : ℝ) (3 / 4)).Infinite := Set.Icc_infinite (by norm_num)
  obtain ⟨t₀, ht₀_mem, ht₀_not⟩ := hinf.exists_notMem_finset (P.image (fun p => 5 * p pi0))
  obtain ⟨v₀, hv₀_feas, hv₀_face, hv₀_x, hv₀_y⟩ := exists_parabola_point ht₀_mem
  have hv₀_hull : v₀ ∈ convexHull ℝ (P : Set (Perm 6 → ℝ)) := hEq ▸ hv₀_feas
  rw [Finset.convexHull_eq] at hv₀_hull
  obtain ⟨w, hw_nn, hw_sum, hw_cm⟩ := hv₀_hull
  have hcm_eq : ∑ p ∈ P, w p • p = v₀ := by
    simpa [id] using (P.centerMass_eq_of_sum_1 id hw_sum).symm.trans hw_cm
  have heval : ∀ τ : Perm 6, ∑ p ∈ P, w p * p τ = v₀ τ := by
    intro τ
    have h := congrFun hcm_eq τ
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
  -- Every `p ∈ P` lies in `feasibleRegion ForbB 6`
  have hP_feas : ∀ p ∈ P, p ∈ feasibleRegion ForbB 6 := by
    intro p hp
    rw [hEq]
    exact subset_convexHull ℝ (P : Set (Perm 6 → ℝ)) (Finset.mem_coe.mpr hp)
  -- Every `p ∈ P` with `0 < w p` must lie on the supporting face (`∀ τ ∈ badPatFinset, p τ = 0`)
  have hbad_sum_zero : ∑ p ∈ P, w p * (∑ τ ∈ badPatFinset, p τ) = 0 := by
    calc ∑ p ∈ P, w p * (∑ τ ∈ badPatFinset, p τ)
        = ∑ p ∈ P, ∑ τ ∈ badPatFinset, w p * p τ := by
          refine Finset.sum_congr rfl fun p _ => Finset.mul_sum _ _ _
      _ = ∑ τ ∈ badPatFinset, ∑ p ∈ P, w p * p τ := Finset.sum_comm
      _ = ∑ τ ∈ badPatFinset, v₀ τ := Finset.sum_congr rfl fun τ _ => heval τ
      _ = 0 := Finset.sum_eq_zero hv₀_face
  have hbad_term_nn : ∀ p ∈ P, 0 ≤ w p * (∑ τ ∈ badPatFinset, p τ) := by
    intro p hp
    exact mul_nonneg (hw_nn p hp)
      (Finset.sum_nonneg fun τ _ => ((hP_feas p hp).1 τ).1)
  have hbad_each : ∀ p ∈ P, w p * (∑ τ ∈ badPatFinset, p τ) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hbad_term_nn).mp hbad_sum_zero
  -- Define the strictly positive tangent gap `gap p := (1/2) * t₀^2 - (5 * p pi1 - (5/2) * (1 - 2 * t₀) * p pi0)`
  let gap : (Perm 6 → ℝ) → ℝ := fun p =>
    (1 / 2) * t₀ ^ 2 - (5 * p pi1 - (5 / 2) * (1 - 2 * t₀) * p pi0)
  have hgap_sum : ∑ p ∈ P, w p * gap p = 0 := by
    have hterm : ∀ p ∈ P, w p * gap p =
        w p * ((1 / 2) * t₀ ^ 2) - 5 * (w p * p pi1) +
        (5 / 2) * (1 - 2 * t₀) * (w p * p pi0) := fun p _ => by
      dsimp only [gap]; ring
    have hlin : ∑ p ∈ P, w p * gap p =
        (∑ p ∈ P, w p) * ((1 / 2) * t₀ ^ 2) -
        5 * (∑ p ∈ P, w p * p pi1) +
        (5 / 2) * (1 - 2 * t₀) * (∑ p ∈ P, w p * p pi0) := by
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hlin, hw_sum, heval pi1, heval pi0, hv₀_y]
    have hx : (5 / 2) * (1 - 2 * t₀) * v₀ pi0 = (1 / 2) * (1 - 2 * t₀) * (5 * v₀ pi0) := by ring
    rw [hx, hv₀_x]
    ring
  have hgap_nn : ∀ p ∈ P, 0 ≤ w p * gap p := by
    intro p hp
    by_cases hwp0 : w p = 0
    · rw [hwp0, zero_mul]
    · have hsum_bad : ∑ τ ∈ badPatFinset, p τ = 0 :=
        (mul_eq_zero.mp (hbad_each p hp)).resolve_left hwp0
      have hp_face : ∀ τ ∈ badPatFinset, p τ = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun τ _ => ((hP_feas p hp).1 τ).1)).mp hsum_bad
      have hup := feasible_upper_bound (hP_feas p hp) hp_face
      have hgap_pos : 0 ≤ gap p := by
        dsimp only [gap]
        nlinarith [sq_nonneg (5 * p pi0 - t₀)]
      exact mul_nonneg (hw_nn p hp) hgap_pos
  -- Since `∑ p ∈ P, w p = 1`, some `p₀ ∈ P` has `0 < w p₀`, forcing `0 < w p₀ * gap p₀`, contradiction!
  have hex_pos : ∃ p₀ ∈ P, w p₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero : ∑ p ∈ P, w p = 0 := Finset.sum_eq_zero hall
    linarith
  obtain ⟨p₀, hp₀, hwp₀⟩ := hex_pos
  have hwp₀_pos : 0 < w p₀ := lt_of_le_of_ne (hw_nn p₀ hp₀) (Ne.symm hwp₀)
  have hsum_bad₀ : ∑ τ ∈ badPatFinset, p₀ τ = 0 :=
    (mul_eq_zero.mp (hbad_each p₀ hp₀)).resolve_left hwp₀
  have hp₀_face : ∀ τ ∈ badPatFinset, p₀ τ = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun τ _ => ((hP_feas p₀ hp₀).1 τ).1)).mp hsum_bad₀
  have hup₀ := feasible_upper_bound (hP_feas p₀ hp₀) hp₀_face
  have hne_t₀ : 5 * p₀ pi0 ≠ t₀ := fun h =>
    ht₀_not (Finset.mem_image.mpr ⟨p₀, hp₀, h⟩)
  have hsq_pos : 0 < (5 * p₀ pi0 - t₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne_t₀)
  have hgap₀_pos : 0 < gap p₀ := by
    dsimp only [gap]
    nlinarith
  have hterm_pos : 0 < w p₀ * gap p₀ := mul_pos hwp₀_pos hgap₀_pos
  have hterm_zero : w p₀ * gap p₀ = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hgap_nn).mp hgap_sum p₀ hp₀
  linarith

end OMA.P_arxiv_2010_06273

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2010_06273.main) := by
  intro hmain
  obtain ⟨P, hP⟩ := hmain OMA.P_arxiv_2010_06273.ForbB 6 (by omega)
    (Or.inl OMA.P_arxiv_2010_06273.closedUnder_ForbB_false)
  exact OMA.P_arxiv_2010_06273.not_convexHull_finset P hP

