import OMAStatements.S_mo_440273

-- Problem: On Behrend's construction
-- Source: https://mathoverflow.net/questions/440273
-- The target is equivalent to PowerScoreBound below.

namespace OMA.Behrend

def Progression (S : Finset ℕ) (x y z : ℕ) : Prop :=
  x ∈ S ∧ y ∈ S ∧ z ∈ S ∧ x < y ∧ y < z ∧ x + z = y + y

private theorem Progression.cast_step {S : Finset ℕ} {x y z : ℕ}
    (h : Progression S x y z) :
    (y : ℝ) = (x : ℝ) + ((y - x : ℕ) : ℝ) ∧
      (z : ℝ) = (x : ℝ) + 2 * ((y - x : ℕ) : ℝ) := by
  obtain ⟨_, _, _, hxy, _, heq⟩ := h
  constructor
  · exact_mod_cast (show y = x + (y - x) by omega)
  · exact_mod_cast (show z = x + 2 * (y - x) by omega)

/-- The expected number of splits in a finite binary tree. At each internal
node the two children are the endpoints of an AP centered at the parent. -/
inductive SplitScore (S : Finset ℕ) : ℕ → ℝ → Prop
  | stop {x : ℕ} (hx : x ∈ S) : SplitScore S x 0
  | split {x y z : ℕ} {a b : ℝ} (h : Progression S x y z)
      (ha : SplitScore S x a) (hb : SplitScore S z b) :
      SplitScore S y (1 + (a + b) / 2)

theorem SplitScore.le_quadratic {N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    {x : ℕ} {s : ℝ} (hs : SplitScore S x s) : s ≤ (N : ℝ)^2 - (x : ℝ)^2 := by
  induction hs with
  | @stop x hx =>
      have hxN : (x : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (Finset.mem_Icc.mp (hS hx)).2
      nlinarith [mul_nonneg (sub_nonneg.mpr hxN)
        (show 0 ≤ (N : ℝ) + (x : ℝ) by positivity)]
  | @split x y z a b hp ha hb iha ihb =>
      obtain ⟨hy, hz⟩ := hp.cast_step
      have hxy := hp.2.2.2.1
      have hd : (1 : ℝ) ≤ ((y - x : ℕ) : ℝ) := by
        exact_mod_cast (show 1 ≤ y - x by omega)
      have hsq : 1 ≤ ((y - x : ℕ) : ℝ)^2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hd)
          (show 0 ≤ ((y - x : ℕ) : ℝ) + 1 by positivity)]
      have havg : ((N : ℝ)^2 - (x : ℝ)^2 + ((N : ℝ)^2 - (z : ℝ)^2)) / 2 =
          (N : ℝ)^2 - (y : ℝ)^2 - ((y - x : ℕ) : ℝ)^2 := by rw [hy, hz]; ring
      linarith

theorem SplitScore.le_of_defect_lower_bound {S : Finset ℕ} {f : ℕ → ℝ} {δ : ℝ}
    (hf : ∀ x ∈ S, f x ≤ 1)
    (hδ : ∀ {x y z}, Progression S x y z → δ ≤ f x + f z - 2 * f y)
    {x : ℕ} {s : ℝ} (hs : SplitScore S x s) : f x + δ * s / 2 ≤ 1 := by
  induction hs with
  | stop hx => simpa using hf _ hx
  | split hp ha hb iha ihb =>
      linarith only [hδ hp, iha, ihb]

noncomputable def maxScore (S : Finset ℕ) (x : ℕ) : ℝ :=
  sSup {s | SplitScore S x s}

private theorem score_bdd {N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N) (x : ℕ) :
    BddAbove {s | SplitScore S x s} :=
  ⟨(N : ℝ)^2 - (x : ℝ)^2, fun _ hs => SplitScore.le_quadratic hS hs⟩

theorem maxScore_progression {N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    {x y z : ℕ} (hp : Progression S x y z) :
    1 + (maxScore S x + maxScore S z) / 2 ≤ maxScore S y := by
  have hz (a : ℝ) (ha : SplitScore S x a) : maxScore S z ≤ 2 * (maxScore S y - 1) - a := by
    apply csSup_le ⟨0, SplitScore.stop hp.2.2.1⟩
    intro b hb
    have hab : 1 + (a + b) / 2 ≤ maxScore S y :=
      le_csSup (score_bdd hS y) (SplitScore.split hp ha hb)
    linarith
  have hx : maxScore S x ≤ 2 * (maxScore S y - 1) - maxScore S z := by
    apply csSup_le ⟨0, SplitScore.stop hp.1⟩
    intro a ha
    linarith [hz a ha]
  linarith

theorem SplitScore.mono {S T : Finset ℕ} {x : ℕ} {s : ℝ} (h : SplitScore S x s)
    (hST : S ⊆ T) : SplitScore T x s := by
  induction h with
  | stop hx => exact SplitScore.stop (hST hx)
  | split hp _ _ iha ihb =>
      obtain ⟨hx, hy, hz, hxy, hyz, heq⟩ := hp
      exact SplitScore.split ⟨hST hx, hST hy, hST hz, hxy, hyz, heq⟩ iha ihb

theorem lt_maxScore_iff {N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    {x : ℕ} (hx : x ∈ S) {B : ℝ} :
    B < maxScore S x ↔ ∃ s : ℝ, SplitScore S x s ∧ B < s :=
  lt_csSup_iff (score_bdd hS x) ⟨0, SplitScore.stop hx⟩

theorem maxScore_le_of_supersolution {S : Finset ℕ} {q : ℕ → ℝ}
    (hnonneg : ∀ y ∈ S, 0 ≤ q y)
    (hq : ∀ {x y z}, Progression S x y z → 1 + (q x + q z) / 2 ≤ q y)
    {x : ℕ} (hx : x ∈ S) : maxScore S x ≤ q x := by
  apply csSup_le ⟨0, SplitScore.stop hx⟩
  intro s hs
  change SplitScore S x s at hs
  clear hx
  induction hs with
  | stop hy => exact hnonneg _ hy
  | split hp _ _ iha ihb => linarith [hq hp]

/-- A function satisfying the strict subsolution inequality wherever it is
positive gives a lower bound on the supremum of the finite-tree scores. -/
theorem le_maxScore_of_subsolution {N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    {q : ℕ → ℝ}
    (hq : ∀ y ∈ S, 0 < q y →
      ∃ x z, Progression S x y z ∧ q y < 1 + (q x + q z) / 2)
    {x : ℕ} (hx : x ∈ S) : q x ≤ maxScore S x := by
  by_contra! h
  obtain ⟨y, hy, hmax⟩ := S.exists_max_image (fun a => q a - maxScore S a) ⟨x, hx⟩
  have hypos : 0 < q y := by
    have hn : 0 ≤ maxScore S y := le_csSup (score_bdd hS y) (SplitScore.stop hy)
    linarith [hmax x hx]
  obtain ⟨a, b, hp, hstep⟩ := hq y hy hypos
  linarith [hmax a hp.1, hmax b hp.2.2.1, maxScore_progression hS hp]

/-- A set in which every point of an interval is either absent or the midpoint
of a short progression supports large scores deep inside the interval. -/
theorem maxScore_lower_of_short_steps {N D : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 N) (hD : 0 < D) {a b : ℝ} (hab : a < b)
    (hstep : ∀ y ∈ S, a < (y : ℝ) → (y : ℝ) < b →
      ∃ x z, Progression S x y z ∧ y - x ≤ D) {y : ℕ} (hy : y ∈ S) :
    ((y : ℝ) - a) * (b - (y : ℝ)) / (2 * (D : ℝ)^2) ≤ maxScore S y := by
  have hDen : 0 < 2 * (D : ℝ)^2 := by positivity
  apply le_maxScore_of_subsolution hS _ hy
  intro u hu hupos
  have hmul := (div_pos_iff_of_pos_right hDen).mp hupos
  have hau : a < (u : ℝ) := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
      (sub_nonneg.mpr (h.trans hab.le)))) hmul
  have hub : (u : ℝ) < b := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hau.le)
      (sub_nonpos.mpr h))) hmul
  obtain ⟨x, z, hp, hshort⟩ := hstep u hu hau hub
  refine ⟨x, z, hp, ?_⟩
  obtain ⟨hequ, heqz⟩ := hp.cast_step
  let d := u - x
  have hdle : (d : ℝ) ≤ (D : ℝ) := by exact_mod_cast hshort
  have hsq : (d : ℝ)^2 ≤ (D : ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hdle) (show 0 ≤ (D : ℝ) + (d : ℝ) by positivity)]
  have hratio : (d : ℝ)^2 / (2 * (D : ℝ)^2) < 1 := (div_lt_one hDen).2 (by linarith)
  have hcurv : ((u : ℝ) - a) * (b - (u : ℝ)) / (2 * (D : ℝ)^2) -
      (((x : ℝ) - a) * (b - (x : ℝ)) / (2 * (D : ℝ)^2) +
       ((z : ℝ) - a) * (b - (z : ℝ)) / (2 * (D : ℝ)^2)) / 2 =
        (d : ℝ)^2 / (2 * (D : ℝ)^2) := by rw [hequ, heqz]; dsimp [d]; ring
  linarith

theorem exists_defect_lower_bound_of_score_bound {N : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 N) {B : ℝ} (hB : 0 < B)
    (h : ∀ {x s}, SplitScore S x s → s ≤ B) :
    ∃ f : ℕ → ℝ, (∀ x ∈ S, 0 ≤ f x ∧ f x ≤ 1) ∧
      ∀ {x y z}, Progression S x y z → 2 / B ≤ f x + f z - 2 * f y := by
  refine ⟨fun x => 1 - maxScore S x / B, ?_, ?_⟩
  · intro x hx
    have hnonneg : 0 ≤ maxScore S x := le_csSup (score_bdd hS x) (SplitScore.stop hx)
    have hbound : maxScore S x ≤ B := csSup_le ⟨0, SplitScore.stop hx⟩ (fun _ hs => h hs)
    constructor
    · exact sub_nonneg.mpr ((div_le_one hB).2 hbound)
    · linarith [div_nonneg hnonneg hB.le]
  · intro x y z hp
    have hscore := maxScore_progression hS hp
    field_simp
    linarith

def PowerScoreBound : Prop :=
  ∀ α : ℝ, 0 < α → ∃ ε : ℝ, 0 < ε ∧ ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ,
    ∀ N : ℕ, N₀ ≤ N → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N → α * N ≤ S.card →
      ∃ x ∈ S, ∃ s : ℝ, SplitScore S x s ∧ K * (N : ℝ) ^ ε ≤ s

def PowerDefectBound : Prop :=
  ∀ α : ℝ, 0 < α → ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N → α * N ≤ S.card →
      ∀ f : ℕ → ℝ, (∀ s ∈ S, 0 ≤ f s ∧ f s ≤ 1) →
        ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x < y ∧ y < z ∧ y - x = z - y ∧
          f x + f z - 2 * f y ≤ C * (N : ℝ) ^ (-ε)

theorem powerDefectBound_of_powerScoreBound (h : PowerScoreBound) : PowerDefectBound := by
  intro α hα
  obtain ⟨ε, hε, K, hK, N₀, htrees⟩ := h α hα
  refine ⟨ε, hε, 4 / K, max N₀ 1, ?_⟩
  intro N hN S hS hdens f hf
  obtain ⟨x, hx, s, hs, hsbound⟩ := htrees N ((le_max_left N₀ 1).trans hN) S hS hdens
  let r : ℝ := (N : ℝ) ^ ε
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hr : 0 < r := Real.rpow_pos_of_pos hNpos _
  let δ := (4 / K) / r
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδeq : δ = (4 / K) * (N : ℝ) ^ (-ε) := by
    rw [Real.rpow_neg hNpos.le]
    exact div_eq_mul_inv _ _
  by_contra! hfailure
  have hdef {a b c : ℕ} (hp : Progression S a b c) : δ ≤ f a + f c - 2 * f b := by
    obtain ⟨ha, hb, hc, hab, hbc, heq⟩ := hp
    rw [hδeq]
    exact (hfailure a ha b hb c hc hab hbc (by omega)).le
  have hscore := hs.le_of_defect_lower_bound (fun y hy => (hf y hy).2) hdef
  have hprod : δ * (K * r) = 4 := by dsimp [δ]; field_simp
  have hmass := mul_le_mul_of_nonneg_left hsbound hδ.le
  change δ * (K * r) ≤ δ * s at hmass
  rw [hprod] at hmass
  linarith [(hf x hx).1]

theorem powerScoreBound_of_powerDefectBound (h : PowerDefectBound) : PowerScoreBound := by
  intro α hα
  obtain ⟨ε, hε, C, N₀, hprog⟩ := h α hα
  let D := max C 1
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨ε, hε, 1 / D, by positivity, max N₀ 1, ?_⟩
  intro N hN S hS hdens
  let r : ℝ := (N : ℝ) ^ ε
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hr : 0 < r := Real.rpow_pos_of_pos hNpos _
  let B := r / D
  have hB : 0 < B := by dsimp [B]; positivity
  have hBeq : (1 / D) * r = B := by dsimp [B]; ring
  by_contra! hfailure
  have hscore {x s} (hs : SplitScore S x s) : s ≤ B := by
    have hx : x ∈ S := by
      cases hs with
      | stop hx => exact hx
      | split hp _ _ => exact hp.2.1
    exact le_of_lt (hBeq ▸ hfailure x hx s hs)
  obtain ⟨f, hf, hdef⟩ := exists_defect_lower_bound_of_score_bound hS hB hscore
  obtain ⟨x, hx, y, hy, z, hz, hxy, hyz, hap, hupper⟩ :=
    hprog N ((le_max_left N₀ 1).trans hN) S hS hdens f hf
  have hboth := (hdef ⟨hx, hy, hz, hxy, hyz, by omega⟩).trans hupper
  rw [Real.rpow_neg hNpos.le, ← div_eq_mul_inv] at hboth
  change 2 / B ≤ C / r at hboth
  have hrB : r = D * B := by dsimp [B]; field_simp
  have hsmall : 2 * D ≤ C := by
    calc
      2 * D = (2 / B) * r := by rw [hrB]; field_simp
      _ ≤ (C / r) * r := mul_le_mul_of_nonneg_right hboth hr.le
      _ = C := by field_simp
  linarith [le_max_left C 1]

theorem powerDefectBound_iff_powerScoreBound : PowerDefectBound ↔ PowerScoreBound :=
  ⟨powerScoreBound_of_powerDefectBound, powerDefectBound_of_powerScoreBound⟩

private noncomputable def centers (S : Finset ℕ) : Finset ℕ := by
  classical
  exact S.filter fun y => ∃ x z, Progression S x y z

private theorem mem_centers {S : Finset ℕ} {y : ℕ} :
    y ∈ centers S ↔ ∃ x z, Progression S x y z := by
  classical
  simp only [centers, Finset.mem_filter]
  exact ⟨And.right, fun ⟨x, z, h⟩ => ⟨h.2.1, x, z, h⟩⟩

private theorem centers_subset (S : Finset ℕ) : centers S ⊆ S := by
  intro y hy
  obtain ⟨_, _, hp⟩ := mem_centers.mp hy
  exact hp.2.1

private theorem card_noncenters_le_roth {N : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 N) : (S \ centers S).card ≤ rothNumberNat (N + 1) := by
  refine ThreeAPFree.le_rothNumberNat _ ?_ (fun _ hx => ?_) rfl
  · intro a ha b hb c hc heq
    have haS := (Finset.mem_sdiff.mp ha).1
    have hbS := (Finset.mem_sdiff.mp hb).1
    have hcS := (Finset.mem_sdiff.mp hc).1
    have hbNot := (Finset.mem_sdiff.mp hb).2
    rcases lt_trichotomy a b with hab | hab | hab
    · exact (hbNot (mem_centers.mpr ⟨a, c, haS, hbS, hcS, hab, by omega, heq⟩)).elim
    · exact hab
    · exact (hbNot (mem_centers.mpr ⟨c, a, hcS, hbS, haS, by omega, hab, by omega⟩)).elim
  · exact Nat.lt_succ_of_le (Finset.mem_Icc.mp (hS (Finset.mem_sdiff.mp hx).1)).2

/-- After `k` rounds of deleting points that cannot serve as midpoints,
the remaining points support a full splitting tree of depth `k`. -/
theorem exists_full_depth_scores {N : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 N) (k : ℕ) : ∃ T : Finset ℕ, T ⊆ S ∧
      S.card ≤ T.card + k * rothNumberNat (N + 1) ∧
        ∀ x ∈ T, SplitScore S x (k : ℝ) := by
  induction k generalizing S with
  | zero =>
      exact ⟨S, subset_rfl, by simp, fun x hx => by simpa using SplitScore.stop hx⟩
  | succ k ih =>
      obtain ⟨T, hTS, hcard, htree⟩ := ih hS
      refine ⟨centers T, (centers_subset T).trans hTS, ?_, ?_⟩
      · have hb := card_noncenters_le_roth (hTS.trans hS)
        have hpartition := Finset.card_sdiff_add_card_eq_card (centers_subset T)
        rw [Nat.succ_mul]
        omega
      · intro y hy
        obtain ⟨x, z, hx, hy', hz, hxy, hyz, heq⟩ := mem_centers.mp hy
        have h := SplitScore.split ⟨hTS hx, hTS hy', hTS hz, hxy, hyz, heq⟩
          (htree x hx) (htree z hz)
        convert h using 1
        push_cast
        ring

theorem exists_progression_defect_le_four_div {N k : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 N) (hk : 0 < k) (hcard : k * rothNumberNat (N + 1) < S.card)
    {f : ℕ → ℝ} (hf : ∀ x ∈ S, 0 ≤ f x ∧ f x ≤ 1) :
    ∃ x y z, Progression S x y z ∧ f x + f z - 2 * f y ≤ 4 / (k : ℝ) := by
  obtain ⟨T, hTS, hc, htree⟩ := exists_full_depth_scores hS k
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  by_contra! hfailure
  have hdef {a b c : ℕ} (h : Progression S a b c) :
      4 / (k : ℝ) ≤ f a + f c - 2 * f b := (hfailure a b c h).le
  have hscore := (htree u hu).le_of_defect_lower_bound (fun y hy => (hf y hy).2) hdef
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hp : 4 / (k : ℝ) * k = 4 := by field_simp
  rw [hp] at hscore
  linarith [(hf u (hTS hu)).1]

end OMA.Behrend

namespace OMA.Behrend

/-- In a tent potential, a splitting step may be long if one endpoint stays
on the same side of the peak, or overshoots it by at most `D`. -/
theorem maxScore_lower_of_tent {N D R t : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 N) (ht : t ∈ S)
    (hstep : ∀ y ∈ S, |(y : ℝ) - t| < R →
      ∃ x z, Progression S x y z ∧ (z ≤ t + D ∨ t ≤ x + D)) :
    (R : ℝ) / (D + 1) ≤ maxScore S t := by
  have hden : 0 < (D : ℝ) + 1 := by positivity
  let q (y : ℕ) : ℝ := ((R : ℝ) - |(y : ℝ) - t|) / (D + 1)
  have h := le_maxScore_of_subsolution hS (q := q) ?_ ht
  · simpa [q] using h
  · intro y hy hypos
    have hyr : |(y : ℝ) - t| < R := by
      have h := (div_pos_iff_of_pos_right hden).mp hypos
      linarith
    obtain ⟨x, z, hp, hovershoot⟩ := hstep y hy hyr
    refine ⟨x, z, hp, ?_⟩
    have hmid : (x : ℝ) + z = (y : ℝ) + y := by exact_mod_cast hp.2.2.2.2.2
    have hxz : (x : ℝ) ≤ z := by exact_mod_cast (hp.2.2.2.1.le.trans hp.2.2.2.2.1.le)
    have hcost : (|(x : ℝ) - t| + |(z : ℝ) - t|) / 2 - |(y : ℝ) - t| ≤ D := by
      rcases hovershoot with h | h
      · have hz : (z : ℝ) ≤ (t : ℝ) + D := by exact_mod_cast h
        by_cases hxt : (x : ℝ) ≤ t
        · rw [abs_of_nonpos (sub_nonpos.mpr hxt)]
          rcases le_total (z : ℝ) t with hzt | htz
          · rw [abs_of_nonpos (sub_nonpos.mpr hzt)]
            linarith [neg_abs_le ((y : ℝ) - t)]
          · rw [abs_of_nonneg (sub_nonneg.mpr htz)]
            linarith [neg_abs_le ((y : ℝ) - t)]
        · push Not at hxt
          rw [abs_of_nonneg (sub_nonneg.mpr hxt.le),
            abs_of_nonneg (sub_nonneg.mpr (hxt.le.trans hxz))]
          linarith [le_abs_self ((y : ℝ) - t)]
      · have hx : (t : ℝ) ≤ (x : ℝ) + D := by exact_mod_cast h
        by_cases htz : (t : ℝ) ≤ z
        · rw [abs_of_nonneg (sub_nonneg.mpr htz)]
          rcases le_total (x : ℝ) t with hxt | htx
          · rw [abs_of_nonpos (sub_nonpos.mpr hxt)]
            linarith [le_abs_self ((y : ℝ) - t)]
          · rw [abs_of_nonneg (sub_nonneg.mpr htx)]
            linarith [le_abs_self ((y : ℝ) - t)]
        · push Not at htz
          rw [abs_of_nonpos (sub_nonpos.mpr htz.le),
            abs_of_nonpos (sub_nonpos.mpr (hxz.trans htz.le))]
          linarith [neg_abs_le ((y : ℝ) - t)]
    have hdiff : q y - (q x + q z) / 2 =
        ((|(x : ℝ) - t| + |(z : ℝ) - t|) / 2 - |(y : ℝ) - t|) / (D + 1) := by
      dsimp [q]
      ring
    have hlt : q y - (q x + q z) / 2 < 1 := by
      rw [hdiff]
      exact (div_lt_one hden).2 (by linarith)
    linarith

private theorem card_le_mul_card_of_interval_starts {ι : Type*}
    [LinearOrder ι] [LocallyFiniteOrder ι] (k : ℕ) {B : Finset ι} :
    ∀ H : Finset ι, (∀ t ∈ B, ∃ u, t ≤ u ∧
      (B ∩ Finset.Icc t u).card ≤ k * (H ∩ Finset.Icc t u).card) →
      B.card ≤ k * H.card := by
  classical
  induction B using Finset.strongInductionOn
  rename_i B ih
  intro H hw
  by_cases hB : B.Nonempty
  · let t := B.min' hB
    have ht : t ∈ B := B.min'_mem hB
    obtain ⟨u, htu, hcard⟩ := hw t ht
    let J := Finset.Icc t u
    have hBJ : (B ∩ J).Nonempty :=
      ⟨t, Finset.mem_inter.mpr ⟨ht, Finset.mem_Icc.mpr ⟨le_rfl, htu⟩⟩⟩
    have hsub : B \ J ⊂ B := by
      rw [← Finset.sdiff_inter_self_left B J]
      exact Finset.sdiff_ssubset Finset.inter_subset_left hBJ
    have hrec : (B \ J).card ≤ k * (H \ J).card := by
      apply ih _ hsub
      intro v hv
      obtain ⟨hvB, hvJ⟩ := Finset.mem_sdiff.mp hv
      obtain ⟨w, hvw, hwcard⟩ := hw v hvB
      have huv : u < v := by
        apply lt_of_not_ge
        intro hvu
        exact hvJ (Finset.mem_Icc.mpr ⟨B.min'_le v hvB, hvu⟩)
      refine ⟨w, hvw, ?_⟩
      have hsame : (H \ J) ∩ Finset.Icc v w = H ∩ Finset.Icc v w := by
        ext a
        simp only [Finset.mem_inter, Finset.mem_sdiff]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun ha =>
          (not_le_of_gt (huv.trans_le (Finset.mem_Icc.mp h.2).1))
            (Finset.mem_Icc.mp ha).2⟩, h.2⟩⟩
      rw [hsame]
      exact (Finset.card_le_card (Finset.inter_subset_inter_right Finset.sdiff_subset)).trans hwcard
    calc
      B.card = (B \ J).card + (B ∩ J).card := (Finset.card_sdiff_add_card_inter B J).symm
      _ ≤ k * (H \ J).card + k * (H ∩ J).card := Nat.add_le_add hrec hcard
      _ = k * H.card := by rw [← Nat.mul_add, Finset.card_sdiff_add_card_inter]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hB]

private theorem exists_endpoints_of_few_holes {N y r : ℕ} {S : Finset ℕ}
    (hl : r + 1 ≤ y) (hr : y + r ≤ N)
    (hfew : ((Finset.Icc 1 N \ S) ∩ Finset.Icc (y - r) (y + r)).card < r) :
    ∃ d ∈ Finset.Icc 1 r, y - d ∈ S ∧ y + d ∈ S := by
  by_contra! h
  let pick (d : ℕ) : ℕ := if y - d ∈ S then y + d else y - d
  have hcard : (Finset.Icc 1 r).card ≤
      ((Finset.Icc 1 N \ S) ∩ Finset.Icc (y - r) (y + r)).card := by
    apply Finset.card_le_card_of_injOn pick
    · intro d hd
      obtain ⟨hd1, hdr⟩ := Finset.mem_Icc.mp hd
      have hmissing : y - d ∈ S → y + d ∉ S := by
        intro hx hz
        exact h d hd hx hz
      apply Finset.mem_inter.mpr
      unfold pick
      split
      · rename_i hx
        exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hmissing hx⟩,
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      · rename_i hx
        exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hx⟩,
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    · intro d hd e he heq
      obtain ⟨hd1, hdr⟩ := Finset.mem_Icc.mp hd
      obtain ⟨he1, her⟩ := Finset.mem_Icc.mp he
      unfold pick at heq
      split at heq <;> split at heq <;> omega
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
  omega

private theorem card_inter_le_twice_holes {B H J : Finset ℕ} {r : ℕ}
    (hdisj : Disjoint B H) (hJ : J.card ≤ 2 * r + 1)
    (hr : 0 < r) (hh : r ≤ (H ∩ J).card) :
    (B ∩ J).card ≤ 2 * (H ∩ J).card := by
  have hdisj' : Disjoint (B ∩ J) (H ∩ J) :=
    hdisj.mono Finset.inter_subset_left Finset.inter_subset_left
  have hcard := Finset.card_le_card
    (Finset.union_subset (s := B ∩ J) (t := H ∩ J)
      Finset.inter_subset_right Finset.inter_subset_right)
  rw [Finset.card_union_of_disjoint hdisj'] at hcard
  omega

/-- With few missing indices, a single peak controls the overshoot of
centered splits with endpoints in the set for every nearby center. -/
theorem exists_tent_peak_of_few_holes {N R : ℕ} {S : Finset ℕ}
    (hR : 0 < R)
    (hholes : 5 * (Finset.Icc 1 N \ S).card + 4 * R < N) :
    ∃ t ∈ S, ∀ y : ℕ, y < t + R → t < y + R →
      ∃ x ∈ S, ∃ z ∈ S, x < y ∧ y < z ∧ x + z = y + y ∧
        (z ≤ t + 1 ∨ t ≤ x + 1) := by
  classical
  let H := Finset.Icc 1 N \ S
  change 5 * H.card + 4 * R < N at hholes
  let I := Finset.Icc (2 * R + 1) (N - 2 * R)
  let BR := (I ∩ S).filter fun t =>
    ∃ r : ℕ, 0 < r ∧ r ≤ R ∧ r ≤ (H ∩ Finset.Icc t (t + 2 * r)).card
  let BL := (I ∩ S).filter fun t =>
    ∃ r : ℕ, 0 < r ∧ r ≤ R ∧ r ≤ (H ∩ Finset.Icc (t - 2 * r) t).card
  have hBR : BR.card ≤ 2 * H.card := by
    apply card_le_mul_card_of_interval_starts 2
    intro t ht
    obtain ⟨r, hr, _, hcard⟩ := (Finset.mem_filter.mp ht).2
    refine ⟨t + 2 * r, by omega, card_inter_le_twice_holes ?_ ?_ hr hcard⟩
    · apply Finset.disjoint_left.mpr
      intro a ha hh
      exact (Finset.mem_sdiff.mp hh).2 (Finset.mem_inter.mp (Finset.mem_filter.mp ha).1).2
    · rw [Nat.card_Icc]
      omega
  have hBL : BL.card ≤ 2 * H.card := by
    apply @card_le_mul_card_of_interval_starts ℕᵒᵈ _ _ 2 BL H
    intro u hu
    let t := OrderDual.ofDual u
    have ht : t ∈ BL := hu
    obtain ⟨hI, _⟩ := Finset.mem_inter.mp (Finset.mem_filter.mp ht).1
    obtain ⟨r, hr, hrR, hcard⟩ := (Finset.mem_filter.mp ht).2
    have htmin : 2 * R + 1 ≤ (t : ℕ) := (Finset.mem_Icc.mp hI).1
    refine ⟨OrderDual.toDual (t - 2 * r), show t - 2 * r ≤ t by omega, ?_⟩
    change (BL ∩ Finset.Icc (t - 2 * r) t).card ≤
      2 * (H ∩ Finset.Icc (t - 2 * r) t).card
    refine card_inter_le_twice_holes ?_ ?_ hr hcard
    · apply Finset.disjoint_left.mpr
      intro a ha hh
      exact (Finset.mem_sdiff.mp hh).2 (Finset.mem_inter.mp (Finset.mem_filter.mp ha).1).2
    · rw [Nat.card_Icc]
      omega
  let B := H ∪ (BR ∪ BL)
  have hB : B.card ≤ 5 * H.card := by
    have hc₁ := Finset.card_union_le H (BR ∪ BL)
    have hc₂ := Finset.card_union_le BR BL
    change (H ∪ (BR ∪ BL)).card ≤ _
    omega
  have hI : I.card = N - 4 * R := by
    dsimp [I]
    rw [Nat.card_Icc]
    omega
  have hgood : (I \ B).Nonempty := by
    apply Finset.card_pos.mp
    have hc := Finset.card_le_card_sdiff_add_card (s := I) (t := B)
    omega
  obtain ⟨t, ht⟩ := hgood
  obtain ⟨htI, htB⟩ := Finset.mem_sdiff.mp ht
  obtain ⟨htmin, htmax⟩ := Finset.mem_Icc.mp htI
  have htS : t ∈ S := by
    by_contra htS
    have htH : t ∈ H := Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, htS⟩
    exact htB (Finset.mem_union.mpr (Or.inl htH))
  have htR (r : ℕ) (hr : 0 < r) (hrR : r ≤ R) :
      (H ∩ Finset.Icc t (t + 2 * r)).card < r := by
    by_contra! h
    have htbad : t ∈ BR := Finset.mem_filter.mpr
      ⟨Finset.mem_inter.mpr ⟨htI, htS⟩, r, hr, hrR, h⟩
    exact htB (Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inl htbad))))
  have htL (r : ℕ) (hr : 0 < r) (hrR : r ≤ R) :
      (H ∩ Finset.Icc (t - 2 * r) t).card < r := by
    by_contra! h
    have htbad : t ∈ BL := Finset.mem_filter.mpr
      ⟨Finset.mem_inter.mpr ⟨htI, htS⟩, r, hr, hrR, h⟩
    exact htB (Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr htbad))))
  refine ⟨t, htS, ?_⟩
  intro y hyt hty
  have hsplit : ∃ x ∈ S, ∃ z ∈ S, x < y ∧ y < z ∧ x + z = y + y ∧
      (z ≤ t + 1 ∨ t ≤ x + 1) := by
    rcases lt_trichotomy y t with hlt | heq | hgt
    · let r := t - y
      have hleft : y - r = t - 2 * r := by dsimp [r]; omega
      have hright : y + r = t := by dsimp [r]; omega
      have hlocal : (H ∩ Finset.Icc (y - r) (y + r)).card < r := by
        rw [hleft, hright]
        apply htL <;> (dsimp [r]; omega)
      obtain ⟨d, hd, hx, hz⟩ := exists_endpoints_of_few_holes
        (by dsimp [r]; omega) (by omega) hlocal
      obtain ⟨hd1, hdr⟩ := Finset.mem_Icc.mp hd
      exact ⟨_, hx, _, hz, by omega, by omega, by omega, Or.inl (by omega)⟩
    · subst y
      have hleft := Finset.card_eq_zero.mp (Nat.lt_one_iff.mp (htL 1 (by decide) hR))
      have hright := Finset.card_eq_zero.mp (Nat.lt_one_iff.mp (htR 1 (by decide) hR))
      have hx : t - 1 ∈ S := by
        by_contra hx
        have hbad : t - 1 ∈ H ∩ Finset.Icc (t - 2 * 1) t := by
          exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr
            ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hx⟩,
            Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
        rw [hleft] at hbad
        exact Finset.notMem_empty _ hbad
      have hz : t + 1 ∈ S := by
        by_contra hz
        have hbad : t + 1 ∈ H ∩ Finset.Icc t (t + 2 * 1) := by
          exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr
            ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hz⟩,
            Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
        rw [hright] at hbad
        exact Finset.notMem_empty _ hbad
      exact ⟨_, hx, _, hz, by omega, by omega, by omega, Or.inl le_rfl⟩
    · let r := y - t
      have hleft : y - r = t := by dsimp [r]; omega
      have hright : y + r = t + 2 * r := by dsimp [r]; omega
      have hlocal : (H ∩ Finset.Icc (y - r) (y + r)).card < r := by
        rw [hleft, hright]
        apply htR <;> (dsimp [r]; omega)
      obtain ⟨d, hd, hx, hz⟩ := exists_endpoints_of_few_holes
        (by omega) (by dsimp [r]; omega) hlocal
      obtain ⟨hd1, hdr⟩ := Finset.mem_Icc.mp hd
      exact ⟨_, hx, _, hz, by omega, by omega, by omega, Or.inr (by omega)⟩
  exact hsplit

/-- A set with few holes admits a tent of height proportional to the
distance to the ends, even when some steps must cross large holes. -/
theorem exists_maxScore_of_few_holes {N R : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 N) (hR : 0 < R)
    (hholes : 5 * (Finset.Icc 1 N \ S).card + 4 * R < N) :
    ∃ t ∈ S, (R : ℝ) / 2 ≤ maxScore S t := by
  obtain ⟨t, ht, hpeak⟩ := exists_tent_peak_of_few_holes hR hholes
  refine ⟨t, ht, ?_⟩
  have hstep : ∀ y ∈ S, |(y : ℝ) - t| < R →
      ∃ x z, Progression S x y z ∧ (z ≤ t + 1 ∨ t ≤ x + 1) := by
    intro y hy hyr
    obtain ⟨hy₁, hy₂⟩ := abs_lt.mp hyr
    have hyt : y < t + R := by exact_mod_cast (show (y : ℝ) < (t : ℝ) + R by linarith)
    have hty : t < y + R := by exact_mod_cast (show (t : ℝ) < (y : ℝ) + R by linarith)
    obtain ⟨x, hx, z, hz, hxy, hyz, hadd, hover⟩ := hpeak y hyt hty
    exact ⟨x, z, ⟨hx, hy, hz, hxy, hyz, hadd⟩, hover⟩
  simpa [one_add_one_eq_two] using maxScore_lower_of_tent hS ht hstep

/-- A positive margin in the few-holes hypothesis gives a reciprocal bound
on the least progression defect. -/
theorem exists_progression_defect_le_of_few_holes {N R : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 N) (hR : 0 < R)
    (hholes : 5 * (Finset.Icc 1 N \ S).card + 4 * R < N)
    {f : ℕ → ℝ} (hf : ∀ x ∈ S, 0 ≤ f x ∧ f x ≤ 1) :
    ∃ x y z, Progression S x y z ∧ f x + f z - 2 * f y ≤ 8 / (R : ℝ) := by
  obtain ⟨t, ht, hscore⟩ := exists_maxScore_of_few_holes hS hR hholes
  have hRp : (0 : ℝ) < R := by exact_mod_cast hR
  have hlt : (R : ℝ) / 4 < maxScore S t := by linarith
  obtain ⟨s, hs, hslt⟩ := (lt_maxScore_iff hS ht).1 hlt
  let δ : ℝ := 8 / (R : ℝ)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  by_contra! hfailure
  have hdef {x y z : ℕ} (h : Progression S x y z) :
      δ ≤ f x + f z - 2 * f y := (hfailure x y z h).le
  have hbound := hs.le_of_defect_lower_bound (fun x hx => (hf x hx).2) hdef
  have hprod := mul_lt_mul_of_pos_left hslt hδ
  have hcancel : δ * ((R : ℝ) / 4) = 2 := by dsimp [δ]; field_simp; norm_num
  rw [hcancel] at hprod
  linarith [(hf t ht).1]

/-- The power defect bound holds with exponent one at every density above
four fifths. -/
theorem exists_progression_defect_le_inv_of_high_density {α : ℝ}
    (hα : 4 / 5 < α) : ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N → α * N ≤ S.card →
        ∀ f : ℕ → ℝ, (∀ x ∈ S, 0 ≤ f x ∧ f x ≤ 1) →
          ∃ x y z, Progression S x y z ∧ f x + f z - 2 * f y ≤ C / N := by
  let β := 5 * α - 4
  have hβ : 0 < β := by dsimp [β]; linarith
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (16 / β)
  refine ⟨64 / β, by positivity, N₀, ?_⟩
  intro N hN S hS hdens f hf
  let H := Finset.Icc 1 N \ S
  have hpart : H.card + S.card = N := by
    simpa [H, Nat.card_Icc] using Finset.card_sdiff_add_card_eq_card hS
  let M := N - 5 * H.card
  have hcast : (H.card : ℝ) + (S.card : ℝ) = N := by exact_mod_cast hpart
  have hN₀' : 16 / β < (N : ℝ) := hN₀.trans_le (by exact_mod_cast hN)
  have hlarge : 16 < β * N := by linarith [(div_lt_iff₀ hβ).1 hN₀']
  have hmargin : β * N ≤ (N : ℝ) - 5 * H.card := by
    dsimp [β]
    linarith [mul_le_mul_of_nonneg_left hdens (show 0 ≤ (5 : ℝ) by norm_num)]
  have hh : 5 * H.card ≤ N := by
    have hnonneg : (5 : ℝ) * H.card ≤ N := by linarith
    exact_mod_cast hnonneg
  have hM : (M : ℝ) = (N : ℝ) - 5 * H.card := by
    simp [M, Nat.cast_sub hh]
  have hbig : 16 ≤ M := by
    exact_mod_cast (show (16 : ℝ) ≤ M by linarith)
  let R := (M - 1) / 4
  have hR : 0 < R := by omega
  have hRlarge : M ≤ 8 * R := by omega
  have hholes : 5 * H.card + 4 * R < N := by omega
  obtain ⟨x, y, z, hp, hdef⟩ := exists_progression_defect_le_of_few_holes hS hR hholes hf
  refine ⟨x, y, z, hp, hdef.trans ?_⟩
  have hRcast : β * N ≤ 8 * (R : ℝ) := by
    have hc : (M : ℝ) ≤ 8 * (R : ℝ) := by exact_mod_cast hRlarge
    linarith
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [div_div]
  exact (div_le_div_iff₀ hRpos (mul_pos hβ hNpos)).2 (by linarith)

end OMA.Behrend

namespace OMA.Behrend

/-- At each fixed base density, there are uniform parameters for finding
either a large score or a density increment on a long affine copy. -/
def IncrementOrScore : Prop :=
  ∀ a : ℝ, 0 < a → ∃ η : ℝ, 0 < η ∧ ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∃ N₀ : ℕ,
    ∀ N ≥ N₀, ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
      ∀ β : ℝ, a ≤ β → β * N ≤ S.card →
        (∃ x ∈ S, ∃ s : ℝ, SplitScore S x s ∧ (N : ℝ) ^ c ≤ s) ∨
        ∃ M b d : ℕ, (N : ℝ) ^ c ≤ (M : ℝ) ∧ 0 < d ∧
          ∃ T : Finset ℕ, T ⊆ Finset.Icc 1 M ∧ (β + η) * M ≤ T.card ∧
            ∀ t ∈ T, b + d * t ∈ S

theorem SplitScore.affine {T S : Finset ℕ} {b d : ℕ} (hd : 0 < d)
    (hmap : ∀ t ∈ T, b + d * t ∈ S) {x : ℕ} {s : ℝ} (ht : SplitScore T x s) :
    SplitScore S (b + d * x) s := by
  induction ht with
  | stop hx => exact SplitScore.stop (hmap _ hx)
  | split hp _ _ ihx ihz =>
    obtain ⟨hx, hy, hz, hxy, hyz, heq⟩ := hp
    refine SplitScore.split ⟨hmap _ hx, hmap _ hy, hmap _ hz, ?_, ?_, ?_⟩ ihx ihz
    · exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hxy hd) b
    · exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hyz hd) b
    · have h := congrArg (d * ·) heq
      rw [Nat.mul_add, Nat.mul_add] at h
      omega

theorem powerScoreBound_of_incrementOrScore (h : IncrementOrScore) :
    PowerScoreBound := by
  intro α hα
  obtain ⟨η, hη, c, hc, hc₁, N₀, hstep⟩ := h α hα
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / η)
  have hkη : 1 < (k : ℝ) * η := (div_lt_iff₀ hη).1 hk
  have iterate (j : ℕ) : ∃ B : ℕ, 1 ≤ B ∧ ∀ N ≥ B, ∀ S : Finset ℕ,
      S ⊆ Finset.Icc 1 N → ∀ β : ℝ, α ≤ β → 1 < β + (j : ℝ) * η →
        β * N ≤ S.card →
        ∃ x ∈ S, ∃ s : ℝ, SplitScore S x s ∧ (N : ℝ) ^ (c ^ j) ≤ s := by
    induction j with
    | zero =>
      refine ⟨1, le_rfl, ?_⟩
      intro N hN S hS β _ hβ hdens
      have hcap : S.card ≤ N := by simpa using Finset.card_le_card hS
      have hcapR : (S.card : ℝ) ≤ N := by exact_mod_cast hcap
      have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      have hb : 1 < β := by simpa using hβ
      have ht := mul_lt_mul_of_pos_right hb hNpos
      linarith
    | succ j ih =>
      obtain ⟨B, hB, hrec⟩ := ih
      obtain ⟨L, hL⟩ := exists_nat_gt ((B : ℝ) ^ c⁻¹)
      refine ⟨max (max 1 N₀) L, by omega, ?_⟩
      intro N hN S hS β ha hβ hdens
      have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
      have hN₀ : N₀ ≤ N := by omega
      have hNL : (L : ℝ) ≤ N := by exact_mod_cast (show L ≤ N by omega)
      have hBr : (B : ℝ) ≤ (N : ℝ) ^ c := by
        have hi := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg B) _)
          (hL.le.trans hNL) hc.le
        rwa [← Real.rpow_mul (Nat.cast_nonneg B), inv_mul_cancel₀ hc.ne', Real.rpow_one] at hi
      have hexp : c ^ (j + 1) ≤ c := by
        rw [pow_succ]
        simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ hc.le hc₁) hc.le
      rcases hstep N hN₀ S hS β ha hdens with hs | hinc
      · obtain ⟨x, hx, s, htree, hs⟩ := hs
        exact ⟨x, hx, s, htree, (Real.rpow_le_rpow_of_exponent_le hN₁ hexp).trans hs⟩
      · obtain ⟨M, b, d, hM, hd, T, hT, hTd, hmap⟩ := hinc
        have hMB : B ≤ M := by exact_mod_cast hBr.trans hM
        have ha' : α ≤ β + η := by linarith
        have hβ' : 1 < β + η + (j : ℝ) * η := by
          push_cast at hβ
          linarith
        obtain ⟨x, hx, s, htree, hs⟩ := hrec M hMB T hT (β + η) ha' hβ' hTd
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg N) _)
          hM (pow_nonneg hc.le j)
        rw [← Real.rpow_mul (Nat.cast_nonneg N), mul_comm c, ← pow_succ] at hpow
        exact ⟨_, hmap x hx, s, htree.affine hd hmap, hpow.trans hs⟩
  obtain ⟨B, _, hB⟩ := iterate k
  refine ⟨c ^ k, pow_pos hc k, 1, zero_lt_one, B, ?_⟩
  intro N hN S hS hdens
  simpa using hB N hN S hS α le_rfl (by linarith) hdens

end OMA.Behrend

namespace OMA.Behrend

open scoped BigOperators

/-- The signed mass sent to the endpoints minus twice the mass at the
centers of weighted progressions. -/
def progressionImbalance {ι : Type*} (A : Finset ι) (w : ι → ℝ)
    (x y z : ι → ℕ) (u : ℕ) : ℝ :=
  ∑ i ∈ A, w i * ((if u = x i then 1 else 0) +
    (if u = z i then 1 else 0) - 2 * (if u = y i then 1 else 0))

private theorem sum_progressionImbalance_mul {ι : Type*} {S : Finset ℕ}
    {A : Finset ι} {w : ι → ℝ} {x y z : ι → ℕ}
    (hp : ∀ i ∈ A, Progression S (x i) (y i) (z i)) (f : ℕ → ℝ) :
    ∑ u ∈ S, progressionImbalance A w x y z u * f u =
      ∑ i ∈ A, w i * (f (x i) + f (z i) - 2 * f (y i)) := by
  simp_rw [progressionImbalance, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨hx, hy, hz, _⟩ := hp i hi
  simp_rw [mul_assoc, ← Finset.mul_sum]
  congr 1
  simp_rw [sub_mul, add_mul, mul_assoc, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  simp_rw [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq']
  simp [hx, hy, hz]

/-- Weighted triples give a finite certificate for a small defect. -/
theorem exists_progression_defect_le_of_imbalance {ι : Type*} {S : Finset ℕ}
    {A : Finset ι} {w : ι → ℝ} {x y z : ι → ℕ}
    (hp : ∀ i ∈ A, Progression S (x i) (y i) (z i))
    (hw : ∀ i ∈ A, 0 ≤ w i) (hmass : 0 < ∑ i ∈ A, w i)
    {f : ℕ → ℝ} (hf : ∀ u ∈ S, 0 ≤ f u ∧ f u ≤ 1) :
    ∃ a b c, Progression S a b c ∧ f a + f c - 2 * f b ≤
      (∑ u ∈ S, max (progressionImbalance A w x y z u) 0) / ∑ i ∈ A, w i := by
  let e (u : ℕ) := progressionImbalance A w x y z u
  let Q : ℝ := (∑ u ∈ S, max (e u) 0) / ∑ i ∈ A, w i
  change ∃ a b c, Progression S a b c ∧ f a + f c - 2 * f b ≤ Q
  by_contra! h
  have hbound : ∑ i ∈ A, w i * (f (x i) + f (z i) - 2 * f (y i)) ≤
      ∑ u ∈ S, max (e u) 0 := by
    rw [← sum_progressionImbalance_mul hp]
    apply Finset.sum_le_sum
    intro u hu
    exact (mul_le_mul_of_nonneg_right (le_max_left (e u) 0) (hf u hu).1).trans
      (mul_le_of_le_one_right (le_max_right (e u) 0) (hf u hu).2)
  have hpos : ∃ i ∈ A, 0 < w i := by
    by_contra! hn
    exact (not_le_of_gt hmass) (Finset.sum_nonpos hn)
  obtain ⟨j, hj, hjw⟩ := hpos
  have hstrict : ∑ i ∈ A, w i * Q <
      ∑ i ∈ A, w i * (f (x i) + f (z i) - 2 * f (y i)) :=
    Finset.sum_lt_sum
      (fun i hi => mul_le_mul_of_nonneg_left (h _ _ _ (hp i hi)).le (hw i hi))
      ⟨j, hj, mul_lt_mul_of_pos_left (h _ _ _ (hp j hj)) hjw⟩
  rw [← Finset.sum_mul, show (∑ i ∈ A, w i) * Q = ∑ u ∈ S, max (e u) 0 by
    rw [mul_comm]
    exact div_mul_cancel₀ _ (ne_of_gt hmass)] at hstrict
  exact (not_lt_of_ge hbound) hstrict

end OMA.Behrend

namespace OMA.Behrend

/-- Block indices start at one, as do the elements of the ambient interval. -/
def blockIndex (L x : ℕ) : ℕ := (x - 1) / L + 1

private theorem blockIndex_bounds {L x : ℕ} (hL : 0 < L) (hx : 0 < x) :
    blockIndex L x * L < x + L ∧ x ≤ blockIndex L x * L := by
  have hr := Nat.mod_lt (x - 1) hL
  have hdiv := Nat.mod_add_div (x - 1) L
  rw [Nat.mul_comm L] at hdiv
  unfold blockIndex
  rw [Nat.add_mul, one_mul]
  omega

private theorem exists_pair_avoiding_block_exceptions {L y a c k : ℕ} {S P : Finset ℕ}
    {E : ℕ → Finset ℕ} (hE : ∀ i, (E i).card ≤ k) (hlarge : 4 * k < P.card)
    (hpairs : ∀ x ∈ P, x ∈ S ∧ 2 * y - x ∈ S ∧ x < y ∧
      blockIndex L x = a ∧ c ≤ blockIndex L (2 * y - x) + 1 ∧
      blockIndex L (2 * y - x) ≤ c + 1) :
    ∃ x ∈ P, x ∉ E (blockIndex L x) ∧ 2 * y - x ∉ E (blockIndex L (2 * y - x)) := by
  classical
  let F := E (c - 1) ∪ E c ∪ E (c + 1)
  have hF : F.card ≤ 3 * k := by
    have h₁ := Finset.card_union_le (E (c - 1)) (E c)
    have h₂ := Finset.card_union_le (E (c - 1) ∪ E c) (E (c + 1))
    have h₃ := hE (c - 1)
    have h₄ := hE c
    have h₅ := hE (c + 1)
    dsimp [F]
    omega
  by_contra! h
  let Q := P \ E a
  have hQ : Q.card ≤ F.card := by
    apply Finset.card_le_card_of_injOn (fun x => 2 * y - x)
    · intro x hx
      obtain ⟨hxP, hxE⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨_, _, _, ha, hlo, hhi⟩ := hpairs x hxP
      have he := h x hxP (by simpa only [ha] using hxE)
      have hcases : blockIndex L (2 * y - x) = c - 1 ∨
          blockIndex L (2 * y - x) = c ∨ blockIndex L (2 * y - x) = c + 1 := by omega
      rcases hcases with hc | hc | hc
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (hc ▸ he))))
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (hc ▸ he))))
      · exact Finset.mem_union.mpr (Or.inr (hc ▸ he))
    · intro x hx z hz heq
      have hxlt := (hpairs x (Finset.mem_sdiff.mp hx).1).2.2.1
      have hzlt := (hpairs z (Finset.mem_sdiff.mp hz).1).2.2.1
      change 2 * y - x = 2 * y - z at heq
      omega
  have hcard : P.card ≤ Q.card + (E a).card := Finset.card_le_card_sdiff_add_card
  have ha := hE a
  omega

/-- Rich sets of endpoint pairs in nearby blocks allow the coarse tent to be
lifted to the original set, after removing one small exceptional set per block. -/
theorem exists_maxScore_of_block_pairs {N M L R k : ℕ} {S G : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 N) (hL : 0 < L) (hR : 0 < R)
    (hholes : 5 * (Finset.Icc 1 M \ G).card + 4 * R < M)
    (hpop : ∀ i ∈ G, k < (S.filter fun x => blockIndex L x = i).card)
    (hpairs : ∀ a b c, a ∈ G → c ∈ G → a < b → b < c → a + c = b + b →
      ∃ E : Finset ℕ, E.card ≤ k ∧ ∀ y, blockIndex L y = b → y ∉ E →
        ∃ P : Finset ℕ, 4 * k < P.card ∧ ∀ x ∈ P, x ∈ S ∧ 2 * y - x ∈ S ∧
          x < y ∧ blockIndex L x = a ∧ c ≤ blockIndex L (2 * y - x) + 1 ∧
          blockIndex L (2 * y - x) ≤ c + 1) :
    ∃ t ∈ S, (((R - 1 : ℕ) * L : ℕ) : ℝ) / ((3 * L : ℕ) + 1) ≤ maxScore S t := by
  classical
  obtain ⟨p, hp, hpeak⟩ := exists_tent_peak_of_few_holes hR hholes
  let Near (b : ℕ) := b < p + R ∧ p < b + R
  have hex (b : ℕ) (hb : Near b) :
      ∃ E : Finset ℕ, E.card ≤ k ∧ ∀ y, blockIndex L y = b → y ∉ E →
        ∃ (a c : ℕ) (P : Finset ℕ), (c ≤ p + 1 ∨ p ≤ a + 1) ∧ 4 * k < P.card ∧
          ∀ x ∈ P, x ∈ S ∧ 2 * y - x ∈ S ∧ x < y ∧ blockIndex L x = a ∧
            c ≤ blockIndex L (2 * y - x) + 1 ∧ blockIndex L (2 * y - x) ≤ c + 1 := by
    obtain ⟨a, ha, c, hc, hab, hbc, hadd, hover⟩ := hpeak b hb.1 hb.2
    obtain ⟨E, hE, h⟩ := hpairs a b c ha hc hab hbc hadd
    exact ⟨E, hE, fun y hy hyE => by
      obtain ⟨P, hP, hpair⟩ := h y hy hyE
      exact ⟨a, c, P, hover, hP, hpair⟩⟩
  let E (b : ℕ) : Finset ℕ := if hb : Near b then (hex b hb).choose else ∅
  have hE (b : ℕ) : (E b).card ≤ k := by
    by_cases hb : Near b
    · simpa only [E, dif_pos hb] using (hex b hb).choose_spec.1
    · simp [E, hb]
  let T := S.filter fun y => y ∉ E (blockIndex L y)
  have hTS : T ⊆ S := Finset.filter_subset _ _
  let U := S.filter fun x => blockIndex L x = p
  obtain ⟨t, htu⟩ : (U \ E p).Nonempty := by
    apply Finset.card_pos.mp
    have hc := Finset.card_le_card_sdiff_add_card (s := U) (t := E p)
    have hless : k < U.card := hpop p hp
    have hEP := hE p
    omega
  obtain ⟨⟨htS, htidx⟩, htE⟩ :=
    (Finset.mem_sdiff.mp htu).imp (fun h => Finset.mem_filter.mp h) id
  have htT : t ∈ T := Finset.mem_filter.mpr ⟨htS, by rwa [htidx]⟩
  have htpos := (Finset.mem_Icc.mp (hS htS)).1
  have htb := blockIndex_bounds hL htpos
  rw [htidx] at htb
  refine ⟨t, htS, ?_⟩
  have ht_score := maxScore_lower_of_tent (hTS.trans hS) htT
    (D := 3 * L) (R := (R - 1) * L) ?_
  apply ht_score.trans
  apply maxScore_le_of_supersolution
  · intro x hx
    exact le_csSup (score_bdd hS x) (SplitScore.stop (hTS hx))
  · intro x y z h
    exact maxScore_progression hS ⟨hTS h.1, hTS h.2.1, hTS h.2.2.1, h.2.2.2⟩
  · exact htT
  · intro y hyT hyR
    obtain ⟨hyS, hyE⟩ := Finset.mem_filter.mp hyT
    have hypos := (Finset.mem_Icc.mp (hS hyS)).1
    let b := blockIndex L y
    have hyb : b * L < y + L ∧ y ≤ b * L := blockIndex_bounds hL hypos
    obtain ⟨hyl, hyr⟩ := abs_lt.mp hyR
    have hyl' : t < y + (R - 1) * L := by
      exact_mod_cast (show (t : ℝ) < y + ↑((R - 1) * L) by linarith)
    have hyr' : y < t + (R - 1) * L := by
      exact_mod_cast (show (y : ℝ) < t + ↑((R - 1) * L) by linarith)
    have hrL : (R - 1) * L + L = R * L := by
      rw [← Nat.succ_mul, show (R - 1).succ = R by omega]
    have hb : Near b := by
      constructor
      · apply (Nat.mul_lt_mul_right hL).mp
        rw [Nat.add_mul]
        omega
      · apply (Nat.mul_lt_mul_right hL).mp
        rw [Nat.add_mul]
        omega
    change y ∉ E b at hyE
    have hdata := (hex b hb).choose_spec.2 y rfl (by simpa only [E, dif_pos hb] using hyE)
    obtain ⟨a, c, P, hover, hP, hpair⟩ := hdata
    obtain ⟨x, hxP, hxE, hzE⟩ := exists_pair_avoiding_block_exceptions hE hP hpair
    obtain ⟨hxS, hzS, hxy, hxidx, _, hzidx⟩ := hpair x hxP
    let z := 2 * y - x
    have hxT : x ∈ T := Finset.mem_filter.mpr ⟨hxS, hxE⟩
    have hzT : z ∈ T := Finset.mem_filter.mpr ⟨hzS, hzE⟩
    have hmid : x + z = y + y := by dsimp [z]; omega
    have hyz : y < z := by omega
    refine ⟨x, z, ⟨hxT, hyT, hzT, hxy, hyz, hmid⟩, ?_⟩
    have hxb := blockIndex_bounds hL (Finset.mem_Icc.mp (hS hxS)).1
    have hzb := blockIndex_bounds hL (Finset.mem_Icc.mp (hS hzS)).1
    change blockIndex L z * L < z + L ∧ z ≤ blockIndex L z * L at hzb
    rw [hxidx] at hxb
    rcases hover with hover | hover
    · left
      have hmul := Nat.mul_le_mul_right L (show blockIndex L z ≤ p + 2 by
        change blockIndex L z ≤ c + 1 at hzidx
        omega)
      rw [Nat.add_mul] at hmul
      change z ≤ t + 3 * L
      omega
    · right
      have hmul := Nat.mul_le_mul_right L hover
      rw [Nat.add_mul, one_mul] at hmul
      omega

end OMA.Behrend

section

open Finset
open scoped BigOperators Classical

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos138.erdos_138.variants.upper.R1.H2.R2.H2.lean (@kaceymon)
namespace OMA.Erdos138H2Roth

open Real

/-- Translating a window of integers: the shifted window covers the support. -/
lemma shift_sum {β : Type*} [AddCommMonoid β] (H : ℤ → β) (N : ℕ) (L c : ℤ)
    (hc1 : 1 ≤ c) (hcL : c ≤ L) (hH : ∀ y, y ∉ Icc (1:ℤ) N → H y = 0) :
    ∑ a ∈ Ico (-L) (N:ℤ), H (a + c) = ∑ y ∈ Icc (1:ℤ) N, H y := by
  have h1 : ∑ a ∈ Ico (-L) (N:ℤ), H (a + c) = ∑ y ∈ Ico (-L + c) (N + c), H y := by
    rw [← map_add_right_Ico, sum_map]; rfl
  rw [h1]
  symm
  apply sum_subset
  · intro y hy; simp only [mem_Icc, mem_Ico] at *; omega
  · intro y _ hy; exact hH y hy

lemma sum_zmod_val (P : ℕ) [NeZero P] {β : Type*} [AddCommMonoid β] (h : ℕ → β) :
    ∑ x : ZMod P, h x.val = ∑ y ∈ range P, h y := by
  rcases P with _ | n
  · exact absurd rfl (NeZero.ne 0)
  · exact Fin.sum_univ_eq_sum_range h (n+1)

lemma range_to_Icc {β : Type*} [AddCommMonoid β] (K : ℤ → β) (N P : ℕ) (hNP : N < P)
    (hK : ∀ y, y ∉ Icc (1:ℤ) N → K y = 0) :
    ∑ y ∈ range P, K (y : ℤ) = ∑ y ∈ Icc (1:ℤ) N, K y := by
  have : ∑ y ∈ range P, K (y : ℤ) = ∑ y ∈ (range P).map Nat.castEmbedding, K y := by
    rw [sum_map]; rfl
  rw [this]
  symm
  apply sum_subset
  · intro y hy
    simp only [mem_Icc] at hy
    simp only [mem_map, mem_range, Nat.castEmbedding_apply]
    exact ⟨y.toNat, by omega, by omega⟩
  · intro y _ hy; exact hK y hy

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos138.erdos_138.variants.upper.R1.H2.R2.H2.lean (@kaceymon)
theorem roth_increment :
  ∀ (N P : ℕ) [NeZero P] (η : ℝ), 0 < N → 2*N < P → 0 < η → η ≤ 1/64 →
    (64/η)^8 ≤ (N : ℝ) → ∀ A : Finset ℕ, A ⊆ Icc 1 N →
    let δ : ℝ := (A.card : ℝ) / N
    let f (x : ZMod P) : ℝ := (if x.val ∈ A then 1 else 0) - δ * (if x.val ∈ Icc 1 N then 1 else 0)
    (∃ ξ : ZMod P, 4*η ≤ ‖ZMod.dft (fun x => (f x : ℂ)) ξ / (P : ℂ)‖) →
    ∃ a d M : ℕ, 1 ≤ d ∧ 1 ≤ M ∧ (N : ℝ)^η ≤ (M : ℝ) ∧
      (∀ i ∈ Icc 1 M, a + i*d ∈ Icc 1 N) ∧
      (δ+η)*(M : ℝ) ≤ (((Icc 1 M).filter fun i => a+i*d ∈ A).card : ℝ) := by
  intro N P _ η hN hP hη hη64 hNη A hA δ f hxi
  obtain ⟨ξ, hξ⟩ := hxi
  -- basic real facts
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0:ℝ) < N := by linarith
  have hAcard : (A.card : ℝ) ≤ N := by
    have := card_le_card hA; simp at this; exact_mod_cast this
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 := by
    show (A.card : ℝ) / N ≤ 1
    rw [div_le_one hNpos]; exact hAcard
  have hδN : δ * N = A.card := by
    show (A.card : ℝ) / N * N = A.card
    field_simp
  -- the integer-indexed balanced function
  set A' : Finset ℤ := A.map Nat.castEmbedding with hA'
  have hA'sub : ∀ y ∈ A', y ∈ Icc (1:ℤ) N := by
    intro y hy
    simp only [hA', mem_map, Nat.castEmbedding_apply] at hy
    obtain ⟨n, hn, rfl⟩ := hy
    have := hA hn
    simp only [mem_Icc] at this ⊢
    omega
  let G : ℤ → ℝ := fun y => (if y ∈ A' then 1 else 0) - δ * (if y ∈ Icc (1:ℤ) N then 1 else 0)
  have hGsupp : ∀ y, y ∉ Icc (1:ℤ) N → G y = 0 := by
    intro y hy
    have : y ∉ A' := fun h => hy (hA'sub y h)
    simp only [G, if_neg this, if_neg hy]; ring
  have hGabs : ∀ y, |G y| ≤ 1 := by
    intro y
    by_cases h1 : y ∈ A'
    · have h2 := hA'sub y h1
      simp only [G, h1, h2, if_true]
      rw [abs_le]; constructor <;> linarith
    · simp only [G, h1, if_false]
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hGle : ∀ y, G y ≤ 1 := fun y => (abs_le.mp (hGabs y)).2
  have hGsum : ∑ y ∈ Icc (1:ℤ) N, G y = 0 := by
    simp only [G, sum_sub_distrib, ← mul_sum, sum_boole]
    have e1 : (Icc (1:ℤ) N).filter (fun y => y ∈ A') = A' := by
      ext y; simp only [mem_filter]; constructor
      · exact fun h => h.2
      · exact fun h => ⟨hA'sub y h, h⟩
    have e2 : (Icc (1:ℤ) N).filter (fun y => y ∈ Icc (1:ℤ) N) = Icc (1:ℤ) N := by
      ext y; simp
    rw [e1, e2, Int.card_Icc, hA', card_map]
    simp only [add_sub_cancel_right, Int.toNat_natCast]
    linarith
  -- phases
  set α : ℝ := (ξ.val : ℝ) / P with hα
  let θ : ℤ → ℝ := fun y => -(2 * π * ((y : ℝ) * α))
  let E : ℤ → ℂ := fun y => Complex.exp (Complex.I * (θ y : ℂ))
  have hEnorm : ∀ y, ‖E y‖ = 1 := fun y => Complex.norm_exp_I_mul_ofReal _
  have hEadd : ∀ a b, E (a + b) = E a * E b := by
    intro a b
    simp only [E, θ, ← Complex.exp_add]
    congr 1
    push_cast; ring
  -- the Fourier coefficient as an integer sum
  set F : ℂ := ∑ y ∈ Icc (1:ℤ) N, (G y : ℂ) * E y with hF
  have hP0 : 0 < P := by omega
  have hPpos : (0:ℝ) < P := by exact_mod_cast hP0
  have hdft : ZMod.dft (fun x => (f x : ℂ)) ξ = F := by
    rw [ZMod.dft_apply]
    have hterm : ∀ x : ZMod P, ZMod.stdAddChar (-(x * ξ)) • (f x : ℂ) =
        (G (x.val : ℤ) : ℂ) * E (x.val : ℤ) := by
      intro x
      have hfx : f x = G (x.val : ℤ) := by
        have i1 : (x.val ∈ A) ↔ ((x.val : ℤ) ∈ A') := by
          simp only [hA', mem_map, Nat.castEmbedding_apply, Nat.cast_inj, exists_eq_right]
        have i2 : (x.val ∈ Icc 1 N) ↔ ((x.val : ℤ) ∈ Icc (1:ℤ) N) := by
          simp only [mem_Icc]; omega
        simp only [f, G]
        rw [if_congr i1 rfl rfl, if_congr i2 rfl rfl]
      have hch : (ZMod.stdAddChar (-(x * ξ)) : ℂ) = E (x.val : ℤ) := by
        have hc : -(x * ξ) = (((-((x.val : ℤ) * (ξ.val : ℤ))) : ℤ) : ZMod P) := by
          push_cast
          simp
        rw [ZMod.stdAddChar_apply, hc, ZMod.toCircle_intCast]
        simp only [E, θ, hα]
        congr 1
        have : (P : ℂ) ≠ 0 := by exact_mod_cast hPpos.ne'
        push_cast
        field_simp
      rw [smul_eq_mul, hch, hfx, mul_comm]
    rw [Finset.sum_congr rfl (fun x _ => hterm x)]
    rw [sum_zmod_val P (fun y => (G (y : ℤ) : ℂ) * E (y : ℤ))]
    exact range_to_Icc (fun y => (G y : ℂ) * E y) N P (by omega)
      (fun y hy => by simp [hGsupp y hy])
  have hFbig : 8 * η * N ≤ ‖F‖ := by
    rw [hdft, norm_div, Complex.norm_natCast] at hξ
    rw [le_div_iff₀ hPpos] at hξ
    have : (2 * N : ℝ) < P := by exact_mod_cast hP
    nlinarith
  -- Dirichlet approximation
  set Q : ℕ := Nat.sqrt N with hQdef
  have hQpos : 0 < Q := Nat.sqrt_pos.mpr hN
  obtain ⟨j, k, hk0, hkQ, hkα⟩ := Real.exists_int_int_abs_mul_sub_le α hQpos
  obtain ⟨q, hqk⟩ : ∃ q : ℕ, (q : ℤ) = k := ⟨k.toNat, Int.toNat_of_nonneg hk0.le⟩
  have hq1 : 1 ≤ q := by omega
  have hqQ : q ≤ Q := by omega
  set s : ℝ := Real.sqrt N with hs
  have hs2 : s * s = N := Real.mul_self_sqrt hNpos.le
  have hs0 : 0 < s := Real.sqrt_pos.mpr hNpos
  have hQs : (Q : ℝ) ≤ s := Real.nat_sqrt_le_real_sqrt
  have hsQ : s < Q + 1 := Real.real_sqrt_lt_nat_sqrt_succ
  have hqs : (q:ℝ) ≤ s := le_trans (by exact_mod_cast hqQ) hQs
  have hkαq : |(q:ℝ) * α - j| ≤ 1 / (Q + 1) := by
    have : ((k:ℤ):ℝ) = (q:ℝ) := by rw [← hqk, Int.cast_natCast]
    rw [← this]; exact hkα
  -- the progression length
  set M : ℕ := ⌊η * s / 2⌋₊ with hMdef
  have hMle : (M:ℝ) ≤ η * s / 2 := Nat.floor_le (by positivity)
  have hMgt : η * s / 2 < M + 1 := Nat.lt_floor_add_one _
  set u : ℝ := (N:ℝ) ^ ((1:ℝ)/8) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hNpos _
  have hu8 : u ^ 8 = N := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
  have hu1 : 1 ≤ u := Real.one_le_rpow hNr (by norm_num)
  have hsu : s = u ^ 4 := by
    rw [hs, ← hu8, show u ^ 8 = (u ^ 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hηu : 64 ≤ η * u := by
    have h := Real.rpow_le_rpow (by positivity) hNη (by norm_num : (0:ℝ) ≤ 1/8)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h
    norm_num at h
    rw [div_le_iff₀ hη] at h
    linarith
  have hNηu : (N:ℝ) ^ η ≤ u := by
    rw [hu]; exact Real.rpow_le_rpow_of_exponent_le hNr (by linarith)
  have hbigM : 32 * u ^ 3 ≤ η * s / 2 := by
    rw [hsu]
    have : 64 * u ^ 3 ≤ η * u * u ^ 3 := mul_le_mul_of_nonneg_right hηu (by positivity)
    have e : η * u ^ 4 = η * u * u ^ 3 := by ring
    linarith
  have hu3 : u ≤ u ^ 3 := by
    have h2 : 1 ≤ u ^ 2 := one_le_pow₀ hu1
    have : u * 1 ≤ u * u ^ 2 := mul_le_mul_of_nonneg_left h2 hu0.le
    have e : u * u ^ 2 = u ^ 3 := by ring
    linarith
  have hNηM : (N:ℝ) ^ η ≤ M := by linarith
  have hM1 : 1 ≤ M := by
    have : (1:ℝ) ≤ M := by linarith
    exact_mod_cast this
  have hMpos : (0:ℝ) < M := by exact_mod_cast hM1
  -- windows of translates
  obtain ⟨L, hL⟩ : ∃ L : ℤ, L = (q:ℤ) * M := ⟨_, rfl⟩
  have hLr : (L:ℝ) = (q:ℝ) * M := by rw [hL]; push_cast; ring
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  set X : Finset ℤ := Ico (-L) (N:ℤ) with hX
  let S : ℤ → ℝ := fun a => ∑ i ∈ Icc 1 M, G (a + (i:ℤ) * q)
  have hc1 : ∀ i ∈ Icc 1 M, (1:ℤ) ≤ (i:ℤ) * q := by
    intro i hi
    have h1 : (1:ℤ) ≤ i := by exact_mod_cast (mem_Icc.mp hi).1
    have h2 : (1:ℤ) ≤ q := by exact_mod_cast hq1
    calc (1:ℤ) = 1 * 1 := by norm_num
      _ ≤ (i:ℤ) * q := mul_le_mul h1 h2 (by norm_num) (by positivity)
  have hcL : ∀ i ∈ Icc 1 M, (i:ℤ) * q ≤ L := by
    intro i hi
    have h1 : (i:ℤ) ≤ M := by exact_mod_cast (mem_Icc.mp hi).2
    have h2 : (0:ℤ) ≤ q := by positivity
    rw [hL, mul_comm (q:ℤ)]; exact mul_le_mul_of_nonneg_right h1 h2
  have hqM : (q:ℝ) * M ≤ η * N / 2 := by
    calc (q:ℝ) * M ≤ s * (η * s / 2) := mul_le_mul hqs hMle (by positivity) hs0.le
      _ = η * N / 2 := by rw [← hs2]; ring
  have hNM : (N:ℝ) * M / (Q + 1) ≤ η * N / 2 := by
    have hQ1 : (0:ℝ) < Q + 1 := by positivity
    rw [div_le_iff₀ hQ1]
    have : (N:ℝ) * M ≤ s * (Q + 1) * M := by
      apply mul_le_mul_of_nonneg_right _ hMpos.le
      rw [← hs2]; exact mul_le_mul_of_nonneg_left hsQ.le hs0.le
    have h2 : s * M ≤ η * N / 2 := by
      calc s * M ≤ s * (η * s / 2) := mul_le_mul_of_nonneg_left hMle hs0.le
        _ = η * N / 2 := by rw [← hs2]; ring
    nlinarith
  have hS_sum : ∑ a ∈ X, S a = 0 := by
    simp only [S]
    rw [sum_comm]
    apply sum_eq_zero
    intro i hi
    rw [shift_sum G N L _ (hc1 i hi) (hcL i hi) hGsupp, hGsum]
  have havg : (M : ℂ) * F =
      ∑ i ∈ Icc 1 M, ∑ a ∈ X, (G (a + (i:ℤ)*q) : ℂ) * E (a + (i:ℤ)*q) := by
    have : ∀ i ∈ Icc 1 M, ∑ a ∈ X, (G (a + (i:ℤ)*q) : ℂ) * E (a + (i:ℤ)*q) = F := by
      intro i hi
      exact shift_sum (fun y => (G y : ℂ) * E y) N L _ (hc1 i hi) (hcL i hi)
        (fun y hy => by simp [hGsupp y hy])
    rw [sum_congr rfl this, sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
  have hsplit : ∑ i ∈ Icc 1 M, ∑ a ∈ X, (G (a + (i:ℤ)*q) : ℂ) * E (a + (i:ℤ)*q) =
      ∑ a ∈ X, E a * (S a : ℂ) +
        ∑ i ∈ Icc 1 M, ∑ a ∈ X, (G (a + (i:ℤ)*q) : ℂ) * E a * (E ((i:ℤ)*q) - 1) := by
    have e1 : ∀ (i : ℕ) (a : ℤ), (G (a + (i:ℤ)*q) : ℂ) * E (a + (i:ℤ)*q) =
        (G (a + (i:ℤ)*q) : ℂ) * E a + (G (a + (i:ℤ)*q) : ℂ) * E a * (E ((i:ℤ)*q) - 1) := by
      intro i a; rw [hEadd]; ring
    simp only [e1, sum_add_distrib]
    congr 1
    rw [sum_comm]
    apply sum_congr rfl; intro a _
    simp only [S]; push_cast; rw [mul_sum]; apply sum_congr rfl; intro i _; ring
  have hphase : ∀ i ∈ Icc 1 M, ‖E ((i:ℤ)*q) - 1‖ ≤ 2 * π * M / (Q + 1) := by
    intro i hi
    have hiM : (i:ℝ) ≤ M := by exact_mod_cast (mem_Icc.mp hi).2
    have hE : E ((i:ℤ)*q) =
        Complex.exp (Complex.I * ((-(2 * π * (i * ((q:ℝ) * α - j)))) : ℝ)) := by
      simp only [E, θ]
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨-((i:ℤ) * j), ?_⟩
      push_cast; ring
    rw [hE]
    refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
    rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos Real.pi_pos,
      Nat.abs_cast]
    calc 2 * π * (i * |(q:ℝ) * α - j|) ≤ 2 * π * (M * (1 / (Q + 1))) := by gcongr
      _ = 2 * π * M / (Q + 1) := by ring
  have hbound : (M:ℝ) * ‖F‖ ≤ ∑ a ∈ X, |S a| + M * (N * (2 * π * M / (Q + 1))) := by
    have h1 : (M:ℝ) * ‖F‖ = ‖(M:ℂ) * F‖ := by rw [norm_mul, Complex.norm_natCast]
    rw [h1, havg, hsplit]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans (le_of_eq ?_)
      apply sum_congr rfl; intro a _
      rw [norm_mul, hEnorm, one_mul, Complex.norm_real, Real.norm_eq_abs]
    · refine (norm_sum_le _ _).trans ?_
      have : ∀ i ∈ Icc 1 M, ‖∑ a ∈ X, (G (a + (i:ℤ)*q) : ℂ) * E a * (E ((i:ℤ)*q) - 1)‖ ≤
          N * (2 * π * M / (Q + 1)) := by
        intro i hi
        refine (norm_sum_le _ _).trans ?_
        calc ∑ a ∈ X, ‖(G (a + (i:ℤ)*q) : ℂ) * E a * (E ((i:ℤ)*q) - 1)‖
            ≤ ∑ a ∈ X, |G (a + (i:ℤ)*q)| * (2 * π * M / (Q + 1)) := by
              apply sum_le_sum; intro a _
              rw [norm_mul, norm_mul, hEnorm, mul_one, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left (hphase i hi) (abs_nonneg _)
          _ = (∑ y ∈ Icc (1:ℤ) N, |G y|) * (2 * π * M / (Q + 1)) := by
              rw [← sum_mul, shift_sum (fun y => |G y|) N L _ (hc1 i hi) (hcL i hi)
                (fun y hy => by simp [hGsupp y hy])]
          _ ≤ N * (2 * π * M / (Q + 1)) := by
              gcongr
              calc ∑ y ∈ Icc (1:ℤ) N, |G y| ≤ ∑ y ∈ Icc (1:ℤ) N, (1:ℝ) :=
                    sum_le_sum (fun y _ => hGabs y)
                _ = N := by simp [Int.card_Icc]
      refine (sum_le_sum this).trans (le_of_eq ?_)
      rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
  have key : ∃ a ∈ X, 0 ≤ a ∧ a + L ≤ N ∧ η * M ≤ S a := by
    by_contra hno
    push Not at hno
    have hSle : ∀ a, S a ≤ M := by
      intro a
      calc S a ≤ ∑ i ∈ Icc 1 M, (1:ℝ) := sum_le_sum (fun i _ => hGle _)
        _ = M := by simp
    have hηM : 0 ≤ η * M := by positivity
    have hpos : ∀ a ∈ X, max (S a) 0 ≤
        η * M + (if 0 ≤ a ∧ a + L ≤ N then (0:ℝ) else (M:ℝ)) := by
      intro a ha
      split_ifs with hin
      · have := hno a ha hin.1 hin.2
        rw [max_le_iff]; constructor <;> linarith
      · rw [max_le_iff]; constructor <;> linarith [hSle a]
    have habs : ∑ a ∈ X, |S a| = 2 * ∑ a ∈ X, max (S a) 0 := by
      have : ∀ a, |S a| = 2 * max (S a) 0 - S a := by
        intro a; rcases le_total 0 (S a) with h | h
        · rw [abs_of_nonneg h, max_eq_left h]; ring
        · rw [abs_of_nonpos h, max_eq_right h]; ring
      simp only [this, sum_sub_distrib, ← mul_sum, hS_sum, sub_zero]
    have hcardX : (X.card : ℝ) = N + q * M := by
      rw [hX, Int.card_Ico]
      have : ((N:ℤ) - -L).toNat = N + L.toNat := by omega
      rw [this]; push_cast
      rw [show ((L.toNat : ℕ) : ℝ) = (L : ℝ) by
        rw [show ((L.toNat : ℕ) : ℝ) = (((L.toNat : ℕ) : ℤ) : ℝ) by push_cast; rfl,
          Int.toNat_of_nonneg hL0], hLr]
    have hcount : ∑ a ∈ X, (if 0 ≤ a ∧ a + L ≤ N then (0:ℝ) else (M:ℝ)) ≤ 2 * (q * M) * M := by
      rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul]
      have hsub : X.filter (fun a => ¬ (0 ≤ a ∧ a + L ≤ N)) ⊆ Ico (-L) 0 ∪ Ico ((N:ℤ) - L + 1) N := by
        intro a ha
        simp only [hX, mem_filter, mem_Ico, mem_union] at ha ⊢
        omega
      have hc := (card_le_card hsub).trans (card_union_le _ _)
      rw [Int.card_Ico, Int.card_Ico] at hc
      have hc' : (X.filter (fun a => ¬ (0 ≤ a ∧ a + L ≤ N))).card ≤ 2 * L.toNat := by omega
      have hc'' : ((X.filter (fun a => ¬ (0 ≤ a ∧ a + L ≤ N))).card : ℝ) ≤ 2 * (q * M) := by
        have : (((X.filter (fun a => ¬ (0 ≤ a ∧ a + L ≤ N))).card : ℤ) : ℝ) ≤ ((2 * L : ℤ) : ℝ) := by
          exact_mod_cast (show ((X.filter (fun a => ¬ (0 ≤ a ∧ a + L ≤ N))).card : ℤ) ≤ 2 * L by omega)
        push_cast at this; rw [hLr] at this; exact this
      exact mul_le_mul_of_nonneg_right hc'' hMpos.le
    have hsumpos : ∑ a ∈ X, max (S a) 0 ≤ X.card * (η * M) + 2 * (q * M) * M := by
      calc ∑ a ∈ X, max (S a) 0
          ≤ ∑ a ∈ X, (η * M + (if 0 ≤ a ∧ a + L ≤ N then (0:ℝ) else (M:ℝ))) := sum_le_sum hpos
        _ = X.card * (η * M) + ∑ a ∈ X, (if 0 ≤ a ∧ a + L ≤ N then (0:ℝ) else (M:ℝ)) := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul]
        _ ≤ _ := by linarith [hcount]
    rw [habs] at hbound
    rw [hcardX] at hsumpos
    -- arithmetic contradiction
    have p0 : (M:ℝ) * (8 * η * N) ≤ M * ‖F‖ := mul_le_mul_of_nonneg_left hFbig hMpos.le
    have p1 : (q:ℝ) * M * M ≤ η * N / 2 * M := mul_le_mul_of_nonneg_right hqM hMpos.le
    have p2 : η * ((q:ℝ) * M * M) ≤ η * (η * N / 2 * M) := mul_le_mul_of_nonneg_left p1 hη.le
    have p3 : (M:ℝ) * (N * (2 * π * M / (Q + 1))) = 2 * π * M * (N * M / (Q + 1)) := by ring
    have p4 : 2 * π * M * (N * M / (Q + 1)) ≤ 2 * π * M * (η * N / 2) :=
      mul_le_mul_of_nonneg_left hNM (by positivity)
    have p5 : π * (M * (η * N)) ≤ 3.15 * (M * (η * N)) :=
      mul_le_mul_of_nonneg_right Real.pi_lt_d2.le (by positivity)
    have p6 : η * (η * N / 2 * M) ≤ (1/64) * (η * N / 2 * M) :=
      mul_le_mul_of_nonneg_right hη64 (by positivity)
    have p7 : 0 < M * (η * N) := by positivity
    linarith
  obtain ⟨a, haX, ha0, haL, haS⟩ := key
  have hta : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg ha0
  have hmemI : ∀ i ∈ Icc 1 M, a + (i:ℤ) * q ∈ Icc (1:ℤ) N := by
    intro i hi
    have := hc1 i hi; have := hcL i hi
    rw [mem_Icc]; constructor <;> linarith
  refine ⟨a.toNat, q, M, hq1, hM1, hNηM, ?_, ?_⟩
  · intro i hi
    have h := hmemI i hi
    rw [mem_Icc] at h ⊢
    have e : (((a.toNat + i * q : ℕ)) : ℤ) = a + (i:ℤ) * q := by push_cast; rw [hta]
    constructor <;> omega
  · have hSa : S a = (((Icc 1 M).filter fun i => a.toNat + i*q ∈ A).card : ℝ) - δ * M := by
      simp only [S]
      have : ∀ i ∈ Icc 1 M, G (a + (i:ℤ)*q) = (if a.toNat + i*q ∈ A then 1 else 0) - δ := by
        intro i hi
        have hiff : (a + (i:ℤ)*q ∈ A') ↔ (a.toNat + i*q ∈ A) := by
          have e : a + (i:ℤ)*q = ((a.toNat + i*q : ℕ) : ℤ) := by push_cast; rw [hta]
          rw [e]
          simp only [hA', mem_map, Nat.castEmbedding_apply, Nat.cast_inj, exists_eq_right]
        simp only [G, if_pos (hmemI i hi), mul_one]
        rw [if_congr hiff rfl rfl]
      rw [sum_congr rfl this, sum_sub_distrib, sum_boole, sum_const, Nat.card_Icc]
      simp [mul_comm]
    have : η * M ≤ (((Icc 1 M).filter fun i => a.toNat + i*q ∈ A).card : ℝ) - δ * M := hSa ▸ haS
    linarith

end OMA.Erdos138H2Roth

end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos344.erdos_344.variants.sqrt_two.R1.H2.lean#L1315
namespace Erdos254.ZModParseval

open Finset AddChar
open scoped BigOperators ComplexConjugate
open ZMod

noncomputable section

variable {N : ℕ} [NeZero N]

private lemma character_sum (t : ZMod N) :
    ∑ k : ZMod N, stdAddChar (t * k) = if t = 0 then (N : ℂ) else 0 := by
  split_ifs with h
  · simp [h]
  · exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar N h)

/-- Parseval's identity for the unnormalized DFT on `ZMod N`. -/
theorem dft_energy (Φ : ZMod N → ℂ) :
    ∑ k : ZMod N, starRingEnd ℂ (𝓕 Φ k) * 𝓕 Φ k =
      (N : ℂ) * ∑ j : ZMod N, starRingEnd ℂ (Φ j) * Φ j := by
  simp only [dft_apply, map_sum, map_mul, smul_eq_mul]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hchar (x y i : ZMod N) :
      starRingEnd ℂ (stdAddChar (-(y * x))) * stdAddChar (-(i * x)) =
        stdAddChar ((y - i) * x) := by
    rw [← inv_apply_eq_conj, ← map_neg_eq_inv, ← map_add_eq_mul]
    congr 1
    ring
  have hinner (y i : ZMod N) :
      (∑ x : ZMod N,
        starRingEnd ℂ (stdAddChar (-(y * x))) * starRingEnd ℂ (Φ y) *
          (stdAddChar (-(i * x)) * Φ i)) =
        if y = i then (N : ℂ) * (starRingEnd ℂ (Φ y) * Φ i) else 0 := by
    calc
      _ = ∑ x : ZMod N, (starRingEnd ℂ (Φ y) * Φ i) *
          (starRingEnd ℂ (stdAddChar (-(y * x))) * stdAddChar (-(i * x))) := by
        apply Finset.sum_congr rfl
        intro x hx
        ring
      _ = (starRingEnd ℂ (Φ y) * Φ i) *
          ∑ x : ZMod N, stdAddChar ((y - i) * x) := by
        simp_rw [hchar]
        rw [Finset.mul_sum]
      _ = (starRingEnd ℂ (Φ y) * Φ i) *
          (if y - i = 0 then (N : ℂ) else 0) := by
        rw [character_sum]
      _ = if y = i then (N : ℂ) * (starRingEnd ℂ (Φ y) * Φ i) else 0 := by
        simp only [sub_eq_zero]
        by_cases h : y = i <;> simp [h, mul_comm]
  have hswap (y : ZMod N) :
      (∑ x : ZMod N, ∑ i : ZMod N,
        starRingEnd ℂ (stdAddChar (-(y * x))) * starRingEnd ℂ (Φ y) *
          (stdAddChar (-(i * x)) * Φ i)) =
      ∑ i : ZMod N,
        if y = i then (N : ℂ) * (starRingEnd ℂ (Φ y) * Φ i) else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    exact hinner y i
  simp_rw [hswap]
  simp

/-- Real norm-squared form of Parseval. -/
theorem sum_norm_sq_dft (Φ : ZMod N → ℂ) :
    ∑ k : ZMod N, ‖𝓕 Φ k‖ ^ 2 =
      (N : ℝ) * ∑ j : ZMod N, ‖Φ j‖ ^ 2 := by
  have h := congrArg Complex.re (dft_energy Φ)
  simp only [mul_comm, Complex.mul_conj,
    Complex.normSq_eq_norm_sq] at h
  norm_cast at h

end

end Erdos254.ZModParseval

namespace OMA.Behrend

open scoped BigOperators

private def cyclicConv {n : ℕ} [NeZero n] (f g : ZMod n → ℂ) (s : ZMod n) : ℂ :=
  ∑ u, f u * g (s - u)

private theorem dft_cyclicConv {n : ℕ} [NeZero n] (f g : ZMod n → ℂ) (ξ : ZMod n) :
    ZMod.dft (cyclicConv f g) ξ = ZMod.dft f ξ * ZMod.dft g ξ := by
  simp only [ZMod.dft_apply, cyclicConv, smul_eq_mul]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  symm
  refine Fintype.sum_equiv (Equiv.addLeft u) _ _ ?_
  intro v
  change ZMod.stdAddChar (-(u * ξ)) * f u * (ZMod.stdAddChar (-(v * ξ)) * g v) =
    ZMod.stdAddChar (-((u + v) * ξ)) * (f u * g (u + v - u))
  rw [show u + v - u = v by abel, add_mul, neg_add, AddChar.map_add_eq_mul]
  ring

private theorem sum_sq_cyclicConv_le {n : ℕ} [NeZero n] {f g : ZMod n → ℂ} {A : ℝ}
    (_hA : 0 ≤ A) (hf : ∀ ξ, ‖ZMod.dft f ξ‖ ≤ A) (hg : ∀ x, ‖g x‖ ≤ 1) :
    ∑ s, ‖cyclicConv f g s‖ ^ 2 ≤ A ^ 2 * n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  apply le_of_mul_le_mul_left _ hn
  rw [← Erdos254.ZModParseval.sum_norm_sq_dft, ← mul_left_comm]
  calc
    ∑ ξ, ‖ZMod.dft (cyclicConv f g) ξ‖ ^ 2
        ≤ ∑ ξ, A ^ 2 * ‖ZMod.dft g ξ‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro ξ _
      rw [dft_cyclicConv, norm_mul, mul_pow]
      gcongr
      exact hf ξ
    _ = A ^ 2 * (n * ∑ x, ‖g x‖ ^ 2) := by
      rw [← Finset.mul_sum, Erdos254.ZModParseval.sum_norm_sq_dft]
    _ ≤ A ^ 2 * (n * n) := by
      gcongr
      calc
        ∑ x : ZMod n, ‖g x‖ ^ 2 ≤ ∑ _x : ZMod n, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro x _
          simpa using (pow_le_pow_left₀ (norm_nonneg _) (hg x) 2)
        _ = n := by simp

private theorem cyclicConv_comm {n : ℕ} [NeZero n] (f g : ZMod n → ℂ) (s : ZMod n) :
    cyclicConv f g s = cyclicConv g f s := by
  unfold cyclicConv
  let e : ZMod n ≃ ZMod n := (Equiv.neg (ZMod n)).trans (Equiv.addLeft s)
  refine Fintype.sum_equiv e _ _ ?_
  intro x
  change f x * g (s - x) = g (s + -x) * f (s - (s + -x))
  rw [show s - (s + -x) = x by abel, sub_eq_add_neg, mul_comm]

private theorem cyclicConv_sub_left {n : ℕ} [NeZero n]
    (f g h : ZMod n → ℂ) (s : ZMod n) :
    cyclicConv (f - g) h s = cyclicConv f h s - cyclicConv g h s := by
  simp [cyclicConv, sub_mul, Finset.sum_sub_distrib]

private theorem sum_sq_cyclicConv_sub_le {n : ℕ} [NeZero n]
    {f g f' g' : ZMod n → ℂ} {A : ℝ} (hA : 0 ≤ A)
    (hf : ∀ ξ, ‖ZMod.dft (f - f') ξ‖ ≤ A)
    (hg : ∀ ξ, ‖ZMod.dft (g - g') ξ‖ ≤ A)
    (hg1 : ∀ x, ‖g x‖ ≤ 1) (hf1 : ∀ x, ‖f' x‖ ≤ 1) :
    ∑ s, ‖cyclicConv f g s - cyclicConv f' g' s‖ ^ 2 ≤ 4 * A ^ 2 * n := by
  have hsplit (s : ZMod n) : cyclicConv f g s - cyclicConv f' g' s =
      cyclicConv (f - f') g s + cyclicConv (g - g') f' s := by
    rw [cyclicConv_sub_left, cyclicConv_sub_left,
      cyclicConv_comm g f', cyclicConv_comm g' f']
    ring
  calc
    _ ≤ ∑ s, (2 * ‖cyclicConv (f - f') g s‖ ^ 2 +
        2 * ‖cyclicConv (g - g') f' s‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro s _
      rw [hsplit]
      have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le
        (cyclicConv (f - f') g s) (cyclicConv (g - g') f' s)) 2
      nlinarith [sq_nonneg (‖cyclicConv (f - f') g s‖ - ‖cyclicConv (g - g') f' s‖)]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      linarith [sum_sq_cyclicConv_le hA hf hg1, sum_sq_cyclicConv_le hA hg hf1]

end OMA.Behrend

namespace OMA.Behrend

open scoped BigOperators

noncomputable def cyclicIndicator (n : ℕ) (A : Finset ℕ) (x : ZMod n) : ℂ :=
  if x.val ∈ A then 1 else 0

private theorem cyclicConv_indicator_eq {n L : ℕ} [NeZero n] (hn : 3 * L < n)
    {A B : Finset ℕ} (hA : A ⊆ Finset.Icc 1 L) {r : ℕ} (hr : r ∈ Finset.Icc 1 L) :
    cyclicConv (cyclicIndicator n A) (cyclicIndicator n B) ((L + 2 * r : ℕ) : ZMod n) =
      ((A.filter fun u => L + 2 * r - u ∈ B).card : ℂ) := by
  classical
  have hs : L + 2 * r < n := by have := Finset.mem_Icc.mp hr; omega
  rw [cyclicConv, ← Finset.sum_subset (Finset.subset_univ
    (A.image fun u : ℕ => (u : ZMod n))) (fun x _ hx => ?_)]
  · rw [Finset.sum_image]
    · calc
        _ = ∑ u ∈ A, (if L + 2 * r - u ∈ B then 1 else 0 : ℂ) := by
          apply Finset.sum_congr rfl
          intro u hu
          have huL := (Finset.mem_Icc.mp (hA hu)).2
          have hun : u < n := by omega
          have heq : ((L + 2 * r : ℕ) : ZMod n) - (u : ZMod n) =
              ((L + 2 * r - u : ℕ) : ZMod n) := by
            rw [Nat.cast_sub (by omega)]
          rw [heq]
          simp [cyclicIndicator, ZMod.val_natCast_of_lt hun, hu,
            ZMod.val_natCast_of_lt (show L + 2 * r - u < n by omega)]
        _ = _ := by simp
    · intro u hu v hv heq
      have huL := (Finset.mem_Icc.mp (hA hu)).2
      have hvL := (Finset.mem_Icc.mp (hA hv)).2
      simpa only [ZMod.val_natCast_of_lt (show u < n by omega),
        ZMod.val_natCast_of_lt (show v < n by omega)] using congrArg ZMod.val heq
  · have hxA : x.val ∉ A := fun ha => hx (Finset.mem_image.mpr ⟨_, ha, ZMod.natCast_zmod_val x⟩)
    simp [cyclicIndicator, hxA]

private theorem window_pair_card_bound {L r : ℕ} (hr : r ∈ Finset.Icc 1 L) :
    ((Finset.Icc 1 L).filter fun u => L + 2 * r - u ∈ Finset.Icc 1 (3 * L)).card = L := by
  obtain ⟨hr1, hrL⟩ := Finset.mem_Icc.mp hr
  rw [Finset.filter_true_of_mem]
  · simp
  · intro u hu
    obtain ⟨hu1, huL⟩ := Finset.mem_Icc.mp hu
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

private theorem cyclicConv_smul_indicator {n : ℕ} [NeZero n] {A B : Finset ℕ} (a b : ℂ)
    (s : ZMod n) :
    cyclicConv (fun x => a * cyclicIndicator n A x) (fun x => b * cyclicIndicator n B x) s =
      a * b * cyclicConv (cyclicIndicator n A) (cyclicIndicator n B) s := by
  simp only [cyclicConv, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- If the two balanced windows have small Fourier coefficients, most centers
have more than four times the exception count in endpoint pairs. The asymmetric
windows have lengths L and 3L, so the uniform model has L pairs per center. -/
theorem exists_few_bad_window_centers {L k n : ℕ} [NeZero n] (hn : 3 * L < n)
    {A B : Finset ℕ} (hA : A ⊆ Finset.Icc 1 L)
    {a b U δ : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hU : 0 ≤ U)
    (hδ : 0 < δ) (hsmall : 4 * U ^ 2 * n < ((k : ℝ) + 1) * δ ^ 2)
    (hgap : 4 * (k : ℝ) + δ ≤ a * b * L)
    (hFA : ∀ ξ, ‖ZMod.dft (cyclicIndicator n A -
      fun x => (a : ℂ) * cyclicIndicator n (Finset.Icc 1 L) x) ξ‖ ≤ U)
    (hFB : ∀ ξ, ‖ZMod.dft (cyclicIndicator n B -
      fun x => (b : ℂ) * cyclicIndicator n (Finset.Icc 1 (3 * L)) x) ξ‖ ≤ U) :
    ∃ E ⊆ Finset.Icc 1 L, E.card ≤ k ∧ ∀ r ∈ Finset.Icc 1 L, r ∉ E →
      4 * k < (A.filter fun u => L + 2 * r - u ∈ B).card := by
  classical
  let left := cyclicIndicator n A
  let right := cyclicIndicator n B
  let leftMean (x : ZMod n) := (a : ℂ) * cyclicIndicator n (Finset.Icc 1 L) x
  let rightMean (x : ZMod n) := (b : ℂ) * cyclicIndicator n (Finset.Icc 1 (3 * L)) x
  let discrepancy (s : ZMod n) := ‖cyclicConv left right s - cyclicConv leftMean rightMean s‖ ^ 2
  have henergy : ∑ s, discrepancy s ≤ 4 * U ^ 2 * n := by
    apply sum_sq_cyclicConv_sub_le hU hFA hFB
    · intro x
      simp only [cyclicIndicator]
      split <;> simp
    · intro x
      simp only [cyclicIndicator]
      split <;> simp [Complex.norm_real, abs_of_nonneg ha, ha1]
  let E := (Finset.Icc 1 L).filter fun r => (A.filter fun u => L + 2 * r - u ∈ B).card ≤ 4 * k
  refine ⟨E, Finset.filter_subset _ _, ?_, ?_⟩
  · have hcost (r : ℕ) (hr : r ∈ E) : δ ^ 2 ≤ discrepancy ((L + 2 * r : ℕ) : ZMod n) := by
      obtain ⟨hr, hcount⟩ := Finset.mem_filter.mp hr
      unfold discrepancy left right leftMean rightMean
      rw [cyclicConv_indicator_eq hn hA hr, cyclicConv_smul_indicator,
        cyclicConv_indicator_eq hn (Finset.Subset.refl _) hr, window_pair_card_bound hr]
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
        ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hc : ((A.filter fun u => L + 2 * r - u ∈ B).card : ℝ) ≤ 4 * (k : ℝ) := by
        exact_mod_cast hcount
      have hdiff : δ ≤ a * b * (L : ℝ) -
          ((A.filter fun u => L + 2 * r - u ∈ B).card : ℝ) := by linarith
      have h := pow_le_pow_left₀ hδ.le hdiff 2
      nlinarith only [h]
    have hinj : Set.InjOn (fun r : ℕ => ((L + 2 * r : ℕ) : ZMod n)) (E : Set ℕ) := by
      intro r hr v hv heq
      have hrL := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hr)).1).2
      have hvL := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).1).2
      have h := congrArg ZMod.val heq
      change (((L + 2 * r : ℕ) : ZMod n)).val = (((L + 2 * v : ℕ) : ZMod n)).val at h
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h
      omega
    have hcomp : (E.card : ℝ) * δ ^ 2 ≤ ∑ s, discrepancy s := by
      calc
        _ = ∑ _r ∈ E, δ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ r ∈ E, discrepancy ((L + 2 * r : ℕ) : ZMod n) := Finset.sum_le_sum hcost
        _ = ∑ s ∈ E.image (fun r : ℕ => ((L + 2 * r : ℕ) : ZMod n)), discrepancy s :=
          (Finset.sum_image (fun _ hr _ hv heq => hinj hr hv heq)).symm
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
          intro s _ _
          exact sq_nonneg _)
    by_contra! h
    have hc : (k : ℝ) + 1 ≤ E.card := by exact_mod_cast (show k + 1 ≤ E.card by omega)
    have := (mul_le_mul_of_nonneg_right hc (sq_nonneg δ)).trans (hcomp.trans henergy)
    linarith
  · intro r hr hE
    by_contra! h
    exact hE (Finset.mem_filter.mpr ⟨hr, h⟩)

end OMA.Behrend

namespace OMA.Behrend

open scoped BigOperators

/-- The portion of a set in a translated interval, returned in local coordinates. -/
def window (S : Finset ℕ) (o L : ℕ) : Finset ℕ :=
  (Finset.Icc 1 L).filter fun j => o + j ∈ S

private theorem window_subset (S : Finset ℕ) (o L : ℕ) : window S o L ⊆ Finset.Icc 1 L :=
  Finset.filter_subset _ _

private theorem density_window_le_one {S : Finset ℕ} {o L : ℕ} (hL : 0 < L) :
    ((window S o L).card : ℝ) / L ≤ 1 := by
  apply (div_le_one (by exact_mod_cast hL)).2
  exact_mod_cast (show (window S o L).card ≤ L by
    simpa using Finset.card_le_card (window_subset S o L))

private theorem blockIndex_add {L i r : ℕ} (hL : 0 < L) (hi : 0 < i)
    (hr : r ∈ Finset.Icc 1 L) : blockIndex L ((i - 1) * L + r) = i := by
  obtain ⟨hr1, hrL⟩ := Finset.mem_Icc.mp hr
  unfold blockIndex
  rw [show (i - 1) * L + r - 1 = (r - 1) + (i - 1) * L by omega,
    Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt (show r - 1 < L by omega)]
  omega

private theorem mem_blockIndex_iff {L i x : ℕ} (hL : 0 < L) (hi0 : 0 < i) (hx : 0 < x) :
    blockIndex L x = i ↔ ∃ r ∈ Finset.Icc 1 L, (i - 1) * L + r = x := by
  constructor
  · intro hi
    let r := (x - 1) % L
    have hr := Nat.mod_lt (x - 1) hL
    have hdiv := Nat.mod_add_div (x - 1) L
    rw [Nat.mul_comm L] at hdiv
    have hd : (x - 1) / L = i - 1 := by unfold blockIndex at hi; omega
    rw [hd] at hdiv
    exact ⟨r + 1, Finset.mem_Icc.mpr ⟨by omega, by dsimp [r]; omega⟩, by dsimp [r]; omega⟩
  · rintro ⟨r, hr, rfl⟩
    exact blockIndex_add hL hi0 hr

private theorem card_window_eq_card_fiber {S : Finset ℕ} {i L : ℕ} (hL : 0 < L)
    (hi : 0 < i) (hpos : ∀ x ∈ S, 0 < x) :
    (window S ((i - 1) * L) L).card = (S.filter fun x => blockIndex L x = i).card := by
  apply Finset.card_bij (fun r _ => (i - 1) * L + r)
  · intro r hr
    obtain ⟨hr, hS⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨hS, blockIndex_add hL hi hr⟩
  · intro r _ s _ heq
    omega
  · intro x hx
    obtain ⟨hxS, hidx⟩ := Finset.mem_filter.mp hx
    obtain ⟨r, hr, heq⟩ := (mem_blockIndex_iff hL hi (hpos _ hxS)).mp hidx
    exact ⟨r, Finset.mem_filter.mpr ⟨hr, by rwa [heq]⟩, heq⟩

private theorem card_window_add (S : Finset ℕ) (o A B : ℕ) :
    (window S o (A + B)).card = (window S o A).card + (window S (o + A) B).card := by
  let W := window S o (A + B)
  change W.card = _
  rw [← Finset.card_filter_add_card_filter_not (s := W) (fun i => i ≤ A)]
  have hf : W.filter (fun i => i ≤ A) = window S o A := by
    ext i
    simp only [W, window, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun h => ⟨⟨h.1.1.1, h.2⟩, h.1.2⟩,
      fun h => ⟨⟨⟨h.1.1, by omega⟩, h.2⟩, h.1.2⟩⟩
  rw [hf]
  congr 1
  symm
  apply Finset.card_bij (fun j _ => A + j)
  · intro j hj
    simp only [W, window, Finset.mem_filter, Finset.mem_Icc] at hj ⊢
    rw [← Nat.add_assoc]
    exact ⟨⟨⟨by omega, by omega⟩, hj.2⟩, by omega⟩
  · intro i _ j _ heq
    omega
  · intro j hj
    simp only [W, window, Finset.mem_filter, Finset.mem_Icc] at hj ⊢
    exact ⟨j - A, ⟨⟨by omega, by omega⟩, by
        rw [show o + A + (j - A) = o + j by omega]
        exact hj.1.2⟩,
      by omega⟩

private theorem sum_card_windows {S : Finset ℕ} {L M : ℕ} (hL : 0 < L)
    (hpos : ∀ x ∈ S, 0 < x) :
    ∑ i ∈ Finset.Icc 1 M, (window S ((i - 1) * L) L).card =
      (S.filter fun x => x ≤ M * L).card := by
  rw [Finset.sum_congr rfl fun i hi =>
    card_window_eq_card_fiber hL (Finset.mem_Icc.mp hi).1 hpos,
    Finset.sum_card_fiberwise_eq_card_filter]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_Icc]
  refine and_congr_right fun hx => ⟨fun h => ?_, fun h => ?_⟩
  · exact (blockIndex_bounds hL (hpos _ hx)).2.trans (Nat.mul_le_mul_right L h.2)
  · refine ⟨by simp [blockIndex], ?_⟩
    by_contra! H
    have hb := (blockIndex_bounds hL (hpos _ hx)).1
    have hm := Nat.mul_le_mul_right L (show M + 1 ≤ blockIndex L x by omega)
    rw [Nat.add_mul, one_mul] at hm
    omega

private theorem card_filter_mul_window_ge {S : Finset ℕ} {N L M : ℕ}
    (hS : S ⊆ Finset.Icc 1 N) (hL : 0 < L) (hrem : N - M * L < L) :
    S.card ≤ L + ∑ i ∈ Finset.Icc 1 M, (window S ((i - 1) * L) L).card := by
  have hpos (x : ℕ) (hx : x ∈ S) : 0 < x := (Finset.mem_Icc.mp (hS hx)).1
  rw [sum_card_windows hL hpos, ← Finset.card_filter_add_card_filter_not
    (s := S) (fun x => x ≤ M * L)]
  have htail : (S.filter fun x => ¬ x ≤ M * L).card ≤ L := by
    have hsub : (S.filter fun x => ¬ x ≤ M * L) ⊆ Finset.Ioc (M * L) N := by
      intro x hx
      obtain ⟨hx, h⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_Ioc.mpr ⟨lt_of_not_ge h, (Finset.mem_Icc.mp (hS hx)).2⟩
    have hc := Finset.card_le_card hsub
    rw [Nat.card_Ioc] at hc
    omega
  omega

private theorem card_missing_three_good {M : ℕ} (G₀ : Finset ℕ) :
    let G := (Finset.Icc 2 (M - 1)).filter fun i => i - 1 ∈ G₀ ∧ i ∈ G₀ ∧ i + 1 ∈ G₀
    (Finset.Icc 1 M \ G).card ≤ 3 * (Finset.Icc 1 M \ G₀).card + 2 := by
  intro G
  let H := Finset.Icc 1 M \ G₀
  let J := ({1, M} : Finset ℕ) ∪ (H ∪ (H.image (· + 1) ∪ H.image (· - 1)))
  have hsub : Finset.Icc 1 M \ G ⊆ J := by
    intro i hi
    obtain ⟨hi, hnot⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨hi1, hiM⟩ := Finset.mem_Icc.mp hi
    by_cases hleft : i = 1
    · exact Finset.mem_union.mpr (Or.inl (by simp [hleft]))
    by_cases hright : i = M
    · exact Finset.mem_union.mpr (Or.inl (by simp [hright]))
    apply Finset.mem_union.mpr
    right
    have hb : ¬ (i - 1 ∈ G₀ ∧ i ∈ G₀ ∧ i + 1 ∈ G₀) := by
      intro h
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h⟩)
    push Not at hb
    by_cases hmid : i ∈ G₀
    · apply Finset.mem_union.mpr
      right
      by_cases hprev : i - 1 ∈ G₀
      · apply Finset.mem_union.mpr
        right
        exact Finset.mem_image.mpr ⟨i + 1, Finset.mem_sdiff.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hb hprev hmid⟩, by omega⟩
      · apply Finset.mem_union.mpr
        left
        exact Finset.mem_image.mpr ⟨i - 1, Finset.mem_sdiff.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hprev⟩, by omega⟩
    · apply Finset.mem_union.mpr
      left
      exact Finset.mem_sdiff.mpr ⟨hi, hmid⟩
  have hc₁ := Finset.card_union_le ({1, M} : Finset ℕ) (H ∪ (H.image (· + 1) ∪ H.image (· - 1)))
  have hc₂ := Finset.card_union_le H (H.image (· + 1) ∪ H.image (· - 1))
  have hc₃ := Finset.card_union_le (H.image (· + 1)) (H.image (· - 1))
  have hc₄ := Finset.card_image_le (s := H) (f := (· + 1))
  have hc₅ := Finset.card_image_le (s := H) (f := (· - 1))
  have hc₆ : ({1, M} : Finset ℕ).card ≤ 2 := by simpa using Finset.card_insert_le 1 ({M} : Finset ℕ)
  have hc := Finset.card_le_card hsub
  dsimp [J] at hc
  change _ ≤ 3 * H.card + 2
  omega

end OMA.Behrend

namespace OMA.Behrend

def HasIncrement (S : Finset ℕ) (length density gain : ℝ) : Prop :=
  ∃ M o d : ℕ, length ≤ (M : ℝ) ∧ 0 < d ∧
    ∃ T : Finset ℕ, T ⊆ Finset.Icc 1 M ∧ (density + gain) * M ≤ T.card ∧
      ∀ t ∈ T, o + d * t ∈ S

private theorem window_card_le_of_no_increment {S : Finset ℕ} {length β η : ℝ}
    (hno : ¬ HasIncrement S length β η) (o L : ℕ) (hL : length ≤ L) :
    ((window S o L).card : ℝ) ≤ (β + η) * L := by
  apply le_of_not_ge
  intro h
  apply hno
  refine ⟨L, o, 1, hL, by decide, window S o L, window_subset S o L, h, ?_⟩
  intro u hu
  simpa only [one_mul] using (Finset.mem_filter.mp hu).2

private theorem window_small_dft_of_no_increment {S : Finset ℕ} {length β η θ : ℝ}
    {P o L : ℕ} [NeZero P] (hno : ¬ HasIncrement S length β η)
    (hL : 0 < L) (hP : 2 * L < P) (hθ : 0 < θ) (hθ₁ : θ ≤ 1 / 64)
    (hthreshold : (64 / θ) ^ (8 : ℕ) ≤ (L : ℝ)) (hlen : length ≤ (L : ℝ) ^ θ)
    (hdens : β + η ≤ ((window S o L).card : ℝ) / L + θ) :
    ∀ ξ, ‖ZMod.dft (cyclicIndicator P (window S o L) -
      fun x => (((window S o L).card : ℝ) / L : ℝ) * cyclicIndicator P (Finset.Icc 1 L) x) ξ‖
      ≤ 4 * θ * P := by
  intro ξ
  apply le_of_not_ge
  intro h
  let A := window S o L
  let δ : ℝ := (A.card : ℝ) / L
  have hcoeff : 4 * θ ≤ ‖ZMod.dft (fun x : ZMod P => (((if x.val ∈ A then 1 else 0) -
      δ * (if x.val ∈ Finset.Icc 1 L then 1 else 0) : ℝ) : ℂ)) ξ / (P : ℂ)‖ := by
    have hpun : (0 : ℝ) < P := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne P)
    rw [norm_div, Complex.norm_natCast, le_div_iff₀ hpun]
    have heq : (fun x : ZMod P => (((if x.val ∈ A then 1 else 0) -
        δ * (if x.val ∈ Finset.Icc 1 L then 1 else 0) : ℝ) : ℂ)) =
        cyclicIndicator P (window S o L) -
        (fun x => (((window S o L).card : ℝ) / L : ℝ) * cyclicIndicator P (Finset.Icc 1 L) x) := by
      funext x
      change ↑((if x.val ∈ A then (1 : ℝ) else 0) -
        δ * (if x.val ∈ Finset.Icc 1 L then 1 else 0)) =
        (if x.val ∈ A then (1 : ℂ) else 0) -
        (δ : ℂ) * (if x.val ∈ Finset.Icc 1 L then 1 else 0)
      by_cases hA : x.val ∈ A <;> by_cases hI : x.val ∈ Finset.Icc 1 L <;>
        simp only [hA, hI, if_true, if_false, Complex.ofReal_sub, Complex.ofReal_mul,
          Complex.ofReal_one, Complex.ofReal_zero]
    rwa [heq]
  obtain ⟨a, d, M, hd, _, hM, _, hdensity⟩ :=
    OMA.Erdos138H2Roth.roth_increment L P θ hL hP hθ hθ₁ hthreshold
      A (window_subset S o L) ⟨ξ, hcoeff⟩
  let T := (Finset.Icc 1 M).filter fun t => a + t * d ∈ A
  apply hno
  refine ⟨M, o + a, d, hlen.trans hM, hd, T, Finset.filter_subset _ _, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right hdens (Nat.cast_nonneg M)).trans hdensity
  · intro t ht
    have htA := (Finset.mem_filter.mp ht).2
    have htS := (Finset.mem_filter.mp htA).2
    rwa [Nat.add_assoc, Nat.mul_comm d t]

private theorem blockIndex_add_mul {L o x : ℕ} (hL : 0 < L) (hx : 0 < x) :
    blockIndex L (o * L + x) = o + blockIndex L x := by
  unfold blockIndex
  rw [show o * L + x - 1 = (x - 1) + o * L by omega, Nat.add_mul_div_right _ _ hL]
  omega

private theorem blockIndex_le_three {L v : ℕ} (hL : 0 < L) (hv : v ∈ Finset.Icc 1 (3 * L)) :
    blockIndex L v ≤ 3 := by
  obtain ⟨hv₁, hv₂⟩ := Finset.mem_Icc.mp hv
  by_contra! h
  have hmul := Nat.mul_le_mul_right L (show 4 ≤ blockIndex L v by omega)
  have hb := (blockIndex_bounds hL hv₁).1
  omega

private theorem lift_window_pairs {L k a b c : ℕ} {S : Finset ℕ} (hL : 0 < L)
    (ha : 0 < a) (_hab : a < b) (hbc : b < c) (hmid : a + c = b + b)
    (hgood : ∃ E ⊆ Finset.Icc 1 L, E.card ≤ k ∧ ∀ r ∈ Finset.Icc 1 L, r ∉ E →
      4 * k < ((window S ((a - 1) * L) L).filter fun u =>
        L + 2 * r - u ∈ window S ((c - 2) * L) (3 * L)).card) :
    ∃ E : Finset ℕ, E.card ≤ k ∧ ∀ y, blockIndex L y = b → y ∉ E →
      ∃ P : Finset ℕ, 4 * k < P.card ∧ ∀ x ∈ P, x ∈ S ∧ 2 * y - x ∈ S ∧
        x < y ∧ blockIndex L x = a ∧ c ≤ blockIndex L (2 * y - x) + 1 ∧
        blockIndex L (2 * y - x) ≤ c + 1 := by
  obtain ⟨E, _, hE, hex⟩ := hgood
  refine ⟨E.image (fun r => (b - 1) * L + r), Finset.card_image_le.trans hE, ?_⟩
  intro y hy hyE
  have hypos : 0 < y := by
    by_contra! h
    have : y = 0 := by omega
    subst y
    simp [blockIndex] at hy
    omega
  obtain ⟨r, hr, rfl⟩ := (mem_blockIndex_iff hL (by omega : 0 < b) hypos).mp hy
  have hrE : r ∉ E := fun h => hyE (Finset.mem_image_of_mem _ h)
  let A := window S ((a - 1) * L) L
  let B := window S ((c - 2) * L) (3 * L)
  let Q := A.filter fun u => L + 2 * r - u ∈ B
  let f (u : ℕ) := (a - 1) * L + u
  have hP : 4 * k < (Q.image f).card := by
    rw [Finset.card_image_of_injective _ (show Function.Injective f from
      fun p q hp => Nat.add_left_cancel hp)]
    exact hex r hr hrE
  refine ⟨Q.image f, hP, ?_⟩
  intro x hx
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨huA, hvB⟩ := Finset.mem_filter.mp hu
  obtain ⟨huL, huS⟩ := Finset.mem_filter.mp huA
  obtain ⟨hvL, hvS⟩ := Finset.mem_filter.mp hvB
  let v := L + 2 * r - u
  have hvpos : 0 < v := (Finset.mem_Icc.mp hvL).1
  have hu_le := (Finset.mem_Icc.mp huL).2
  have hr_pos := (Finset.mem_Icc.mp hr).1
  have hindices := congrArg (· * L)
    (show (a - 1) + (c - 2) + 1 = (b - 1) + (b - 1) by omega)
  simp only [Nat.add_mul, one_mul] at hindices
  have hxz : 2 * ((b - 1) * L + r) - f u = (c - 2) * L + v := by
    dsimp [f, v]
    omega
  change f u ∈ S ∧ 2 * ((b - 1) * L + r) - f u ∈ S ∧ _
  rw [hxz]
  have hxlt : f u < (b - 1) * L + r := by
    have haL := Nat.mul_le_mul_right L (show (a - 1) + 1 ≤ b - 1 by omega)
    rw [Nat.add_mul, one_mul] at haL
    dsimp [f]
    omega
  refine ⟨huS, hvS, hxlt, blockIndex_add hL ha huL, ?_, ?_⟩
  · rw [blockIndex_add_mul hL hvpos]
    have : 0 < blockIndex L v := by simp [blockIndex]
    omega
  · rw [blockIndex_add_mul hL hvpos]
    have hv₃ : blockIndex L v ≤ 3 := blockIndex_le_three hL hvL
    omega

end OMA.Behrend

namespace OMA.Behrend

open scoped BigOperators

private theorem card_sparse_blocks_le {S : Finset ℕ} {N L M : ℕ} {β θ : ℝ}
    (hS : S ⊆ Finset.Icc 1 N) (hL : 0 < L) (hML : M * L ≤ N) (hrem : N - M * L < L)
    (hβ : 0 ≤ β) (hθ : 0 < θ) (hdens : β * N ≤ S.card)
    (hM : 1024 ≤ θ * M)
    (hupper : ∀ i ∈ Finset.Icc 1 M, ((window S ((i - 1) * L) L).card : ℝ) ≤
      (β + θ / 1024) * L) :
    let G := (Finset.Icc 1 M).filter fun i =>
      (β - θ / 4) * L ≤ ((window S ((i - 1) * L) L).card : ℝ)
    128 * (Finset.Icc 1 M \ G).card ≤ M := by
  classical
  intro G
  let I := Finset.Icc 1 M
  let H := I \ G
  let count (i : ℕ) := (window S ((i - 1) * L) L).card
  have hLr : 0 < (L : ℝ) := by exact_mod_cast hL
  have high : ∑ i ∈ I, (count i : ℝ) ≤
      (β + θ / 1024) * L * M - (θ / 4 * L) * H.card := by
    calc
      _ ≤ ∑ i ∈ I, ((β + θ / 1024) * L - if i ∈ H then θ / 4 * L else 0) := by
        apply Finset.sum_le_sum
        intro i hi
        split
        · rename_i h
          have hn := (Finset.mem_sdiff.mp h).2
          have hc : (count i : ℝ) < (β - θ / 4) * L := by
            by_contra! h'
            exact hn (Finset.mem_filter.mpr ⟨hi, h'⟩)
          have hp := mul_nonneg (div_nonneg hθ.le (by norm_num : (0:ℝ) ≤ 1024)) hLr.le
          linarith
        · rw [sub_zero]
          exact hupper i hi
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite,
          Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        have hi : I.card = M := by simp [I]
        have hf : I.filter (fun i => i ∈ H) = H := by
          ext i
          simp only [Finset.mem_filter]
          exact ⟨fun h => h.2, fun h => ⟨(Finset.mem_sdiff.mp h).1, h⟩⟩
        rw [hi, hf]
        ring
  have low : β * ((M : ℝ) * L) ≤ L + ∑ i ∈ I, (count i : ℝ) := by
    have h1 : β * ((M : ℝ) * L) ≤ β * N := by
      gcongr
      exact_mod_cast hML
    have h2 : (S.card : ℝ) ≤ L + ∑ i ∈ I, (count i : ℝ) := by
      exact_mod_cast card_filter_mul_window_ge hS hL hrem
    exact h1.trans (hdens.trans h2)
  have hdebt : θ / 4 * (H.card : ℝ) ≤ θ / 1024 * M + 1 := by
    apply le_of_mul_le_mul_right _ hLr
    linarith only [high, low]
  have hscaled : θ * (128 * (H.card : ℝ)) ≤ θ * M := by linarith
  have hfin := le_of_mul_le_mul_left hscaled hθ
  exact_mod_cast hfin

end OMA.Behrend

namespace OMA.Behrend

private theorem exists_block_score_of_no_increment {N L M : ℕ} {S : Finset ℕ}
    {α β θ length : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) (hαβ : α ≤ β)
    (hθdef : θ = α ^ 3 / 1048576)
    (hS : S ⊆ Finset.Icc 1 N) (hβ : β * N ≤ S.card)
    (hL : 0 < L) (hML : M * L ≤ N) (hrem : N - M * L < L)
    (hM : 1024 ≤ θ * M) (hM₀ : 32 ≤ M)
    (hthreshold : (64 / θ) ^ (8 : ℕ) ≤ (L : ℝ))
    (hpower : length ≤ (L : ℝ) ^ θ) (hlen : length ≤ L)
    (hno : ¬ HasIncrement S length β (θ / 1024)) :
    ∃ x ∈ S, (M : ℝ) / 64 ≤ maxScore S x := by
  classical
  let G₀ := (Finset.Icc 1 M).filter fun i =>
    (β - θ / 4) * L ≤ ((window S ((i - 1) * L) L).card : ℝ)
  let G := (Finset.Icc 2 (M - 1)).filter fun i => i - 1 ∈ G₀ ∧ i ∈ G₀ ∧ i + 1 ∈ G₀
  let R := M / 8
  let k := ⌊α ^ 2 * (L : ℝ) / 128⌋₊
  let P := 8 * L
  let : NeZero P := ⟨by dsimp [P]; omega⟩
  let δ := α ^ 2 * (L : ℝ) / 8
  have hLr : 0 < (L : ℝ) := by exact_mod_cast hL
  have hθ : 0 < θ := by rw [hθdef]; positivity
  have hα₃ : α ^ 3 ≤ α := by
    calc α ^ 3 = α ^ 2 * α := by ring
      _ ≤ 1 * α := mul_le_mul_of_nonneg_right (pow_le_one₀ hα.le hα₁) hα.le
      _ = α := one_mul _
  have hθα : θ ≤ α / 2 := by linarith only [hθdef, hα₃, hα]
  have hθ₁ : θ ≤ 1 / 64 := by linarith only [hθdef, hα₃, hα₁]
  have hk : (k : ℝ) ≤ α ^ 2 * (L : ℝ) / 128 := Nat.floor_le (by positivity)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hdense (i : ℕ) (hi : i ∈ G₀) :
      (β - θ / 4) * L ≤ ((window S ((i - 1) * L) L).card : ℝ) :=
    (Finset.mem_filter.mp hi).2
  have hmem (i : ℕ) (hi : i ∈ G) : 2 ≤ i ∧ i - 1 ∈ G₀ ∧ i ∈ G₀ ∧ i + 1 ∈ G₀ := by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hi
    exact ⟨(Finset.mem_Icc.mp h1).1, h2⟩
  have hbad : 128 * (Finset.Icc 1 M \ G₀).card ≤ M :=
    card_sparse_blocks_le hS hL hML hrem (hα.le.trans hαβ) hθ hβ hM
      (fun i _ => window_card_le_of_no_increment hno _ _ hlen)
  have hbad' : (Finset.Icc 1 M \ G).card ≤ 3 * (Finset.Icc 1 M \ G₀).card + 2 :=
    card_missing_three_good G₀
  have hR : 0 < R := by dsimp [R]; omega
  have hholes : 5 * (Finset.Icc 1 M \ G).card + 4 * R < M := by
    dsimp [R]
    omega
  have hpop (i : ℕ) (hi : i ∈ G) : k < (S.filter fun x => blockIndex L x = i).card := by
    obtain ⟨hi₁, _, hi₀, _⟩ := hmem i hi
    rw [← card_window_eq_card_fiber hL (by omega : 0 < i)
      (fun x hx => (Finset.mem_Icc.mp (hS hx)).1)]
    have hα₂ : α ^ 2 ≤ α := by
      simpa [pow_two] using (mul_le_mul_of_nonneg_right hα₁ hα.le)
    have hcap : α ^ 2 * (L : ℝ) / 128 < (β - θ / 4) * L := by
      have hh : α ^ 2 / 128 < β - θ / 4 := by linarith only [hα, hα₂, hαβ, hθα]
      linarith only [mul_lt_mul_of_pos_right hh hLr]
    exact_mod_cast hk.trans_lt (hcap.trans_le (hdense i hi₀))
  have hsmall : 4 * (4 * θ * (P : ℝ)) ^ 2 * P < ((k : ℝ) + 1) * δ ^ 2 := by
    have hcalc : 4 * (4 * θ * (P : ℝ)) ^ 2 * P = (α ^ 2 * (L : ℝ) / 128) * δ ^ 2 / 4096 := by
      simp only [P, Nat.cast_mul, Nat.cast_ofNat, hθdef, δ]
      ring
    rw [hcalc]
    have hpos : 0 ≤ (α ^ 2 * (L : ℝ) / 128) * δ ^ 2 := by positivity
    apply (show (α ^ 2 * (L : ℝ) / 128) * δ ^ 2 / 4096 ≤
      (α ^ 2 * (L : ℝ) / 128) * δ ^ 2 by linarith).trans_lt
    exact mul_lt_mul_of_pos_right (Nat.lt_floor_add_one _) (sq_pos_of_pos hδ)
  have hpairs (a b c : ℕ) (ha : a ∈ G) (hc : c ∈ G) (hab : a < b)
      (hbc : b < c) (hmid : a + c = b + b) :
      ∃ E : Finset ℕ, E.card ≤ k ∧ ∀ y, blockIndex L y = b → y ∉ E →
        ∃ Q : Finset ℕ, 4 * k < Q.card ∧ ∀ x ∈ Q, x ∈ S ∧ 2 * y - x ∈ S ∧
          x < y ∧ blockIndex L x = a ∧ c ≤ blockIndex L (2 * y - x) + 1 ∧
          blockIndex L (2 * y - x) ≤ c + 1 := by
    obtain ⟨ha₂, _, ha₀, _⟩ := hmem a ha
    obtain ⟨hc₂, hc₀, hc₁, hc₃⟩ := hmem c hc
    let A := window S ((a - 1) * L) L
    let B := window S ((c - 2) * L) (3 * L)
    let u : ℝ := (A.card : ℝ) / L
    let v : ℝ := (B.card : ℝ) / ((3 * L : ℕ) : ℝ)
    have hu : β - θ / 4 ≤ u := (le_div_iff₀ hLr).mpr (hdense a ha₀)
    have hv : β - θ / 4 ≤ v := by
      have hoff₁ : (c - 1 - 1) * L = (c - 2) * L := by congr 1
      have hoff₂ : (c - 2) * L + L = (c - 1) * L := by rw [← Nat.succ_mul]; congr 1; omega
      have hoff₃ : (c - 2) * L + (L + L) = (c + 1 - 1) * L := by
        rw [← Nat.add_assoc, hoff₂, ← Nat.succ_mul]
        congr 1
        omega
      have hd₀ := hdense (c - 1) hc₀
      have hd₁ := hdense c hc₁
      have hd₂ := hdense (c + 1) hc₃
      rw [hoff₁] at hd₀
      rw [Nat.add_sub_cancel] at hd₂
      apply (le_div_iff₀ (by positivity : (0 : ℝ) < ((3 * L : ℕ) : ℝ))).2
      dsimp [B]
      rw [show 3 * L = (L + L) + L by omega, card_window_add,
        card_window_add, hoff₂, hoff₃]
      push_cast
      linarith only [hd₀, hd₁, hd₂]
    have hupos : α / 2 ≤ u := by linarith only [hu, hαβ, hθα, hα]
    have hvpos : α / 2 ≤ v := by linarith only [hv, hαβ, hθα, hα]
    have huv : α ^ 2 / 4 ≤ u * v := by
      simpa only [show (α / 2) * (α / 2) = α ^ 2 / 4 by ring] using
        (mul_le_mul hupos hvpos (by positivity : 0 ≤ α / 2)
          (le_trans (by positivity : 0 ≤ α / 2) hupos))
    have hgap : 4 * (k : ℝ) + δ ≤ u * v * L := by
      have h := mul_le_mul_of_nonneg_right huv hLr.le
      dsimp only [δ]
      linarith only [h, hk, show 0 ≤ α ^ 2 * (L : ℝ) by positivity]
    have hcoeffA := window_small_dft_of_no_increment (P := P) (o := (a - 1) * L)
      hno hL (by dsimp [P]; omega) hθ hθ₁ hthreshold hpower
      (show β + θ / 1024 ≤ u + θ by linarith only [hu, hθ])
    have hL₃ : (L : ℝ) ≤ ((3 * L : ℕ) : ℝ) := by exact_mod_cast (show L ≤ 3 * L by omega)
    have hcoeffB := window_small_dft_of_no_increment (P := P) (o := (c - 2) * L)
      hno (show 0 < 3 * L by omega) (by dsimp [P]; omega) hθ hθ₁
      (hthreshold.trans hL₃) (hpower.trans (Real.rpow_le_rpow hLr.le hL₃ hθ.le))
      (show β + θ / 1024 ≤ v + θ by linarith only [hv, hθ])
    apply lift_window_pairs hL (by omega) hab hbc hmid
    exact exists_few_bad_window_centers (by dsimp [P]; omega)
      (window_subset S _ _) (le_trans (by positivity : 0 ≤ α / 2) hupos)
      (density_window_le_one hL) (by positivity) hδ hsmall hgap hcoeffA hcoeffB
  obtain ⟨x, hx, hscore⟩ := exists_maxScore_of_block_pairs hS hL hR hholes hpop hpairs
  refine ⟨x, hx, ?_⟩
  apply le_trans _ hscore
  have hcard : M ≤ 16 * (R - 1) := by dsimp [R]; omega
  have hcardR : (M : ℝ) ≤ 16 * ((R - 1 : ℕ) : ℝ) := by exact_mod_cast hcard
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast hL
  calc
    (M : ℝ) / 64 ≤ ((R - 1 : ℕ) : ℝ) / 4 := by linarith
    _ ≤ (((R - 1 : ℕ) * L : ℕ) : ℝ) / ((3 * L : ℕ) + 1) := by
      push_cast
      apply (le_div_iff₀ (by positivity)).mpr
      have hh := mul_le_mul_of_nonneg_left hL₁ (Nat.cast_nonneg (R - 1))
      linarith only [hh]

end OMA.Behrend

namespace OMA.Behrend

theorem incrementOrScore : IncrementOrScore := by
  intro α hα
  let a := min α 1
  have ha : 0 < a := lt_min hα zero_lt_one
  have ha₁ : a ≤ 1 := min_le_right _ _
  let θ := a ^ 3 / 1048576
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθ₁ : θ ≤ 1 / 64 := by
    have h := pow_le_one₀ ha.le ha₁ (n := 3)
    dsimp [θ]
    linarith
  let c := θ / 4
  have hc : 0 < c := by dsimp [c]; positivity
  have hc₈ : c ≤ 1 / 8 := by dsimp [c]; linarith
  let Q := max (128 : ℝ) (max ((64 / θ) ^ (8 : ℕ)) (1024 / θ))
  have hQ₀ : 128 ≤ Q := le_max_left _ _
  have hQ₁ : (64 / θ) ^ (8 : ℕ) ≤ Q := (le_max_left _ _).trans (le_max_right _ _)
  have hQ₂ : 1024 / θ ≤ Q := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Q ^ (8 : ℕ))
  refine ⟨θ / 1024, by positivity, c, hc, by linarith, N₀ + 1, ?_⟩
  intro N hN S hS β hαβ hdens
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hNreal : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  let p := (N : ℝ) ^ ((1 : ℝ) / 8)
  have hp : 0 ≤ p := Real.rpow_nonneg hNreal _
  have hp₈ : p ^ 8 = N := by
    dsimp [p]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNreal]
    norm_num
  have hp₄ : p ^ 4 = Real.sqrt N := by
    dsimp [p]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNreal, Real.sqrt_eq_rpow]
    norm_num
  have hp₂ : p ^ 2 = (N : ℝ) ^ ((1 : ℝ) / 4) := by
    dsimp [p]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNreal]
    norm_num
  have hQp : Q < p := by
    by_contra! h
    have hle := pow_le_pow_left₀ hp h 8
    rw [hp₈] at hle
    have hNN₀ : (N₀ : ℝ) ≤ N := by exact_mod_cast (show N₀ ≤ N by omega)
    exact (not_lt_of_ge hle) (hN₀.trans_le hNN₀)
  have hp128 : 128 < p := hQ₀.trans_lt hQp
  have hp_sq : p ≤ p ^ 2 := by nlinarith only [hp128, mul_nonneg hp (show 0 ≤ p - 1 by linarith)]
  let L := Nat.sqrt N
  have hLbase : p ^ 2 ≤ (L : ℝ) := by
    have hs : p ^ 4 < (L : ℝ) + 1 := by
      rw [hp₄]
      exact Real.real_sqrt_lt_nat_sqrt_succ
    have hpp : 4 ≤ p ^ 2 := by nlinarith only [hp128, sq_nonneg (p - 128)]
    have hh := mul_nonneg (show 0 ≤ p ^ 2 by positivity) (show 0 ≤ p ^ 2 - 2 by linarith)
    nlinarith only [hs, hpp, hh]
  have hL : 0 < L := Nat.sqrt_pos.mpr (by omega)
  let M := N / L
  have hML : M * L ≤ N := Nat.div_mul_le_self _ _
  have hrem : N - M * L < L := by
    have heq := Nat.mod_add_div N L
    rw [Nat.mul_comm L] at heq
    have hlt := Nat.mod_lt N hL
    change N - (N / L) * L < L
    omega
  have hLM : L ≤ M := (Nat.le_div_iff_mul_le hL).2 (Nat.sqrt_le N)
  have hLMr : (L : ℝ) ≤ M := by exact_mod_cast hLM
  have hpM : p ≤ (M : ℝ) := hp_sq.trans (hLbase.trans hLMr)
  have hM₀ : 32 ≤ M := by
    exact_mod_cast (show (32 : ℝ) ≤ M by linarith only [hpM, hp128])
  have hM : 1024 ≤ θ * M := by
    have hdiv : 1024 / θ ≤ (M : ℝ) := hQ₂.trans (hQp.le.trans hpM)
    simpa only [mul_comm] using (div_le_iff₀ hθ).1 hdiv
  have hthreshold : (64 / θ) ^ (8 : ℕ) ≤ (L : ℝ) := hQ₁.trans (hQp.le.trans (hp_sq.trans hLbase))
  have hpower : (N : ℝ) ^ c ≤ (L : ℝ) ^ θ := by
    rw [show c = (1 / 4 : ℝ) * θ by dsimp [c]; ring, Real.rpow_mul hNreal, ← hp₂]
    exact Real.rpow_le_rpow (sq_nonneg p) hLbase hθ.le
  have hNp : (N : ℝ) ^ c ≤ p := Real.rpow_le_rpow_of_exponent_le hN₁ hc₈
  have hlen : (N : ℝ) ^ c ≤ (L : ℝ) := hNp.trans (hp_sq.trans hLbase)
  have hscore : (N : ℝ) ^ c < (M : ℝ) / 64 := by
    apply hNp.trans_lt
    have hlt : 64 * p < p ^ 2 := by
      nlinarith only [mul_pos (show 0 < p by linarith) (show 0 < p - 64 by linarith)]
    linarith only [hlt, hLbase, hLMr]
  by_cases hinc : HasIncrement S ((N : ℝ) ^ c) β (θ / 1024)
  · exact Or.inr hinc
  · left
    obtain ⟨x, hx, hmax⟩ := exists_block_score_of_no_increment ha ha₁
      ((min_le_left α 1).trans hαβ) rfl hS hdens hL hML hrem hM hM₀ hthreshold hpower hlen hinc
    obtain ⟨s, hs, hs'⟩ := (lt_maxScore_iff hS hx).mp (hscore.trans_le hmax)
    exact ⟨x, hx, s, hs, hs'.le⟩

end OMA.Behrend

theorem OMA.solution : type_of% @OMA.S_mo_440273.main :=
  OMA.Behrend.powerDefectBound_of_powerScoreBound
    (OMA.Behrend.powerScoreBound_of_incrementOrScore OMA.Behrend.incrementOrScore)
