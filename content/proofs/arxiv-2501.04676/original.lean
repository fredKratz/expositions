import OMAStatements.S_arxiv_2501_04676

/-!
Exponential decay on the forward half-line and a constant backward half-line
give a counterexample on every nontrivial real normed space. The backward
dichotomy estimate at time zero forces the complementary projection to vanish.
-/

open Filter
open scoped Topology

namespace OMA.P_arxiv_2501_04676

open OMA.S_arxiv_2501_04676

private noncomputable def growth (n : ℤ) : ℝ := Real.exp (n : ℝ)

private def tail (n : ℤ) : ℝ := max (n : ℝ) 0

private noncomputable def evolve (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k n : ℤ) : E →L[ℝ] E := Real.exp (tail n - tail k) • 1

private theorem growth_spec : IsGrowth growth := by
  refine ⟨fun n => Real.exp_pos _, ?_, by simp [growth], ?_, ?_⟩
  · intro a b hab
    exact Real.exp_le_exp.mpr (by exact_mod_cast hab)
  · exact Real.tendsto_exp_atTop.comp tendsto_intCast_atTop_atTop
  · exact Real.tendsto_exp_atBot.comp (tendsto_intCast_atBot_iff.mpr tendsto_id)

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem evolve_spec : IsEvolution (evolve E) := by
  refine ⟨?_, ?_⟩
  · intro n
    simp [evolve]
  · intro k m n
    simp only [evolve, mul_smul_comm, mul_one, smul_smul, ← Real.exp_add]
    congr 2
    ring

private theorem sign_identity (n : ℤ) :
    (n : ℝ) + (n : ℝ) * (n.sign : ℝ) = 2 * tail n := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have h : (n : ℝ) ≤ 0 := by exact_mod_cast hn.le
    simp [tail, max_eq_right h, Int.sign_eq_neg_one_of_neg hn]
  · simp [tail]
  · have h : 0 ≤ (n : ℝ) := by exact_mod_cast hn.le
    simp [tail, max_eq_left h, Int.sign_eq_one_of_pos hn, two_mul]

private theorem stableId [Nontrivial E] : SlowDichotomy growth (evolve E) (fun _ => 1) := by
  refine ⟨by simp, by simp, 1, -1, 1, 1, 0, le_rfl, by norm_num, by norm_num,
    by norm_num, le_rfl, ?_, ?_⟩
  · intro k n _
    simp only [evolve, growth, mul_one, one_mul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), norm_one, ← Real.exp_mul, ← Real.exp_sub,
      ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hn : 0 ≤ tail n := le_max_right _ _
    have hk : (k : ℝ) ≤ tail k := le_max_left _ _
    have hs := sign_identity n
    nlinarith
  · intro k n _
    simp [growth]
    positivity

private theorem uniqueId {P : ℤ → E →L[ℝ] E} (hP : SlowDichotomy growth (evolve E) P) :
    P = fun _ => 1 := by
  obtain ⟨_, hcomm, K, α, β, θ, ν, hK, hα, hβ, hθ, hν, _, hback⟩ := hP
  have ht : Tendsto (fun k : ℤ => (k : ℝ)) atBot atBot := tendsto_intCast_atBot_iff.mpr tendsto_id
  have ht2 : Tendsto (fun k : ℤ => (k : ℝ) * β) atBot atBot :=
    (tendsto_mul_const_atBot_of_pos hβ).mpr ht
  have hlim : Tendsto (fun k : ℤ => K * Real.exp ((k : ℝ) * β)) atBot (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp ht2).const_mul K
  have hbound : ∀ᶠ k : ℤ in atBot, ‖(1 : E →L[ℝ] E) - P 0‖ ≤ K * Real.exp ((k : ℝ) * β) := by
    filter_upwards [eventually_le_atBot (0 : ℤ)] with k hk
    have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast hk
    simpa [evolve, tail, growth, max_eq_right hk', ← Real.exp_mul] using hback k 0 hk
  have hz : (1 : E →L[ℝ] E) - P 0 = 0 :=
    norm_eq_zero.mp (le_antisymm (ge_of_tendsto hlim hbound) (norm_nonneg _))
  have hp : P 0 = 1 := (sub_eq_zero.mp hz).symm
  funext n
  ext x
  have h := congrArg (fun F : E →L[ℝ] E => F x) (hcomm n 0)
  rw [hp] at h
  simp only [evolve, mul_one, mul_apply_eq_comp, smul_apply,
    one_apply_eq_self, map_smul] at h ⊢
  exact (smul_right_injective E (Real.exp_pos (tail 0 - tail n)).ne' h).symm

private theorem boundedTrajectory [Nontrivial E] : ¬ USP (evolve E) := by
  intro h
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  apply hv
  refine h v ⟨‖v‖, ?_⟩
  intro k
  simp only [evolve, smul_apply, one_apply_eq_self,
    norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply mul_le_of_le_one_left (norm_nonneg _)
  simp only [tail, Int.cast_zero, max_self, zero_sub, Real.exp_le_one_iff, neg_nonpos]
  exact le_max_right _ _

/-- The same evolution gives a unique slow dichotomy projector and a nonzero
bounded trajectory in every nontrivial real normed phase space. -/
theorem plateauCounterexample [Nontrivial E] :
    ∃ μ : ℤ → ℝ, ∃ Φ : ℤ → ℤ → E →L[ℝ] E,
      IsGrowth μ ∧ IsEvolution Φ ∧ (∃ P, SlowDichotomy μ Φ P) ∧ UPP μ Φ ∧ ¬ USP Φ :=
  ⟨growth, evolve E, growth_spec, evolve_spec E, ⟨fun _ => 1, stableId E⟩,
    fun _ _ hp hq => (uniqueId E hp).trans (uniqueId E hq).symm, boundedTrajectory E⟩

end OMA.P_arxiv_2501_04676

namespace DichotomySplitting

open OMA.S_arxiv_2501_04676

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {μ : ℤ → ℝ} {Φ : ℤ → ℤ → E →L[ℝ] E}

private theorem zero_of_bounded_tails (he : IsEvolution Φ) (hu : USP Φ)
    {n : ℤ} {v : E} (hs : v ∈ Stable Φ n) (ht : v ∈ Unstable Φ n) : v = 0 := by
  obtain ⟨A,hA⟩ := hs
  obtain ⟨B,hB⟩ := ht
  have hzero : Φ 0 n v = 0 := by
    apply hu
    refine ⟨max A B,fun k => ?_⟩
    have h := congrArg (fun f : E →L[ℝ] E => f v) (he.2 k 0 n)
    change Φ k 0 (Φ 0 n v) = Φ k n v at h
    rw [h]
    rcases le_total n k with hk | hk
    · exact (hA k hk).trans (le_max_left _ _)
    · exact (hB k hk).trans (le_max_right _ _)
  have h := congrArg (fun f : E →L[ℝ] E => f v) ((he.2 n 0 n).trans (he.1 n))
  change Φ n 0 (Φ 0 n v) = v at h
  simpa [hzero] using h.symm

private theorem image_tails (hg : IsGrowth μ) {P : ℤ → E →L[ℝ] E}
    (hp : SlowDichotomy μ Φ P) (n : ℤ) (x : E) :
    P n x ∈ Stable Φ n ∧ x-P n x ∈ Unstable Φ n := by
  obtain ⟨_,_,K,α,β,θ,ν,hK,hα,hβ,hθ,hν,hs,hu⟩ := hp
  have hk : 0 ≤ K := by linarith
  have pos (u : ℝ) : 0 ≤ (μ n)^((n.sign : ℝ)*u) := Real.rpow_nonneg (hg.1 n).le _
  constructor
  · refine ⟨K*(μ n)^((n.sign : ℝ)*θ)*‖x‖,fun k hkn => ?_⟩
    have hpow := Real.rpow_le_one_of_one_le_of_nonpos ((one_le_div (hg.1 n)).mpr (hg.2.1 hkn)) hα.le
    have h := (Φ k n * P n).le_opNorm x
    apply h.trans
    gcongr
    exact (hs k n hkn).trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hk) (pos θ))
  · refine ⟨K*(μ n)^((n.sign : ℝ)*ν)*‖x‖,fun k hkn => ?_⟩
    have hpow := Real.rpow_le_one (div_nonneg (hg.1 k).le (hg.1 n).le)
      ((div_le_one (hg.1 n)).mpr (hg.2.1 hkn)) hβ.le
    have h := (Φ k n * (1-P n)).le_opNorm x
    apply h.trans
    gcongr
    exact (hu k n hkn).trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hk) (pos ν))

private theorem stable_sub {n : ℤ} {x y : E} (hx : x ∈ Stable Φ n) (hy : y ∈ Stable Φ n) :
    x-y ∈ Stable Φ n := by
  obtain ⟨A,ha⟩ := hx
  obtain ⟨B,hb⟩ := hy
  exact ⟨A+B,fun k hk => by rw [map_sub]; exact (norm_sub_le _ _).trans (add_le_add (ha k hk) (hb k hk))⟩

private theorem unstable_sub {n : ℤ} {x y : E} (hx : x ∈ Unstable Φ n) (hy : y ∈ Unstable Φ n) :
    x-y ∈ Unstable Φ n := by
  obtain ⟨A,ha⟩ := hx
  obtain ⟨B,hb⟩ := hy
  exact ⟨A+B,fun k hk => by rw [map_sub]; exact (norm_sub_le _ _).trans (add_le_add (ha k hk) (hb k hk))⟩

/-- Bounded entire trajectories determine uniqueness and the stable and unstable spaces
for every slow dichotomy, without a commutation hypothesis on candidate projectors. -/
theorem usp_gives_splitting (hg : IsGrowth μ) (he : IsEvolution Φ) (hu : USP Φ) :
    UPP μ Φ ∧ ∀ P, SlowDichotomy μ Φ P → ∀ n,
      Set.range (P n) = Stable Φ n ∧ {v | P n v = 0} = Unstable Φ n := by
  constructor
  · intro P Q hp hq
    funext n
    ext x
    obtain ⟨ps,pu⟩ := image_tails hg hp n x
    obtain ⟨qs,qu⟩ := image_tails hg hq n x
    apply sub_eq_zero.mp
    apply zero_of_bounded_tails he hu (stable_sub ps qs)
    convert unstable_sub qu pu using 1; abel
  · intro P hp n
    constructor <;> ext x
    · constructor
      · rintro ⟨v,rfl⟩
        exact (image_tails hg hp n v).1
      · intro h
        obtain ⟨hs,ht⟩ := image_tails hg hp n x
        exact ⟨x,(sub_eq_zero.mp (zero_of_bounded_tails he hu (stable_sub h hs) ht)).symm⟩
    · change P n x = 0 ↔ x ∈ Unstable Φ n
      obtain ⟨hs,ht⟩ := image_tails hg hp n x
      constructor
      · intro h
        simpa [h] using ht
      · intro h
        apply zero_of_bounded_tails he hu hs
        convert unstable_sub h ht using 1; abel

end DichotomySplitting

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2501_04676.main) := by
  intro h
  obtain ⟨μ, Φ, hμ, hΦ, hD, hu, hs⟩ := OMA.P_arxiv_2501_04676.plateauCounterexample ℝ
  exact hs ((h ℝ μ Φ hμ hΦ hD).1.mpr hu)
