import OMAStatements.S_arxiv_2607_26687
import Mathlib

namespace OMA.Aux26687
open OMA.S_arxiv_2607_26687 MeasureTheory Filter
open scoped Topology ENNReal

abbrev Ker (s : ℕ → ℕ) := (n : ℕ) → Fin (s n + 1) → Fin (s n + 1) → ℝ

noncomputable def av {m : ℕ} (g : Fin (m+1) → Fin (m+1) → ℝ) : ℝ :=
  (∑ x, ∑ y, g x y) / ((m + 1 : ℕ) : ℝ) ^ 2

abbrev Cu := ℕ → Set.Icc (-1:ℝ) 1

/-- weak limit of the codes of vertices -/
def WL (s : ℕ → ℕ) (ω : Ultrafilter ℕ) (c : ∀ n, Fin (s n + 1) → Cu) (ν : Measure Cu) : Prop :=
  ∀ (k : ℕ) (F : C(Fin k → Cu, ℝ)),
    Tendsto (fun n => (∑ φ : Fin k → Fin (s n + 1), F (fun j => c n (φ j))) / ((s n + 1 : ℕ) : ℝ) ^ k) ω
      (𝓝 (∫ x, F x ∂(Measure.pi fun _ => ν)))

/-- near in the cut sense -/
def Link (s : ℕ → ℕ) (ω : Ultrafilter ℕ) (c : ∀ n, Fin (s n + 1) → Cu) (ν : Measure Cu)
    (g : Ker s) (w : Cu × Cu → ℝ) : Prop :=
  ∀ (σ : C(Cu × Cu, ℝ)) (u v : ∀ n, Fin (s n + 1) → ℝ), (∀ n x, |u n x| ≤ 1) → (∀ n x, |v n x| ≤ 1) →
    ∀ a : ℝ, Tendsto (fun n => av fun x y => (g n x y - σ (c n x, c n y)) * (u n x * v n y)) ω (𝓝 a) →
      a ^ 2 ≤ ∫ z, (w z - σ z) ^ 2 ∂(ν.prod ν)

instance instNeCu : Nonempty Cu := ⟨fun _ => ⟨0, by constructor <;> norm_num⟩⟩

/-! ### uniform measure and weak limits -/
noncomputable def un (m : ℕ) : Measure (Fin (m+1)) := ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ • Measure.count

instance instUn (m : ℕ) : IsProbabilityMeasure (un m) := ⟨by
  simp only [un, Measure.smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  rw [show (((m+1 : ℕ) : ℕ∞) : ℝ≥0∞) = ((m+1 : ℕ) : ℝ≥0∞) from by simp]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)⟩

theorem un_real (m : ℕ) (x : Fin (m+1)) : (un m) {x} = ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  simp [un]

theorem int_pi_un {m k : ℕ} (f : (Fin k → Fin (m+1)) → ℝ) :
    ∫ φ, f φ ∂(Measure.pi fun _ => un m) = (∑ φ, f φ) / ((m + 1 : ℕ) : ℝ) ^ k := by
  rw [integral_fintype (Integrable.of_finite), Finset.sum_div]
  refine Finset.sum_congr rfl fun φ _ => ?_
  have : (Measure.pi (fun _ : Fin k => un m)).real {φ} = (((m + 1 : ℕ) : ℝ) ^ k)⁻¹ := by
    rw [Measure.real, Measure.pi_singleton]
    simp only [un_real, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_pow]
  rw [this, smul_eq_mul, div_eq_inv_mul]

theorem wlim (s : ℕ → ℕ) (ω : Ultrafilter ℕ) (c : ∀ n, Fin (s n + 1) → Cu) :
    ∃ ν : Measure Cu, IsProbabilityMeasure ν ∧ WL s ω c ν := by
  have hcm : ∀ n, Measurable (c n) := fun n => measurable_of_finite _
  let law : ℕ → ProbabilityMeasure Cu := fun n => ⟨(un (s n)).map (c n), Measure.isProbabilityMeasure_map (hcm n).aemeasurable⟩
  obtain ⟨ν, -, hν⟩ := (isCompact_univ : IsCompact (Set.univ : Set (ProbabilityMeasure Cu))).ultrafilter_le_nhds
    (ω.map law) (by simp)
  have hT : Tendsto law ω (𝓝 ν) := hν
  refine ⟨ν, inferInstance, fun k F => ?_⟩
  have h1 : Tendsto (fun n => ProbabilityMeasure.pi (fun _ : Fin k => law n)) ω (𝓝 (ProbabilityMeasure.pi fun _ : Fin k => ν)) :=
    (ProbabilityMeasure.continuous_pi.tendsto _).comp (tendsto_pi_nhds.2 fun _ => hT)
  have h2 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h1 (BoundedContinuousFunction.mkOfCompact F)
  simp only [BoundedContinuousFunction.mkOfCompact_apply, ProbabilityMeasure.toMeasure_pi] at h2
  refine h2.congr fun n => ?_
  rw [← int_pi_un (fun φ : Fin k → Fin (s n + 1) => F (fun j => c n (φ j)))]
  have h3 : (Measure.pi fun _ : Fin k => ((law n : ProbabilityMeasure Cu) : Measure Cu)) =
      (Measure.pi fun _ : Fin k => un (s n)).map (fun x i => c n (x i)) := by
    have := Measure.pi_map_pi (μ := fun _ : Fin k => un (s n)) (f := fun _ => c n) (fun _ => (hcm n).aemeasurable)
    rw [this]; rfl
  rw [h3, integral_map]
  · exact (measurable_of_finite _).aemeasurable
  · exact F.continuous.aestronglyMeasurable

/-- two-variable form -/
theorem WL.two {s : ℕ → ℕ} {ω : Ultrafilter ℕ} {c : ∀ n, Fin (s n + 1) → Cu} {ν : Measure Cu}
    [IsProbabilityMeasure ν] (h : WL s ω c ν) (F : C(Cu × Cu, ℝ)) :
    Tendsto (fun n => av fun x y => F (c n x, c n y)) ω (𝓝 (∫ z, F z ∂(ν.prod ν))) := by
  have h1 := h 2 ⟨fun x => F (x 0, x 1), by fun_prop⟩
  have h2 := (measurePreserving_finTwoArrow ν)
  have e : ∫ z, F z ∂(ν.prod ν) = ∫ x : Fin 2 → Cu, F (x 0, x 1) ∂(Measure.pi fun _ => ν) := by
    rw [← h2.map_eq, integral_map h2.measurable.aemeasurable F.continuous.aestronglyMeasurable]
    rfl
  rw [e]
  refine h1.congr fun n => ?_
  simp only [av, ContinuousMap.coe_mk]
  congr 1
  rw [← Fintype.sum_prod_type' (f := fun x y => F (c n x, c n y))]
  exact Fintype.sum_equiv (finTwoArrowEquiv _) _ _ fun φ => rfl

/-! ### the ultraproduct Hilbert space -/
theorem av_add {m : ℕ} (f g : Fin (m+1) → Fin (m+1) → ℝ) : av (fun x y => f x y + g x y) = av f + av g := by
  simp only [av, Finset.sum_add_distrib, add_div]

theorem av_smul {m : ℕ} (r : ℝ) (f : Fin (m+1) → Fin (m+1) → ℝ) : av (fun x y => r * f x y) = r * av f := by
  simp only [av, ← Finset.mul_sum, mul_div_assoc]

theorem av_mono {m : ℕ} {f g : Fin (m+1) → Fin (m+1) → ℝ} (h : ∀ x y, f x y ≤ g x y) : av f ≤ av g := by
  unfold av
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => h x y) (by positivity)

theorem av_nonneg {m : ℕ} {f : Fin (m+1) → Fin (m+1) → ℝ} (h : ∀ x y, 0 ≤ f x y) : 0 ≤ av f := by
  unfold av
  exact div_nonneg (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => h x y) (by positivity)

theorem av_const {m : ℕ} (r : ℝ) : av (fun (_ _ : Fin (m+1)) => r) = r := by
  simp only [av, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : ((m+1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

theorem av_abs {m : ℕ} (f : Fin (m+1) → Fin (m+1) → ℝ) : |av f| ≤ av (fun x y => |f x y|) := by
  unfold av
  rw [abs_div, abs_of_nonneg (by positivity : (0:ℝ) ≤ ((m+1 : ℕ) : ℝ)^2)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _)

theorem av_mul_le {m : ℕ} (f g : Fin (m+1) → Fin (m+1) → ℝ) :
    av (fun x y => |f x y * g x y|) ≤ (av (fun x y => f x y ^ 2) + av (fun x y => g x y ^ 2)) / 2 := by
  rw [← av_add, div_eq_inv_mul, ← av_smul]
  refine av_mono fun x y => ?_
  rw [abs_mul]
  nlinarith [sq_nonneg (|f x y| - |g x y|), sq_abs (f x y), sq_abs (g x y)]

theorem exists_ulim (ω : Ultrafilter ℕ) (a : ℕ → ℝ) (C : ℝ) (h : ∀ n, |a n| ≤ C) :
    ∃ l, Tendsto a ω (𝓝 l) := by
  obtain ⟨l, -, hl⟩ := (isCompact_Icc : IsCompact (Set.Icc (-C) C)).ultrafilter_le_nhds (ω.map a)
    (by
      rw [Filter.le_principal_iff]
      exact Filter.mem_map.2 (Filter.univ_mem' fun n => abs_le.1 (h n)))
  exact ⟨l, hl⟩

def Bd (s : ℕ → ℕ) : Submodule ℝ (Ker s) where
  carrier := {g | ∃ C, ∀ n, av (fun x y => g n x y ^ 2) ≤ C}
  zero_mem' := ⟨0, fun n => by simp [av]⟩
  add_mem' := by
    rintro a b ⟨C, hC⟩ ⟨D, hD⟩
    refine ⟨2 * C + 2 * D, fun n => ?_⟩
    calc av (fun x y => (a + b) n x y ^ 2) ≤ av (fun x y => 2 * a n x y ^ 2 + 2 * b n x y ^ 2) :=
          av_mono fun x y => by
            simp only [Pi.add_apply]; nlinarith [sq_nonneg (a n x y - b n x y)]
      _ = 2 * av (fun x y => a n x y ^ 2) + 2 * av (fun x y => b n x y ^ 2) := by rw [av_add, av_smul, av_smul]
      _ ≤ _ := by linarith [hC n, hD n]
  smul_mem' := by
    rintro r a ⟨C, hC⟩
    refine ⟨r ^ 2 * C, fun n => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
    rw [av_smul]
    exact mul_le_mul_of_nonneg_left (hC n) (sq_nonneg _)

theorem Bd.lim {s : ℕ → ℕ} (ω : Ultrafilter ℕ) (a b : Bd s) :
    ∃ l, Tendsto (fun n => av fun x y => a.1 n x y * b.1 n x y) ω (𝓝 l) := by
  obtain ⟨C, hC⟩ := a.2
  obtain ⟨D, hD⟩ := b.2
  refine exists_ulim ω _ ((C + D) / 2) fun n => (av_abs _).trans ((av_mul_le _ _).trans ?_)
  linarith [hC n, hD n]

noncomputable def ip {s : ℕ → ℕ} (ω : Ultrafilter ℕ) (a b : Bd s) : ℝ := (Bd.lim ω a b).choose

theorem ip_spec {s : ℕ → ℕ} (ω : Ultrafilter ℕ) (a b : Bd s) :
    Tendsto (fun n => av fun x y => a.1 n x y * b.1 n x y) ω (𝓝 (ip ω a b)) := (Bd.lim ω a b).choose_spec

/-- synonym without the product topology -/
def BdH (s : ℕ → ℕ) : Type := Bd s
noncomputable instance instBdH1 (s : ℕ → ℕ) : AddCommGroup (BdH s) := inferInstanceAs (AddCommGroup (Bd s))
noncomputable instance instBdH2 (s : ℕ → ℕ) : Module ℝ (BdH s) := inferInstanceAs (Module ℝ (Bd s))

noncomputable def ipCore (s : ℕ → ℕ) (ω : Ultrafilter ℕ) : PreInnerProductSpace.Core ℝ (BdH s) where
  inner a b := ip ω a b
  conj_inner_symm a b := by
    refine tendsto_nhds_unique (f := fun n => av fun x y => a.1 n x y * b.1 n x y) ?_ (ip_spec ω a b)
    have := ip_spec ω b a
    simpa only [mul_comm, conj_trivial] using this
  re_inner_nonneg a := by
    refine ge_of_tendsto' (ip_spec ω a a) fun n => av_nonneg fun x y => mul_self_nonneg _
  add_left a b c := by
    refine tendsto_nhds_unique (ip_spec ω (a+b) c) (((ip_spec ω a c).add (ip_spec ω b c)).congr fun n => ?_)
    rw [← av_add]; congr 1; ext x y; exact (add_mul (a.1 n x y) (b.1 n x y) (c.1 n x y)).symm
  smul_left a b r := by
    refine tendsto_nhds_unique (ip_spec ω (r • a) b) (((ip_spec ω a b).const_mul r).congr fun n => ?_)
    rw [← av_smul]; congr 1; ext x y; exact (mul_assoc r (a.1 n x y) (b.1 n x y)).symm

theorem hilb (s : ℕ → ℕ) (ω : Ultrafilter ℕ) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (ι : Bd s →ₗ[ℝ] H), ∀ a b : Bd s,
      Tendsto (fun n => av fun x y => a.1 n x y * b.1 n x y) ω (𝓝 (inner ℝ (ι a) (ι b))) := by
  let core := ipCore s ω
  let i1 : SeminormedAddCommGroup (BdH s) := @InnerProductSpace.Core.toSeminormedAddCommGroup ℝ (BdH s) _ _ _ core
  let i2 : InnerProductSpace ℝ (BdH s) := InnerProductSpace.ofCore core
  refine ⟨UniformSpace.Completion (BdH s), inferInstance, inferInstance, inferInstance,
    (UniformSpace.Completion.toComplL (𝕜 := ℝ) (E := BdH s)).toLinearMap, fun a b => ?_⟩
  have : inner ℝ ((UniformSpace.Completion.toComplL (𝕜 := ℝ) (E := BdH s)).toLinearMap a)
    ((UniformSpace.Completion.toComplL (𝕜 := ℝ) (E := BdH s)).toLinearMap b) = ip ω a b :=
    UniformSpace.Completion.inner_coe (𝕜 := ℝ) (E := BdH s) a b
  exact this ▸ ip_spec ω a b

/-! ### matrices -/
section mats
variable {n : Type} [Fintype n]

def ipm (a b : Matrix n n ℝ) : ℝ := ∑ i, ∑ j, a i j * b i j

theorem ipm_eq (a b : Matrix n n ℝ) : ipm a b = (a.transpose * b).trace := by
  simp only [ipm, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

theorem ipm_comm (a b : Matrix n n ℝ) : ipm a b = ipm b a := by
  simp only [ipm, mul_comm]

theorem ipm_self_nonneg (a : Matrix n n ℝ) : 0 ≤ ipm a a :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem ipm_cs (a b : Matrix n n ℝ) : ipm a b ^ 2 ≤ ipm a a * ipm b b := by
  have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (n × n)) (fun p => a p.1 p.2) (fun p => b p.1 p.2)
  simpa only [ipm, Fintype.sum_prod_type, sq] using this

theorem ipm_mul_le (a b : Matrix n n ℝ) : ipm (a * b) (a * b) ≤ ipm a a * ipm b b := by
  have h : ∀ i j, (a * b) i j * (a * b) i j ≤ (∑ k, a i k * a i k) * ∑ k, b k j * b k j := fun i j => by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => a i k) (fun k => b k j)
    simpa only [Matrix.mul_apply, sq] using this
  calc ipm (a * b) (a * b) ≤ ∑ i, ∑ j, (∑ k, a i k * a i k) * ∑ k, b k j * b k j :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
    _ = ipm a a * ipm b b := by
      simp only [ipm]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum, Finset.sum_comm]

theorem ipm_mul_left (a b c : Matrix n n ℝ) : ipm (a * b) c = ipm b (a.transpose * c) := by
  rw [ipm_eq, ipm_eq, Matrix.transpose_mul, Matrix.mul_assoc]

theorem ipm_mul_right (a y z : Matrix n n ℝ) : ipm a (y * z.transpose) = ipm (a * z) y := by
  rw [ipm_eq, ipm_eq, Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]

theorem ipm_sub_self (a b : Matrix n n ℝ) : ipm (a - b) (a - b) = ipm a a - 2 * ipm a b + ipm b b := by
  simp only [ipm, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Matrix.sub_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

variable [DecidableEq n]

theorem step_le {a : Matrix n n ℝ} (ha : a.transpose = a) (h1 : ipm a a ≤ 1) (w : Matrix n n ℝ) :
    ipm (a * w) (a * w) + ipm ((1 - a * a) * w) ((1 - a * a) * w) ≤ ipm w w := by
  have e : (1 - a * a) * w = w - a * (a * w) := by rw [sub_mul, one_mul, mul_assoc]
  have e2 : ipm w (a * (a * w)) = ipm (a * w) (a * w) := by
    rw [ipm_comm, ipm_mul_left, ha]
  have e3 := ipm_mul_le a (a * w)
  have := mul_le_mul_of_nonneg_right h1 (ipm_self_nonneg (a * w))
  rw [e, ipm_sub_self, e2]; linarith

def kap (a : Matrix n n ℝ) (m : ℕ) : Matrix n n ℝ := a * (1 - a * a) ^ m

theorem kap_mul_le {a : Matrix n n ℝ} (ha : a.transpose = a) (h1 : ipm a a ≤ 1) (y : Matrix n n ℝ) (m : ℕ) :
    ((m:ℝ) + 1) * ipm (kap a m * y) (kap a m * y) + ipm ((1 - a * a) ^ (m+1) * y) ((1 - a * a) ^ (m+1) * y) ≤ ipm y y := by
  induction m with
  | zero =>
    have := step_le ha h1 y
    simpa [kap] using this
  | succ m ih =>
    have c : Commute a (1 - a * a) := (Commute.one_right a).sub_right ((Commute.refl a).mul_right (Commute.refl a))
    have e : kap a (m+1) * y = (1 - a * a) * (kap a m * y) := by
      unfold kap
      rw [pow_succ', ← mul_assoc, ← mul_assoc, ← mul_assoc, c.eq]
    have e0 : kap a (m+1) * y = a * ((1 - a * a) ^ (m+1) * y) := by unfold kap; rw [mul_assoc]
    have e1 : ipm (kap a (m+1) * y) (kap a (m+1) * y) ≤ ipm (kap a m * y) (kap a m * y) := by
      rw [e]
      have := step_le ha h1 (kap a m * y)
      linarith [ipm_self_nonneg (a * (kap a m * y))]
    have e2 := step_le ha h1 ((1 - a * a) ^ (m+1) * y)
    rw [← e0, ← mul_assoc (1 - a * a), ← pow_succ'] at e2
    push_cast
    have := mul_le_mul_of_nonneg_left e1 (by positivity : (0:ℝ) ≤ (m:ℝ) + 1)
    linarith

theorem kap_bound {a : Matrix n n ℝ} (ha : a.transpose = a) (h1 : ipm a a ≤ 1) (y z : Matrix n n ℝ) (m : ℕ) :
    ipm (kap a m) (y * z.transpose) ^ 2 ≤ ipm y y * ipm z z / ((m:ℝ) + 1) := by
  rw [ipm_mul_right]
  have h := kap_mul_le ha h1 z m
  have h0 := ipm_self_nonneg ((1 - a * a) ^ (m+1) * z)
  have hm : (0:ℝ) < (m:ℝ) + 1 := by positivity
  have h2 : ipm (kap a m * z) (kap a m * z) ≤ ipm z z / ((m:ℝ) + 1) := by
    rw [le_div_iff₀ hm]; linarith
  calc _ ≤ ipm (kap a m * z) (kap a m * z) * ipm y y := ipm_cs _ _
    _ ≤ ipm z z / ((m:ℝ) + 1) * ipm y y := mul_le_mul_of_nonneg_right h2 (ipm_self_nonneg _)
    _ = _ := by ring

theorem kap_self_le {a : Matrix n n ℝ} (ha : a.transpose = a) (h1 : ipm a a ≤ 1) (m : ℕ) :
    ipm (kap a m) (kap a m) ≤ 1 := by
  induction m with
  | zero => simpa [kap] using h1
  | succ m ih =>
    have c : Commute a (1 - a * a) := (Commute.one_right a).sub_right ((Commute.refl a).mul_right (Commute.refl a))
    have e : kap a (m+1) = (1 - a * a) * (kap a m) := by
      unfold kap
      rw [pow_succ', ← mul_assoc, ← mul_assoc, c.eq]
    rw [e]
    have := step_le ha h1 (kap a m)
    linarith [ipm_self_nonneg (a * kap a m)]

theorem ipm_pow_le (a : Matrix n n ℝ) {C : ℝ} (h : ipm a a ≤ C) (k : ℕ) : ipm (a ^ (k+1)) (a ^ (k+1)) ≤ C ^ (k+1) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ]
    refine (ipm_mul_le _ _).trans ?_
    rw [pow_succ C]
    exact mul_le_mul ih h (ipm_self_nonneg _) ((ipm_self_nonneg _).trans ih)

end mats

/-- the polynomial identity, in any algebra -/
theorem kap_span {A : Type} [Ring A] [Algebra ℝ A] (a : A) (m : ℕ) :
    a - a * (1 - a * a) ^ m ∈ Submodule.span ℝ {x : A | ∃ k : ℕ, x = a ^ (k + 2)} := by
  set P := Submodule.span ℝ {x : A | ∃ k : ℕ, x = a ^ (k + 2)} with hP
  have hmul : ∀ x ∈ P, x * (a * a) ∈ P := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨k, rfl⟩ := h
      exact Submodule.subset_span ⟨k + 2, by rw [pow_add a (k+2) 2, sq]⟩
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul]; exact P.add_mem hx hy
    | smul r x _ hx => rw [smul_mul_assoc]; exact P.smul_mem r hx
  induction m with
  | zero => simp
  | succ m ih =>
    have e : a - a * (1 - a * a) ^ (m+1) = (a - a * (1 - a * a) ^ m) + (a ^ 3 - (a - a * (1 - a * a) ^ m) * (a * a)) := by
      rw [pow_succ]; noncomm_ring
    rw [e]
    exact P.add_mem ih (P.sub_mem (Submodule.subset_span ⟨1, rfl⟩) (hmul _ ih))

/-- walks -/
theorem walk {m : ℕ} (Ψ g : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) (k : ℕ) :
    ∑ φ : Fin (k + 1) → Fin (m+1), Ψ (φ 0) (φ (Fin.last k)) * ∏ i : Fin k, g (φ i.castSucc) (φ i.succ) =
      ∑ x, ∑ y, Ψ x y * (g ^ k) x y := by
  induction k generalizing Ψ with
  | zero =>
    rw [← (Equiv.funUnique (Fin 1) (Fin (m+1))).symm.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [Matrix.one_apply, Equiv.funUnique]
  | succ k ih =>
    rw [← (Fin.consEquiv (fun _ => Fin (m+1))).sum_comp, Fintype.sum_prod_type]
    have h : ∀ x : Fin (m+1), ∑ φ : Fin (k+1) → Fin (m+1),
        Ψ x (φ (Fin.last k)) * (g x (φ 0) * ∏ i : Fin k, g (φ i.castSucc) (φ i.succ)) =
        ∑ y, Ψ x y * (g ^ (k+1)) x y := by
      intro x
      have := ih (fun x' y => Ψ x y * g x x')
      calc _ = ∑ φ : Fin (k+1) → Fin (m+1), (Ψ x (φ (Fin.last k)) * g x (φ 0)) * ∏ i : Fin k, g (φ i.castSucc) (φ i.succ) :=
            Finset.sum_congr rfl fun φ _ => by ring
        _ = ∑ x', ∑ y, Ψ x y * g x x' * (g ^ k) x' y := this
        _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [pow_succ', Matrix.mul_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun z _ => by ring
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← h x]
    refine Finset.sum_congr rfl fun φ _ => ?_
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ]
    rfl

/-! ### cycles and weak sequential completeness -/
section cyc
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def cycT (k : ℕ) (f f' : X →L[ℝ] ℝ) : Test X where
  size := k + 2 + 1
  edges := insert (0, Fin.last (k+2)) (Finset.univ.image fun i : Fin (k+2) => (i.castSucc, i.succ))
  ordered := by
    intro e he
    rcases Finset.mem_insert.1 he with rfl | he
    · exact Fin.last_pos
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he
      exact Fin.castSucc_lt_succ
  label := fun e => if e = (0, Fin.last (k+2)) then f' else f

noncomputable def mA (f : X →L[ℝ] ℝ) (T : Target X) : Matrix (Fin (T.sizePred+1)) (Fin (T.sizePred+1)) ℝ :=
  fun x y => f (T.label x y) / ((T.sizePred + 1 : ℕ) : ℝ)

theorem cyc_density (k : ℕ) (f f' : X →L[ℝ] ℝ) (T : Target X) :
    density (cycT k f f') T = ipm (mA f' T) (mA f T ^ (k+2)) := by
  have hne : ∀ i : Fin (k+2), ((i.castSucc, i.succ) : Fin (k+2+1) × Fin (k+2+1)) ≠ (0, Fin.last (k+2)) := by
    intro i h
    have h1 : i.val = 0 := congrArg (fun e => e.1.val) h
    have h2 : i.val + 1 = k + 2 := congrArg (fun e => e.2.val) h
    omega
  have hN : ((T.sizePred + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  unfold density
  change (∑ φ : Fin (k+2+1) → Fin (T.sizePred + 1), ∏ e ∈ (cycT k f f').edges, _) / _ ^ (k+2+1) = _
  have hp : ∀ φ : Fin (k+2+1) → Fin (T.sizePred + 1),
      ∏ e ∈ (cycT k f f').edges, (cycT k f f').label e (T.label (φ e.1) (φ e.2)) =
      f' (T.label (φ 0) (φ (Fin.last (k+2)))) * ∏ i : Fin (k+2), f (T.label (φ i.castSucc) (φ i.succ)) := by
    intro φ
    simp only [cycT]
    rw [Finset.prod_insert, Finset.prod_image]
    · simp only [if_true]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [if_neg (hne i)]
    · intro i _ j _ h
      exact Fin.castSucc_injective _ (congrArg Prod.fst h)
    · intro h
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
      exact hne i hi
  have hg : (fun x y => f (T.label x y) : Matrix (Fin (T.sizePred+1)) (Fin (T.sizePred+1)) ℝ) =
      ((T.sizePred + 1 : ℕ) : ℝ) • mA f T := by
    ext x y
    simp only [Matrix.smul_apply, mA, smul_eq_mul]
    field_simp
  have hw := walk (fun x y => f' (T.label x y)) (fun x y => f (T.label x y)) (k+2)
  rw [Finset.sum_congr rfl fun φ _ => hp φ, hw, hg, smul_pow]
  simp only [ipm, Finset.sum_div, mA, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [pow_succ _ (k+2)]
  field_simp

def Zp (G : ℕ → Target X) (ω : Ultrafilter ℕ)
    (b : ∀ n, Matrix (Fin ((G n).sizePred+1)) (Fin ((G n).sizePred+1)) ℝ) : Prop :=
  ∃ x : X, ∀ f : X →L[ℝ] ℝ, Tendsto (fun n => ipm (mA f (G n)) (b n)) ω (𝓝 (f x))

theorem cyc_Z (hW : WeaklySeqComplete X) (G : ℕ → Target X)
    (hG : ∀ F : Test X, ∃ a : ℝ, Tendsto (fun n => density F (G n)) atTop (𝓝 a))
    (ω : Ultrafilter ℕ) (hω : (ω : Filter ℕ) ≤ atTop) (f : X →L[ℝ] ℝ) (k : ℕ) :
    Zp G ω (fun n => mA f (G n) ^ (k+2)) := by
  let xs : ℕ → X := fun n => ∑ x, ∑ y, ((mA f (G n) ^ (k+2)) x y / (((G n).sizePred + 1 : ℕ) : ℝ)) • (G n).label x y
  have hx : ∀ (f' : X →L[ℝ] ℝ) n, f' (xs n) = density (cycT k f f') (G n) := by
    intro f' n
    rw [cyc_density]
    simp only [xs, map_sum, map_smul, smul_eq_mul, ipm, mA]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  obtain ⟨x, hx'⟩ := hW xs (fun f' => by
    obtain ⟨a, ha⟩ := hG (cycT k f f')
    simp_rw [hx]
    exact ha.cauchySeq)
  refine ⟨x, fun f' => ?_⟩
  refine ((hx' f').mono_left hω).congr fun n => ?_
  rw [hx, cyc_density]

end cyc

/-! ### key step: averages over products are in X -/
section key

theorem Zclosed {X H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (T : (X →L[ℝ] ℝ) → H) (D : ℝ) (hD : 0 ≤ D)
    (hT : ∀ f, ‖T f‖ ≤ D * ‖f‖) : IsClosed {q : H | ∃ x : X, ∀ f, inner ℝ (T f) q = f x} := by
  refine isClosed_of_closure_subset fun q hq => ?_
  obtain ⟨y, hy, hyq⟩ := mem_closure_iff_seq_limit.1 hq
  choose x hx using hy
  have hle : ∀ n m, dist (x n) (x m) ≤ D * dist (y n) (y m) := by
    intro n m
    rw [dist_eq_norm, dist_eq_norm]
    refine NormedSpace.norm_le_dual_bound ℝ _ (by positivity) fun f => ?_
    rw [map_sub, ← hx n f, ← hx m f, ← inner_sub_right]
    refine (norm_inner_le_norm _ _).trans ?_
    have := mul_le_mul_of_nonneg_right (hT f) (norm_nonneg (y n - y m))
    linarith
  have hc : CauchySeq x := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    have h1 := (cauchySeq_iff_tendsto_dist_atTop_0.1 hyq.cauchySeq).const_mul D
    rw [mul_zero] at h1
    exact squeeze_zero (fun _ => dist_nonneg) (fun p => hle p.1 p.2) h1
  obtain ⟨x0, hx0⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨x0, fun f => ?_⟩
  refine tendsto_nhds_unique (f := fun n => inner ℝ (T f) (y n)) ?_ ?_ (l := atTop)
  · exact (Filter.Tendsto.inner tendsto_const_nhds hyq)
  · simp_rw [hx]
    exact (f.continuous.tendsto _).comp hx0

abbrev Mseq (s : ℕ → ℕ) := ∀ n, Matrix (Fin (s n + 1)) (Fin (s n + 1)) ℝ

noncomputable def Em (s : ℕ → ℕ) : Bd s →ₗ[ℝ] Mseq s where
  toFun g := fun n => fun x y => g.1 n x y / ((s n + 1 : ℕ) : ℝ)
  map_add' a b := by
    funext n; ext x y
    exact add_div _ _ _
  map_smul' r a := by
    funext n; ext x y
    exact mul_div_assoc _ _ _

theorem Em_apply {s : ℕ → ℕ} (g : Bd s) (n x y) : Em s g n x y = g.1 n x y / ((s n + 1 : ℕ) : ℝ) := rfl

theorem av_ipm {s : ℕ → ℕ} (g h : Bd s) (n : ℕ) :
    av (fun x y => g.1 n x y * h.1 n x y) = ipm (Em s g n) (Em s h n) := by
  simp only [av, ipm, Em_apply, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [div_mul_div_comm, sq]

theorem ofM {s : ℕ → ℕ} (b : Mseq s) (C : ℝ) (hb : ∀ n, ipm (b n) (b n) ≤ C) : ∃ g : Bd s, Em s g = b := by
  have hN : ∀ n, ((s n + 1 : ℕ) : ℝ) ≠ 0 := fun n => by positivity
  refine ⟨⟨fun n x y => ((s n + 1 : ℕ) : ℝ) * b n x y, C, fun n => ?_⟩, ?_⟩
  · refine le_trans (le_of_eq ?_) (hb n)
    simp only [av, ipm, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have := hN n
    field_simp
  · funext n; ext x y
    exact mul_div_cancel_left₀ _ (hN n)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem Zp.add {G : ℕ → Target X} {ω : Ultrafilter ℕ} {a b : Mseq (fun n => (G n).sizePred)}
    (ha : Zp G ω a) (hb : Zp G ω b) : Zp G ω (a + b) := by
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hb
  refine ⟨x + y, fun f => ?_⟩
  rw [map_add]
  refine ((hx f).add (hy f)).congr fun n => ?_
  simp only [ipm, ← Finset.sum_add_distrib, Pi.add_apply, Matrix.add_apply, mul_add]

theorem Zp.smul {G : ℕ → Target X} {ω : Ultrafilter ℕ} {a : Mseq (fun n => (G n).sizePred)}
    (ha : Zp G ω a) (r : ℝ) : Zp G ω (r • a) := by
  obtain ⟨x, hx⟩ := ha
  refine ⟨r • x, fun f => ?_⟩
  rw [map_smul]
  refine ((hx f).const_mul r).congr fun n => ?_
  simp only [ipm, Finset.mul_sum, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

/-- uniformly small against the kernels `kap` -/
def Dp {s : ℕ → ℕ} (A b : Mseq s) : Prop :=
  ∃ C : ℝ, ∀ m n, |ipm (kap (A n) m) (b n)| ≤ C / Real.sqrt ((m : ℝ) + 1)

theorem Dp.add {s : ℕ → ℕ} {A a b : Mseq s} (ha : Dp A a) (hb : Dp A b) : Dp A (a + b) := by
  obtain ⟨C, hC⟩ := ha
  obtain ⟨D, hD⟩ := hb
  refine ⟨C + D, fun m n => ?_⟩
  have : ipm (kap (A n) m) ((a + b) n) = ipm (kap (A n) m) (a n) + ipm (kap (A n) m) (b n) := by
    simp only [ipm, ← Finset.sum_add_distrib, Pi.add_apply, Matrix.add_apply, mul_add]
  rw [this, add_div]
  exact (abs_add_le _ _).trans (add_le_add (hC m n) (hD m n))

theorem Dp.smul {s : ℕ → ℕ} {A a : Mseq s} (ha : Dp A a) (r : ℝ) : Dp A (r • a) := by
  obtain ⟨C, hC⟩ := ha
  refine ⟨|r| * C, fun m n => ?_⟩
  have : ipm (kap (A n) m) ((r • a) n) = r * ipm (kap (A n) m) (a n) := by
    simp only [ipm, Finset.mul_sum, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [this, abs_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hC m n) (abs_nonneg _)

theorem Dp.mk {s : ℕ → ℕ} {A : Mseq s} (hs : ∀ n, (A n).transpose = A n) (h1 : ∀ n, ipm (A n) (A n) ≤ 1)
    (y z : Mseq s) (C : ℝ) (hC : ∀ n, ipm (y n) (y n) * ipm (z n) (z n) ≤ C) :
    Dp A (fun n => y n * (z n).transpose) := by
  refine ⟨Real.sqrt C, fun m n => ?_⟩
  rw [← Real.sqrt_div' _ (by positivity)]
  refine Real.abs_le_sqrt ((kap_bound (hs n) (h1 n) (y n) (z n) m).trans ?_)
  gcongr
  exact hC n

theorem mA_smul (t : ℝ) (f : X →L[ℝ] ℝ) (T : Target X) : mA (t • f) T = t • mA f T := by
  ext x y; simp [mA, mul_div_assoc]

theorem mA_symm (f : X →L[ℝ] ℝ) (T : Target X) : (mA f T).transpose = mA f T := by
  ext x y; simp only [mA, Matrix.transpose_apply, T.symm y x]

theorem mA_bound (f : X →L[ℝ] ℝ) (T : Target X) {C : ℝ} (hm : av (fun x y => ‖T.label x y‖ ^ 2) ≤ C) :
    ipm (mA f T) (mA f T) ≤ ‖f‖ ^ 2 * C := by
  have e : ipm (mA f T) (mA f T) = av (fun x y => (f (T.label x y)) ^ 2) := by
    simp only [av, ipm, mA, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [div_mul_div_comm, sq, sq]
  rw [e]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (sq_nonneg _))
  rw [← av_smul]
  refine av_mono fun x y => ?_
  rw [← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (f.le_opNorm _) 2

noncomputable def rowc {m : ℕ} (w : Fin (m+1) → ℝ) : Matrix (Fin (m+1)) (Fin (m+1)) ℝ := Matrix.of fun x _ => w x / ((m + 1 : ℕ) : ℝ)

theorem rowc_le {m : ℕ} {w : Fin (m+1) → ℝ} (hw : ∀ x, |w x| ≤ 1) : ipm (rowc w) (rowc w) ≤ 1 := by
  have e : ipm (rowc w) (rowc w) = av (fun (x : Fin (m + 1)) (_ : Fin (m + 1)) => w x ^ 2) := by
    simp only [av, ipm, rowc, Matrix.of_apply, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [div_mul_div_comm, sq, sq]
  rw [e, ← av_const (m := m) 1]
  refine av_mono fun x y => ?_
  rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hw x)

theorem rowc_mul {m : ℕ} (u v : Fin (m+1) → ℝ) (x y) :
    (rowc u * (rowc v).transpose) x y = u x * v y / ((m + 1 : ℕ) : ℝ) := by
  have hN : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [rowc, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem key [CompleteSpace X] (hW : WeaklySeqComplete X) (G : ℕ → Target X)
    (C : ℝ) (hm : ∀ n, av (fun x y => ‖(G n).label x y‖ ^ 2) ≤ C)
    (hG : ∀ F : Test X, ∃ a : ℝ, Tendsto (fun n => density F (G n)) atTop (𝓝 a))
    (ω : Ultrafilter ℕ) (hω : (ω : Filter ℕ) ≤ atTop)
    (u v : ∀ n, Fin ((G n).sizePred + 1) → ℝ) (hu : ∀ n x, |u n x| ≤ 1) (hv : ∀ n x, |v n x| ≤ 1) :
    ∃ x : X, ∀ f : X →L[ℝ] ℝ, Tendsto (fun n => av fun x y => f ((G n).label x y) * (u n x * v n y)) ω (𝓝 (f x)) := by
  set s : ℕ → ℕ := fun n => (G n).sizePred with hs
  have hC0 : 0 ≤ C := (av_nonneg fun x y => by positivity).trans (hm 0)
  obtain ⟨H, i1, i2, i3, ι, hι⟩ := hilb s ω
  have hin : ∀ a b : Bd s, Tendsto (fun n => ipm (Em s a n) (Em s b n)) ω (𝓝 (inner ℝ (ι a) (ι b))) :=
    fun a b => (hι a b).congr fun n => av_ipm a b n
  -- the kernels of functionals
  have hUex : ∀ f : X →L[ℝ] ℝ, ∃ g : Bd s, Em s g = fun n => mA f (G n) :=
    fun f => ofM _ (‖f‖ ^ 2 * C) fun n => mA_bound f (G n) (hm n)
  choose U hU using hUex
  have hUn : ∀ f, ‖ι (U f)‖ ≤ Real.sqrt C * ‖f‖ := by
    intro f
    have h1 : ‖ι (U f)‖ ^ 2 ≤ ‖f‖ ^ 2 * C := by
      rw [← real_inner_self_eq_norm_sq]
      refine le_of_tendsto' (hin (U f) (U f)) fun n => ?_
      rw [hU]; exact mA_bound f (G n) (hm n)
    have h2 := Real.abs_le_sqrt h1
    rw [abs_of_nonneg (norm_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), mul_comm] at h2
    exact h2
  -- the test product
  have hΦex : ∃ g : Bd s, g.1 = fun n x y => u n x * v n y := by
    refine ⟨⟨fun n x y => u n x * v n y, 1, fun n => ?_⟩, rfl⟩
    rw [← av_const (m := s n) 1]
    refine av_mono fun x y => ?_
    rw [← sq_abs, abs_mul]
    exact pow_le_one₀ (by positivity) (mul_le_one₀ (hu n x) (abs_nonneg _) (hv n y))
  obtain ⟨Φ, hΦ⟩ := hΦex
  let P : Submodule ℝ (Mseq s) := Submodule.span ℝ {b | ∃ (f : X →L[ℝ] ℝ) (k : ℕ), b = fun n => mA f (G n) ^ (k+2)}
  have hPZ : ∀ b ∈ P, Zp G ω b := by
    intro b hb
    induction hb using Submodule.span_induction with
    | mem x h => obtain ⟨f, k, rfl⟩ := h; exact cyc_Z hW G hG ω hω f k
    | zero => exact ⟨0, fun f => by simp [ipm]⟩
    | add x y _ _ hx hy => exact hx.add hy
    | smul r x _ hx => exact hx.smul r
  let Q : Submodule ℝ H := (P.comap (Em s)).map ι
  let Qc := Q.topologicalClosure
  have hZQ : ∀ q ∈ Qc, ∃ x : X, ∀ f, inner ℝ (ι (U f)) q = f x := by
    have hcl := Zclosed (X := X) (fun f => ι (U f)) (Real.sqrt C) (Real.sqrt_nonneg _) hUn
    have hsub : (Q : Set H) ⊆ {q : H | ∃ x : X, ∀ f, inner ℝ (ι (U f)) q = f x} := by
      rintro _ ⟨g, hg, rfl⟩
      obtain ⟨x, hx⟩ := hPZ _ hg
      refine ⟨x, fun f => ?_⟩
      have h1 := hin (U f) g
      rw [hU] at h1
      exact tendsto_nhds_unique h1 (hx f)
    exact fun q hq => hcl.closure_subset_iff.2 hsub hq
  have : CompleteSpace Qc := Submodule.topologicalClosure.completeSpace Q
  set p : H := Qc.starProjection (ι Φ) with hp
  have hpQ : p ∈ Qc := Submodule.starProjection_apply_mem _ _
  have hr : ∀ q ∈ Qc, inner ℝ q (ι Φ - p) = 0 := fun q hq =>
    (Submodule.sub_starProjection_mem_orthogonal (K := Qc) (ι Φ)) q hq
  have horth : ∀ f : X →L[ℝ] ℝ, inner ℝ (ι (U f)) (ι Φ - p) = 0 := by
    intro f
    set D := ‖f‖ ^ 2 * C with hD
    have hD0 : 0 ≤ D := by positivity
    set t : ℝ := 1 / (D + 1) with ht
    have ht0 : t ≠ 0 := by positivity
    have htD : t ^ 2 * D ≤ 1 := by
      rw [ht, div_pow, one_pow, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
      nlinarith
    let A : Mseq s := fun n => mA (t • f) (G n)
    have hAs : ∀ n, (A n).transpose = A n := fun n => mA_symm _ _
    have hA1 : ∀ n, ipm (A n) (A n) ≤ 1 := fun n => by
      refine (mA_bound (t • f) (G n) (hm n)).trans ?_
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_assoc]
      exact htD
    have hkex : ∀ m : ℕ, ∃ g : Bd s, Em s g = fun n => kap (A n) m := fun m =>
      ofM _ 1 fun n => kap_self_le (hAs n) (hA1 n) m
    choose kk hkk using hkex
    have hkn : ∀ m, ‖ι (kk m)‖ ≤ 1 := by
      intro m
      have h1 : ‖ι (kk m)‖ ^ 2 ≤ 1 := by
        rw [← real_inner_self_eq_norm_sq]
        refine le_of_tendsto' (hin (kk m) (kk m)) fun n => ?_
        rw [hkk]; exact kap_self_le (hAs n) (hA1 n) m
      nlinarith [norm_nonneg (ι (kk m))]
    have hdiff : ∀ m, ι (U (t • f)) - ι (kk m) ∈ Qc := by
      intro m
      refine Q.le_topologicalClosure ?_
      rw [← map_sub]
      refine Submodule.mem_map_of_mem ?_
      rw [Submodule.mem_comap, map_sub, hU, hkk]
      have h1 := kap_span A m
      refine Submodule.span_mono ?_ h1
      rintro _ ⟨k, rfl⟩
      exact ⟨t • f, k, rfl⟩
    have hscale : ι (U (t • f)) = t • ι (U f) := by
      have : U (t • f) = t • U f := by
        apply Subtype.ext
        have h1 : Em s (U (t • f)) = Em s (t • U f) := by
          rw [map_smul, hU, hU]; funext n; exact mA_smul t f (G n)
        funext n x y
        have h2 := congrFun (congrFun (congrFun h1 n) x) y
        have hN : ((s n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        exact (div_left_inj' hN).1 h2
      rw [this, map_smul]
    have hval : ∀ m, inner ℝ (ι (U (t • f))) (ι Φ - p) = inner ℝ (ι (kk m)) (ι Φ - p) := by
      intro m
      have := hr _ (hdiff m)
      rw [inner_sub_left] at this
      linarith
    have hDp : ∀ g : Bd s, Dp A (Em s g) → Tendsto (fun m => inner ℝ (ι (kk m)) (ι g)) atTop (𝓝 0) := by
      rintro g ⟨C', hC'⟩
      have hb : ∀ m : ℕ, |inner ℝ (ι (kk m)) (ι g)| ≤ C' / Real.sqrt ((m:ℝ) + 1) := by
        intro m
        refine le_of_tendsto' (hin (kk m) g).abs fun n => ?_
        rw [hkk]; exact hC' m n
      refine squeeze_zero_norm hb ?_
      refine Tendsto.div_atTop tendsto_const_nhds ?_
      exact Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have hDP : ∀ b ∈ P, Dp A b := by
      intro b hb
      induction hb using Submodule.span_induction with
      | mem x h =>
        obtain ⟨f', k, rfl⟩ := h
        have h1 := Dp.mk hAs hA1 (fun n => mA f' (G n) ^ (k+1)) (fun n => mA f' (G n))
          ((‖f'‖ ^ 2 * C) ^ (k+1) * (‖f'‖ ^ 2 * C)) (fun n => by
            have e1 := mA_bound f' (G n) (hm n)
            exact mul_le_mul (ipm_pow_le _ e1 k) e1 (ipm_self_nonneg _) (by positivity))
        simp only [mA_symm, ← pow_succ] at h1
        exact h1
      | zero => exact ⟨0, fun m n => by simp [ipm]⟩
      | add x y _ _ hx hy => exact hx.add hy
      | smul r x _ hx => exact hx.smul r
    have hDΦ : Dp A (Em s Φ) := by
      have h1 := Dp.mk hAs hA1 (fun n => rowc (u n)) (fun n => rowc (v n)) 1
        (fun n => mul_le_one₀ (rowc_le (hu n)) (ipm_self_nonneg _) (rowc_le (hv n)))
      convert h1 using 1
      funext n; ext x y
      rw [Em_apply, hΦ, rowc_mul]
    have hz : inner ℝ (ι (U (t • f))) (ι Φ - p) = 0 := by
      by_contra hne
      have hpos : 0 < |inner ℝ (ι (U (t • f))) (ι Φ - p)| := abs_pos.2 hne
      obtain ⟨q, hqQ, hq⟩ := Metric.mem_closure_iff.1 hpQ _ hpos
      obtain ⟨g, hg, rfl⟩ := hqQ
      have hlim : Tendsto (fun m => |inner ℝ (ι (kk m)) (ι Φ - ι g)| + dist p (ι g)) atTop (𝓝 (0 + dist p (ι g))) := by
        have h1 := (hDp Φ hDΦ).sub (hDp g (hDP _ hg))
        rw [sub_zero] at h1
        have h2 := h1.abs
        rw [abs_zero] at h2
        simp only [← inner_sub_right] at h2
        exact h2.add_const _
      have hge : ∀ m, |inner ℝ (ι (U (t • f))) (ι Φ - p)| ≤ |inner ℝ (ι (kk m)) (ι Φ - ι g)| + dist p (ι g) := by
        intro m
        rw [hval m]
        have e : ι Φ - p = (ι Φ - ι g) - (p - ι g) := by abel
        rw [e, inner_sub_right]
        refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [dist_eq_norm]
        exact mul_le_of_le_one_left (norm_nonneg _) (hkn m)
      have := ge_of_tendsto' hlim hge
      linarith
    rw [hscale, inner_smul_left] at hz
    exact (mul_eq_zero.1 hz).resolve_left (by simpa using ht0)
  obtain ⟨x, hx⟩ := hZQ p hpQ
  refine ⟨x, fun f => ?_⟩
  have h1 := horth f
  rw [inner_sub_right, hx f] at h1
  have h2 := hι (U f) Φ
  rw [sub_eq_zero.1 h1] at h2
  refine h2.congr fun n => ?_
  congr 1
  funext a b
  have h3 := congrFun (congrFun (congrFun (hU f) n) a) b
  have hN : ((s n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h4 : (U f).1 n a b = f ((G n).label a b) := (div_left_inj' hN).1 h3
  rw [h4, hΦ]

end key

/-! ### Radon-Nikodym step -/
section rnp
open ProbabilityTheory

theorem rnp {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (hR : HasRNP X)
    {S : Type} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S] (π : Measure S) [IsProbabilityMeasure π]
    (m : Lp ℝ 2 π →ₗ[ℝ] X) (h : S → ℝ) (hhm : Measurable h) (h0 : ∀ s, 0 ≤ h s) (hh : MemLp h 2 π)
    (hm : ∀ φ : Lp ℝ 2 π, ‖m φ‖ ≤ ∫ s, h s * |φ s| ∂π) :
    ∃ V : S → X, StronglyMeasurable V ∧ (∃ c : ℝ, 0 ≤ c ∧ ∀ s, ‖V s‖ ≤ c * (1 + h s)) ∧
      ∀ E (hE : MeasurableSet E), m (indicatorConstLp 2 hE (measure_ne_top π E) (1:ℝ)) = ∫ s in E, V s ∂π := by
  obtain ⟨θ, hθm, hθ⟩ := Measure.exists_measurable_map_eq π
  have hθp : MeasurePreserving θ volume π := ⟨hθm, hθ⟩
  let k : Lp ℝ 2 π →ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure unitInterval) := Lp.compMeasurePreservingₗᵢ ℝ θ hθp
  have hkc : ∀ φ : Lp ℝ 2 π, (k φ : unitInterval → ℝ) =ᵐ[volume] φ ∘ θ := fun φ => Lp.coeFn_compMeasurePreserving φ hθp
  let kd := ContinuousLinearMap.adjoint k.toContinuousLinearMap
  have hkd : ∀ φ, kd (k φ) = φ := fun φ =>
    congrArg (fun L : Lp ℝ 2 π →L[ℝ] Lp ℝ 2 π => L φ) k.adjoint_comp_self
  have hpos : ∀ s, (0:ℝ) < 1 + h s := fun s => by linarith [h0 s]
  have hcm : Measurable (fun s => (1 + h s)⁻¹) := (measurable_const.add hhm).inv
  have hcle : ∀ s, |(1 + h s)⁻¹| ≤ 1 := fun s => by
    rw [abs_of_pos (inv_pos.2 (hpos s))]; exact inv_le_one_of_one_le₀ (by linarith [h0 s])
  have hML : ∀ φ : Lp ℝ 2 π, MemLp (fun s => (1 + h s)⁻¹ * φ s) 2 π := fun φ => by
    refine MemLp.of_le (Lp.memLp φ) (hcm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable φ)) ?_
    refine Eventually.of_forall fun s => ?_
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hcle s)
  let M : Lp ℝ 2 π →ₗ[ℝ] Lp ℝ 2 π :=
    { toFun := fun φ => (hML φ).toLp _
      map_add' := fun a b => by
        rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
        filter_upwards [Lp.coeFn_add a b] with s hs
        simp only [hs, Pi.add_apply, mul_add]
      map_smul' := fun r a => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
        filter_upwards [Lp.coeFn_smul r a] with s hs
        simp only [hs, Pi.smul_apply, smul_eq_mul]
        ring }
  have hMc : ∀ φ, (M φ : S → ℝ) =ᵐ[π] fun s => (1 + h s)⁻¹ * φ s := fun φ => MemLp.coeFn_toLp (hML φ)
  have h21 : ∀ ψ : Lp ℝ 2 (volume : Measure unitInterval), MemLp ψ 1 volume := fun ψ =>
    (Lp.memLp ψ).mono_exponent (by norm_num)
  let e : Lp ℝ 2 (volume : Measure unitInterval) →ₗ[ℝ] Lp ℝ 1 (volume : Measure unitInterval) :=
    { toFun := fun ψ => (h21 ψ).toLp _
      map_add' := fun a b => by
        rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
        exact Lp.coeFn_add a b
      map_smul' := fun r a => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
        exact Lp.coeFn_smul r a }
  have hec : ∀ ψ, (e ψ : unitInterval → ℝ) =ᵐ[volume] ψ := fun ψ => MemLp.coeFn_toLp (h21 ψ)
  have hed : DenseRange e := by
    have := ContinuousMap.toLp_denseRange (p := 1) ℝ (volume : Measure unitInterval) ℝ (by norm_num)
    refine this.mono ?_
    rintro _ ⟨F, rfl⟩
    refine ⟨ContinuousMap.toLp 2 volume ℝ F, ?_⟩
    apply Lp.ext
    filter_upwards [hec (ContinuousMap.toLp 2 volume ℝ F), ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) volume F,
      ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) volume F] with t h1 h2 h3
    rw [h1, h2, h3]
  -- the adjoint is an L¹ contraction
  have hcontr : ∀ ψ : Lp ℝ 2 (volume : Measure unitInterval), ∫ s, |kd ψ s| ∂π ≤ ∫ t, |ψ t| := by
    intro ψ
    let sg : S → ℝ := fun s => if 0 ≤ kd ψ s then 1 else -1
    have hsgm : Measurable sg :=
      Measurable.ite (measurableSet_le measurable_const (Lp.stronglyMeasurable (kd ψ)).measurable) measurable_const measurable_const
    have hsg1 : ∀ s, ‖sg s‖ ≤ 1 := fun s => by simp only [sg]; split_ifs <;> simp
    have hsgL : MemLp sg 2 π := MemLp.of_bound hsgm.aestronglyMeasurable 1 (Eventually.of_forall hsg1)
    have e1 : ∫ s, |kd ψ s| ∂π = inner ℝ (hsgL.toLp sg) (kd ψ) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp hsgL] with s hs
      rw [hs]
      simp only [sg, RCLike.inner_apply, conj_trivial]
      split_ifs with h1
      · rw [abs_of_nonneg h1, mul_one]
      · rw [abs_of_neg (not_le.1 h1)]; ring
    rw [e1, ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
    refine (le_abs_self _).trans (abs_integral_le_integral_abs.trans ?_)
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) ((h21 ψ).integrable le_rfl).abs ?_
    filter_upwards [hkc (hsgL.toLp sg), hθp.quasiMeasurePreserving.ae (MemLp.coeFn_toLp hsgL)] with t h1 h2
    have h3 : (k.toContinuousLinearMap (hsgL.toLp sg) : unitInterval → ℝ) t = sg (θ t) := h1.trans h2
    rw [h3]
    refine (abs_real_inner_le_norm _ _).trans ?_
    exact mul_le_of_le_one_left (norm_nonneg _) (hsg1 _)
  let T : Lp ℝ 1 (volume : Measure unitInterval) →L[ℝ] X := (m ∘ₗ M ∘ₗ kd.toLinearMap).extendOfNorm e
  have hT : ∀ ψ, T (e ψ) = m (M (kd ψ)) := by
    intro ψ
    refine LinearMap.extendOfNorm_eq hed ⟨1, fun ψ => ?_⟩ ψ
    rw [one_mul, L1.norm_eq_integral_norm]
    have e1 : ∫ t, ‖e ψ t‖ = ∫ t, |ψ t| := integral_congr_ae (by
      filter_upwards [hec ψ] with t ht; rw [ht, Real.norm_eq_abs])
    rw [e1]
    refine le_trans ?_ (hcontr ψ)
    refine (hm _).trans ?_
    refine integral_mono_of_nonneg (Eventually.of_forall fun s => mul_nonneg (h0 s) (abs_nonneg _)) ?_ ?_
    · exact (((Lp.memLp (kd ψ)).mono_exponent (by norm_num : (1:ℝ≥0∞) ≤ 2)).integrable le_rfl).abs
    · filter_upwards [hMc (kd ψ)] with s hs
      change h s * |(M (kd ψ) : S → ℝ) s| ≤ _
      rw [hs, abs_mul, abs_of_pos (inv_pos.2 (hpos s)), ← mul_assoc]
      refine mul_le_of_le_one_left (abs_nonneg _) ?_
      rw [← div_eq_mul_inv, div_le_one (hpos s)]; linarith
  obtain ⟨g, hg, hgT⟩ := hR T
  -- bounded strongly measurable version
  obtain ⟨g', hg'm, ⟨c, hc0, hc⟩, hgg'⟩ : ∃ g' : unitInterval → X, StronglyMeasurable g' ∧ (∃ c : ℝ, 0 ≤ c ∧ ∀ t, ‖g' t‖ ≤ c) ∧ g =ᵐ[volume] g' := by
    let g1 := hg.1.mk g
    have hg1 : StronglyMeasurable g1 := hg.1.stronglyMeasurable_mk
    let c : ℝ := (eLpNormEssSup g volume).toReal
    refine ⟨{t | ‖g1 t‖ ≤ c}.indicator g1, hg1.indicator (measurableSet_le hg1.norm.measurable measurable_const),
      ⟨c, ENNReal.toReal_nonneg, fun t => ?_⟩, ?_⟩
    · by_cases ht : ‖g1 t‖ ≤ c
      · rw [Set.indicator_of_mem (by exact ht)]; exact ht
      · rw [Set.indicator_of_notMem (by exact ht), norm_zero]; exact ENNReal.toReal_nonneg
    · have hlt : eLpNormEssSup g volume ≠ ⊤ := by
        have := hg.2; rw [eLpNorm_exponent_top] at this; exact this.ne
      filter_upwards [hg.1.ae_eq_mk, ae_le_eLpNormEssSup (f := g) (μ := volume)] with t h1 h2
      have : ‖g1 t‖ ≤ c := by
        change ‖hg.1.mk g t‖ ≤ c
        rw [← h1]
        have := ENNReal.toReal_mono hlt h2
        simpa using this
      rw [Set.indicator_of_mem (by exact this)]
      exact h1
  have hgT' : ∀ f : Lp ℝ 1 (volume : Measure unitInterval), T f = ∫ x, f x • g' x := fun f => by
    rw [hgT f]
    refine integral_congr_ae ?_
    filter_upwards [hgg'] with t ht; rw [ht]
  let κ := condDistrib (id : unitInterval → unitInterval) θ volume
  refine ⟨fun s => (1 + h s) • ∫ t, g' t ∂(κ s), ?_, ⟨c, hc0, fun s => ?_⟩, fun E hE => ?_⟩
  · exact (measurable_const.add hhm).stronglyMeasurable.smul hg'm.integral_kernel
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hpos s), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (hpos s).le
    refine (norm_integral_le_of_norm_le_const (Eventually.of_forall hc)).trans ?_
    simp
  · let w : S → ℝ := E.indicator (fun s => 1 + h s)
    have hwm : Measurable w := (measurable_const.add hhm).indicator hE
    have hwL : MemLp w 2 π := ((memLp_const (1:ℝ)).add hh).indicator hE
    have h1 := hT (k (hwL.toLp w))
    have e1 : M (kd (k (hwL.toLp w))) = indicatorConstLp 2 hE (measure_ne_top π E) (1:ℝ) := by
      rw [hkd]
      apply Lp.ext
      filter_upwards [hMc (hwL.toLp w), MemLp.coeFn_toLp hwL, indicatorConstLp_coeFn (p := 2) (hs := hE) (hμs := measure_ne_top π E) (c := (1:ℝ))] with s h1 h2 h3
      rw [h1, h2, h3]
      by_cases hs : s ∈ E
      · simp only [w, Set.indicator_of_mem hs]; exact inv_mul_cancel₀ (hpos s).ne'
      · simp only [w, Set.indicator_of_notMem hs, mul_zero]
    rw [← e1, ← h1, hgT']
    have e2 : ∫ x, (e (k (hwL.toLp w)) x) • g' x = ∫ x, w (θ x) • g' x := by
      refine integral_congr_ae ?_
      filter_upwards [hec (k (hwL.toLp w)), hkc (hwL.toLp w), hθp.quasiMeasurePreserving.ae (MemLp.coeFn_toLp hwL)] with t h1 h2 h3
      rw [h1, h2, Function.comp_apply, h3]
    rw [e2, ← integral_indicator hE]
    have hcp : π ⊗ₘ κ = (volume : Measure unitInterval).map (fun t => (θ t, t)) := by
      rw [← hθ]; exact compProd_map_condDistrib aemeasurable_id
    have hFm : StronglyMeasurable (fun p : S × unitInterval => w p.1 • g' p.2) :=
      (hwm.stronglyMeasurable.comp_measurable measurable_fst).smul (hg'm.comp_measurable measurable_snd)
    have hpm : Measurable (fun t : unitInterval => (θ t, t)) := hθm.prodMk measurable_id
    have e3 : ∫ x, w (θ x) • g' x = ∫ p, w p.1 • g' p.2 ∂(π ⊗ₘ κ) := by
      rw [hcp, integral_map hpm.aemeasurable hFm.aestronglyMeasurable]
    have hint : Integrable (fun p : S × unitInterval => w p.1 • g' p.2) (π ⊗ₘ κ) := by
      rw [hcp, integrable_map_measure hFm.aestronglyMeasurable hpm.aemeasurable]
      have hw1 : Integrable (fun t => w (θ t)) volume :=
        hθp.integrable_comp_of_integrable ((hwL.mono_exponent (by norm_num : (1:ℝ≥0∞) ≤ 2)).integrable le_rfl)
      exact hw1.smul_bdd c hg'm.aestronglyMeasurable (Eventually.of_forall hc)
    rw [e3, Measure.integral_compProd hint]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [integral_smul]
    by_cases hs : s ∈ E
    · simp only [w, Set.indicator_of_mem hs]
    · simp only [w, Set.indicator_of_notMem hs, zero_smul]

end rnp

/-! ### tools -/
section tools

theorem approx (π : Measure (Cu × Cu)) [IsProbabilityMeasure π] (h : Cu × Cu → ℝ) (hm : Measurable h) (lo K : ℝ)
    (hlK : lo ≤ K) (hlo : ∀ z, lo ≤ h z) (hK : ∀ z, h z ≤ K) :
    ∃ σ : ℕ → C(Cu × Cu, ℝ), (∀ j z, lo ≤ σ j z ∧ σ j z ≤ K) ∧ ∀ᵐ z ∂π, Tendsto (fun j => σ j z) atTop (𝓝 (h z)) := by
  have hL : MemLp h 1 π := MemLp.of_bound hm.aestronglyMeasurable (max |lo| |K|)
    (Eventually.of_forall fun z => abs_le_max_abs_abs (hlo z) (hK z))
  have hex : ∀ j : ℕ, ∃ g : BoundedContinuousFunction (Cu × Cu) ℝ, eLpNorm (h - (g : Cu × Cu → ℝ)) 1 π ≤ ((j : ℝ≥0∞) + 1)⁻¹ ∧ MemLp g 1 π :=
    fun j => hL.exists_boundedContinuous_eLpNorm_sub_le (by norm_num) (by simp)
  choose g hg hgL using hex
  have hT : TendstoInMeasure π (fun j => (g j : Cu × Cu → ℝ)) atTop h := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 1) (by norm_num) (fun j => (hgL j).1) hL.1 ?_
    have h1 : Tendsto (fun j : ℕ => ((j : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
      have := (ENNReal.tendsto_inv_nat_nhds_zero).comp (tendsto_add_atTop_nat 1)
      simpa [Function.comp_def] using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le) fun j => ?_
    have := hg j
    rwa [eLpNorm_sub_comm] at this
  obtain ⟨ns, -, hns⟩ := hT.exists_seq_tendsto_ae
  refine ⟨fun j => ⟨fun z => max lo (min K (g (ns j) z)), by fun_prop⟩, fun j z => ⟨le_max_left _ _, ?_⟩, ?_⟩
  · exact max_le hlK (min_le_left _ _)
  · filter_upwards [hns] with z hz
    have h1 := (tendsto_const_nhds (x := lo)).max ((tendsto_const_nhds (x := K)).min hz)
    rw [min_eq_right (hK z), max_eq_right (hlo z)] at h1
    exact h1

theorem prod_dense (Q : Submodule ℝ C(Cu × Cu, ℝ)) (hQ : IsClosed (Q : Set C(Cu × Cu, ℝ)))
    (h : ∀ f g : C(Cu, ℝ), (⟨fun z => f z.1 * g z.2, by fun_prop⟩ : C(Cu × Cu, ℝ)) ∈ Q) : ∀ F, F ∈ Q := by
  let S : Set C(Cu × Cu, ℝ) := {F | (∃ f : C(Cu, ℝ), F = ⟨fun z => f z.1, by fun_prop⟩) ∨ ∃ f : C(Cu, ℝ), F = ⟨fun z => f z.2, by fun_prop⟩}
  have hA : (Algebra.adjoin ℝ S).topologicalClosure = ⊤ := by
    refine ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _ ?_
    intro x y hxy
    by_cases h1 : x.1 = y.1
    · have h2 : x.2 ≠ y.2 := fun h2 => hxy (Prod.ext h1 h2)
      obtain ⟨i, hi⟩ := Function.ne_iff.1 h2
      refine ⟨_, ⟨⟨fun z => ((z.2 i : Set.Icc (-1:ℝ) 1) : ℝ), by fun_prop⟩, Algebra.subset_adjoin (Or.inr ⟨⟨fun w => ((w i : Set.Icc (-1:ℝ) 1) : ℝ), by fun_prop⟩, rfl⟩), rfl⟩, ?_⟩
      exact fun h => hi (Subtype.ext h)
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 h1
      refine ⟨_, ⟨⟨fun z => ((z.1 i : Set.Icc (-1:ℝ) 1) : ℝ), by fun_prop⟩, Algebra.subset_adjoin (Or.inl ⟨⟨fun w => ((w i : Set.Icc (-1:ℝ) 1) : ℝ), by fun_prop⟩, rfl⟩), rfl⟩, ?_⟩
      exact fun h => hi (Subtype.ext h)
  have hsub : ((Algebra.adjoin ℝ S : Subalgebra ℝ C(Cu × Cu, ℝ)) : Set C(Cu × Cu, ℝ)) ⊆ Q := by
    intro F hF
    have hF' : F ∈ Subalgebra.toSubmodule (Algebra.adjoin ℝ S) := hF
    rw [Algebra.adjoin_eq_span] at hF'
    refine (Submodule.span_le.2 ?_) hF'
    intro M hM
    have : ∃ f g : C(Cu, ℝ), M = ⟨fun z => f z.1 * g z.2, by fun_prop⟩ := by
      induction hM using Submonoid.closure_induction with
      | mem x hx =>
        rcases hx with ⟨f, rfl⟩ | ⟨f, rfl⟩
        · exact ⟨f, 1, by ext z; simp⟩
        · exact ⟨1, f, by ext z; simp⟩
      | one => exact ⟨1, 1, by ext z; simp⟩
      | mul x y _ _ hx hy =>
        obtain ⟨f, g, rfl⟩ := hx
        obtain ⟨f', g', rfl⟩ := hy
        exact ⟨f * f', g * g', by ext z; simp; ring⟩
    obtain ⟨f, g, rfl⟩ := this
    exact h f g
  intro F
  have hF : F ∈ (Algebra.adjoin ℝ S).topologicalClosure := by rw [hA]; trivial
  exact hQ.closure_subset_iff.2 hsub hF

theorem ctbl_span {H I : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] (Φ : I → H) (q : H)
    (hq : q ∈ (Submodule.span ℝ (Set.range Φ)).topologicalClosure) :
    ∃ T : Set I, T.Countable ∧ q ∈ (Submodule.span ℝ (Φ '' T)).topologicalClosure := by
  obtain ⟨y, hy, hyq⟩ := mem_closure_iff_seq_limit.1 hq
  have hfin : ∀ n, ∃ c : I →₀ ℝ, (c.sum fun i a => a • Φ i) = y n := fun n =>
    (Finsupp.mem_span_range_iff_exists_finsupp).1 (hy n)
  choose c hc using hfin
  refine ⟨⋃ n, (c n).support, Set.countable_iUnion fun n => (c n).support.countable_toSet, ?_⟩
  refine mem_closure_iff_seq_limit.2 ⟨y, fun n => ?_, hyq⟩
  rw [← hc n]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, ?_, rfl⟩)
  exact Set.mem_iUnion.2 ⟨n, hi⟩

theorem sepd {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (S : Set X) (hS : S.Countable) :
    ∃ d : ℕ → (X →L[ℝ] ℝ), ∀ x ∈ (Submodule.span ℝ S).topologicalClosure, (∀ k, d k x = 0) → x = 0 := by
  have h1 : TopologicalSpace.IsSeparable (closure (Submodule.span ℝ S : Set X)) := hS.isSeparable.span.closure
  obtain ⟨c, hc, hcl⟩ := h1
  have hne : c.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, closure_empty] at hcl
    exact hcl (subset_closure (Submodule.zero_mem _))
  obtain ⟨y, rfl⟩ := hc.exists_eq_range hne
  have hd : ∀ k, ∃ g : X →L[ℝ] ℝ, ‖g‖ ≤ 1 ∧ g (y k) = ‖y k‖ := fun k => by
    simpa using! exists_dual_vector'' ℝ (y k)
  choose d hd1 hd2 using hd
  refine ⟨d, fun x hx h => ?_⟩
  by_contra hne
  have hpos : 0 < ‖x‖ / 2 := by positivity
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := Metric.mem_closure_iff.1 (hcl hx) _ hpos
  have e1 : ‖y k‖ ≤ ‖y k - x‖ := by
    have : d k (y k - x) = ‖y k‖ := by rw [map_sub, h k, hd2, sub_zero]
    rw [← this]
    refine (le_abs_self _).trans (((d k).le_opNorm _).trans ?_)
    exact mul_le_of_le_one_left (norm_nonneg _) (hd1 k)
  have e2 : ‖x‖ ≤ ‖y k‖ + ‖y k - x‖ := by
    have := norm_sub_le (y k) (y k - x)
    simpa using this
  rw [dist_comm, dist_eq_norm] at hk
  linarith

theorem hmom (π : Measure (Cu × Cu)) [IsProbabilityMeasure π] (g : Cu × Cu → ℝ) (hgm : Measurable g) (hg : Integrable g π)
    (q : ℕ) (C : ℝ) (hs : ∀ σ : C(Cu × Cu, ℝ), (∀ z, 0 ≤ σ z) →
      ((q:ℝ) + 2) * ∫ z, g z * σ z ^ (q+1) ∂π ≤ C + ((q:ℝ) + 1) * ∫ z, σ z ^ (q+2) ∂π) :
    MemLp (fun z => max (g z) 0) ((q + 2 : ℕ) : ℝ≥0∞) π := by
  have hbd : ∀ K : ℕ, ∫ z, (min (max (g z) 0) K) ^ (q+2) ∂π ≤ C := by
    intro K
    have hh0 : ∀ z, 0 ≤ min (max (g z) 0) (K:ℝ) := fun z => le_min (le_max_right _ _) (by positivity)
    obtain ⟨σ, hσ, hσt⟩ := approx π (fun z => min (max (g z) 0) (K:ℝ)) ((hgm.max measurable_const).min measurable_const) 0 K (by positivity) hh0 (fun z => min_le_right _ _)
    have t1 : Tendsto (fun j => ∫ z, g z * σ j z ^ (q+1) ∂π) atTop (𝓝 (∫ z, g z * (min (max (g z) 0) (K:ℝ)) ^ (q+1) ∂π)) := by
      refine tendsto_integral_of_dominated_convergence (fun z => |g z| * (K:ℝ) ^ (q+1)) (fun j => ?_) (hg.abs.mul_const _) (fun j => ?_) ?_
      · exact (hgm.mul ((σ j).continuous.measurable.pow_const _)).aestronglyMeasurable
      · refine Eventually.of_forall fun z => ?_
        rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hσ j z).1]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hσ j z).1 (hσ j z).2 _) (abs_nonneg _)
      · filter_upwards [hσt] with z hz
        exact (hz.pow _).const_mul _
    have t2 : Tendsto (fun j => ∫ z, σ j z ^ (q+2) ∂π) atTop (𝓝 (∫ z, (min (max (g z) 0) (K:ℝ)) ^ (q+2) ∂π)) := by
      refine tendsto_integral_of_dominated_convergence (fun z => (K:ℝ) ^ (q+2)) (fun j => ?_) (integrable_const _) (fun j => ?_) ?_
      · exact ((σ j).continuous.measurable.pow_const _).aestronglyMeasurable
      · refine Eventually.of_forall fun z => ?_
        rw [norm_pow, Real.norm_eq_abs, abs_of_nonneg (hσ j z).1]
        exact pow_le_pow_left₀ (hσ j z).1 (hσ j z).2 _
      · filter_upwards [hσt] with z hz
        exact hz.pow _
    have t3 := le_of_tendsto_of_tendsto' (t1.const_mul ((q:ℝ) + 2)) ((t2.const_mul ((q:ℝ) + 1)).const_add C) fun j => hs (σ j) fun z => (hσ j z).1
    have hb : ∀ z, |min (max (g z) 0) (K:ℝ)| ≤ K := fun z => by rw [abs_of_nonneg (hh0 z)]; exact min_le_right _ _
    have hmm : Measurable (fun z => min (max (g z) 0) (K:ℝ)) := (hgm.max measurable_const).min measurable_const
    have t4 : ∫ z, (min (max (g z) 0) (K:ℝ)) ^ (q+2) ∂π ≤ ∫ z, g z * (min (max (g z) 0) (K:ℝ)) ^ (q+1) ∂π := by
      refine integral_mono ?_ ?_ fun z => ?_
      · refine Integrable.of_bound (hmm.pow_const _).aestronglyMeasurable ((K:ℝ) ^ (q+2)) (Eventually.of_forall fun z => ?_)
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hb z) _
      · refine hg.mul_bdd (c := (K:ℝ) ^ (q+1)) (hmm.pow_const _).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hb z) _
      · change (min (max (g z) 0) (K:ℝ)) ^ (q+2) ≤ g z * (min (max (g z) 0) (K:ℝ)) ^ (q+1)
        rcases le_total (g z) 0 with h | h
        · rw [max_eq_right h, min_eq_left (by positivity : (0:ℝ) ≤ K)]; simp
        · rw [max_eq_left h, pow_succ' _ (q+1)]
          exact mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg (le_min h (by positivity)) _)
    nlinarith
  have hC0 : 0 ≤ C := le_trans (integral_nonneg fun z => pow_nonneg (le_min (le_max_right _ _) (by positivity)) _) (hbd 0)
  have hmax : Measurable (fun z => max (g z) 0) := hgm.max measurable_const
  refine ⟨hmax.aestronglyMeasurable, ?_⟩
  have hle : ∀ K : ℕ, eLpNorm (fun z => min (max (g z) 0) (K:ℝ)) ((q+2 : ℕ) : ℝ≥0∞) π ≤ ENNReal.ofReal (C ^ (((q+2 : ℕ) : ℝ)⁻¹)) := by
    intro K
    have hh0 : ∀ z, 0 ≤ min (max (g z) 0) (K:ℝ) := fun z => le_min (le_max_right _ _) (by positivity)
    have hM : MemLp (fun z => min (max (g z) 0) (K:ℝ)) ((q+2 : ℕ) : ℝ≥0∞) π := by
      refine MemLp.of_bound (hmax.min measurable_const).aestronglyMeasurable (K:ℝ) (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hh0 z)]; exact min_le_right _ _
    rw [hM.eLpNorm_eq_integral_rpow_norm (by simp) (by simp)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [ENNReal.toReal_natCast]
    refine Real.rpow_le_rpow (integral_nonneg fun z => by positivity) ?_ (by positivity)
    refine le_trans (le_of_eq ?_) (hbd K)
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [Real.rpow_natCast, Real.norm_eq_abs, abs_of_nonneg (hh0 z)]
  refine lt_of_le_of_lt (Lp.eLpNorm_le_of_ae_tendsto (u := atTop) (Eventually.of_forall hle) (fun K => (hmax.min measurable_const).aestronglyMeasurable) ?_) ENNReal.ofReal_lt_top
  refine Eventually.of_forall fun z => ?_
  obtain ⟨N, hN⟩ := exists_nat_ge (max (g z) 0)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with K hK
  rw [min_eq_left (hN.trans (by exact_mod_cast hK))]

end tools

/-! ### the isometry -/
section jex

noncomputable def kF {s : ℕ → ℕ} (c : ∀ n, Fin (s n + 1) → Cu) : C(Cu × Cu, ℝ) →ₗ[ℝ] Bd s where
  toFun F := ⟨fun n x y => F (c n x, c n y), ‖F‖ ^ 2, fun n => by
    rw [← av_const (m := s n) (‖F‖ ^ 2)]
    refine av_mono fun x y => ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (F.norm_coe_le_norm _) 2⟩
  map_add' a b := rfl
  map_smul' r a := rfl

theorem Jex {s : ℕ → ℕ} {ω : Ultrafilter ℕ} {c : ∀ n, Fin (s n + 1) → Cu} {ν : Measure Cu}
    [IsProbabilityMeasure ν] (hWL : WL s ω c ν) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (ι : Bd s →ₗ[ℝ] H)
    (hι : ∀ a b : Bd s, Tendsto (fun n => av fun x y => a.1 n x y * b.1 n x y) ω (𝓝 (inner ℝ (ι a) (ι b)))) :
    ∃ J : Lp ℝ 2 (ν.prod ν) →ₗᵢ[ℝ] H, ∀ F : C(Cu × Cu, ℝ), J (ContinuousMap.toLp 2 (ν.prod ν) ℝ F) = ι (kF c F) := by
  let e : C(Cu × Cu, ℝ) →ₗ[ℝ] Lp ℝ 2 (ν.prod ν) := (ContinuousMap.toLp 2 (ν.prod ν) ℝ).toLinearMap
  have hed : DenseRange e := ContinuousMap.toLp_denseRange (p := 2) ℝ (ν.prod ν) ℝ (by norm_num)
  have hn : ∀ F, ‖(ι ∘ₗ kF c) F‖ = ‖e F‖ := by
    intro F
    have h1 : ‖(ι ∘ₗ kF c) F‖ ^ 2 = ∫ z, F z * F z ∂(ν.prod ν) := by
      rw [← real_inner_self_eq_norm_sq]
      exact tendsto_nhds_unique (hι (kF c F) (kF c F)) (hWL.two (F * F))
    have h2 : ‖e F‖ ^ 2 = ∫ z, F z * F z ∂(ν.prod ν) := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (ν.prod ν) F] with z hz
      change inner ℝ ((ContinuousMap.toLp 2 (ν.prod ν) ℝ F : Cu × Cu → ℝ) z) ((ContinuousMap.toLp 2 (ν.prod ν) ℝ F : Cu × Cu → ℝ) z) = _
      rw [hz]; simp [sq]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (h1.trans h2.symm)
  let J0 : Lp ℝ 2 (ν.prod ν) →L[ℝ] H := (ι ∘ₗ kF c).extendOfNorm e
  have hJ0 : ∀ F, J0 (e F) = ι (kF c F) := fun F =>
    LinearMap.extendOfNorm_eq hed ⟨1, fun F => by rw [one_mul, hn]⟩ F
  have hiso : ∀ φ, ‖J0 φ‖ = ‖φ‖ := by
    intro φ
    refine hed.induction_on φ (isClosed_eq J0.continuous.norm continuous_norm) fun F => ?_
    rw [hJ0]; exact hn F
  exact ⟨⟨J0.toLinearMap, hiso⟩, hJ0⟩

end jex

/-! ### small lemmas -/
section pre

theorem young_nat (t s : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) (n : ℕ) : ((n:ℝ) + 1) * (t * s ^ n) ≤ t ^ (n+1) + n * s ^ (n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := mul_le_mul_of_nonneg_left ih hs
    have h2 : 0 ≤ (t - s) * (t ^ (n+1) - s ^ (n+1)) := by
      rcases le_total t s with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [pow_le_pow_left₀ ht h (n+1)])
      · exact mul_nonneg (by linarith) (by linarith [pow_le_pow_left₀ hs h (n+1)])
    push_cast
    ring_nf at h1 h2 ⊢
    nlinarith

theorem eq_dual {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x y : X} (h : ∀ f : X →L[ℝ] ℝ, f x = f y) : x = y := by
  by_contra hne
  obtain ⟨f, hf⟩ := SeparatingDual.exists_ne_zero (R := ℝ) (sub_ne_zero.2 hne)
  exact hf (by rw [map_sub, h, sub_self])

theorem mem_of_dual {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (Y : Submodule ℝ X) (hY : IsClosed (Y : Set X))
    (x : X) (h : ∀ f : X →L[ℝ] ℝ, (∀ z ∈ Y, f z = 0) → f x = 0) : x ∈ Y := by
  by_contra hx
  have : IsClosed (Y : Set X) := hY
  have hne : Y.mkQ x ≠ 0 := by simpa using hx
  obtain ⟨g, hg⟩ := SeparatingDual.exists_ne_zero (R := ℝ) hne
  refine hg (h (g.comp Y.mkQL) fun z hz => ?_)
  change g (Y.mkQ z) = 0
  rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero Y).2 hz]
  simp

end pre

/-! ### the limit object -/
section lim
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

set_option maxHeartbeats 8000000 in
theorem limitObj [CompleteSpace X] (hW : WeaklySeqComplete X) (hR : HasRNP X) (G : ℕ → Target X)
    (hm : ∀ p : ℕ, ∃ C, ∀ n, av (fun x y => ‖(G n).label x y‖ ^ p) ≤ C)
    (hG : ∀ F : Test X, ∃ a : ℝ, Tendsto (fun n => density F (G n)) atTop (𝓝 a))
    (ω : Ultrafilter ℕ) (hω : (ω : Filter ℕ) ≤ atTop) :
    ∃ (c : ∀ n, Fin ((G n).sizePred + 1) → Cu) (ν : Measure Cu) (V : Cu × Cu → X),
      IsProbabilityMeasure ν ∧ WL (fun n => (G n).sizePred) ω c ν ∧ StronglyMeasurable V ∧
      (∀ᵐ z ∂(ν.prod ν), V z = V (z.2, z.1)) ∧ (∀ p : ℕ, MemLp V p (ν.prod ν)) ∧
      ∀ f : X →L[ℝ] ℝ, Link (fun n => (G n).sizePred) ω c ν (fun n x y => f ((G n).label x y)) (fun z => f (V z)) := by
  set s : ℕ → ℕ := fun n => (G n).sizePred with hs
  obtain ⟨C2, hC2⟩ := hm 2
  have hC0 : 0 ≤ C2 := (av_nonneg fun x y => by positivity).trans (hC2 0)
  obtain ⟨H, i1, i2, i3, ι, hι⟩ := hilb s ω
  have hUb : ∀ (f : X →L[ℝ] ℝ) n, av (fun x y => f ((G n).label x y) ^ 2) ≤ ‖f‖ ^ 2 * C2 := by
    intro f n
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hC2 n) (sq_nonneg _))
    rw [← av_smul]
    refine av_mono fun x y => ?_
    rw [← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (f.le_opNorm _) 2
  let U : (X →L[ℝ] ℝ) → Bd s := fun f => ⟨fun n x y => f ((G n).label x y), _, hUb f⟩
  let Nr : Bd s := ⟨fun n x y => ‖(G n).label x y‖, C2, hC2⟩
  have hUn : ∀ f, ‖ι (U f)‖ ≤ Real.sqrt C2 * ‖f‖ := by
    intro f
    have h1 : ‖ι (U f)‖ ^ 2 ≤ ‖f‖ ^ 2 * C2 := by
      rw [← real_inner_self_eq_norm_sq]
      refine le_of_tendsto' (hι (U f) (U f)) fun n => ?_
      simp only [← sq]
      exact hUb f n
    have h2 := Real.abs_le_sqrt h1
    rw [abs_of_nonneg (norm_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), mul_comm] at h2
    exact h2
  -- products
  let I := ∀ n, Fin (s n + 1) → Set.Icc (-1:ℝ) 1
  have hI : ∀ (u : I) n x, |((u n x : Set.Icc (-1:ℝ) 1) : ℝ)| ≤ 1 := fun u n x => abs_le.2 (u n x).2
  let Φ : I × I → Bd s := fun p => ⟨fun n x y => (p.1 n x : ℝ) * (p.2 n y : ℝ), 1, fun n => by
    refine le_trans (av_mono (g := fun _ _ => (1:ℝ)) fun x y => ?_) (av_const 1).le
    rw [← sq_abs, abs_mul]
    exact pow_le_one₀ (by positivity) (mul_le_one₀ (hI p.1 n x) (abs_nonneg _) (hI p.2 n y))⟩
  have hΦn : ∀ p, ‖ι (Φ p)‖ ^ 2 ≤ 1 := by
    intro p
    rw [← real_inner_self_eq_norm_sq]
    refine le_of_tendsto' (hι (Φ p) (Φ p)) fun n => ?_
    refine le_trans (av_mono (g := fun _ _ => (1:ℝ)) fun x y => ?_) (av_const 1).le
    change ((p.1 n x : ℝ) * (p.2 n y : ℝ)) * ((p.1 n x : ℝ) * (p.2 n y : ℝ)) ≤ 1
    rw [← sq, ← sq_abs, abs_mul]
    exact pow_le_one₀ (by positivity) (mul_le_one₀ (hI p.1 n x) (abs_nonneg _) (hI p.2 n y))
  let Rc : Submodule ℝ H := (Submodule.span ℝ (Set.range fun p => ι (Φ p))).topologicalClosure
  have hΦR : ∀ p, ι (Φ p) ∈ Rc := fun p => Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨p, rfl⟩)
  have hRcl : IsClosed (Rc : Set H) := Submodule.isClosed_topologicalClosure _
  have hZ : ∀ q ∈ Rc, ∃ x : X, ∀ f, inner ℝ (ι (U f)) q = f x := by
    have hcl := Zclosed (X := X) (fun f => ι (U f)) (Real.sqrt C2) (Real.sqrt_nonneg _) hUn
    have hsub : (Submodule.span ℝ (Set.range fun p => ι (Φ p)) : Set H) ⊆ {q : H | ∃ x : X, ∀ f, inner ℝ (ι (U f)) q = f x} := by
      intro q hq
      induction hq using Submodule.span_induction with
      | mem x h =>
        obtain ⟨p, rfl⟩ := h
        obtain ⟨x, hx⟩ := key hW G C2 hC2 hG ω hω (fun n x => (p.1 n x : ℝ)) (fun n x => (p.2 n x : ℝ)) (hI p.1) (hI p.2)
        exact ⟨x, fun f => tendsto_nhds_unique (hι (U f) (Φ p)) (hx f)⟩
      | zero => exact ⟨0, fun f => by simp⟩
      | add a b _ _ ha hb =>
        obtain ⟨x, hx⟩ := ha
        obtain ⟨y, hy⟩ := hb
        exact ⟨x + y, fun f => by rw [inner_add_right, hx, hy, map_add]⟩
      | smul r a _ ha =>
        obtain ⟨x, hx⟩ := ha
        exact ⟨r • x, fun f => by rw [inner_smul_right, hx, map_smul, smul_eq_mul]⟩
    exact fun q hq => hcl.closure_subset_iff.2 hsub hq
  have : CompleteSpace Rc := Submodule.topologicalClosure.completeSpace _
  -- countable separation
  let L : Set X := ⋃ n, ⋃ x, ⋃ y, {(G n).label x y}
  have hLc : L.Countable := Set.countable_iUnion fun n => Set.countable_iUnion fun x => Set.countable_iUnion fun y => Set.countable_singleton _
  obtain ⟨d, hd⟩ := sepd L hLc
  let X0 : Submodule ℝ X := (Submodule.span ℝ L).topologicalClosure
  have hX0c : IsClosed (X0 : Set X) := Submodule.isClosed_topologicalClosure _
  have hX0 : ∀ f : X →L[ℝ] ℝ, (∀ z ∈ X0, f z = 0) → ι (U f) = 0 := by
    intro f hf
    have : U f = 0 := by
      apply Subtype.ext
      funext n x y
      refine hf _ (Submodule.le_topologicalClosure _ (Submodule.subset_span ?_))
      exact Set.mem_iUnion.2 ⟨n, Set.mem_iUnion.2 ⟨x, Set.mem_iUnion.2 ⟨y, rfl⟩⟩⟩
    rw [this, map_zero]
  let q : ℕ → H := fun k => Rc.starProjection (ι (U (d k)))
  have hqR : ∀ k, q k ∈ Rc := fun k => Submodule.starProjection_apply_mem _ _
  have hqo : ∀ k, ∀ r ∈ Rc, inner ℝ r (ι (U (d k)) - q k) = 0 := fun k r hr =>
    (Submodule.sub_starProjection_mem_orthogonal (K := Rc) (ι (U (d k)))) r hr
  have hT := fun k => ctbl_span (fun p => ι (Φ p)) (q k) (hqR k)
  choose T hTc hTq using hT
  let one : I := fun n x => ⟨0, by constructor <;> norm_num⟩
  let W : Set I := (⋃ k, (Prod.fst '' T k ∪ Prod.snd '' T k)) ∪ {one}
  have hWc : W.Countable := (Set.countable_iUnion fun k => ((hTc k).image _).union ((hTc k).image _)).union (Set.countable_singleton _)
  obtain ⟨w, hw⟩ := hWc.exists_eq_range ⟨one, Or.inr rfl⟩
  let c : ∀ n, Fin (s n + 1) → Cu := fun n x i => w i n x
  obtain ⟨ν, hν, hWL⟩ := wlim s ω c
  obtain ⟨J, hJ⟩ := Jex hWL ι hι
  let Jd := ContinuousLinearMap.adjoint J.toContinuousLinearMap
  have hJd : ∀ φ ψ, inner ℝ (Jd φ) ψ = inner ℝ φ (J ψ) := fun φ ψ => ContinuousLinearMap.adjoint_inner_left _ _ _
  have hJJ : ∀ φ, Jd (J φ) = φ := fun φ => congrArg (fun L : Lp ℝ 2 (ν.prod ν) →L[ℝ] Lp ℝ 2 (ν.prod ν) => L φ) J.adjoint_comp_self
  have hdense : DenseRange (ContinuousMap.toLp 2 (ν.prod ν) ℝ : C(Cu × Cu, ℝ) → Lp ℝ 2 (ν.prod ν)) := ContinuousMap.toLp_denseRange (p := 2) ℝ (ν.prod ν) ℝ (by norm_num)
  -- range of J lies in Rc
  have hJR : ∀ φ, J φ ∈ Rc := by
    have h1 : ∀ F : C(Cu × Cu, ℝ), J (ContinuousMap.toLp 2 (ν.prod ν) ℝ F) ∈ Rc := by
      let Q : Submodule ℝ C(Cu × Cu, ℝ) := Rc.comap (J.toLinearMap ∘ₗ (ContinuousMap.toLp 2 (ν.prod ν) ℝ).toLinearMap)
      refine prod_dense Q (hRcl.preimage (J.continuous.comp (ContinuousMap.toLp 2 (ν.prod ν) ℝ).continuous)) fun f g => ?_
      change J (ContinuousMap.toLp 2 (ν.prod ν) ℝ _) ∈ Rc
      rw [hJ]
      have hb : ∀ (f : C(Cu, ℝ)) (z : Cu), f z / (‖f‖ + 1) ∈ Set.Icc (-1:ℝ) 1 := by
        intro f z
        have h0 : (0:ℝ) < ‖f‖ + 1 := by positivity
        rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos h0, div_le_one h0]
        have := f.norm_coe_le_norm z
        rw [Real.norm_eq_abs] at this
        linarith
      have e : kF c (⟨fun z => f z.1 * g z.2, by fun_prop⟩ : C(Cu × Cu, ℝ)) =
          ((‖f‖ + 1) * (‖g‖ + 1)) • Φ (fun n x => ⟨_, hb f (c n x)⟩, fun n x => ⟨_, hb g (c n x)⟩) := by
        apply Subtype.ext
        funext n x y
        change f (c n x) * g (c n y) = ((‖f‖ + 1) * (‖g‖ + 1)) * (f (c n x) / (‖f‖ + 1) * (g (c n y) / (‖g‖ + 1)))
        have h1 : ‖f‖ + 1 ≠ 0 := by positivity
        have h2 : ‖g‖ + 1 ≠ 0 := by positivity
        field_simp
      rw [e, map_smul]
      exact Rc.smul_mem _ (hΦR _)
    intro φ
    exact hdense.induction_on φ (hRcl.preimage J.continuous) h1
  -- q k in the range of J
  have hqJ : ∀ k, ∃ ψ, J ψ = q k := by
    intro k
    have hcl : IsClosed (J.toLinearMap.range : Set H) := by
      have := J.isometry.isClosedEmbedding.isClosed_range
      simpa using! this
    have hsub : (Submodule.span ℝ ((fun p => ι (Φ p)) '' T k)).topologicalClosure ≤ J.toLinearMap.range := by
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) hcl
      rintro _ ⟨p, hp, rfl⟩
      have h1 : p.1 ∈ W := Or.inl (Set.mem_iUnion.2 ⟨k, Or.inl ⟨p, hp, rfl⟩⟩)
      have h2 : p.2 ∈ W := Or.inl (Set.mem_iUnion.2 ⟨k, Or.inr ⟨p, hp, rfl⟩⟩)
      rw [hw] at h1 h2
      obtain ⟨i, hi⟩ := h1
      obtain ⟨j, hj⟩ := h2
      refine ⟨ContinuousMap.toLp 2 (ν.prod ν) ℝ ⟨fun z => ((z.1 i : Set.Icc (-1:ℝ) 1) : ℝ) * ((z.2 j : Set.Icc (-1:ℝ) 1) : ℝ), by fun_prop⟩, ?_⟩
      change J _ = _
      rw [hJ]
      congr 1
      apply Subtype.ext
      funext n x y
      change ((w i n x : Set.Icc (-1:ℝ) 1) : ℝ) * ((w j n y : Set.Icc (-1:ℝ) 1) : ℝ) = (p.1 n x : ℝ) * (p.2 n y : ℝ)
      rw [hi, hj]
    obtain ⟨ψ, hψ⟩ := hsub (hTq k)
    exact ⟨ψ, hψ⟩
  -- the operator m
  have hmex : ∀ φ : Lp ℝ 2 (ν.prod ν), ∃ x : X, ∀ f, inner ℝ (ι (U f)) (J φ) = f x := fun φ => hZ _ (hJR φ)
  choose m0 hm0 using hmex
  let m : Lp ℝ 2 (ν.prod ν) →ₗ[ℝ] X :=
    { toFun := m0
      map_add' := fun a b => eq_dual fun f => by
        rw [← hm0, map_add, map_add, inner_add_right, hm0, hm0]
      map_smul' := fun r a => eq_dual fun f => by
        rw [← hm0, map_smul, RingHom.id_apply, map_smul, inner_smul_right, hm0, smul_eq_mul] }
  let g0L : Lp ℝ 2 (ν.prod ν) := Jd (ι Nr)
  let g0 : Cu × Cu → ℝ := g0L
  have hg0m : Measurable g0 := (Lp.stronglyMeasurable g0L).measurable
  have hg0L : MemLp g0 2 (ν.prod ν) := Lp.memLp g0L
  have habs : ∀ F : C(Cu × Cu, ℝ), |(ContinuousMap.toLp 2 (ν.prod ν) ℝ F : Lp ℝ 2 (ν.prod ν))| = ContinuousMap.toLp 2 (ν.prod ν) ℝ ⟨fun z => |F z|, by fun_prop⟩ := by
    intro F
    apply Lp.ext
    filter_upwards [Lp.coeFn_abs (ContinuousMap.toLp 2 (ν.prod ν) ℝ F : Lp ℝ 2 (ν.prod ν)), ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (ν.prod ν) F,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (ν.prod ν) (⟨fun z => |F z|, by fun_prop⟩ : C(Cu × Cu, ℝ))] with z h1 h2 h3
    rw [h1, h2, h3]; rfl
  have hdom : ∀ (f : X →L[ℝ] ℝ) (φ : Lp ℝ 2 (ν.prod ν)), |inner ℝ (ι (U f)) (J φ)| ≤ ‖f‖ * inner ℝ g0L |φ| := by
    intro f φ
    refine hdense.induction_on φ (isClosed_le ?_ ?_) fun F => ?_
    · exact (continuous_const.inner J.continuous).abs
    · exact continuous_const.mul (continuous_const.inner (continuous_id.sup continuous_neg))
    · rw [habs, hJd, hJ, hJ]
      refine le_of_tendsto_of_tendsto' (hι (U f) (kF c F)).abs ((hι Nr (kF c _)).const_mul ‖f‖) fun n => ?_
      refine (av_abs _).trans ?_
      rw [← av_smul]
      refine av_mono fun x y => ?_
      change |f ((G n).label x y) * F (c n x, c n y)| ≤ ‖f‖ * (‖(G n).label x y‖ * |F (c n x, c n y)|)
      rw [abs_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (f.le_opNorm _) (abs_nonneg _)
  let h : Cu × Cu → ℝ := fun z => max (g0 z) 0
  have hhm : Measurable h := hg0m.max measurable_const
  have hhL : ∀ p : ℕ, MemLp h p (ν.prod ν) := by
    have h1 : ∀ q : ℕ, MemLp h ((q + 2 : ℕ) : ℝ≥0∞) (ν.prod ν) := by
      intro q
      obtain ⟨C, hC⟩ := hm (q + 2)
      refine hmom (ν.prod ν) g0 hg0m ((hg0L.mono_exponent (by norm_num : (1:ℝ≥0∞) ≤ 2)).integrable le_rfl) q C fun σ hσ => ?_
      have e1 : ∫ z, g0 z * σ z ^ (q+1) ∂(ν.prod ν) = inner ℝ (ι Nr) (ι (kF c (σ ^ (q+1)))) := by
        rw [← hJ, ← hJd, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (ν.prod ν) (σ ^ (q+1))] with z hz
        rw [hz]
        simp only [RCLike.inner_apply, conj_trivial, ContinuousMap.coe_pow, Pi.pow_apply]
        rw [mul_comm]
      rw [e1]
      refine le_of_tendsto_of_tendsto' ((hι Nr (kF c (σ ^ (q+1)))).const_mul ((q:ℝ) + 2))
        (((hWL.two (σ ^ (q+2))).const_mul ((q:ℝ) + 1)).const_add C) fun n => ?_
      refine le_trans ?_ (add_le_add_left (hC n) _)
      rw [← av_smul, ← av_smul, ← av_add]
      refine av_mono fun x y => ?_
      have := young_nat (‖(G n).label x y‖) (σ (c n x, c n y)) (norm_nonneg _) (hσ _) (q+1)
      push_cast at this
      change ((q:ℝ) + 2) * (‖(G n).label x y‖ * σ (c n x, c n y) ^ (q+1)) ≤ ‖(G n).label x y‖ ^ (q+2) + ((q:ℝ) + 1) * σ (c n x, c n y) ^ (q+2)
      rw [show (q:ℝ) + 2 = (q:ℝ) + 1 + 1 by ring]
      exact this
    intro p
    exact (h1 p).mono_exponent (by exact_mod_cast Nat.le_add_right p 2)
  have hhL2 : MemLp h 2 (ν.prod ν) := by exact_mod_cast hhL 2
  have hmb : ∀ φ : Lp ℝ 2 (ν.prod ν), ‖m φ‖ ≤ ∫ z, h z * |φ z| ∂(ν.prod ν) := by
    intro φ
    have hi : Integrable (fun z => |φ z|) (ν.prod ν) := (((Lp.memLp φ).mono_exponent (by norm_num : (1:ℝ≥0∞) ≤ 2)).integrable le_rfl).abs
    refine NormedSpace.norm_le_dual_bound ℝ _ (integral_nonneg fun z => mul_nonneg (le_max_right _ _) (abs_nonneg _)) fun f => ?_
    change ‖f (m0 φ)‖ ≤ _
    rw [← hm0, mul_comm]
    refine (hdom f φ).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [L2.inner_def]
    have hφ2 : MemLp (fun z => |φ z|) 2 (ν.prod ν) := (Lp.memLp φ).norm
    refine integral_mono_ae (L2.integrable_inner (𝕜 := ℝ) g0L |φ|) ?_ ?_
    · have := MemLp.integrable_mul hhL2 hφ2
      exact this
    · filter_upwards [Lp.coeFn_abs φ] with z hz
      rw [hz]
      simp only [RCLike.inner_apply, conj_trivial]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
  obtain ⟨V, hVm, ⟨cV, hcV0, hcV⟩, hVE⟩ := rnp hR (ν.prod ν) m h hhm (fun z => le_max_right _ _) hhL2 hmb
  have hVp : ∀ p : ℕ, MemLp V p (ν.prod ν) := by
    intro p
    refine MemLp.of_le_mul (g := fun z => 1 + h z) ((memLp_const (1:ℝ)).add (hhL p)) hVm.aestronglyMeasurable (c := cV) ?_
    refine Eventually.of_forall fun z => (hcV z).trans ?_
    exact mul_le_mul_of_nonneg_left (le_abs_self _) hcV0
  have hVi : Integrable V (ν.prod ν) := memLp_one_iff_integrable.1 (by simpa using hVp 1)
  have hVp2 : MemLp V 2 (ν.prod ν) := by exact_mod_cast hVp 2
  have hfV : ∀ f : X →L[ℝ] ℝ, (fun z => f (V z)) =ᵐ[(ν.prod ν)] (Jd (ι (U f)) : Cu × Cu → ℝ) := by
    intro f
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ (f.integrable_comp hVi)
      (((Lp.memLp _).mono_exponent (by norm_num : (1:ℝ≥0∞) ≤ 2)).integrable le_rfl) fun E hE _ => ?_
    rw [f.integral_comp_comm hVi.integrableOn, ← hVE E hE]
    change f (m0 _) = _
    rw [← hm0, ← hJd, real_inner_comm, L2.inner_indicatorConstLp_one]
  have hfV2 : ∀ f : X →L[ℝ] ℝ, MemLp (fun z => f (V z)) 2 (ν.prod ν) := fun f => f.comp_memLp' hVp2
  have hfVL : ∀ f : X →L[ℝ] ℝ, (hfV2 f).toLp _ = Jd (ι (U f)) := fun f => by
    apply Lp.ext
    exact (MemLp.coeFn_toLp (hfV2 f)).trans (hfV f)
  -- the main identity
  have hclaim : ∀ (f : X →L[ℝ] ℝ) p, inner ℝ (ι (U f)) (ι (Φ p)) = inner ℝ (J (Jd (ι (U f)))) (ι (Φ p)) := by
    intro f p
    obtain ⟨x, hx⟩ := hZ _ (hΦR p)
    let y : X := ∫ z, (Jd (ι (Φ p)) : Cu × Cu → ℝ) z • V z ∂(ν.prod ν)
    have hyi : Integrable (fun z => (Jd (ι (Φ p)) : Cu × Cu → ℝ) z • V z) (ν.prod ν) :=
      memLp_one_iff_integrable.1 (hVp2.smul (Lp.memLp (Jd (ι (Φ p)))))
    have hy : ∀ f : X →L[ℝ] ℝ, f y = inner ℝ (J (Jd (ι (U f)))) (ι (Φ p)) := by
      intro f
      rw [real_inner_comm, ← hJd, L2.inner_def]
      change f (∫ z, _ ∂(ν.prod ν)) = _
      rw [← f.integral_comp_comm hyi]
      refine integral_congr_ae ?_
      filter_upwards [hfV f] with z hz
      rw [map_smul, smul_eq_mul, hz]
      simp only [RCLike.inner_apply, conj_trivial]
      rw [mul_comm]
    have hxy : x - y = 0 := by
      refine hd _ (mem_of_dual X0 hX0c _ fun f hf => ?_) fun k => ?_
      · rw [map_sub, hy, ← hx, hX0 f hf]; simp
      · rw [map_sub, hy, ← hx]
        obtain ⟨ψ, hψ⟩ := hqJ k
        have e1 : Jd (ι (U (d k))) = ψ := by
          refine ext_inner_right ℝ fun φ => ?_
          have := hqo k _ (hJR φ)
          rw [inner_sub_right, ← hψ, real_inner_comm] at this
          rw [hJd, sub_eq_zero.1 this, J.inner_map_map, real_inner_comm]
        rw [e1, hψ]
        have := hqo k _ (hΦR p)
        rw [inner_sub_right] at this
        rw [real_inner_comm, real_inner_comm (q k)] at this
        exact this
    rw [hx, ← hy, sub_eq_zero.1 hxy]
  refine ⟨c, ν, V, hν, hWL, hVm, ?_, hVp, fun f σ u v hu hv a ha => ?_⟩
  · -- symmetry
    have hsw : MeasurePreserving (Prod.swap : Cu × Cu → Cu × Cu) (ν.prod ν) (ν.prod ν) := Measure.measurePreserving_swap
    have hinv : ∀ (f : X →L[ℝ] ℝ) (φ : Lp ℝ 2 (ν.prod ν)), inner ℝ (ι (U f)) (J (Lp.compMeasurePreservingₗᵢ ℝ Prod.swap hsw φ)) = inner ℝ (ι (U f)) (J φ) := by
      intro f φ
      refine hdense.induction_on φ (isClosed_eq ?_ ?_) fun F => ?_
      · exact continuous_const.inner (J.continuous.comp (LinearIsometry.continuous _))
      · exact continuous_const.inner J.continuous
      · have e : Lp.compMeasurePreservingₗᵢ ℝ Prod.swap hsw (ContinuousMap.toLp 2 (ν.prod ν) ℝ F) = ContinuousMap.toLp 2 (ν.prod ν) ℝ ⟨fun z => F z.swap, by fun_prop⟩ := rfl
        rw [e, hJ, hJ]
        refine tendsto_nhds_unique (hι (U f) _) ((hι (U f) (kF c F)).congr fun n => ?_)
        unfold av
        rw [Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        change f ((G n).label y x) * F (c n y, c n x) = f ((G n).label x y) * F (c n y, c n x)
        rw [(G n).symm]
    have hVs : Integrable (fun z => V z.swap) (ν.prod ν) := hsw.integrable_comp_of_integrable hVi
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hVi hVs fun E hE _ => ?_
    rw [← hVE E hE]
    have e1 : ∫ z in E, V z.swap ∂(ν.prod ν) = ∫ z in Prod.swap ⁻¹' E, V z ∂(ν.prod ν) := by
      have h1 := hsw.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding V (Prod.swap ⁻¹' E)
      rw [← h1]
      congr 1
    change _ = ∫ z in E, V z.swap ∂(ν.prod ν)
    rw [e1, ← hVE _ (measurable_swap hE)]
    refine eq_dual fun f => ?_
    change f (m0 _) = f (m0 _)
    rw [← hm0, ← hm0, ← hinv]
    congr 2
  · -- link
    let uI : I := fun n x => ⟨u n x, abs_le.1 (hu n x)⟩
    let vI : I := fun n x => ⟨v n x, abs_le.1 (hv n x)⟩
    have h1 : Tendsto (fun n => av fun x y => (f ((G n).label x y) - σ (c n x, c n y)) * (u n x * v n y)) ω
        (𝓝 (inner ℝ (ι (U f - kF c σ)) (ι (Φ (uI, vI))))) := hι (U f - kF c σ) (Φ (uI, vI))
    have h2 := tendsto_nhds_unique ha h1
    have h3 : a = inner ℝ (J ((hfV2 f).toLp _ - ContinuousMap.toLp 2 (ν.prod ν) ℝ σ)) (ι (Φ (uI, vI))) := by
      rw [h2, map_sub, map_sub, inner_sub_left, inner_sub_left, hJ, hfVL, hclaim]
    have h4 : |a| ≤ ‖(hfV2 f).toLp _ - ContinuousMap.toLp 2 (ν.prod ν) ℝ σ‖ * ‖ι (Φ (uI, vI))‖ := by
      rw [h3, ← J.norm_map]
      exact abs_real_inner_le_norm _ _
    have h5 : ‖(hfV2 f).toLp _ - ContinuousMap.toLp 2 (ν.prod ν) ℝ σ‖ ^ 2 = ∫ z, (f (V z) - σ z) ^ 2 ∂(ν.prod ν) := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub ((hfV2 f).toLp _) (ContinuousMap.toLp 2 (ν.prod ν) ℝ σ), MemLp.coeFn_toLp (hfV2 f),
        ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (ν.prod ν) σ] with z h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
      simp [sq]
    calc a ^ 2 = |a| ^ 2 := (sq_abs a).symm
      _ ≤ (‖(hfV2 f).toLp _ - ContinuousMap.toLp 2 (ν.prod ν) ℝ σ‖ * ‖ι (Φ (uI, vI))‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h4 2
      _ = ‖(hfV2 f).toLp _ - ContinuousMap.toLp 2 (ν.prod ν) ℝ σ‖ ^ 2 * ‖ι (Φ (uI, vI))‖ ^ 2 := mul_pow _ _ _
      _ ≤ ‖(hfV2 f).toLp _ - ContinuousMap.toLp 2 (ν.prod ν) ℝ σ‖ ^ 2 := mul_le_of_le_one_right (sq_nonneg _) (hΦn _)
      _ = _ := h5

end lim

/-! ### counting lemma -/
section count

noncomputable def avk {m k : ℕ} (F : (Fin k → Fin (m+1)) → ℝ) : ℝ := (∑ φ, F φ) / ((m + 1 : ℕ) : ℝ) ^ k

theorem avk_add {m k : ℕ} (F G : (Fin k → Fin (m+1)) → ℝ) : avk (fun φ => F φ + G φ) = avk F + avk G := by
  simp only [avk, Finset.sum_add_distrib, add_div]

theorem avk_smul {m k : ℕ} (r : ℝ) (F : (Fin k → Fin (m+1)) → ℝ) : avk (fun φ => r * F φ) = r * avk F := by
  simp only [avk, ← Finset.mul_sum, mul_div_assoc]

theorem avk_mono {m k : ℕ} {F G : (Fin k → Fin (m+1)) → ℝ} (h : ∀ φ, F φ ≤ G φ) : avk F ≤ avk G :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun φ _ => h φ) (by positivity)

theorem avk_const {m k : ℕ} (r : ℝ) : avk (fun _ : Fin k → Fin (m+1) => r) = r := by
  simp only [avk, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
  have : ((m+1 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast at *
  field_simp

theorem avk_abs {m k : ℕ} (F : (Fin k → Fin (m+1)) → ℝ) : |avk F| ≤ avk (fun φ => |F φ|) := by
  unfold avk
  rw [abs_div, abs_of_nonneg (by positivity : (0:ℝ) ≤ ((m+1 : ℕ) : ℝ)^k)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)

theorem sum_marg {m k : ℕ} (i : Fin k) (F : (Fin k → Fin (m+1)) → ℝ) :
    ∑ φ, ∑ x, F (Function.update φ i x) = ((m + 1 : ℕ) : ℝ) * ∑ φ, F φ := by
  let T : (Fin k → Fin (m+1)) × Fin (m+1) → (Fin k → Fin (m+1)) × Fin (m+1) := fun p => (Function.update p.1 i p.2, p.1 i)
  have hT : Function.Involutive T := fun p => by simp [T]
  calc ∑ φ, ∑ x, F (Function.update φ i x) = ∑ p : (Fin k → Fin (m+1)) × Fin (m+1), F (T p).1 := by
        rw [Fintype.sum_prod_type]
    _ = ∑ p : (Fin k → Fin (m+1)) × Fin (m+1), F p.1 :=
        Equiv.sum_comp (Function.Involutive.toPerm T hT) (fun p : (Fin k → Fin (m+1)) × Fin (m+1) => F p.1)
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      simp

theorem avk_marg {m k : ℕ} (i j : Fin k) (F : (Fin k → Fin (m+1)) → ℝ) :
    avk F = avk (fun φ => av fun x y => F (Function.update (Function.update φ i x) j y)) := by
  have hN : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h1 := sum_marg i (fun φ => ∑ y, F (Function.update φ j y))
  rw [sum_marg j F] at h1
  simp only [avk, av, ← Finset.sum_div]
  rw [h1]
  field_simp

theorem avk_pair {m k : ℕ} {i j : Fin k} (hij : i ≠ j) (h : Fin (m+1) → Fin (m+1) → ℝ) :
    avk (fun φ : Fin k → Fin (m+1) => h (φ i) (φ j)) = av h := by
  rw [avk_marg i j]
  simp only [Function.update_self, Function.update_of_ne hij]
  exact avk_const _

theorem cutb {m k : ℕ} {i j : Fin k} (hij : i ≠ j) (E : Fin (m+1) → Fin (m+1) → ℝ) (u v : (Fin k → Fin (m+1)) → ℝ)
    (K δ : ℝ) (hK : 0 < K) (hu : ∀ φ, |u φ| ≤ K) (hv : ∀ φ, |v φ| ≤ K)
    (hu' : ∀ φ y, u (Function.update φ j y) = u φ) (hv' : ∀ φ x, v (Function.update φ i x) = v φ)
    (hE : ∀ p q : Fin (m+1) → ℝ, (∀ x, |p x| ≤ 1) → (∀ x, |q x| ≤ 1) → |av fun x y => E x y * (p x * q y)| ≤ δ) :
    |avk fun φ => E (φ i) (φ j) * (u φ * v φ)| ≤ K ^ 2 * δ := by
  rw [avk_marg i j]
  refine (avk_abs _).trans ?_
  refine (avk_mono fun φ => ?_).trans (avk_const (m := m) (k := k) (K ^ 2 * δ)).le
  have e : (av fun x y => E (Function.update (Function.update φ i x) j y i) (Function.update (Function.update φ i x) j y j) *
      (u (Function.update (Function.update φ i x) j y) * v (Function.update (Function.update φ i x) j y))) =
      K ^ 2 * av (fun x y => E x y * ((u (Function.update φ i x) / K) * (v (Function.update φ j y) / K))) := by
    rw [← av_smul]
    congr 1
    funext x y
    rw [hu', Function.update_comm hij, hv']
    simp only [Function.update_self, Function.update_of_ne hij.symm]
    field_simp
  rw [e, abs_mul, abs_of_pos (by positivity : 0 < K ^ 2)]
  refine mul_le_mul_of_nonneg_left (hE _ _ (fun x => ?_) (fun x => ?_)) (by positivity)
  · rw [abs_div, abs_of_pos hK, div_le_one hK]; exact hu _
  · rw [abs_div, abs_of_pos hK, div_le_one hK]; exact hv _

/-- the finite estimate for one edge -/
theorem edge_est {m k : ℕ} {i j : Fin k} (hij : i ≠ j) (E : Fin (m+1) → Fin (m+1) → ℝ) (u v : (Fin k → Fin (m+1)) → ℝ)
    (K δ CE CB : ℝ) (hK : 0 < K)
    (hu' : ∀ φ y, u (Function.update φ j y) = u φ) (hv' : ∀ φ x, v (Function.update φ i x) = v φ)
    (hE : ∀ p q : Fin (m+1) → ℝ, (∀ x, |p x| ≤ 1) → (∀ x, |q x| ≤ 1) → |av fun x y => E x y * (p x * q y)| ≤ δ)
    (hCE : av (fun x y => E x y ^ 2) ≤ CE) (hCB : avk (fun φ => u φ ^ 8 + v φ ^ 8 + 1) ≤ CB) :
    |avk fun φ => E (φ i) (φ j) * (u φ * v φ)| ≤ K ^ 2 * δ + (CE + 4 * CB) / K := by
  classical
  let u1 : (Fin k → Fin (m+1)) → ℝ := fun φ => if |u φ| ≤ K then u φ else 0
  let v1 : (Fin k → Fin (m+1)) → ℝ := fun φ => if |v φ| ≤ K then v φ else 0
  have h1 := cutb hij E u1 v1 K δ hK (fun φ => by simp only [u1]; split_ifs with h; exacts [h, by simpa using hK.le])
    (fun φ => by simp only [v1]; split_ifs with h; exacts [h, by simpa using hK.le])
    (fun φ y => by simp only [u1, hu']) (fun φ x => by simp only [v1, hv']) hE
  have e : (avk fun φ => E (φ i) (φ j) * (u φ * v φ)) =
      (avk fun φ => E (φ i) (φ j) * (u1 φ * v1 φ)) + avk (fun φ => E (φ i) (φ j) * (u φ * v φ - u1 φ * v1 φ)) := by
    rw [← avk_add]; congr 1; funext φ; ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add h1 ?_)
  refine (avk_abs _).trans ?_
  have hpt : ∀ φ, |E (φ i) (φ j) * (u φ * v φ - u1 φ * v1 φ)| ≤ K⁻¹ * (E (φ i) (φ j) ^ 2 + 4 * (u φ ^ 8 + v φ ^ 8 + 1)) := by
    intro φ
    set a := u φ with ha
    set b := v φ with hb
    set t := E (φ i) (φ j) with ht
    have hgen : |t| * (|a| * |b| * (|a| + |b|)) ≤ t ^ 2 + 4 * (a ^ 8 + b ^ 8 + 1) := by
      rw [← sq_abs t, show a ^ 8 = |a| ^ 8 by rw [← abs_pow, abs_of_nonneg (by positivity)], show b ^ 8 = |b| ^ 8 by rw [← abs_pow, abs_of_nonneg (by positivity)]]
      have ha0 := abs_nonneg a
      have hb0 := abs_nonneg b
      generalize |a| = x at *
      generalize |b| = y at *
      generalize |t| = z at *
      have h1 : z * (x * y * (x + y)) ≤ z ^ 2 + (x * y * (x + y)) ^ 2 := by nlinarith [sq_nonneg (z - x * y * (x+y)), sq_nonneg z, sq_nonneg (x * y * (x+y))]
      have h2 : (x * y * (x + y)) ^ 2 ≤ 2 * (x ^ 4 * y ^ 2) + 2 * (x ^ 2 * y ^ 4) := by
        nlinarith [mul_nonneg (mul_nonneg (sq_nonneg x) (sq_nonneg y)) (sq_nonneg (x - y))]
      have h3 : x ^ 4 * y ^ 2 ≤ x ^ 8 + (y ^ 8 + 1) := by
        have a1 : x ^ 4 * y ^ 2 ≤ x ^ 8 + y ^ 4 := by nlinarith [sq_nonneg (x ^ 4 - y ^ 2), sq_nonneg (x^4), sq_nonneg (y^2)]
        have a2 : y ^ 4 ≤ y ^ 8 + 1 := by nlinarith [sq_nonneg (y ^ 4 - 1), sq_nonneg (y^4)]
        linarith
      have h4 : x ^ 2 * y ^ 4 ≤ y ^ 8 + (x ^ 8 + 1) := by
        have a1 : x ^ 2 * y ^ 4 ≤ y ^ 8 + x ^ 4 := by nlinarith [sq_nonneg (y ^ 4 - x ^ 2), sq_nonneg (y^4), sq_nonneg (x^2)]
        have a2 : x ^ 4 ≤ x ^ 8 + 1 := by nlinarith [sq_nonneg (x ^ 4 - 1), sq_nonneg (x^4)]
        linarith
      linarith
    have hKi : 0 < K⁻¹ := inv_pos.2 hK
    have key1 : |a * b - u1 φ * v1 φ| ≤ K⁻¹ * (|a| * |b| * (|a| + |b|)) := by
      by_cases h1 : |a| ≤ K
      · by_cases h2 : |b| ≤ K
        · simp only [u1, v1, ← ha, ← hb, if_pos h1, if_pos h2, sub_self, abs_zero]; positivity
        · simp only [u1, v1, ← ha, ← hb, if_pos h1, if_neg h2, mul_zero, sub_zero, abs_mul]
          have h3 : 1 ≤ K⁻¹ * (|a| + |b|) := by
            rw [← div_eq_inv_mul, one_le_div hK]; linarith [abs_nonneg a, not_le.1 h2]
          nlinarith [mul_nonneg (abs_nonneg a) (abs_nonneg b)]
      · simp only [u1, v1, ← ha, ← hb, if_neg h1, zero_mul, sub_zero, abs_mul]
        have h3 : 1 ≤ K⁻¹ * (|a| + |b|) := by
          rw [← div_eq_inv_mul, one_le_div hK]; linarith [abs_nonneg b, not_le.1 h1]
        nlinarith [mul_nonneg (abs_nonneg a) (abs_nonneg b)]
    rw [abs_mul]
    calc |t| * |a * b - u1 φ * v1 φ| ≤ |t| * (K⁻¹ * (|a| * |b| * (|a| + |b|))) := mul_le_mul_of_nonneg_left key1 (abs_nonneg _)
      _ = K⁻¹ * (|t| * (|a| * |b| * (|a| + |b|))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hgen hKi.le
  refine (avk_mono hpt).trans ?_
  rw [avk_smul, avk_add, avk_smul, avk_pair hij (fun x y => E x y ^ 2), ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right (by linarith) hK.le

/-- all moments bounded -/
def AB {s : ℕ → ℕ} {k : ℕ} (F : ∀ n, (Fin k → Fin (s n + 1)) → ℝ) : Prop :=
  ∀ p : ℕ, ∃ C, ∀ n, avk (fun φ => |F n φ| ^ p) ≤ C

theorem AB.mul {s : ℕ → ℕ} {k : ℕ} {F F' : ∀ n, (Fin k → Fin (s n + 1)) → ℝ} (h : AB F) (h' : AB F') :
    AB (fun n φ => F n φ * F' n φ) := by
  intro p
  obtain ⟨C, hC⟩ := h (2 * p)
  obtain ⟨D, hD⟩ := h' (2 * p)
  refine ⟨C + D, fun n => ?_⟩
  refine le_trans ?_ (add_le_add (hC n) (hD n))
  rw [← avk_add]
  refine avk_mono fun φ => ?_
  rw [abs_mul, mul_pow, pow_mul', pow_mul']
  nlinarith [sq_nonneg (|F n φ| ^ p - |F' n φ| ^ p), sq_nonneg (|F n φ| ^ p), sq_nonneg (|F' n φ| ^ p)]

theorem AB.prod {s : ℕ → ℕ} {k : ℕ} (E : Finset (Fin k × Fin k)) (hE : ∀ e ∈ E, e.1 < e.2) (g : Fin k × Fin k → Ker s)
    (hg : ∀ e, ∀ p : ℕ, ∃ C, ∀ n, av (fun x y => |g e n x y| ^ p) ≤ C) :
    AB (fun n (φ : Fin k → Fin (s n + 1)) => ∏ e ∈ E, g e n (φ e.1) (φ e.2)) := by
  classical
  induction E using Finset.induction_on with
  | empty =>
    intro p
    refine ⟨1, fun n => ?_⟩
    simp only [Finset.prod_empty, abs_one, one_pow]
    exact (avk_const _).le
  | insert e E he ih =>
    have h1 : AB (fun n (φ : Fin k → Fin (s n + 1)) => g e n (φ e.1) (φ e.2)) := by
      intro p
      obtain ⟨C, hC⟩ := hg e p
      refine ⟨C, fun n => ?_⟩
      have := avk_pair (k := k) (hE e (Finset.mem_insert_self _ _)).ne (fun x y => |g e n x y| ^ p)
      rw [this]; exact hC n
    simp only [Finset.prod_insert he]
    exact h1.mul (ih fun e' he' => hE e' (Finset.mem_insert_of_mem he'))

theorem mp_pair {ν : Measure Cu} [IsProbabilityMeasure ν] {k : ℕ} {i j : Fin k} (hij : i ≠ j) :
    MeasurePreserving (fun x : Fin k → Cu => (x i, x j)) (Measure.pi fun _ => ν) (ν.prod ν) := by
  refine ⟨by fun_prop, ?_⟩
  have h1 : ProbabilityTheory.iIndepFun (fun (l : Fin k) (x : Fin k → Cu) => x l) (Measure.pi fun _ => ν) :=
    ProbabilityTheory.iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have h2 := (h1.indepFun hij)
  rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable] at h2
  rw [h2, (measurePreserving_eval (fun _ : Fin k => ν) i).map_eq, (measurePreserving_eval (fun _ : Fin k => ν) j).map_eq]

theorem allp_mul {α : Type} [MeasurableSpace α] {μ : Measure α} {f f' : α → ℝ} (h : ∀ p : ℕ, MemLp f p μ) (h' : ∀ p : ℕ, MemLp f' p μ) :
    ∀ p : ℕ, MemLp (fun x => f x * f' x) p μ := by
  intro p
  have : ENNReal.HolderTriple ((2 * p : ℕ) : ℝ≥0∞) ((2 * p : ℕ) : ℝ≥0∞) (p : ℝ≥0∞) := by
    refine ⟨?_⟩
    push_cast
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp
    · rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  exact (h' (2 * p)).mul (h (2 * p))

theorem allp_prod {ν : Measure Cu} [IsProbabilityMeasure ν] {k : ℕ} (E : Finset (Fin k × Fin k)) (hE : ∀ e ∈ E, e.1 < e.2)
    (w : Fin k × Fin k → Cu × Cu → ℝ) (hw : ∀ e, ∀ p : ℕ, MemLp (w e) p (ν.prod ν)) :
    ∀ p : ℕ, MemLp (fun x : Fin k → Cu => ∏ e ∈ E, w e (x e.1, x e.2)) p (Measure.pi fun _ => ν) := by
  classical
  induction E using Finset.induction_on with
  | empty => intro p; simp only [Finset.prod_empty]; exact memLp_const _
  | insert e E he ih =>
    simp only [Finset.prod_insert he]
    refine allp_mul (fun p => ?_) (ih fun e' he' => hE e' (Finset.mem_insert_of_mem he'))
    exact (hw e p).comp_measurePreserving (mp_pair (hE e (Finset.mem_insert_self _ _)).ne)

/-- from `Link` to a uniform cut bound -/
theorem Link.cut {s : ℕ → ℕ} {ω : Ultrafilter ℕ} {c : ∀ n, Fin (s n + 1) → Cu} {ν : Measure Cu}
    {g : Ker s} {w : Cu × Cu → ℝ} (h : Link s ω c ν g w) (σ : C(Cu × Cu, ℝ)) (Cg : ℝ)
    (hg : ∀ n, av (fun x y => g n x y ^ 2) ≤ Cg) (δ : ℝ) (hδ : 0 < δ)
    (hσ : ∫ z, (w z - σ z) ^ 2 ∂(ν.prod ν) < δ ^ 2) :
    ∀ᶠ n in (ω : Filter ℕ), ∀ p q : Fin (s n + 1) → ℝ, (∀ x, |p x| ≤ 1) → (∀ x, |q x| ≤ 1) →
      |av fun x y => (g n x y - σ (c n x, c n y)) * (p x * q y)| ≤ δ := by
  by_contra hcon
  rw [← Ultrafilter.eventually_not] at hcon
  have hch : ∀ n, ∃ pq : (Fin (s n + 1) → ℝ) × (Fin (s n + 1) → ℝ), (∀ x, |pq.1 x| ≤ 1) ∧ (∀ x, |pq.2 x| ≤ 1) ∧
      ((¬ ∀ p q : Fin (s n + 1) → ℝ, (∀ x, |p x| ≤ 1) → (∀ x, |q x| ≤ 1) →
        |av fun x y => (g n x y - σ (c n x, c n y)) * (p x * q y)| ≤ δ) →
        δ < |av fun x y => (g n x y - σ (c n x, c n y)) * (pq.1 x * pq.2 y)|) := by
    intro n
    by_cases hn : ∀ p q : Fin (s n + 1) → ℝ, (∀ x, |p x| ≤ 1) → (∀ x, |q x| ≤ 1) →
        |av fun x y => (g n x y - σ (c n x, c n y)) * (p x * q y)| ≤ δ
    · exact ⟨(0, 0), by simp, by simp, fun h => absurd hn h⟩
    · push Not at hn
      obtain ⟨p, q, hp, hq, hlt⟩ := hn
      exact ⟨(p, q), hp, hq, fun _ => hlt⟩
  choose pq h1 h2 h3 using hch
  obtain ⟨a, ha⟩ := exists_ulim ω (fun n => av fun x y => (g n x y - σ (c n x, c n y)) * ((pq n).1 x * (pq n).2 y))
    (Cg + ‖σ‖ ^ 2 + 1) (fun n => by
      refine (av_abs _).trans ?_
      have : av (fun x y => g n x y ^ 2 + (‖σ‖ ^ 2 + 1)) ≤ Cg + (‖σ‖ ^ 2 + 1) := by
        rw [av_add, av_const]; linarith [hg n]
      refine le_trans (av_mono fun x y => ?_) (this.trans (by linarith))
      have hs := σ.norm_coe_le_norm (c n x, c n y)
      rw [Real.norm_eq_abs] at hs
      rw [abs_mul]
      have hb : |(pq n).1 x * (pq n).2 y| ≤ 1 := by
        rw [abs_mul]; exact mul_le_one₀ (h1 n x) (abs_nonneg _) (h2 n y)
      refine (mul_le_of_le_one_right (abs_nonneg _) hb).trans ?_
      refine (abs_sub _ _).trans ?_
      nlinarith [sq_nonneg (|g n x y| - 1), sq_nonneg (‖σ‖ - 1), sq_abs (g n x y), sq_nonneg (|g n x y|), sq_nonneg ‖σ‖])
  have hle := h σ _ _ h1 h2 a ha
  have hge : δ ≤ |a| := ge_of_tendsto ha.abs (hcon.mono fun n hn => (h3 n hn).le)
  have : δ ^ 2 ≤ a ^ 2 := by rw [← sq_abs a]; exact pow_le_pow_left₀ hδ.le hge 2
  linarith

theorem dense2 {ν : Measure Cu} [IsProbabilityMeasure ν] (w : Cu × Cu → ℝ) (hw : MemLp w 2 (ν.prod ν)) (δ : ℝ) (hδ : 0 < δ) :
    ∃ σ : C(Cu × Cu, ℝ), ∫ z, (w z - σ z) ^ 2 ∂(ν.prod ν) < δ ^ 2 := by
  have hd : DenseRange (ContinuousMap.toLp 2 (ν.prod ν) ℝ : C(Cu × Cu, ℝ) → Lp ℝ 2 (ν.prod ν)) := ContinuousMap.toLp_denseRange (p := 2) ℝ _ ℝ (by norm_num)
  obtain ⟨σ, hσ⟩ := hd.exists_dist_lt (hw.toLp w) hδ
  refine ⟨σ, ?_⟩
  have h5 : ‖hw.toLp w - ContinuousMap.toLp 2 (ν.prod ν) ℝ σ‖ ^ 2 = ∫ z, (w z - σ z) ^ 2 ∂(ν.prod ν) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (hw.toLp w) (ContinuousMap.toLp 2 (ν.prod ν) ℝ σ), MemLp.coeFn_toLp hw,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (ν.prod ν) σ] with z h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
    simp [sq]
  rw [← h5]
  rw [dist_eq_norm] at hσ
  exact pow_lt_pow_left₀ hσ (norm_nonneg _) (by norm_num)

theorem count_aux {s : ℕ → ℕ} {ω : Ultrafilter ℕ} {c : ∀ n, Fin (s n + 1) → Cu} {ν : Measure Cu}
    [IsProbabilityMeasure ν] (hWL : WL s ω c ν) {k : ℕ} (E : Finset (Fin k × Fin k))
    (hE : ∀ e ∈ E, e.1 < e.2) (S : Finset (Fin k × Fin k)) : ∀ (g : Fin k × Fin k → Ker s) (w : Fin k × Fin k → Cu × Cu → ℝ)
    (_ : ∀ e, ∀ p : ℕ, ∃ C, ∀ n, av (fun x y => |g e n x y| ^ p) ≤ C)
    (_ : ∀ e, StronglyMeasurable (w e)) (_ : ∀ e, ∀ p : ℕ, MemLp (w e) p (ν.prod ν))
    (_ : ∀ e ∈ S, Link s ω c ν (g e) (w e))
    (_ : ∀ e ∈ E, e ∉ S → ∃ σ : C(Cu × Cu, ℝ), (g e = fun n x y => σ (c n x, c n y)) ∧ w e = σ),
    Tendsto (fun n => avk fun φ : Fin k → Fin (s n + 1) => ∏ e ∈ E, g e n (φ e.1) (φ e.2)) ω
      (𝓝 (∫ x, ∏ e ∈ E, w e (x e.1, x e.2) ∂(Measure.pi fun _ => ν))) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro g w _ _ _ _ hc
    have hc' : ∀ e, ∃ σ : C(Cu × Cu, ℝ), e ∈ E → ((g e = fun n x y => σ (c n x, c n y)) ∧ w e = σ) := by
      intro e
      by_cases he : e ∈ E
      · obtain ⟨σ, h⟩ := hc e he (Finset.notMem_empty _); exact ⟨σ, fun _ => h⟩
      · exact ⟨0, fun h => absurd h he⟩
    choose σ hσ using hc'
    have hF := hWL k ⟨fun x => ∏ e ∈ E, σ e (x e.1, x e.2), by fun_prop⟩
    have e1 : ∫ x, ∏ e ∈ E, w e (x e.1, x e.2) ∂(Measure.pi fun _ => ν) = ∫ x : Fin k → Cu, ∏ e ∈ E, σ e (x e.1, x e.2) ∂(Measure.pi fun _ => ν) := by
      congr 1; funext x
      exact Finset.prod_congr rfl fun e he => by rw [(hσ e he).2]
    rw [e1]
    refine hF.congr fun n => ?_
    unfold avk
    congr 1
    refine Finset.sum_congr rfl fun φ _ => ?_
    exact Finset.prod_congr rfl fun e he => by rw [(hσ e he).1]
  | insert e0 S he0S ih =>
    intro g w hg hwm hw hl hc
    by_cases he0 : e0 ∈ E
    swap
    · refine ih g w hg hwm hw (fun e he => hl e (Finset.mem_insert_of_mem he)) fun e he heS => hc e he ?_
      rw [Finset.mem_insert, not_or]
      exact ⟨fun h => he0 (h ▸ he), heS⟩
    have hij : e0.1 < e0.2 := hE e0 he0
    have hE' : ∀ e ∈ E.erase e0, e.1 < e.2 := fun e he => hE e (Finset.mem_of_mem_erase he)
    let A : Finset (Fin k × Fin k) := (E.erase e0).filter fun e => e.1 = e0.1 ∨ e.2 = e0.1
    let B : Finset (Fin k × Fin k) := (E.erase e0).filter fun e => ¬ (e.1 = e0.1 ∨ e.2 = e0.1)
    have hA : ∀ e ∈ A, e.1 < e.2 := fun e he => hE' e (Finset.mem_filter.1 he).1
    have hB : ∀ e ∈ B, e.1 < e.2 := fun e he => hE' e (Finset.mem_filter.1 he).1
    let u : ∀ n, (Fin k → Fin (s n + 1)) → ℝ := fun n φ => ∏ e ∈ A, g e n (φ e.1) (φ e.2)
    let v : ∀ n, (Fin k → Fin (s n + 1)) → ℝ := fun n φ => ∏ e ∈ B, g e n (φ e.1) (φ e.2)
    have huv : ∀ n φ, ∏ e ∈ E.erase e0, g e n (φ e.1) (φ e.2) = u n φ * v n φ := fun n φ =>
      (Finset.prod_filter_mul_prod_filter_not (E.erase e0) (fun e => e.1 = e0.1 ∨ e.2 = e0.1) _).symm
    have hu' : ∀ n φ y, u n (Function.update φ e0.2 y) = u n φ := by
      intro n φ y
      refine Finset.prod_congr rfl fun e he => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 he
      have hne : e ≠ e0 := Finset.ne_of_mem_erase h1
      have hlt := hE' e h1
      have n1 : e.1 ≠ e0.2 := by
        rintro h
        rcases h2 with h2 | h2
        · exact hij.ne (h2.symm.trans h)
        · rw [h, h2] at hlt; exact absurd hlt hij.le.not_gt
      have n2 : e.2 ≠ e0.2 := by
        rintro h
        rcases h2 with h2 | h2
        · exact hne (Prod.ext h2 h)
        · exact hij.ne (h2.symm.trans h)
      rw [Function.update_of_ne n1, Function.update_of_ne n2]
    have hv' : ∀ n φ x, v n (Function.update φ e0.1 x) = v n φ := by
      intro n φ x
      refine Finset.prod_congr rfl fun e he => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 he
      rw [not_or] at h2
      rw [Function.update_of_ne h2.1, Function.update_of_ne h2.2]
    -- constants
    obtain ⟨Cg, hCg0⟩ := hg e0 2
    have hCg : ∀ n, av (fun x y => g e0 n x y ^ 2) ≤ Cg := fun n => by simpa only [sq_abs] using hCg0 n
    obtain ⟨Cu8, hCu⟩ := AB.prod A hA g hg 8
    obtain ⟨Cv8, hCv⟩ := AB.prod B hB g hg 8
    set CB := Cu8 + Cv8 + 1 with hCBd
    have hCB : ∀ n, avk (fun φ => u n φ ^ 8 + v n φ ^ 8 + 1) ≤ CB := by
      intro n
      rw [avk_add, avk_add, avk_const]
      have e8 : ∀ t : ℝ, |t| ^ 8 = t ^ 8 := fun t => by rw [← abs_pow, abs_of_nonneg (by positivity)]
      have h1 := hCu n
      have h2 := hCv n
      simp only [e8] at h1 h2
      change avk (fun φ => u n φ ^ 8) ≤ _ at h1
      change avk (fun φ => v n φ ^ 8) ≤ _ at h2
      linarith
    let rest : (Fin k → Cu) → ℝ := fun x => ∏ e ∈ E.erase e0, w e (x e.1, x e.2)
    have hrest := allp_prod (E.erase e0) hE' w hw
    have hrest2 : Integrable (fun x => rest x ^ 2) (Measure.pi fun _ => ν) := by
      have : MemLp rest 2 (Measure.pi fun _ => ν) := by exact_mod_cast hrest 2
      exact this.integrable_sq
    set B' := ∫ x, rest x ^ 2 ∂(Measure.pi fun _ => ν) with hB'
    have hB'0 : 0 ≤ B' := integral_nonneg fun _ => sq_nonneg _
    have hw2 : MemLp (w e0) 2 (ν.prod ν) := by exact_mod_cast hw e0 2
    set Cw := ∫ z, w e0 z ^ 2 ∂(ν.prod ν) with hCw
    have hCw0 : 0 ≤ Cw := integral_nonneg fun _ => sq_nonneg _
    set CE := 2 * Cg + 2 * (2 * Cw + 2 + 1) with hCE
    have hCg0' : 0 ≤ Cg := (av_nonneg fun x y => sq_nonneg _).trans (hCg 0)
    have hCB0 : 0 ≤ CB := by
      have := hCB 0
      refine le_trans ?_ this
      refine le_trans (avk_const (m := s 0) (k := k) 0).ge (avk_mono fun φ => by positivity)
    rw [Metric.tendsto_nhds]
    intro ε hε
    set K := (CE + 4 * CB) * 4 / ε + 1 with hK
    have hK0 : 0 < K := by positivity
    set δ := min 1 (min (ε / (4 * K ^ 2)) (ε / (4 * (1 + B')))) with hδ
    have hδ0 : 0 < δ := by
      refine lt_min one_pos (lt_min (by positivity) (by positivity))
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hδ2 : K ^ 2 * δ ≤ ε / 4 := by
      have : δ ≤ ε / (4 * K ^ 2) := (min_le_right _ _).trans (min_le_left _ _)
      calc K ^ 2 * δ ≤ K ^ 2 * (ε / (4 * K ^ 2)) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = ε / 4 := by field_simp
    have hδ3 : δ * (1 + B') ≤ ε / 4 := by
      have : δ ≤ ε / (4 * (1 + B')) := (min_le_right _ _).trans (min_le_right _ _)
      calc δ * (1 + B') ≤ (ε / (4 * (1 + B'))) * (1 + B') := mul_le_mul_of_nonneg_right this (by positivity)
        _ = ε / 4 := by field_simp
    have hKt : (CE + 4 * CB) / K < ε / 4 := by
      rw [div_lt_iff₀ hK0, hK]
      have : ε / 4 * ((CE + 4 * CB) * 4 / ε + 1) = (CE + 4 * CB) + ε / 4 := by field_simp
      rw [this]; linarith
    obtain ⟨σ, hσ⟩ := dense2 (w e0) hw2 δ hδ0
    let g' : Fin k × Fin k → Ker s := Function.update g e0 (fun n x y => σ (c n x, c n y))
    let w' : Fin k × Fin k → Cu × Cu → ℝ := Function.update w e0 σ
    have hσp : ∀ p : ℕ, MemLp σ p (ν.prod ν) := fun p =>
      MemLp.of_bound σ.continuous.aestronglyMeasurable ‖σ‖ (Eventually.of_forall σ.norm_coe_le_norm)
    have hg' : ∀ e, ∀ p : ℕ, ∃ C, ∀ n, av (fun x y => |g' e n x y| ^ p) ≤ C := by
      intro e p
      by_cases h : e = e0
      · subst h
        refine ⟨‖σ‖ ^ p, fun n => ?_⟩
        refine (av_mono fun x y => ?_).trans (av_const (m := s n) (‖σ‖ ^ p)).le
        simp only [g', Function.update_self]
        exact pow_le_pow_left₀ (abs_nonneg _) (σ.norm_coe_le_norm _) _
      · simp only [g', Function.update_of_ne h]; exact hg e p
    have hw'm : ∀ e, StronglyMeasurable (w' e) := by
      intro e
      by_cases h : e = e0
      · subst h; simp only [w', Function.update_self]; exact σ.continuous.stronglyMeasurable
      · simp only [w', Function.update_of_ne h]; exact hwm e
    have hw' : ∀ e, ∀ p : ℕ, MemLp (w' e) p (ν.prod ν) := by
      intro e p
      by_cases h : e = e0
      · subst h; simp only [w', Function.update_self]; exact hσp p
      · simp only [w', Function.update_of_ne h]; exact hw e p
    have hIH := ih g' w' hg' hw'm hw' (fun e he => by
        have h : e ≠ e0 := fun h => he0S (h ▸ he)
        simp only [g', w', Function.update_of_ne h]
        exact hl e (Finset.mem_insert_of_mem he)) (fun e he heS => by
        by_cases h : e = e0
        · subst h; exact ⟨σ, by simp only [g', Function.update_self], by simp only [w', Function.update_self]⟩
        · simp only [g', w', Function.update_of_ne h]
          exact hc e he (by rw [Finset.mem_insert, not_or]; exact ⟨h, heS⟩))
    -- limit side
    have hlim : |(∫ x, ∏ e ∈ E, w e (x e.1, x e.2) ∂(Measure.pi fun _ => ν)) - ∫ x, ∏ e ∈ E, w' e (x e.1, x e.2) ∂(Measure.pi fun _ => ν)| ≤ ε / 4 := by
      have i1 : Integrable (fun x : Fin k → Cu => ∏ e ∈ E, w e (x e.1, x e.2)) (Measure.pi fun _ => ν) :=
        memLp_one_iff_integrable.1 (by exact_mod_cast allp_prod E hE w hw 1)
      have i2 : Integrable (fun x : Fin k → Cu => ∏ e ∈ E, w' e (x e.1, x e.2)) (Measure.pi fun _ => ν) :=
        memLp_one_iff_integrable.1 (by exact_mod_cast allp_prod E hE w' hw' 1)
      rw [← integral_sub i1 i2]
      have hdiffL : MemLp (fun z => w e0 z - σ z) 2 (ν.prod ν) := hw2.sub (by exact_mod_cast hσp 2)
      have hmp := mp_pair (ν := ν) (k := k) hij.ne
      have i3 : Integrable (fun x : Fin k → Cu => (w e0 (x e0.1, x e0.2) - σ (x e0.1, x e0.2)) ^ 2) (Measure.pi fun _ => ν) :=
        hmp.integrable_comp_of_integrable hdiffL.integrable_sq
      have e3 : ∫ x : Fin k → Cu, (w e0 (x e0.1, x e0.2) - σ (x e0.1, x e0.2)) ^ 2 ∂(Measure.pi fun _ => ν) = ∫ z, (w e0 z - σ z) ^ 2 ∂(ν.prod ν) := by
        rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable]
        rw [hmp.map_eq]
        exact hdiffL.integrable_sq.aestronglyMeasurable
      have hpt : ∀ x : Fin k → Cu, |(∏ e ∈ E, w e (x e.1, x e.2)) - ∏ e ∈ E, w' e (x e.1, x e.2)| ≤
          δ⁻¹ * (w e0 (x e0.1, x e0.2) - σ (x e0.1, x e0.2)) ^ 2 + δ * rest x ^ 2 := by
        intro x
        rw [← Finset.mul_prod_erase E _ he0, ← Finset.mul_prod_erase E _ he0]
        have e4 : ∏ e ∈ E.erase e0, w' e (x e.1, x e.2) = rest x :=
          Finset.prod_congr rfl fun e he => by simp only [w', Function.update_of_ne (Finset.ne_of_mem_erase he)]
        rw [e4]
        simp only [w', Function.update_self]
        change |w e0 (x e0.1, x e0.2) * rest x - σ (x e0.1, x e0.2) * rest x| ≤ _
        rw [← sub_mul, abs_mul]
        generalize w e0 (x e0.1, x e0.2) - σ (x e0.1, x e0.2) = a
        generalize rest x = b
        have : 0 ≤ δ⁻¹ * (|a| - δ * |b|) ^ 2 := by positivity
        have e5 : δ⁻¹ * (|a| - δ * |b|) ^ 2 = δ⁻¹ * a ^ 2 - 2 * (|a| * |b|) + δ * b ^ 2 := by
          rw [← sq_abs a, ← sq_abs b]; field_simp; ring
        have : 0 ≤ |a| * |b| := by positivity
        linarith
      refine (abs_integral_le_integral_abs).trans ?_
      refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) ((i3.const_mul _).add (hrest2.const_mul _)) (Eventually.of_forall hpt)).trans ?_
      simp only [Pi.add_apply]
      rw [integral_add (i3.const_mul _) (hrest2.const_mul _), integral_const_mul, integral_const_mul, e3]
      have : δ⁻¹ * ∫ z, (w e0 z - σ z) ^ 2 ∂(ν.prod ν) ≤ δ := by
        rw [inv_mul_le_iff₀ hδ0, ← sq]; exact hσ.le
      linarith
    -- finite side
    have hcut := (hl e0 (Finset.mem_insert_self _ _)).cut σ Cg hCg δ hδ0 hσ
    have hσ2 : ∫ z, σ z ^ 2 ∂(ν.prod ν) ≤ 2 * Cw + 2 := by
      have i1 : Integrable (fun z => (w e0 z - σ z) ^ 2) (ν.prod ν) := (hw2.sub (by exact_mod_cast hσp 2)).integrable_sq
      have i2 : Integrable (fun z => w e0 z ^ 2) (ν.prod ν) := hw2.integrable_sq
      have h1 : ∫ z, σ z ^ 2 ∂(ν.prod ν) ≤ ∫ z, (2 * w e0 z ^ 2 + 2 * (w e0 z - σ z) ^ 2) ∂(ν.prod ν) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) ((i2.const_mul 2).add (i1.const_mul 2)) (Eventually.of_forall fun z => ?_)
        change σ z ^ 2 ≤ 2 * w e0 z ^ 2 + 2 * (w e0 z - σ z) ^ 2
        nlinarith [sq_nonneg (2 * w e0 z - σ z)]
      rw [integral_add (i2.const_mul 2) (i1.const_mul 2), integral_const_mul, integral_const_mul] at h1
      have : δ ^ 2 ≤ 1 := pow_le_one₀ hδ0.le hδ1
      linarith
    have hσav : ∀ᶠ n in (ω : Filter ℕ), av (fun x y => σ (c n x, c n y) ^ 2) < 2 * Cw + 2 + 1 := by
      have := hWL.two (σ ^ 2)
      simp only [ContinuousMap.coe_pow, Pi.pow_apply] at this
      exact this.eventually_lt_const (by linarith)
    filter_upwards [hcut, hσav, (Metric.tendsto_nhds.1 hIH) (ε / 4) (by positivity)] with n h1 h2 h3
    have hest := edge_est hij.ne (fun x y => g e0 n x y - σ (c n x, c n y)) (u n) (v n) K δ CE CB hK0 (hu' n) (hv' n) h1 (by
      have : av (fun x y => 2 * g e0 n x y ^ 2 + 2 * σ (c n x, c n y) ^ 2) ≤ CE := by
        rw [av_add, av_smul, av_smul]
        linarith [hCg n]
      refine (av_mono fun x y => ?_).trans this
      nlinarith [sq_nonneg (g e0 n x y + σ (c n x, c n y))]) (hCB n)
    have e6 : (avk fun φ : Fin k → Fin (s n + 1) => ∏ e ∈ E, g e n (φ e.1) (φ e.2)) =
        (avk fun φ => ∏ e ∈ E, g' e n (φ e.1) (φ e.2)) +
        avk fun φ => (g e0 n (φ e0.1) (φ e0.2) - σ (c n (φ e0.1), c n (φ e0.2))) * (u n φ * v n φ) := by
      rw [← avk_add]
      congr 1
      funext φ
      rw [← Finset.mul_prod_erase E _ he0, ← Finset.mul_prod_erase E _ he0, huv]
      have e4 : ∏ e ∈ E.erase e0, g' e n (φ e.1) (φ e.2) = u n φ * v n φ := by
        rw [← huv]
        exact Finset.prod_congr rfl fun e he => by simp only [g', Function.update_of_ne (Finset.ne_of_mem_erase he)]
      rw [e4]
      simp only [g', Function.update_self]
      ring
    rw [Real.dist_eq] at h3 ⊢
    rw [e6]
    have h4 := abs_lt.1 h3
    have h5 := abs_le.1 hest
    have h6 := abs_le.1 hlim
    rw [abs_lt]
    constructor <;> linarith [h4.1, h4.2, h5.1, h5.2, h6.1, h6.2]

theorem count {s : ℕ → ℕ} {ω : Ultrafilter ℕ} {c : ∀ n, Fin (s n + 1) → Cu} {ν : Measure Cu}
    [IsProbabilityMeasure ν] (hWL : WL s ω c ν) {k : ℕ} (E : Finset (Fin k × Fin k))
    (hE : ∀ e ∈ E, e.1 < e.2) (g : Fin k × Fin k → Ker s) (w : Fin k × Fin k → Cu × Cu → ℝ)
    (hg : ∀ e, ∀ p : ℕ, ∃ C, ∀ n, av (fun x y => |g e n x y| ^ p) ≤ C)
    (hwm : ∀ e, StronglyMeasurable (w e)) (hw : ∀ e, ∀ p : ℕ, MemLp (w e) p (ν.prod ν))
    (hl : ∀ e, Link s ω c ν (g e) (w e)) :
    Tendsto (fun n => (∑ φ : Fin k → Fin (s n + 1), ∏ e ∈ E, g e n (φ e.1) (φ e.2)) /
      ((s n + 1 : ℕ) : ℝ) ^ k) ω (𝓝 (∫ x, ∏ e ∈ E, w e (x e.1, x e.2) ∂(Measure.pi fun _ => ν))) :=
  count_aux hWL E hE E g w hg hwm hw (fun e _ => hl e) fun e he h => absurd he h

end count

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem represents [CompleteSpace X] (hW : WeaklySeqComplete X) (hR : HasRNP X) : Represents X := by
  intro G hm hG
  let ω := hyperfilter ℕ
  have hω : (ω : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  have hm' : ∀ p : ℕ, ∃ C, ∀ n, av (fun x y => ‖(G n).label x y‖ ^ p) ≤ C := by
    intro p
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · refine ⟨1, fun n => ?_⟩
      simp only [av, pow_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      rw [← sq]; exact div_self_le_one _
    · obtain ⟨C, hC⟩ := hm p (by exact_mod_cast hp)
      refine ⟨C, fun n => ?_⟩
      have := hC n
      simp only [moment, Real.rpow_natCast] at this
      exact this
  obtain ⟨c, ν, V, hν, hWL, hVm, hVs, hVp, hV⟩ := limitObj hW hR G hm' hG ω hω
  obtain ⟨τ, hτm, hτ⟩ := Measure.exists_measurable_map_eq ν
  have hτp : MeasurePreserving τ volume ν := ⟨hτm, hτ⟩
  have hτ2 : MeasurePreserving (Prod.map τ τ) (volume : Measure (unitInterval × unitInterval)) (ν.prod ν) :=
    hτp.prod hτp
  refine ⟨fun z => V (τ z.1, τ z.2), ⟨?_, ?_, ?_⟩, fun F => ?_⟩
  · exact (hVm.comp_measurable (g := Prod.map τ τ) hτ2.measurable).aestronglyMeasurable
  · exact hτ2.quasiMeasurePreserving.ae hVs
  · intro p hp
    obtain ⟨q, hq⟩ := exists_nat_ge p
    have h1 : MemLp (V ∘ Prod.map τ τ) q volume := (hVp q).comp_measurePreserving hτ2
    refine MemLp.mono_exponent h1 ?_
    rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hq
  · obtain ⟨a, ha⟩ := hG F
    have h1 := count hWL F.edges F.ordered (fun e n x y => F.label e ((G n).label x y))
      (fun e z => F.label e (V z)) (fun e p => ?_) (fun e => (F.label e).continuous.comp_stronglyMeasurable hVm)
      (fun e p => (F.label e).comp_memLp' (hVp p)) (fun e => hV (F.label e))
    · have h2 := tendsto_nhds_unique (ha.mono_left hω) h1
      have h3 : graphonDensity F (fun z => V (τ z.1, τ z.2)) = a := by
        rw [h2]
        have hp : MeasurePreserving (fun (x : Fin F.size → unitInterval) i => τ (x i)) volume
            (Measure.pi fun _ => ν) := measurePreserving_pi _ _ (fun _ => hτp)
        rw [← hp.map_eq, integral_map hp.measurable.aemeasurable]
        · rfl
        · refine (Finset.stronglyMeasurable_fun_prod F.edges fun e _ => ?_).aestronglyMeasurable
          exact ((F.label e).continuous.comp_stronglyMeasurable hVm).comp_measurable
            (g := fun x : Fin F.size → Cu => (x e.1, x e.2)) (by fun_prop)
      rw [h3]; exact ha
    · obtain ⟨C, hC⟩ := hm' p
      refine ⟨‖F.label e‖ ^ p * C, fun n => ?_⟩
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hC n) (by positivity))
      unfold av
      rw [← mul_div_assoc, Finset.mul_sum]
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => ?_) (by positivity)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) ((F.label e).le_opNorm _) _

end OMA.Aux26687

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2607_26687.main) := by
  rintro ⟨X, i1, i2, i3, h1, h2, h3⟩
  exact h3 (OMA.Aux26687.represents h1 h2)
