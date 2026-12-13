import OMAStatements.S_arxiv_1802_05904
import Mathlib

namespace OMA.Aux180205904

open OMA.S_arxiv_1802_05904 MeasureTheory Set Metric Filter
open scoped Topology Interval NNReal ENNReal

private theorem pospart_smooth : ContDiff ℝ 1 (fun x : ℝ => (max x 0)^8) := by
  have h (x : ℝ) : HasDerivAt (fun y : ℝ => (max y 0)^8) (8 * (max x 0)^7) x := by
    rcases lt_trichotomy x 0 with hneg | rfl | hpos
    · rw [max_eq_right hneg.le]; norm_num
      apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds hneg] with y hy
      simp [max_eq_right hy.le]
    · simp only [max_self, zero_pow (by decide : (7 : ℕ) ≠ 0), mul_zero]
      have left : HasDerivWithinAt (fun y : ℝ => (max y 0)^8) 0 (Iic 0) 0 := by
        apply (hasDerivAt_const 0 (0 : ℝ)).hasDerivWithinAt.congr
        · intro y hy; simp [max_eq_right (show y ≤ 0 from hy)]
        · norm_num
      have right : HasDerivWithinAt (fun y : ℝ => (max y 0)^8) 0 (Ici 0) 0 := by
        have hp : HasDerivAt (fun y : ℝ => y^8) 0 0 := by simpa using (hasDerivAt_pow 8 (0 : ℝ))
        apply hp.hasDerivWithinAt.congr
        · intro y hy; simp [max_eq_left (show 0 ≤ y from hy)]
        · norm_num
      simpa using left.union right
    · rw [max_eq_left hpos.le]
      apply (hasDerivAt_pow 8 x).congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds hpos] with y hy
      simp [max_eq_left hy.le]
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun x => (h x).differentiableAt, ?_⟩
  have he : deriv (fun x : ℝ => (max x 0)^8) = fun x => 8 * (max x 0)^7 :=
    funext fun x => (h x).deriv
  rw [he]
  fun_prop

theorem kernel_smooth : ContDiff ℝ 1 kernel := by
  unfold kernel
  apply ContDiff.mul
  · exact pospart_smooth.comp (contDiff_const.sub contDiff_id)
  · fun_prop

theorem derivative_lower {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {w : ℝ}
    (hw : 0 < w) (hp : w ≤ Real.pi) (hz : f w = 0) :
    (f 0)^2 ≤ w * l2Sq (deriv f) := by
  have hD := (contDiff_one_iff_deriv.mp hf).2
  have hI := hD.intervalIntegrable (μ := volume) 0 w
  have hFTC := intervalIntegral.integral_deriv_eq_sub (a := 0) (b := w)
    (fun x _ => hf.differentiable (by decide) x) hI
  rw [hz, zero_sub] at hFTC
  let c := f 0 / w
  have hsq := intervalIntegral.integral_nonneg (μ := volume) (a := (0 : ℝ)) (b := w) hw.le
    (f := fun x => (deriv f x + c)^2) (fun x _ => sq_nonneg _)
  have he : (fun x => (deriv f x+c)^2) =
      fun x => (deriv f x)^2 + (2*c) * deriv f x + c^2 := by funext; ring
  rw [he, intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, hFTC, intervalIntegral.integral_const] at hsq
  · simp only [sub_zero, smul_eq_mul] at hsq
    have hc : c*w = f 0 := div_mul_cancel₀ _ (ne_of_gt hw)
    have h1 : (f 0)^2 ≤ w * (∫ x in (0 : ℝ)..w, deriv f x ^ 2) := by
      nlinarith [mul_nonneg hsq hw.le, congrArg (fun x : ℝ => x^2) hc,
        congrArg (fun x : ℝ => x * f 0) hc]
    apply h1.trans
    apply mul_le_mul_of_nonneg_left _ hw.le
    rw [intervalIntegral.integral_of_le hw.le]
    apply setIntegral_mono_set
    · exact (hD.pow 2).integrableOn_Icc
    · exact Filter.Eventually.of_forall (fun x => sq_nonneg _)
    · exact Filter.Eventually.of_forall (fun x hx => ⟨by linarith [hx.1, Real.pi_pos], hx.2.trans hp⟩)
  all_goals exact (by fun_prop : Continuous _).intervalIntegrable ..

theorem net_with_center {z y : Plane} (hz : z ∈ disk) (hy : y ∈ disk)
    {δ : ℝ} (hd : 0 < δ) (he : dist y z = δ/2) :
    ∃ X : Finset Plane, z ∈ X ∧ (X : Set Plane) ⊆ disk ∧
      δ/2 ≤ fill X ∧ fill X ≤ δ ∧ separated X (fill X) := by
  classical
  let d : ℝ≥0 := ⟨δ, hd.le⟩
  let U : Set Plane := {v ∈ disk | δ < dist v z}
  have htb : TotallyBounded U :=
    (isCompact_closedBall (0 : Plane) 2).totallyBounded.subset
      (fun _ hu => ball_subset_closedBall hu.1)
  obtain ⟨T, _, hTf, hTc⟩ := exists_finite_isCover_of_totallyBounded
    (ε := d / 2) (div_ne_zero (show d ≠ 0 from ne_of_gt (show 0 < d from hd)) (by norm_num)) htb
  have hpack : packingNumber d U ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt ?_ hTf.encard_lt_top)
    have hh := (packingNumber_two_mul_le_externalCoveringNumber (d/2) U).trans hTc.externalCoveringNumber_le_encard
    simpa only [mul_div_cancel₀ d (by norm_num : (2 : ℝ≥0) ≠ 0), show 2*(d/2) = d by ring] using hh
  let Z := maximalSeparatedSet d U
  have hsf : Z.Finite := Set.encard_ne_top_iff.mp (by
    rw [show Z.encard = packingNumber d U from encard_maximalSeparatedSet hpack]
    exact hpack)
  have hZ : Z ⊆ U := maximalSeparatedSet_subset
  let X := insert z hsf.toFinset
  have hzX : z ∈ X := Finset.mem_insert_self .. 
  have hmem {v : Plane} : v ∈ X ↔ v = z ∨ v ∈ Z := by simp [X]
  have sep {u v : Plane} (hu : u ∈ X) (hv : v ∈ X) (hne : u ≠ v) : δ ≤ dist u v := by
    rcases hmem.mp hu with rfl | hu
    · rcases hmem.mp hv with rfl | hv
      · exact (hne rfl).elim
      · rw [dist_comm]; exact (hZ hv).2.le
    · rcases hmem.mp hv with rfl | hv
      · exact (hZ hu).2.le
      · have ht := isSeparated_maximalSeparatedSet (ε := d) (A := U) hu hv hne
        change (d : ℝ≥0∞) < edist u v at ht
        rw [edist_nndist] at ht
        exact (show d < nndist u v by exact_mod_cast ht).le
  have cover (v : Plane) (hv : v ∈ disk) : infDist v (X : Set Plane) ≤ δ := by
    by_cases hu : δ < dist v z
    · obtain ⟨w, hw, hdw⟩ := isCover_maximalSeparatedSet hpack (show v ∈ U from ⟨hv, hu⟩)
      apply (infDist_le_dist_of_mem (show w ∈ (X : Set Plane) from hmem.mpr (.inr hw))).trans
      exact_mod_cast hdw
    · exact (infDist_le_dist_of_mem (show z ∈ (X : Set Plane) from hzX)).trans (not_lt.mp hu)
  have hbw : BddAbove ((fun v : Plane => infDist v (X : Set Plane)) '' disk) :=
    ⟨δ, by rintro _ ⟨v,hv,rfl⟩; exact cover v hv⟩
  have hup : fill X ≤ δ := csSup_le ⟨_, z, hz, rfl⟩ (by
    rintro _ ⟨v,hv,rfl⟩; exact cover v hv)
  refine ⟨X, hzX, ?_, ?_, hup, fun u hu v hv huv => hup.trans (sep hu hv huv)⟩
  · intro v hv
    rcases hmem.mp hv with rfl | hv
    · exact hz
    · exact (hZ hv).1
  · apply le_trans _ (le_csSup hbw (Set.mem_image_of_mem _ hy))
    apply (le_infDist ⟨z, hzX⟩).mpr
    intro v hv
    by_cases heq : z = v
    · simpa [← heq] using he.ge
    · have hs := sep hzX hv heq
      have hh := dist_triangle z y v
      rw [dist_comm z y, he] at hh
      linarith

private noncomputable def center (r : ℝ) : Plane :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![r,0]

private theorem center_dist (r s : ℝ) : dist (center r) (center s) = |r-s| := by
  apply (sq_eq_sq₀ (dist_nonneg ..) (abs_nonneg _)).mp
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  change dist r s ^ 2 + dist (0 : ℝ) 0 ^ 2 = _
  simp [Real.dist_eq]

private theorem center_mem {r : ℝ} (hr : |r| < 2) : center r ∈ disk := by
  have he : center 0 = 0 := by ext i; fin_cases i <;> rfl
  change dist (center r) 0 < 2
  simpa [← he, center_dist] using hr

private theorem dist_formula (r t : ℝ) :
    dist (circle t) (center r) ^ 2 = (2-r)^2 + 4*r*(1-Real.cos t) := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  change dist (2*Real.cos t) r ^ 2 + dist (2*Real.sin t) 0 ^ 2 = _
  simp only [Real.dist_eq, sq_abs, sub_zero]
  nlinarith [Real.sin_sq_add_cos_sq t]

private theorem smooth_trace {r : ℝ} (hr : 0 ≤ r) (hr' : r < 2) :
    ContDiff ℝ 1 (traceCenter (center r)) := by
  have hpos (t : ℝ) : 0 < (2-r)^2 + 4*r*(1-Real.cos t) := by
    have a : 0 < (2-r)^2 := sq_pos_of_pos (by linarith)
    have b : 0 ≤ 4*r*(1-Real.cos t) := mul_nonneg (by linarith) (by linarith [Real.cos_le_one t])
    linarith
  have he : traceCenter (center r) = fun t => kernel (Real.sqrt ((2-r)^2 + 4*r*(1-Real.cos t))) := by
    funext t
    simp only [← dist_formula, Real.sqrt_sq (dist_nonneg ..), traceCenter]
  rw [he]
  exact kernel_smooth.comp ((by fun_prop : ContDiff ℝ 1 (fun t : ℝ => (2-r)^2 + 4*r*(1-Real.cos t))).sqrt
    (fun t => (hpos t).ne'))

private theorem zero_value {e : ℝ} (h : 0 < e) (hl : e < 1) :
    e^8 ≤ traceCenter (center (1+e)) 0 := by
  have hdist : dist (circle 0) (center (1+e)) = 1-e := by
    apply (sq_eq_sq₀ (dist_nonneg ..) (by linarith : 0 ≤ 1-e)).mp
    rw [dist_formula,Real.cos_zero]
    ring
  simp only [traceCenter,kernel,hdist,sub_sub_cancel, max_eq_left h.le]
  have hr : 0 ≤ 1-e := by linarith
  have hn : 1 ≤ 32*(1-e)^3+25*(1-e)^2+8*(1-e)+1 := by
    linarith [pow_nonneg hr 3, sq_nonneg (1-e)]
  nlinarith [mul_nonneg (pow_nonneg h.le 8) (sub_nonneg.mpr hn)]

private theorem trace_bounds {e : ℝ} (h : 0 < e) (hl : e < 1) (t : ℝ) :
    0 ≤ traceCenter (center (1+e)) t ∧ traceCenter (center (1+e)) t ≤
      66 * traceCenter (center (1+e)) 0 := by
  let r := dist (circle t) (center (1+e))
  have hr : 0 ≤ r := dist_nonneg .. 
  have lower : 1-e ≤ r := by
    have hh := dist_formula (1+e) t
    change r^2 = _ at hh
    nlinarith [mul_nonneg (by linarith : 0 ≤ 4*(1+e)) (by linarith [Real.cos_le_one t] : 0 ≤ 1-Real.cos t)]
  have hv := zero_value h hl
  change 0 ≤ max (1-r) 0 ^ 8 * _ ∧ max (1-r) 0 ^ 8 * _ ≤ _
  constructor
  · positivity
  by_cases hge : 1 ≤ r
  · rw [max_eq_right (by linarith : 1-r ≤ 0)]
    simp only [zero_pow (by decide : 8 ≠ 0), zero_mul]
    linarith [pow_nonneg h.le 8]
  · have hpow : max (1-r) 0 ^ 8 ≤ e^8 := by gcongr; exact max_le (by linarith) h.le
    have hpoly : 32*r^3+25*r^2+8*r+1 ≤ 66 := by
      have h2 : r^2 ≤ (1:ℝ)^2 := by gcongr; linarith
      have h3 : r^3 ≤ (1:ℝ)^3 := by gcongr; linarith
      linarith
    change max (1-r) 0 ^ 8 * (32*r^3+25*r^2+8*r+1) ≤ _
    calc
      _ ≤ e^8 * 66 := mul_le_mul hpow hpoly (by positivity) (by positivity)
      _ ≤ _ := by linarith

end OMA.Aux180205904
open OMA.Aux180205904 OMA.S_arxiv_1802_05904 MeasureTheory Set Metric

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1802_05904.main) := by
  classical
  rintro ⟨A, h₀, hA, hh, hb⟩
  let δ := min h₀ (1/2 : ℝ)
  have hd : 0 < δ := lt_min hh (by norm_num)
  have hd₁ : δ ≤ h₀ := min_le_left .. 
  have hd₂ : δ ≤ 1/2 := min_le_right ..
  let K := A * (δ/2)⁻¹^3 * (2*Real.pi) * 66^2
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨w, hw, hw'⟩ := exists_between (lt_min Real.pi_pos (one_div_pos.mpr hK))
  have hwπ := (lt_min_iff.mp hw').1.le
  have hwK := (lt_div_iff₀ hK).mp (lt_min_iff.mp hw').2
  have hcos : Real.cos w < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) le_rfl hwπ hw
  let e := min (1/4 : ℝ) ((1-Real.cos w)/2)
  have he : 0 < e := lt_min (by norm_num) (by linarith)
  have he₁ : e ≤ 1/4 := min_le_left ..
  have he₂ : e ≤ (1-Real.cos w)/2 := min_le_right ..
  let z : Plane := OMA.Aux180205904.center (1+e)
  let y : Plane := OMA.Aux180205904.center (1+e-δ/2)
  let f := traceCenter z
  have hz : z ∈ disk := center_mem (abs_lt.mpr ⟨by linarith, by linarith⟩)
  have hy : y ∈ disk := center_mem (abs_lt.mpr ⟨by linarith, by linarith⟩)
  have hyd : dist y z = δ/2 := by dsimp [y,z]; rw [center_dist, abs_of_nonpos (by linarith)]; ring
  obtain ⟨X, hzX, hX, hlo, hhi, hs⟩ := net_with_center hz hy hd hyd
  let c : Plane → ℝ := fun x => if x = z then 1 else 0
  have hfun : boundaryTrace X c = f := by
    funext t
    simp [boundaryTrace, c, f, ite_mul, Finset.sum_ite_eq', hzX]
  have hfill : 0 < fill X := by linarith
  have hineq := hb X hX hfill (hhi.trans hd₁) hs c
  rw [hfun] at hineq
  have hf : ContDiff ℝ 1 f := smooth_trace (by linarith) (by linarith)
  have hew : 1 ≤ dist (circle w) z := by
    have := dist_formula (1+e) w
    change dist (circle w) z ^ 2 = _ at this
    nlinarith [(show 0 ≤ dist (circle w) z from dist_nonneg), sq_nonneg e, mul_nonneg he.le (sub_nonneg.mpr hcos.le)]
  have hwz : f w = 0 := by
    change max (1-dist (circle w) z) 0 ^ 8 * _ = 0
    rw [max_eq_right (by linarith : 1-dist (circle w) z ≤ 0)]
    norm_num
  have fpos : 0 < f 0 := (pow_pos he 8).trans_le (zero_value he (by linarith))
  have hdif := derivative_lower hf hw hwπ hwz
  have hnorm : l2Sq f ≤ (2*Real.pi)*(66*f 0)^2 := by
    have heq (t : ℝ) : f t^2 ≤ (66*f 0)^2 := by
      obtain ⟨hn,hv⟩ := trace_bounds he (by linarith) t
      exact pow_le_pow_left₀ hn hv 2
    unfold l2Sq
    calc
      _ ≤ ∫ _ in Icc (-Real.pi) Real.pi, (66*f 0)^2 :=
        setIntegral_mono_on (hf.continuous.pow 2).integrableOn_Icc
          (continuous_const.integrableOn_Icc) measurableSet_Icc (fun t _ => heq t)
      _ = _ := by simp [Real.pi_pos.le, smul_eq_mul, two_mul]
  have hder : l2Sq (deriv f) ≤ h32Sq f := by
    unfold h32Sq l2Sq
    linarith [show 0 ≤ ∫ t in Icc (-Real.pi) Real.pi, f t^2 from integral_nonneg fun _ => sq_nonneg _,
      show 0 ≤ ∫ t in Icc (-Real.pi) Real.pi, ∫ u in Icc (-Real.pi) Real.pi,
        (deriv f t - deriv f u)^2 / (min |t-u| (2*Real.pi-|t-u|))^2 from
          integral_nonneg fun _ => integral_nonneg fun _ => by positivity]
  have hcoeff : (fill X)⁻¹^3 ≤ (δ/2)⁻¹^3 := by gcongr
  have hfinal : (f 0)^2 ≤ w * K * (f 0)^2 := calc
    _ ≤ w * l2Sq (deriv f) := hdif
    _ ≤ w * (A * (fill X)⁻¹^3 * l2Sq f) := by gcongr; exact hder.trans hineq
    _ ≤ w * (A * (δ/2)⁻¹^3 * ((2*Real.pi)*(66*f 0)^2)) := by
      have hbase : 0 ≤ l2Sq f := integral_nonneg fun _ => sq_nonneg _
      gcongr
    _ = _ := by dsimp [K]; ring
  nlinarith [mul_pos (sub_pos.mpr hwK) (sq_pos_of_pos fpos)]
