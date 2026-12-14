import OMAStatements.S_arxiv_2606_13271

/- Five successive half-differences reconstruct any signed source function. The midpoint of a unit bin changes the reconstruction by at most five halves. -/

namespace Benjamini

open Finset Set

noncomputable def halfGap (h : ℕ → ℝ) (j : ℕ) : ℝ := (h (j+1) - h j) / 2

def orientation (r j : ℕ) : ℝ := if j < r then 1 else -1

theorem reconstruct (h : ℕ → ℝ) {n r : ℕ} (hr : r ≤ n) (hend : h n = -h 0) :
    ∑ j ∈ range n, orientation r j * halfGap h j = h r := by
  have telesc (m : ℕ) : ∑ j ∈ range m, halfGap h j = (h m - h 0)/2 := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih]; unfold halfGap; ring
  have split (m : ℕ) : ∑ j ∈ range m, orientation r j * halfGap h j =
      2 * (∑ j ∈ range (min m r), halfGap h j) - ∑ j ∈ range m, halfGap h j := by
    induction m with
    | zero => simp
    | succ m ih =>
      by_cases hm : m < r
      · rw [sum_range_succ, ih, min_eq_left (by omega : m ≤ r),
            min_eq_left (by omega : m+1 ≤ r), sum_range_succ]
        simp [orientation, hm]; ring
      · rw [sum_range_succ, ih, min_eq_right (by omega : r ≤ m),
            min_eq_right (by omega : r ≤ m+1), sum_range_succ]
        simp [orientation, hm]; ring
  rw [split, min_eq_right hr, telesc, telesc, hend]
  ring

theorem abs_orientation (r j : ℕ) : |orientation r j| = 1 := by
  unfold orientation
  split <;> norm_num

noncomputable def potential (n r : ℕ) (k : ℕ → ℤ) : ℝ :=
  ∑ j ∈ range n, orientation r j * ((k j : ℝ) + 1/2)

theorem potential_error {n r : ℕ} (h : ℕ → ℝ) (k : ℕ → ℤ)
    (hr : r ≤ n) (hend : h n = -h 0)
    (hk : ∀ j < n, (k j : ℝ) ≤ halfGap h j ∧ halfGap h j ≤ (k j : ℝ)+1) :
    |potential n r k - h r| ≤ n / 2 := by
  rw [← reconstruct h hr hend, potential, ← sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ range n, |orientation r j * ((k j : ℝ)+1/2) -
          orientation r j * halfGap h j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ range n, (1/2 : ℝ) := by
      apply sum_le_sum
      intro j hj
      rw [← mul_sub, abs_mul, abs_orientation, one_mul, abs_le]
      obtain ⟨hl, hu⟩ := hk j (mem_range.mp hj)
      constructor <;> linarith
    _ = _ := by simp; ring

theorem seam_step {a b f : ℝ} (ha : |a-f| ≤ 5/2) (hb : |b-f| ≤ 5/2) :
    |a-b| ≤ 5 := by
  rw [abs_le] at *
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

theorem angular_order {n r j : ℕ} (a : ℕ → ℝ) (hr : r ≤ n) (hj : j < n)
    (hb : ∀ k ≤ n, a k ∈ Icc 0 Real.pi)
    (ho : ∀ k l, k ≤ l → l ≤ n → a k ≤ a l) :
    0 ≤ orientation r j * halfGap (fun k => Real.cos (a k - a r)) j := by
  have b₁ := hb j (by omega)
  have b₂ := hb (j+1) (by omega)
  have br := hb r hr
  have hadj := ho j (j+1) (by omega) (by omega)
  unfold orientation halfGap
  split <;> rename_i hh
  · have hh' := ho (j+1) r (by omega) hr
    have hcos := Real.cos_le_cos_of_nonneg_of_le_pi
      (by linarith : 0 ≤ a r - a (j+1))
      (by linarith [br.2,b₁.1] : a r-a j ≤ Real.pi)
      (by linarith : a r - a (j+1) ≤ a r - a j)
    dsimp only
    rw [← Real.cos_neg (a j-a r), ← Real.cos_neg (a (j+1)-a r)]
    simp only [neg_sub]
    linarith
  · have hh' := ho r j (by omega) (by omega)
    have hcos := Real.cos_le_cos_of_nonneg_of_le_pi
      (by linarith : 0 ≤ a j - a r)
      (by linarith [b₂.2,br.1] : a (j+1)-a r ≤ Real.pi)
      (by linarith : a j-a r ≤ a (j+1)-a r)
    linarith

theorem ray_wall_monotone {n r j : ℕ} (hr : r ≤ n) (hj : j < n)
    {s : Set ℝ} (hs : Convex ℝ s) (h a : ℕ → ℝ → ℝ)
    (hc : ∀ k ≤ n, ContinuousOn (h k) s)
    (hd : ∀ t ∈ interior s, ∀ k ≤ n, HasDerivAt (h k) (Real.cos (a k t - a r t)) t)
    (hb : ∀ t ∈ interior s, ∀ k ≤ n, a k t ∈ Icc 0 Real.pi)
    (ho : ∀ t ∈ interior s, ∀ k l, k ≤ l → l ≤ n → a k t ≤ a l t) :
    MonotoneOn (fun t => orientation r j * halfGap (fun k => h k t) j) s := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg hs
    (continuousOn_const.mul (((hc _ (by omega)).sub (hc _ (by omega))).div_const 2))
    (f' := fun t => orientation r j * halfGap (fun k => Real.cos (a k t - a r t)) j)
  · intro t ht
    exact ((((hd t ht _ (by omega)).sub (hd t ht _ (by omega))).div_const 2).const_mul
      (orientation r j)).hasDerivWithinAt
  · intro t ht
    exact angular_order _ hr hj (hb t ht) (ho t ht)

end Benjamini

/- The determinant of two signed radial or coordinate direction fields is affine in the point. Its signs specify a convex chamber with constant angular order. -/

namespace Benjamini

open Set Complex

noncomputable def det (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re
noncomputable def dot (u v : ℂ) : ℝ := u.re * v.re + u.im * v.im

theorem det_angle (u v : ℂ) :
    det u v = ‖u‖ * ‖v‖ * Real.sin (v.arg - u.arg) := by
  rw [Real.sin_sub]
  unfold det
  linear_combination
    v.im * (u.norm_mul_cos_arg).symm + (‖u‖ * Real.cos u.arg) * (v.norm_mul_sin_arg).symm -
    v.re * (u.norm_mul_sin_arg).symm - (‖u‖ * Real.sin u.arg) * (v.norm_mul_cos_arg).symm

theorem dot_angle (u v : ℂ) :
    dot u v = ‖u‖ * ‖v‖ * Real.cos (u.arg - v.arg) := by
  rw [Real.cos_sub]
  unfold dot
  linear_combination
    v.re * (u.norm_mul_cos_arg).symm + (‖u‖ * Real.cos u.arg) * (v.norm_mul_cos_arg).symm +
    v.im * (u.norm_mul_sin_arg).symm + (‖u‖ * Real.sin u.arg) * (v.norm_mul_sin_arg).symm

theorem arg_order {u v : ℂ} (hv : 0 ≤ v.im) (h : 0 < det u v) :
    u.arg < v.arg := by
  by_contra! hh
  have H := Real.sin_nonpos_of_nonpos_of_neg_pi_le (sub_nonpos.mpr hh)
    (by linarith [u.arg_le_pi, arg_nonneg_iff.mpr hv] : -Real.pi ≤ v.arg-u.arg)
  rw [det_angle] at h
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) H)) h

structure Direction where
  slope : ℝ
  offset : ℂ

noncomputable def Direction.atPoint (f : Direction) (z : ℂ) : ℂ :=
  (f.slope : ℂ)*z + f.offset

theorem det_affine (f g : Direction) (x y : ℂ) (a b : ℝ) (hab : a+b=1) :
    det (f.atPoint (a • x + b • y)) (g.atPoint (a • x + b • y)) =
    a*det (f.atPoint x) (g.atPoint x) + b*det (f.atPoint y) (g.atPoint y) := by
  have ha : a = 1-b := by linarith
  rw [ha]
  simp [det, Direction.atPoint, Complex.real_smul, Complex.mul_re, Complex.mul_im]
  ring

def chamber (n : ℕ) (f : ℕ → Direction) : Set ℂ :=
  {z | ∀ k l, k < l → l < n → 0 < det ((f k).atPoint z) ((f l).atPoint z)}

theorem convex_chamber (n : ℕ) (f : ℕ → Direction) : Convex ℝ (chamber n f) := by
  intro x hx y hy a b ha hb hab k l hkl hln
  rw [det_affine _ _ _ _ _ _ hab]
  have h₁ := hx k l hkl hln
  have h₂ := hy k l hkl hln
  rcases ha.eq_or_lt with rfl | ha
  · have hb' : b = 1 := by linarith
    simp [hb', h₂]
  · exact add_pos_of_pos_of_nonneg (mul_pos ha h₁) (mul_nonneg hb h₂.le)

theorem chamber_angles {n : ℕ} {f : ℕ → Direction} {z : ℂ} (h : z ∈ chamber n f)
    (hstart : (f 0).atPoint z = 1) {k l : ℕ} (hkl : k < l) (hln : l < n) :
    ((f k).atPoint z).arg < ((f l).atPoint z).arg := by
  have H {i : ℕ} (hi : i < n) : 0 ≤ ((f i).atPoint z).im := by
    rcases Nat.eq_zero_or_pos i with rfl | hp
    · simp [hstart]
    · have hp' := h _ _ hp hi
      simpa [hstart,det] using hp'.le
  exact arg_order (H hln) (h k l hkl hln)

inductive Feature where
  | radial (p : ℂ) (reverse : Bool)
  | linear (u : ℂ)

noncomputable def Feature.value : Feature → ℂ → ℝ
  | .radial p false, z => ‖z-p‖
  | .radial p true, z => -‖z-p‖
  | .linear u, z => dot u z

noncomputable def Feature.direction : Feature → Direction
  | .radial p false => ⟨1,-p⟩
  | .radial p true => ⟨-1,p⟩
  | .linear u => ⟨0,u⟩

def Feature.unitAxis : Feature → Prop
  | .radial .. => True
  | .linear u => ‖u‖ = 1

noncomputable def ray (o v : ℂ) (t : ℝ) : ℂ := o + t • v

theorem ray_deriv (o v : ℂ) (t : ℝ) : HasDerivAt (ray o v) v t := by
  unfold ray
  simpa only [one_smul, id_eq] using (((hasDerivAt_id t).smul_const v).const_add o)

theorem radial_deriv (o v p : ℂ) (t : ℝ) (hp : ray o v t - p ≠ 0) :
    HasDerivAt (fun t => ‖ray o v t - p‖)
      (dot (ray o v t - p) v / ‖ray o v t - p‖) t := by
  have H := (((ray_deriv o v t).sub_const p).norm_sq).sqrt
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hp))
  simp only [Real.sqrt_sq (norm_nonneg _), Complex.inner, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add] at H
  convert H using 1
  unfold dot
  ring

theorem feature_deriv (f : Feature) (o v : ℂ) (t : ℝ) (hv : ‖v‖ = 1)
    (hu : f.unitAxis) (hn : f.direction.atPoint (ray o v t) ≠ 0) :
    HasDerivAt (fun t => f.value (ray o v t))
      (Real.cos ((f.direction.atPoint (ray o v t)).arg - v.arg)) t := by
  have angle (u : ℂ) (hne : u ≠ 0) :
      Real.cos (u.arg-v.arg) = dot u v / ‖u‖ := by
    rw [dot_angle,hv,mul_one]
    field_simp
  cases f with
  | radial p rev =>
    cases rev with
    | false =>
      simp only [Feature.direction,Direction.atPoint, Complex.ofReal_one, one_mul, ← sub_eq_add_neg] at hn ⊢
      rw [angle _ hn]
      exact radial_deriv o v p t (by simpa [sub_eq_add_neg] using hn)
    | true =>
      simp [Feature.direction,Direction.atPoint] at hn ⊢
      rw [angle _ hn]
      have he : -ray o v t + p = -(ray o v t-p) := by abel
      rw [he, norm_neg]
      have hh := (radial_deriv o v p t (by intro h; apply hn; rw [he,h,neg_zero])).neg
      change HasDerivAt (fun t => -‖ray o v t - p‖) _ t
      have nd (w : ℂ) : dot (-w) v = -dot w v := by simp [dot]; ring
      rw [nd, neg_div]
      exact hh
  | linear u =>
    change ‖u‖ = 1 at hu
    simp [Feature.direction,Direction.atPoint] at hn ⊢
    rw [angle u hn, hu, div_one]
    have eq (s : ℝ) : dot u (ray o v s) = dot u o + s * dot u v := by
      simp [dot, ray, Complex.real_smul, Complex.mul_re, Complex.mul_im]
      ring
    simp_rw [Feature.value, eq]
    simpa using (((hasDerivAt_id t).mul_const (dot u v)).const_add (dot u o))

end Benjamini

namespace Benjamini

open Set Complex Finset

theorem Feature.continuous (f : Feature) : Continuous f.value := by
  cases f with
  | radial p b => cases b <;> unfold Feature.value <;> fun_prop
  | linear u => unfold Feature.value dot; fun_prop

theorem ordered_angles {n : ℕ} (f : ℕ → Feature) (h₀ : f 0 = .linear 1)
    (hₙ : f n = .linear (-1)) (z : ℂ) (hc : z ∈ chamber n (fun i => (f i).direction)) :
    (∀ k ≤ n, ((f k).direction.atPoint z).arg ∈ Icc 0 Real.pi) ∧
    (∀ k l, k ≤ l → l ≤ n →
      ((f k).direction.atPoint z).arg ≤ ((f l).direction.atPoint z).arg) := by
  have E : (f 0).direction.atPoint z = 1 := by simp [h₀,Feature.direction,Direction.atPoint]
  have N : (f n).direction.atPoint z = -1 := by simp [hₙ,Feature.direction,Direction.atPoint]
  constructor
  · intro k hk
    refine ⟨?_,Complex.arg_le_pi _⟩
    rcases eq_or_lt_of_le hk with rfl | hk
    · simp [N, Real.pi_pos.le]
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · simp [E]
    have := chamber_angles hc E hk' hk
    simpa [E] using this.le
  · intro k l hk hl
    rcases eq_or_lt_of_le hl with rfl | hl
    · rw [N,Complex.arg_neg_one]; exact arg_le_pi _
    rcases eq_or_lt_of_le hk with rfl | hk
    · exact le_rfl
    exact (chamber_angles hc E hk hl).le

end Benjamini

namespace Benjamini

open Set Complex Filter
open scoped Topology

abbrev SourceAxis := Fin 3 ⊕ Bool

noncomputable def axis : Bool → ℂ
  | false => 1
  | true => Complex.I

noncomputable def signedFeature (p : Fin 3 → ℂ) : SourceAxis → Bool → Feature
  | .inl i, b => .radial (p i) b
  | .inr i, b => .linear (if b then -axis i else axis i)

theorem signed_unitAxis (p : Fin 3 → ℂ) (i : SourceAxis) (b : Bool) :
    (signedFeature p i b).unitAxis := by
  cases i with
  | inl i => trivial
  | inr i => cases b <;> cases i <;> simp [signedFeature,axis,Feature.unitAxis]

noncomputable def numerator (p : Fin 3 → ℂ) (i : SourceAxis) (z : ℂ) :=
  (signedFeature p i false).direction.atPoint z

theorem signed_numerator (p : Fin 3 → ℂ) (i : SourceAxis) (b : Bool) (z : ℂ) :
    (signedFeature p i b).direction.atPoint z = if b then -numerator p i z else numerator p i z := by
  cases i <;> cases b <;> simp [numerator,signedFeature,Feature.direction,Direction.atPoint,add_comm]

theorem det_swap (u v : ℂ) : det v u = -det u v := by unfold det; ring

theorem det_witness (p : Fin 3 → ℂ) (hp : Function.Injective p) (i j : SourceAxis) (hij : i ≠ j) :
    ∃ z, det (numerator p i z) (numerator p j z) ≠ 0 := by
  have mixed (i : Fin 3) (b : Bool) :
      ∃ z, det (numerator p (.inl i) z) (numerator p (.inr b) z) ≠ 0 := by
    refine ⟨p i + Complex.I * axis b, ?_⟩
    cases b <;> simp [det,numerator,signedFeature,Feature.direction,Direction.atPoint,axis]
  cases i with
  | inl i =>
    cases j with
    | inr b => exact mixed i b
    | inl j =>
      have hne : p j-p i ≠ 0 := sub_ne_zero.mpr (hp.ne (fun h => hij (by rw [h])))
      have hs := Complex.normSq_pos.mpr hne
      refine ⟨p i + Complex.I*(p j-p i), ?_⟩
      simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im] at hs
      simp [det,numerator,signedFeature,Feature.direction,Direction.atPoint,
        Complex.mul_re,Complex.mul_im]
      nlinarith
  | inr b =>
    cases j with
    | inl i =>
      obtain ⟨z,hz⟩ := mixed i b
      exact ⟨z,by rw [det_swap]; exact neg_ne_zero.mpr hz⟩
    | inr c =>
      refine ⟨0, ?_⟩
      cases b <;> cases c <;> simp_all [det,numerator,signedFeature,Feature.direction,Direction.atPoint,axis]

theorem dense_off_seam (f g : Direction) (hfg : ∃ w, det (f.atPoint w) (g.atPoint w) ≠ 0) :
    Dense {z | det (f.atPoint z) (g.atPoint z) ≠ 0} := by
  obtain ⟨w, hw⟩ := hfg
  apply dense_iff_inter_open.mpr
  intro U hU ⟨x,hx⟩
  by_cases hn : det (f.atPoint x) (g.atPoint x) = 0
  · have E : ∀ᶠ t : ℝ in 𝓝 0, (1-t) • x+t • w ∈ U := by
      have cont : Continuous (fun t : ℝ => (1-t) • x+t • w) := by fun_prop
      exact cont.continuousAt.eventually_mem (hU.mem_nhds (by simpa using hx))
    obtain ⟨t,ht,htU⟩ := E.exists_gt
    refine ⟨_,htU,?_⟩
    change det (f.atPoint _) (g.atPoint _) ≠ 0
    rw [det_affine f g x w (1-t) t (by ring),hn, mul_zero,zero_add]
    exact mul_ne_zero ht.ne' hw
  · exact ⟨x,hx,hn⟩

def regular (p : Fin 3 → ℂ) : Set ℂ :=
  {z | ∀ i j : SourceAxis, i ≠ j → det (numerator p i z) (numerator p j z) ≠ 0}

theorem dense_regular (p : Fin 3 → ℂ) (hp : Function.Injective p) : Dense (regular p) := by
  let T := {ij : SourceAxis × SourceAxis // ij.1 ≠ ij.2}
  let U (ij : T) : Set ℂ := {z | det (numerator p ij.1.1 z) (numerator p ij.1.2 z) ≠ 0}
  have O (ij : T) : IsOpen (U ij) := by
    apply isOpen_ne_fun
    · unfold det numerator Direction.atPoint
      fun_prop
    · fun_prop
  have hd (ij : T) : Dense (U ij) :=
    dense_off_seam _ _ (det_witness p hp _ _ ij.2)
  exact (dense_iInter_of_isOpen O hd).mono (by
    intro z hz i j hij
    exact mem_iInter.mp hz (⟨(i,j),hij⟩ : T))

theorem signed_det_ne {p : Fin 3 → ℂ} {i j : SourceAxis} {z : ℂ} (hz : z ∈ regular p)
    (hij : i ≠ j) (b c : Bool) :
    det ((signedFeature p i b).direction.atPoint z) ((signedFeature p j c).direction.atPoint z) ≠ 0 := by
  have h := hz i j hij
  rw [signed_numerator,signed_numerator]
  cases b <;> cases c <;> simp_all [det] <;> intro H <;> apply h <;> linarith

theorem dense_off_level (f g : Feature) (hf : f.unitAxis) (hg : g.unitAxis)
    (hd : Dense {z | det (f.direction.atPoint z) (g.direction.atPoint z) ≠ 0}) (c : ℝ) :
    Dense {z | g.value z - f.value z ≠ c} := by
  apply dense_iff_inter_open.mpr
  intro U hU hne
  obtain ⟨z,hz,hU₁⟩ := hd.exists_mem_open hU hne
  change det (f.direction.atPoint z) (g.direction.atPoint z) ≠ 0 at hz
  by_contra h
  have eqU (w : ℂ) (hw : w ∈ U) : g.value w - f.value w = c := by
    by_contra he
    exact h ⟨w,hw,he⟩
  let u := f.direction.atPoint z
  let w := g.direction.atPoint z
  have hu : u ≠ 0 := by intro he; exact hz (by change det u w = 0; simp [he,det])
  have hw : w ≠ 0 := by intro he; exact hz (by change det u w = 0; simp [he,det])
  let v : ℂ := (‖u‖⁻¹ : ℝ) • u
  have hv : ‖v‖ = 1 := by simp [v, norm_ne_zero_iff.mpr hu]
  have ha : v.arg = u.arg := Complex.arg_real_mul u (inv_pos.mpr (norm_pos_iff.mpr hu))
  have hr : ray z v 0 = z := by simp [ray]
  have df := feature_deriv f z v 0 hv hf (hr.symm ▸ hu)
  have dg := feature_deriv g z v 0 hv hg (hr.symm ▸ hw)
  have H := dg.sub df
  have ec : (fun t => g.value (ray z v t) - f.value (ray z v t)) =ᶠ[𝓝 (0:ℝ)] fun _ => c := by
    have hc : Continuous (ray z v) := by unfold ray; fun_prop
    exact (hc.continuousAt.eventually_mem (hU.mem_nhds (hr.symm ▸ hU₁))).mono (fun t ht => eqU _ ht)
  have he := H.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq ec)
  rw [hr, ha] at he
  change Real.cos (w.arg-u.arg) - Real.cos (u.arg-u.arg) = 0 at he
  simp only [sub_self,Real.cos_zero] at he
  have sn := Real.sin_sq_add_cos_sq (w.arg-u.arg)
  have hs : Real.sin (w.arg-u.arg) = 0 := by nlinarith
  exact hz (by change det u w = 0; rw [det_angle, hs, mul_zero])

theorem dense_ordinary (p : Fin 3 → ℂ) (hp : Function.Injective p) :
    Dense {z ∈ regular p | ∀ i j : SourceAxis, i ≠ j → ∀ b c : Bool, ∀ k : ℤ,
      (signedFeature p j c).value z - (signedFeature p i b).value z ≠ 2*(k : ℝ)} := by
  let T := {ij : SourceAxis × SourceAxis // ij.1 ≠ ij.2}
  let U (t : T × Bool × Bool × ℤ) : Set ℂ := {z |
    (signedFeature p t.1.1.2 t.2.2.1).value z - (signedFeature p t.1.1.1 t.2.1).value z ≠ 2*(t.2.2.2 : ℝ)}
  have O (t) : IsOpen (U t) := isOpen_ne_fun (Feature.continuous _ |>.sub (Feature.continuous _)) continuous_const
  have H (t) : Dense (U t) := dense_off_level _ _ (signed_unitAxis ..) (signed_unitAxis ..)
    ((dense_regular p hp).mono (fun _ hz => signed_det_ne hz t.1.2 _ _)) _
  have Ro : IsOpen (regular p) := by
    let V (t : T) : Set ℂ := {z | det (numerator p t.1.1 z) (numerator p t.1.2 z) ≠ 0}
    have E : regular p = ⋂ t, V t := by
      ext z
      simp only [regular,mem_ofPred_eq,mem_iInter]
      exact ⟨fun h t => h _ _ t.2, fun h i j hij => h ⟨(i,j),hij⟩⟩
    rw [E]
    apply isOpen_iInter_of_finite
    intro t
    apply isOpen_ne_fun
    · unfold det numerator Direction.atPoint
      fun_prop
    · fun_prop
  apply ((dense_regular p hp).inter_of_isOpen_left (dense_iInter_of_isOpen O H) Ro).mono
  intro z hz
  exact ⟨hz.1,fun i j hij b c k => mem_iInter.mp hz.2 ((⟨(i,j),hij⟩ : T),b,c,k)⟩

end Benjamini

namespace Benjamini

open Set Complex

abbrev east : SourceAxis := Sum.inr false

structure Layout where
  order : Fin 5 ≃ SourceAxis
  neg : SourceAxis → Bool
  start : order 0 = east
  positive : neg east = false

noncomputable def Layout.feature (L : Layout) (p : Fin 3 → ℂ) (k : ℕ) : Feature :=
  if h : k < 5 then signedFeature p (L.order ⟨k,h⟩) (L.neg (L.order ⟨k,h⟩))
  else .linear (-1)

theorem Layout.start_feature (L : Layout) (p : Fin 3 → ℂ) : L.feature p 0 = .linear 1 := by
  simp [Layout.feature,L.start,L.positive,signedFeature,east,axis]

theorem Layout.end_feature (L : Layout) (p : Fin 3 → ℂ) : L.feature p 5 = .linear (-1) := by
  simp [Layout.feature]

theorem layout_at {p : Fin 3 → ℂ} {z : ℂ} (hz : z ∈ regular p) :
    ∃ L : Layout, z ∈ chamber 5 (fun k => (L.feature p k).direction) := by
  classical
  let neg (i : SourceAxis) := decide ((numerator p i z).im < 0)
  let u (i : SourceAxis) := (signedFeature p i (neg i)).direction.atPoint z
  let a (i : SourceAxis) := (u i).arg
  have E : numerator p east z = 1 := by simp [numerator,signedFeature,axis,Feature.direction,Direction.atPoint]
  have En : neg east = false := by simp [neg,E]
  have Eu : u east = 1 := by simpa only [u,En,numerator] using E
  have Ea : a east = 0 := by simp [a,Eu]
  have hpos (i) (hi : i ≠ east) : 0 < (u i).im := by
    have H := hz east i hi.symm
    rw [E] at H
    simp [det] at H
    by_cases hn : (numerator p i z).im < 0
    · simp [u,neg,hn,signed_numerator]
    · simp [u,neg,hn,signed_numerator,lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm H)]
  have he (i) : a i ∈ Ico 0 Real.pi := by
    by_cases hi : i = east
    · simp [hi,Ea,Real.pi_pos]
    have h := hpos i hi
    refine ⟨arg_nonneg_iff.mpr h.le, lt_of_le_of_ne (arg_le_pi _) ?_⟩
    intro he
    have hh := Complex.norm_mul_sin_arg (u i)
    change (u i).arg = Real.pi at he
    simp only [he, Real.sin_pi, mul_zero] at hh
    linarith
  have inj : Function.Injective a := by
    intro i j hij
    by_contra hn
    have H := signed_det_ne hz hn (neg i) (neg j)
    change det (u i) (u j) ≠ 0 at H
    change (u i).arg = (u j).arg at hij
    simp [det_angle,hij] at H
  let e : Fin 5 ≃ SourceAxis := (Fintype.equivFinOfCardEq (by decide : Fintype.card SourceAxis = 5)).symm
  let σ := Tuple.sort (a ∘ e)
  let b := σ.trans e
  have mono : Monotone (a ∘ b) := Tuple.monotone_sort (a ∘ e)
  have strict := mono.strictMono_of_injective (inj.comp b.injective)
  have first : b 0 = east := by
    apply inj
    have H := mono (show (0 : Fin 5) ≤ b.symm east from Fin.zero_le _)
    change a (b 0) ≤ a (b (b.symm east)) at H
    rw [b.apply_symm_apply] at H
    exact H.antisymm (Ea ▸ (he _).1)
  let L : Layout := ⟨b,neg,first,En⟩
  refine ⟨L,?_⟩
  intro k l hkl hl
  have hk : k < 5 := by omega
  change 0 < det ((L.feature p k).direction.atPoint z) ((L.feature p l).direction.atPoint z)
  simp only [Layout.feature,dif_pos hk,dif_pos hl]
  change 0 < det (u (b ⟨k,hk⟩)) (u (b ⟨l,hl⟩))
  let i := b ⟨k,hk⟩
  let j := b ⟨l,hl⟩
  have hlt : a i < a j := strict (show (⟨k,hk⟩ : Fin 5) < ⟨l,hl⟩ from hkl)
  have ne (s) : u s ≠ 0 := by
    by_cases hh : s = east
    · simp [hh,Eu]
    intro hx
    have H := hpos s hh
    simp [hx] at H
  rw [det_angle]
  exact mul_pos (mul_pos (norm_pos_iff.mpr (ne _)) (norm_pos_iff.mpr (ne _)))
    (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hlt) (by change a j - a i < Real.pi; linarith [(he j).2,(he i).1]))

noncomputable def Layout.gap (L : Layout) (p : Fin 3 → ℂ) (z : ℂ) : ℕ → ℝ :=
  halfGap (fun k => (L.feature p k).value z)

def Layout.bin (L : Layout) (p : Fin 3 → ℂ) (K : ℕ → ℤ) : Set ℂ :=
  {z ∈ chamber 5 (fun k => (L.feature p k).direction) |
    ∀ j < 5, L.gap p z j ∈ Ioo (K j : ℝ) (K j+1)}

theorem bin_cover {p : Fin 3 → ℂ} {z : ℂ} (hz : z ∈ regular p)
    (ho : ∀ i j : SourceAxis, i ≠ j → ∀ b c : Bool, ∀ k : ℤ,
        (signedFeature p j c).value z - (signedFeature p i b).value z ≠ 2*(k : ℝ)) :
    ∃ (L : Layout) (K : ℕ → ℤ), z ∈ L.bin p K := by
  obtain ⟨L,hL⟩ := layout_at hz
  refine ⟨L,fun j => ⌊L.gap p z j⌋,hL,?_⟩
  intro j hj
  refine ⟨lt_of_le_of_ne (Int.floor_le _) ?_,Int.lt_floor_add_one _⟩
  intro he
  let i := L.order ⟨j,hj⟩
  let k := ⌊L.gap p z j⌋
  have eq : (L.feature p (j+1)).value z - (L.feature p j).value z = 2*(k : ℝ) := by
    change (k : ℝ) = ((L.feature p (j+1)).value z - (L.feature p j).value z)/2 at he
    linarith
  by_cases hn : j+1 < 5
  · have ne : i ≠ L.order ⟨j+1,hn⟩ := fun H => (show j ≠ j+1 by omega) (congrArg Fin.val (L.order.injective H))
    apply ho _ _ ne (L.neg i) (L.neg _) k
    simpa [Layout.feature,hj,hn,i] using eq
  · have he₅ : j+1 = 5 := by omega
    have ne : i ≠ east := by
      intro H
      rw [← L.start] at H
      have := congrArg Fin.val (L.order.injective H)
      simp at this
      omega
    apply ho i east ne (L.neg i) true k
    simpa [he₅,Layout.end_feature,Layout.feature,hj,east,signedFeature,axis,i] using eq

def Face (p : Fin 3 → ℂ) := {A : Set ℂ // ∃ (L : Layout) (K : ℕ → ℤ) (z : ℂ),
    z ∈ L.bin p K ∧ A = connectedComponentIn (L.bin p K) z}

theorem face_nonempty {p : Fin 3 → ℂ} (F : Face p) : F.val.Nonempty := by
  obtain ⟨L,K,z,hz,E⟩ := F.property
  exact ⟨z, E.symm ▸ mem_connectedComponentIn hz⟩

noncomputable def facePoint {p : Fin 3 → ℂ} (F : Face p) := (face_nonempty F).choose

theorem face_diameter {p : Fin 3 → ℂ} (F : Face p) {z w : ℂ} (hz : z ∈ F.val) (hw : w ∈ F.val) :
    dist z w ≤ 8 := by
  obtain ⟨L,K,x,hx,E⟩ := F.property
  rw [E] at hz hw
  have Z := connectedComponentIn_subset _ _ hz
  have W := connectedComponentIn_subset _ _ hw
  have err (s : ℂ) (hs : s ∈ L.bin p K) (j : Fin 5) :
      |potential 5 j.val K - (L.feature p j.val).value s| ≤ (5:ℝ)/2 := by
    apply potential_error (fun k => (L.feature p k).value s) K (by omega)
    · simp [L.start_feature,L.end_feature,Feature.value,dot]
    · intro k hk
      exact ⟨(hs.2 k hk).1.le,(hs.2 k hk).2.le⟩
  have delta (b : Bool) : |dot (axis b) z - dot (axis b) w| ≤ 5 := by
    let j := L.order.symm (Sum.inr b)
    have H := seam_step (a := (L.feature p j.val).value z) (b := (L.feature p j.val).value w)
      (by rw [abs_sub_comm]; exact err z Z j) (by rw [abs_sub_comm]; exact err w W j)
    have J : L.order j = Sum.inr b := L.order.apply_symm_apply _
    simp only [Layout.feature,dif_pos j.isLt,Fin.eta,J,signedFeature,Feature.value] at H
    split at H
    · have nd (x : ℂ) : dot (-axis b) x = -dot (axis b) x := by simp [dot]; ring
      simpa only [nd,neg_sub_neg,abs_sub_comm (dot (axis b) w)] using H
    · exact H
  have hr := delta false
  have hi := delta true
  simp [axis,dot] at hr hi
  rw [Complex.dist_eq]
  have sq := Complex.sq_norm (z-w)
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im] at sq
  have bound (t : ℝ) (ht : |t| ≤ 5) : t*t ≤ 25 := by
    have h := abs_le.mp ht
    nlinarith [mul_nonneg (by linarith [h.1] : 0 ≤ t+5) (by linarith [h.2] : 0 ≤ 5-t)]
  nlinarith [bound _ hr,bound _ hi]

theorem face_net (p : Fin 3 → ℂ) (hp : Function.Injective p) (y : ℂ) :
    ∃ F : Face p, dist y (facePoint F) ≤ 9 := by
  obtain ⟨z,hz,hd⟩ := (dense_ordinary p hp).exists_mem_open (Metric.isOpen_ball (x := y) (ε := 1))
    ⟨y,Metric.mem_ball_self (by norm_num)⟩
  obtain ⟨L,K,hL⟩ := bin_cover hz.1 hz.2
  let F : Face p := ⟨connectedComponentIn (L.bin p K) z,L,K,z,hL,rfl⟩
  refine ⟨F,?_⟩
  have h₁ : z ∈ F.val := mem_connectedComponentIn hL
  have h₂ := face_diameter F h₁ (face_nonempty F).choose_spec
  change dist z (facePoint F) ≤ 8 at h₂
  have h₃ := dist_triangle y z (facePoint F)
  rw [Metric.mem_ball,dist_comm] at hd
  linarith

end Benjamini

namespace Benjamini

open Set Complex

theorem chamber_open (n : ℕ) (f : ℕ → Direction) : IsOpen (chamber n f) := by
  let V (t : Fin n × Fin n) : Set ℂ := if t.1 < t.2 then
    {z | 0 < det ((f t.1).atPoint z) ((f t.2).atPoint z)} else univ
  have E : chamber n f = ⋂ t, V t := by
    ext z
    constructor
    · intro hz
      apply mem_iInter.mpr
      intro t
      dsimp [V]
      split
      · exact hz _ _ (by assumption) t.2.isLt
      · trivial
    · intro hz k l hkl hl
      have := mem_iInter.mp hz ((⟨k,by omega⟩ : Fin n),(⟨l,hl⟩ : Fin n))
      simpa [V,(show (⟨k,by omega⟩ : Fin n) < ⟨l,hl⟩ from hkl)] using this
  rw [E]
  apply isOpen_iInter_of_finite
  intro t
  dsimp [V]
  split
  · apply isOpen_lt continuous_const
    unfold det Direction.atPoint
    fun_prop
  · exact isOpen_univ

theorem bin_open (L : Layout) (p : Fin 3 → ℂ) (K : ℕ → ℤ) : IsOpen (L.bin p K) := by
  let B (j : Fin 5) : Set ℂ := {z | L.gap p z j ∈ Ioo (K j : ℝ) (K j+1)}
  have E : L.bin p K = chamber 5 (fun k => (L.feature p k).direction) ∩ ⋂ j, B j := by
    ext z
    constructor
    · rintro ⟨hc, h⟩
      exact ⟨hc,mem_iInter.mpr (fun j => h j j.isLt)⟩
    · rintro ⟨hc,h⟩
      exact ⟨hc,fun j hj => mem_iInter.mp h (⟨j,hj⟩ : Fin 5)⟩
  rw [E]
  refine (chamber_open 5 (fun k => (L.feature p k).direction)).inter (isOpen_iInter_of_finite (fun j => ?_))
  exact isOpen_Ioo.preimage ((Feature.continuous _ |>.sub (Feature.continuous _)).div_const 2)

theorem face_open {p : Fin 3 → ℂ} (F : Face p) : IsOpen F.val := by
  obtain ⟨L,K,z,_,E⟩ := F.property
  rw [E]
  exact (bin_open L p K).connectedComponentIn

theorem face_connected {p : Fin 3 → ℂ} (F : Face p) : IsConnected F.val := by
  obtain ⟨L,K,z,hz,E⟩ := F.property
  rw [E]
  exact isConnected_connectedComponentIn_iff.mpr hz

theorem ray_preimage_convex (o v : ℂ) {S : Set ℂ} (h : Convex ℝ S) :
    Convex ℝ (ray o v ⁻¹' S) := by
  intro a ha b hb s t hs ht hst
  have H := h ha hb hs ht hst
  change s • ray o v a + t • ray o v b ∈ S at H
  change ray o v (s*a+t*b) ∈ S
  have E : ray o v (s*a+t*b) = s • ray o v a + t • ray o v b := by
    unfold ray
    simp only [smul_add,smul_smul,add_smul]
    have he : s • o+t • o = o := by rw [← add_smul,hst,one_smul]
    calc
      _ = (s • o + t • o) + ((s*a) • v + (t*b) • v) := by rw [he]
      _ = _ := by abel
  exact E.symm ▸ H

theorem bin_horizontal (L : Layout) (p : Fin 3 → ℂ) (K : ℕ → ℤ) (o : ℂ) :
    OrdConnected (ray o 1 ⁻¹' L.bin p K) := by
  constructor
  intro a ha b hb t ht
  have ha' : ray o 1 a ∈ L.bin p K := ha
  have hb' : ray o 1 b ∈ L.bin p K := hb
  let f := L.feature p
  let C := chamber 5 (fun k => (f k).direction)
  have hc : Icc a b ⊆ ray o 1 ⁻¹' C := (ray_preimage_convex o 1 (convex_chamber ..)).ordConnected.out ha'.1 hb'.1
  refine ⟨hc ht,?_⟩
  intro j hj
  let angle (k : ℕ) (t : ℝ) := ((f k).direction.atPoint (ray o 1 t)).arg
  have start (t : ℝ) : angle 0 t = 0 := by
    simp [angle,f,Layout.start_feature,Feature.direction,Direction.atPoint]
  have ord (t : ℝ) (ht : t ∈ Icc a b) := ordered_angles f (L.start_feature p) (L.end_feature p)
    (ray o 1 t) (hc ht)
  have hm := ray_wall_monotone (show 0 ≤ 5 by omega) hj (convex_Icc a b)
    (fun k t => (f k).value (ray o 1 t)) angle
    (fun k _ => ((f k).continuous.comp (by unfold ray; fun_prop)).continuousOn)
    (by
      intro t ht k hk
      have hs := hc (interior_subset ht)
      have hn : (f k).direction.atPoint (ray o 1 t) ≠ 0 := by
        rcases eq_or_lt_of_le hk with rfl | hk
        · simp [f,L.end_feature,Feature.direction,Direction.atPoint]
        rcases Nat.eq_zero_or_pos k with rfl | hk'
        · simp [f,L.start_feature,Feature.direction,Direction.atPoint]
        intro he
        have hdet := hs 0 k hk' hk
        simp [det,he] at hdet
      have hu : (f k).unitAxis := by
        dsimp [f,Layout.feature]
        split
        · apply signed_unitAxis
        · simp [Feature.unitAxis]
      simpa only [start,Complex.arg_one,angle] using
        feature_deriv (f k) o 1 t (by simp) hu hn)
    (fun t ht => (ord t (interior_subset ht)).1)
    (fun t ht => (ord t (interior_subset ht)).2)
  have h₁ := hm (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  have h₂ := hm ht (right_mem_Icc.mpr (ht.1.trans ht.2)) ht.2
  simp only [orientation,Nat.not_lt_zero,ite_false,neg_one_mul,neg_le_neg_iff] at h₁ h₂
  exact ⟨lt_of_lt_of_le (hb'.2 j hj).1 h₂, lt_of_le_of_lt h₁ (ha'.2 j hj).2⟩

set_option maxHeartbeats 800000 in
theorem face_horizontal {p : Fin 3 → ℂ} (F : Face p) (o : ℂ) : OrdConnected (ray o 1 ⁻¹' F.val) := by
  obtain ⟨L,K,z,_,E⟩ := F.property
  constructor
  intro a ha b hb t ht
  rw [E] at ha hb ⊢
  have ha' : ray o 1 a ∈ connectedComponentIn (L.bin p K) z := ha
  have hb' : ray o 1 b ∈ connectedComponentIn (L.bin p K) z := hb
  have A : ray o 1 a ∈ L.bin p K := connectedComponentIn_subset (L.bin p K) z ha'
  have B : ray o 1 b ∈ L.bin p K := connectedComponentIn_subset (L.bin p K) z hb'
  have H : Icc a b ⊆ ray o 1 ⁻¹' L.bin p K := (bin_horizontal L p K o).out (x := a) A (y := b) B
  have C : Continuous (ray o 1) := by unfold ray; fun_prop
  let S := ray o 1 '' Icc a b
  have hp : IsPreconnected S := (isPreconnected_Icc (a := a) (b := b)).image (ray o 1) C.continuousOn
  have hs : S ⊆ L.bin p K := image_subset_iff.mpr H
  have hstart : ray o 1 a ∈ S := mem_image_of_mem (ray o 1) (show a ∈ Icc a b from ⟨le_rfl,ht.1.trans ht.2⟩)
  have hsub : S ⊆ connectedComponentIn (L.bin p K) (ray o 1 a) := hp.subset_connectedComponentIn hstart hs
  change ray o 1 t ∈ connectedComponentIn (L.bin p K) z
  rw [connectedComponentIn_eq ha']
  exact hsub (mem_image_of_mem _ ht)

end Benjamini

/- A finite set of common zeros has at most d squared points if both coordinate powers of degree d reduce to lower total degree. Monomials reduce by induction, while products of separating linear factors interpolate every function on the set. -/

namespace Benjamini

open Set Finset Submodule

def powerPair {ι : Type*} (x y : ι → ℝ) (i j : ℕ) := x^i*y^j

def lowerPowers {ι : Type*} (x y : ι → ℝ) (d : ℕ) : Submodule ℝ (ι → ℝ) :=
  span ℝ ((fun t : ℕ × ℕ => powerPair x y t.1 t.2) '' {t | t.1+t.2 < d})

theorem mul_shift {ι : Type*} (x y : ι → ℝ) (d a b : ℕ) (W : Submodule ℝ (ι → ℝ))
    (h : ∀ i j, i+j < d → powerPair x y (a+i) (b+j) ∈ W) {v : ι → ℝ} (hv : v ∈ lowerPowers x y d) :
    powerPair x y a b * v ∈ W := by
  induction hv using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := hz
    simpa [powerPair,pow_add,mul_mul_mul_comm] using h i j hij
  | zero => simp
  | add v w _ _ H K => simpa [mul_add] using W.add_mem H K
  | smul r v _ H => simpa [mul_smul_comm] using W.smul_mem r H

theorem finite_critical_bound {ι : Type*} [Fintype ι] (x y : ι → ℝ)
    (inj : Function.Injective (fun i => (x i,y i))) (d : ℕ)
    (hx : x^d ∈ lowerPowers x y d) (hy : y^d ∈ lowerPowers x y d) :
    Fintype.card ι ≤ d*d := by
  classical
  let m (t : Fin d × Fin d) := powerPair x y t.1 t.2
  let W := span ℝ (Set.range m)
  have reduced (i j : ℕ) : powerPair x y i j ∈ W := by
    induction hn : i+j using Nat.strong_induction_on generalizing i j with
    | h n ih =>
      by_cases hi : i < d
      · by_cases hj : j < d
        · exact subset_span ⟨(⟨i,hi⟩,⟨j,hj⟩),rfl⟩
        have H := mul_shift x y d i (j-d) W (fun k l hkl => ih _ (by omega) _ _ rfl) hy
        have E : powerPair x y i (j-d) * y^d = powerPair x y i j := by
          unfold powerPair
          rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega : d ≤ j)]
        exact E ▸ H
      · have H := mul_shift x y d (i-d) j W (fun k l hkl => ih _ (by omega) _ _ rfl) hx
        have E : powerPair x y (i-d) j * x^d = powerPair x y i j := by
          unfold powerPair
          rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel (by omega : d ≤ i)]
        exact E ▸ H
  have oneW : (1 : ι → ℝ) ∈ W := by simpa [powerPair] using reduced 0 0
  have xW : x ∈ W := by simpa [powerPair] using reduced 1 0
  have yW : y ∈ W := by simpa [powerPair] using reduced 0 1
  have mulW {f g : ι → ℝ} (hf : f ∈ W) (hg : g ∈ W) : f*g ∈ W := by
    apply Submodule.span_induction₂ (p := fun p q _ _ => p*q ∈ W) _ _ _ _ _ _ _ hf hg
    · rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
      simpa [m,powerPair,pow_add,mul_mul_mul_comm] using reduced (i.1.val+j.1.val) (i.2.val+j.2.val)
    · simp
    · simp
    · intro a b c _ _ _ h k
      simpa [add_mul] using W.add_mem h k
    · intro a b c _ _ _ h k
      simpa [mul_add] using W.add_mem h k
    · intro r a b _ _ h
      simpa [smul_mul_assoc] using W.smul_mem r h
    · intro r a b _ _ h
      simpa [mul_smul_comm] using W.smul_mem r h
  have sep (i j : ι) (hij : i ≠ j) : ∃ f ∈ W, f i = 1 ∧ f j = 0 := by
    have H (v : ι → ℝ) (hv : v ∈ W) (hn : v i ≠ v j) : ∃ f ∈ W, f i = 1 ∧ f j = 0 := by
      let f := (v i-v j)⁻¹ • (v - v j • (1 : ι → ℝ))
      exact ⟨f,W.smul_mem _ (W.sub_mem hv (W.smul_mem _ oneW)),by simp [f,sub_ne_zero.mpr hn],by simp [f]⟩
    by_cases h : x i = x j
    · exact H y yW (fun e => hij (inj (Prod.ext h e)))
    · exact H x xW h
  have indic (i : ι) : (fun j => if i=j then (1:ℝ) else 0) ∈ W := by
    choose f hm hf hg using sep i
    let g (j : ι) : ι → ℝ := if h : i = j then 1 else f j h
    have hmem (j) : g j ∈ W := by unfold g; split <;> first | exact oneW | apply hm
    have hprod (S : Finset ι) : (∏ j ∈ S, g j) ∈ W := by
      induction S using Finset.induction_on with
      | empty => simpa using oneW
      | insert j s hj ih => rw [prod_insert hj]; exact mulW (hmem j) ih
    convert hprod univ using 1
    ext j
    rw [Finset.prod_apply]
    by_cases h : i=j
    · subst j
      simp only [ite_true]
      symm
      exact prod_eq_one (fun j _ => by unfold g; split <;> first | rfl | apply hf)
    · simp only [if_neg h]
      symm
      exact prod_eq_zero (mem_univ j) (by simp [g,h,hg])
  have topW : W = ⊤ := by
    apply eq_top_iff.mpr
    intro f _
    have H := W.sum_mem (t := univ) (fun i _ => W.smul_mem (f i) (indic i))
    convert H using 1
    ext i
    simp [Finset.sum_apply]
  have dim := finrank_range_le_card (R := ℝ) m
  change Module.finrank ℝ W ≤ _ at dim
  rw [topW,finrank_top,Module.finrank_fintype_fun_eq_card] at dim
  simpa using dim

end Benjamini

/- To count disjoint regions, perturb a polynomial that vanishes on their boundaries by subtracting a small positive multiple of two even coordinate powers. Each region contributes an interior maximum. Both derivatives vanish there, giving the power relations above. -/

namespace Benjamini

open Set Complex Filter Submodule
open scoped Topology

theorem basicPower_mem {ι : Type*} (x y : ι → ℝ) {a b d : ℕ} (h : a+b < d) :
    powerPair x y a b ∈ lowerPowers x y d := subset_span ⟨(a,b),h,rfl⟩

theorem powers_comp {ι κ : Type*} (x y : ι → ℝ) (s : κ → ι) (d : ℕ) {f : ι → ℝ}
    (h : f ∈ lowerPowers x y d) : f ∘ s ∈ lowerPowers (x ∘ s) (y ∘ s) d := by
  induction h using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := hz
    exact basicPower_mem _ _ hab
  | zero => exact (lowerPowers ..).zero_mem
  | add v w _ _ H K => exact (lowerPowers ..).add_mem H K
  | smul r v _ H => exact (lowerPowers ..).smul_mem r H

theorem power_gradient {d : ℕ} {f : ℂ → ℝ} (hf : f ∈ lowerPowers Complex.re Complex.im d) :
    Continuous f ∧ ∃ P ∈ lowerPowers Complex.re Complex.im d,
      ∃ Q ∈ lowerPowers Complex.re Complex.im d, ∀ z : ℂ,
        HasDerivAt (fun x => f (Complex.mk x z.im)) (P z) z.re ∧
        HasDerivAt (fun y => f (Complex.mk z.re y)) (Q z) z.im := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := hg
    change a+b < d at hab
    refine ⟨by change Continuous (fun z : ℂ => z.re^a*z.im^b); fun_prop,
      (a : ℝ) • powerPair Complex.re Complex.im (a-1) b,
      (lowerPowers ..).smul_mem _ (basicPower_mem _ _ (by omega)),
      (b : ℝ) • powerPair Complex.re Complex.im a (b-1),
      (lowerPowers ..).smul_mem _ (basicPower_mem _ _ (by omega)),?_⟩
    intro z
    constructor
    · simpa [powerPair,mul_assoc] using (((hasDerivAt_id z.re).pow a).mul_const (z.im^b))
    · simpa [powerPair,mul_left_comm,mul_assoc] using (((hasDerivAt_id z.im).pow b).const_mul (z.re^a))
  | zero =>
    exact ⟨continuous_const,0,(lowerPowers ..).zero_mem,0,(lowerPowers ..).zero_mem,
      fun z => ⟨hasDerivAt_const _ _,hasDerivAt_const _ _⟩⟩
  | add f g _ _ hf hg =>
    obtain ⟨cf,P,hP,Q,hQ,D⟩ := hf
    obtain ⟨cg,R,hR,S,hS,E⟩ := hg
    exact ⟨cf.add cg,P+R,(lowerPowers ..).add_mem hP hR,Q+S,(lowerPowers ..).add_mem hQ hS,
      fun z => ⟨((D z).1).add ((E z).1),((D z).2).add ((E z).2)⟩⟩
  | smul r f _ hf =>
    obtain ⟨cf,P,hP,Q,hQ,D⟩ := hf
    exact ⟨continuous_const.smul cf,r • P,(lowerPowers ..).smul_mem r hP,r • Q,(lowerPowers ..).smul_mem r hQ,
      fun z => ⟨((D z).1).const_mul r,((D z).2).const_mul r⟩⟩

theorem region_bound {ι : Type*} [Fintype ι] (A : ι → Set ℂ)
    (openA : ∀ i, IsOpen (A i)) (compactA : ∀ i, IsCompact (closure (A i)))
    (disj : ∀ i j z, z ∈ A i → z ∈ A j → i=j)
    (d : ℕ) (f : ℂ → ℝ) (hf : f ∈ lowerPowers Complex.re Complex.im (2*d+1))
    (hbound : ∀ i z, z ∈ closure (A i) → z ∉ A i → f z ≤ 0)
    (sample : ∀ i, ∃ z ∈ A i, 0 < f z) : Fintype.card ι ≤ (2*d+1)^2 := by
  classical
  obtain ⟨cf,P,hP,Q,hQ,D⟩ := power_gradient hf
  let m := 2*d+1
  let H (z : ℂ) := z.re^(m+1)+z.im^(m+1)
  have nonneg (z : ℂ) : 0 ≤ H z := by
    change 0 ≤ z.re^(2*d+1+1)+z.im^(2*d+1+1)
    rw [show 2*d+1+1=2*(d+1) by omega,pow_mul,pow_mul]
    positivity
  choose z hz pos using sample
  have E (i : ι) : ∀ᶠ δ : ℝ in 𝓝 0, 0 < f (z i) - δ*H (z i) := by
    apply (show Continuous (fun δ : ℝ => f (z i)-δ*H (z i)) by fun_prop).continuousAt.eventually_mem
      (isOpen_Ioi.mem_nhds _)
    simpa using pos i
  obtain ⟨δ,hδ,small⟩ := (Filter.eventually_all.mpr E).exists_gt
  let F (z : ℂ) := f z - δ*H z
  have cF : Continuous F := by dsimp [F,H]; fun_prop
  have maxes (i : ι) : ∃ w ∈ A i, IsLocalMax F w := by
    obtain ⟨w,hw,M⟩ := (compactA i).exists_isMaxOn ⟨z i,subset_closure (hz i)⟩ cF.continuousOn
    have hpos : 0 < F w := (small i).trans_le (M (subset_closure (hz i)))
    have inside : w ∈ A i := by
      by_contra hn
      have hb := hbound i w hw hn
      dsimp [F] at hpos
      linarith [mul_nonneg hδ.le (nonneg w)]
    exact ⟨w,inside,M.isLocalMax (mem_of_superset ((openA i).mem_nhds inside) subset_closure)⟩
  choose w hw hmax using maxes
  have critical (i : ι) :
      P (w i) = (δ*(m+1 : ℝ)) * (w i).re^m ∧ Q (w i) = (δ*(m+1 : ℝ)) * (w i).im^m := by
    let u := w i
    have mx : IsLocalMax (fun x => F (Complex.mk x u.im)) u.re :=
      (hmax i).comp_continuous (g := fun x => Complex.mk x u.im)
        (by simp only [Complex.mk_eq_add_mul_I]; fun_prop)
    have my : IsLocalMax (fun y => F (Complex.mk u.re y)) u.im :=
      (hmax i).comp_continuous (g := fun y => Complex.mk u.re y)
        (by simp only [Complex.mk_eq_add_mul_I]; fun_prop)
    have dx := ((D u).1).sub (((((hasDerivAt_id u.re).pow (m+1)).add_const (u.im^(m+1)))).const_mul δ)
    have dy := ((D u).2).sub (((((hasDerivAt_id u.im).pow (m+1)).const_add (u.re^(m+1)))).const_mul δ)
    have ex := mx.hasDerivAt_eq_zero dx
    have ey := my.hasDerivAt_eq_zero dy
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,mul_one,id_eq] at ex ey
    exact ⟨by simpa only [u,mul_assoc] using sub_eq_zero.mp ex, by simpa only [u,mul_assoc] using sub_eq_zero.mp ey⟩
  let a := Complex.re ∘ w
  let b := Complex.im ∘ w
  have nz : δ*(m+1 : ℝ) ≠ 0 := by positivity
  have pa : a^m = (δ*(m+1 : ℝ))⁻¹ • (P ∘ w) := by
    ext i
    change (w i).re^m = (δ*(m+1 : ℝ))⁻¹ * P (w i)
    rw [(critical i).1,inv_mul_cancel_left₀ nz]
  have pb : b^m = (δ*(m+1 : ℝ))⁻¹ • (Q ∘ w) := by
    ext i
    change (w i).im^m = (δ*(m+1 : ℝ))⁻¹ * Q (w i)
    rw [(critical i).2,inv_mul_cancel_left₀ nz]
  rw [pow_two]
  refine finite_critical_bound a b ?_ m ?_ ?_
  · intro i j he
    have eq : w i = w j := Complex.ext (congrArg Prod.fst he) (congrArg Prod.snd he)
    exact disj i j _ (hw i) (eq.symm ▸ hw j)
  · rw [pa]; exact (lowerPowers ..).smul_mem _ (powers_comp _ _ _ _ hP)
  · rw [pb]; exact (lowerPowers ..).smul_mem _ (powers_comp _ _ _ _ hQ)

end Benjamini

namespace Benjamini

open Set Finset Complex Submodule

def Degree (d : ℕ) (f : ℂ → ℝ) : Prop := f ∈ lowerPowers Complex.re Complex.im (d+1)

theorem Degree.mono {a b : ℕ} {f : ℂ → ℝ} (h : Degree a f) (hab : a ≤ b) : Degree b f := by
  apply Submodule.span_mono (Set.image_mono (show {t : ℕ × ℕ | t.1+t.2<a+1} ⊆ {t : ℕ × ℕ | t.1+t.2<b+1} from fun t (ht : t.1+t.2<a+1) => (show t.1+t.2<b+1 by omega))) h

theorem Degree.const (d : ℕ) (c : ℝ) : Degree d (fun _ => c) := by
  have H := (lowerPowers Complex.re Complex.im (d+1)).smul_mem c (basicPower_mem _ _
    (show 0+0 < d+1 by omega))
  change (fun _ : ℂ => c) ∈ lowerPowers re im (d+1)
  convert H using 1
  ext z
  simp [powerPair]

theorem Degree.add {d : ℕ} {f g : ℂ → ℝ} (h : Degree d f) (k : Degree d g) :
    Degree d (fun z => f z+g z) := (lowerPowers ..).add_mem h k

theorem Degree.sub {d : ℕ} {f g : ℂ → ℝ} (h : Degree d f) (k : Degree d g) :
    Degree d (fun z => f z-g z) := (lowerPowers ..).sub_mem h k

theorem Degree.scale {d : ℕ} {f : ℂ → ℝ} (h : Degree d f) (c : ℝ) :
    Degree d (fun z => c*f z) := (lowerPowers ..).smul_mem c h

theorem Degree.mul {a b : ℕ} {f g : ℂ → ℝ} (h : Degree a f) (k : Degree b g) :
    Degree (a+b) (fun z => f z*g z) := by
  let W := lowerPowers Complex.re Complex.im (a+b+1)
  change f*g ∈ W
  apply Submodule.span_induction₂ (p := fun p q _ _ => p*q ∈ W) _ _ _ _ _ _ _ h k
  · rintro _ _ ⟨⟨i,j⟩,hi,rfl⟩ ⟨⟨l,m⟩,hl,rfl⟩
    change i+j < a+1 at hi
    change l+m < b+1 at hl
    have H := basicPower_mem Complex.re Complex.im (show (i+l)+(j+m)<a+b+1 by omega)
    simpa [W,powerPair,pow_add,mul_mul_mul_comm] using H
  · simp
  · simp
  · intro p q r _ _ _ H K
    simpa [add_mul] using W.add_mem H K
  · intro p q r _ _ _ H K
    simpa [mul_add] using W.add_mem H K
  · intro r p q _ _ H
    simpa [smul_mul_assoc] using W.smul_mem r H
  · intro r p q _ _ H
    simpa [mul_smul_comm] using W.smul_mem r H

theorem Degree.sq {a : ℕ} {f : ℂ → ℝ} (h : Degree a f) : Degree (a+a) (fun z => (f z)^2) := by
  simpa [pow_two] using h.mul h

theorem Degree.prod {ι : Type*} (s : Finset ι) (d : ℕ) (f : ι → ℂ → ℝ) (hf : ∀ i ∈ s, Degree d (f i)) :
    Degree (s.card*d) (fun z => ∏ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Degree.const 0 1
  | insert i s hi ih =>
    have H := (hf i (mem_insert_self ..)).mul (ih (fun j hj => hf j (mem_insert_of_mem hj)))
    simpa [hi,Nat.add_mul,add_comm] using H

theorem degree_re : Degree 1 Complex.re := by simpa [Degree,powerPair] using
  (basicPower_mem Complex.re Complex.im (show 1+0 < 1+1 by decide))
theorem degree_im : Degree 1 Complex.im := by simpa [Degree,powerPair] using
  (basicPower_mem Complex.re Complex.im (show 0+1 < 1+1 by decide))

theorem degree_det (f g : Direction) :
    Degree 2 (fun z => det (f.atPoint z) (g.atPoint z)) := by
  have R (h : Direction) : Degree 1 (fun z => (h.atPoint z).re) := by
    simpa [Direction.atPoint,Complex.mul_re] using (degree_re.scale h.slope).add (Degree.const 1 h.offset.re)
  have J (h : Direction) : Degree 1 (fun z => (h.atPoint z).im) := by
    simpa [Direction.atPoint,Complex.mul_im] using (degree_im.scale h.slope).add (Degree.const 1 h.offset.im)
  exact ((R f).mul (J g)).sub ((J f).mul (R g))

theorem degree_value_sq (f : Feature) : Degree 2 (fun z => (f.value z)^2) := by
  cases f with
  | radial p b =>
    have H := ((degree_re.sub (Degree.const 1 p.re)).sq).add ((degree_im.sub (Degree.const 1 p.im)).sq)
    have E (z : ℂ) : ‖z-p‖^2 = (z.re-p.re)^2 + (z.im-p.im)^2 := by rw [Complex.sq_norm]; simp [Complex.normSq_apply,pow_two]
    cases b <;> simpa [Feature.value,E] using H
  | linear u =>
    exact ((degree_re.scale u.re).add (degree_im.scale u.im)).sq

noncomputable def wall (f g : Feature) (k : ℤ) (z : ℂ) : ℝ :=
  (f.value z ^ 2 + g.value z ^ 2 - (2*(k : ℝ))^2)^2 - 4*(f.value z)^2*(g.value z)^2

theorem wall_degree (f g : Feature) (k : ℤ) : Degree 4 (wall f g k) :=
  (((degree_value_sq f).add (degree_value_sq g)).sub (Degree.const 2 _)).sq.sub
    (((degree_value_sq f).scale 4).mul (degree_value_sq g))

theorem wall_factor (f g : Feature) (k : ℤ) (z : ℂ) :
    wall f g k z = (g.value z-f.value z-2*k)*(g.value z-f.value z+2*k)*
      (g.value z+f.value z-2*k)*(g.value z+f.value z+2*k) := by unfold wall; ring

theorem wall_vanish {f g : Feature} {k : ℤ} {z : ℂ} (h : (g.value z-f.value z)/2 = (k:ℝ)) :
    wall f g k z = 0 := by
  rw [wall_factor,show g.value z-f.value z-2*k=0 by linarith]
  ring

theorem flip_value (p : Fin 3 → ℂ) (i : SourceAxis) (b : Bool) (z : ℂ) :
    (signedFeature p i (!b)).value z = -(signedFeature p i b).value z := by
  cases i with
  | inl i => cases b <;> simp [signedFeature,Feature.value]
  | inr i => cases b <;> simp [signedFeature,Feature.value,dot] <;> ring

def Ordinary (p : Fin 3 → ℂ) (z : ℂ) : Prop :=
  z ∈ regular p ∧ ∀ i j : SourceAxis, i ≠ j → ∀ b c : Bool, ∀ k : ℤ,
    (signedFeature p j c).value z - (signedFeature p i b).value z ≠ 2*(k : ℝ)

theorem ordinary_wall {p : Fin 3 → ℂ} {z : ℂ} (H : Ordinary p z) {i j : SourceAxis}
    (hne : i ≠ j) (b c : Bool) (k : ℤ) :
    wall (signedFeature p i b) (signedFeature p j c) k z ≠ 0 := by
  rw [wall_factor]
  have A := H.2 i j hne b c k
  have B := H.2 i j hne b c (-k)
  have C := H.2 i j hne (!b) c k
  have D := H.2 i j hne (!b) c (-k)
  simp only [Int.cast_neg,flip_value,sub_neg_eq_add] at B C D
  repeat' apply mul_ne_zero
  all_goals intro he
  · exact A (by linarith)
  · exact B (by linarith)
  · exact C (by linarith)
  · exact D (by linarith)

end Benjamini

/- Within sixteen units of a chosen center, each wall family has only thirty-five possible levels. The product of their supporting polynomials and the chamber determinants vanishes on every relevant face boundary. -/

namespace Benjamini

open Set Finset Complex

theorem Layout.adjacent_pair (L : Layout) (p : Fin 3 → ℂ) {j : ℕ} (hj : j < 5) :
    ∃ (i k : SourceAxis) (b c : Bool), i ≠ k ∧ L.feature p j = signedFeature p i b ∧
      L.feature p (j+1) = signedFeature p k c := by
  let i := L.order ⟨j,hj⟩
  have E : L.feature p j = signedFeature p i (L.neg i) := dif_pos hj
  by_cases hn : j+1 < 5
  · let k := L.order ⟨j+1,hn⟩
    exact ⟨i,k,L.neg i,L.neg k, fun H => (show j ≠ j+1 by omega) (congrArg Fin.val (L.order.injective H)),E,dif_pos hn⟩
  · have ne : i ≠ east := by
      intro H
      rw [← L.start] at H
      have := congrArg Fin.val (L.order.injective H)
      simp at this
      omega
    exact ⟨i,east,L.neg i,true,ne,E,by rw [show j+1=5 by omega,L.end_feature]; rfl⟩

theorem signed_lipschitz (p : Fin 3 → ℂ) (i : SourceAxis) (b : Bool) (z w : ℂ) :
    |(signedFeature p i b).value z - (signedFeature p i b).value w| ≤ dist z w := by
  have negabs (a b : ℝ) : |-a+b| = |a-b| := by rw [show -a+b = -(a-b) by ring,abs_neg]
  cases i with
  | inl i =>
    have H := abs_dist_sub_le z w (p i)
    cases b <;> simpa [signedFeature,Feature.value,dist_eq_norm,negabs] using H
  | inr i =>
    have R := Complex.abs_re_le_norm (z-w)
    have J := Complex.abs_im_le_norm (z-w)
    cases i <;> cases b <;> simp [signedFeature,Feature.value,axis,dot,dist_eq_norm,negabs] at * <;> assumption

theorem gap_lipschitz (L : Layout) (p : Fin 3 → ℂ) {j : ℕ} (hj : j < 5) (z w : ℂ) :
    |L.gap p z j - L.gap p w j| ≤ dist z w := by
  obtain ⟨i,k,b,c,_,E,H⟩ := L.adjacent_pair p hj
  have A := abs_le.mp (signed_lipschitz p i b z w)
  have B := abs_le.mp (signed_lipschitz p k c z w)
  simp only [Layout.gap,halfGap,E,H,abs_le]
  constructor <;> linarith [A.1,A.2,B.1,B.2]

noncomputable def localLevel (L : Layout) (p : Fin 3 → ℂ) (center : ℂ) (j : Fin 5) (l : Fin 35) : ℤ :=
  ⌊L.gap p center j⌋ + (l.val : ℤ) - 17

theorem localLevel_covers {L : Layout} {p : Fin 3 → ℂ} {center z : ℂ} {j : Fin 5} {k : ℤ}
    (h : dist z center ≤ 16) (he : L.gap p z j = (k : ℝ)) :
    ∃ l : Fin 35, localLevel L p center j l = k := by
  let n := ⌊L.gap p center j⌋
  have hs := abs_le.mp ((gap_lipschitz L p j.isLt z center).trans h)
  rw [he] at hs
  have f₁ : (n : ℝ) ≤ L.gap p center j := Int.floor_le _
  have f₂ : L.gap p center j < (n : ℝ)+1 := Int.lt_floor_add_one _
  have lo : n - 17 ≤ k := by exact_mod_cast (show (n : ℝ)-17 ≤ k by linarith [hs.1])
  have hi : k ≤ n + 17 := by exact_mod_cast (show (k : ℝ) ≤ n+17 by linarith [hs.2])
  refine ⟨⟨(k-n+17).toNat,by omega⟩,?_⟩
  change n + ((k-n+17).toNat : ℤ) -17 = k
  omega

noncomputable def seamFactor (L : Layout) (p : Fin 3 → ℂ) (t : Fin 5 × Fin 5) (z : ℂ) : ℝ :=
  if t.1 < t.2 then det ((L.feature p t.1).direction.atPoint z) ((L.feature p t.2).direction.atPoint z) else 1

noncomputable def levelFactor (L : Layout) (p : Fin 3 → ℂ) (center : ℂ) (t : Fin 5 × Fin 35) :=
  wall (L.feature p t.1) (L.feature p (t.1.val+1)) (localLevel L p center t.1 t.2)

noncomputable def barrier (L : Layout) (p : Fin 3 → ℂ) (center z : ℂ) : ℝ :=
  (∏ t, seamFactor L p t z) * ∏ t, levelFactor L p center t z

theorem barrier_degree (L : Layout) (p : Fin 3 → ℂ) (center : ℂ) : Degree 750 (barrier L p center) := by
  have A (t : Fin 5 × Fin 5) : Degree 2 (seamFactor L p t) := by
    unfold seamFactor
    split
    · exact degree_det _ _
    · exact Degree.const _ _
  have B (t : Fin 5 × Fin 35) : Degree 4 (levelFactor L p center t) := wall_degree _ _ _
  have H := (Degree.prod univ 2 _ (fun t _ => A t)).mul (Degree.prod univ 4 _ (fun t _ => B t))
  unfold barrier
  simpa using H

theorem barrier_nonzero (L : Layout) {p : Fin 3 → ℂ} {z : ℂ} (hz : Ordinary p z) (center : ℂ) :
    barrier L p center z ≠ 0 := by
  apply mul_ne_zero <;> apply Finset.prod_ne_zero_iff.mpr
  · rintro ⟨i,j⟩ _
    unfold seamFactor
    split
    · rename_i h
      simpa only [Layout.feature,dif_pos i.isLt,dif_pos j.isLt,Fin.eta] using
        signed_det_ne hz.1 (L.order.injective.ne h.ne) (L.neg (L.order i)) (L.neg (L.order j))
    · exact one_ne_zero
  · rintro ⟨j,k⟩ _
    obtain ⟨i,l,b,c,ne,H,E⟩ := L.adjacent_pair p j.isLt
    simpa only [levelFactor,H,E] using ordinary_wall hz ne b c (localLevel L p center j k)

theorem bin_of_barrier_ne {L : Layout} {p : Fin 3 → ℂ} {K : ℕ → ℤ} {center z : ℂ}
    (hz : z ∈ closure (L.bin p K)) (h : dist z center ≤ 16) (hn : barrier L p center z ≠ 0) :
    z ∈ L.bin p K := by
  obtain ⟨S,P⟩ := mul_ne_zero_iff.mp hn
  change (∏ t, seamFactor L p t z) ≠ 0 at S
  change (∏ t, levelFactor L p center t z) ≠ 0 at P
  have s := Finset.prod_ne_zero_iff.mp S
  have q := Finset.prod_ne_zero_iff.mp P
  constructor
  · intro i j hij hj
    have hi : i < 5 := by omega
    have ne := s ((⟨i,hi⟩ : Fin 5),(⟨j,hj⟩ : Fin 5)) (mem_univ _)
    simp only [seamFactor,if_pos (show (⟨i,hi⟩ : Fin 5) < ⟨j,hj⟩ from hij)] at ne
    apply lt_of_le_of_ne _ ne.symm
    let V := fun t => det ((L.feature p i).direction.atPoint t) ((L.feature p j).direction.atPoint t)
    have cV : Continuous V := by unfold V det Direction.atPoint; fun_prop
    exact closure_minimal (t := {x | 0 ≤ V x})
      (fun x (hx : x ∈ L.bin p K) => (hx.1 i j hij hj).le) (isClosed_le continuous_const cV) hz
  · intro j hj
    have cG : Continuous (fun t => L.gap p t j) :=
      ((Feature.continuous _).sub (Feature.continuous _)).div_const 2
    have H := closure_minimal (t := (fun t => L.gap p t j) ⁻¹' Set.Icc (K j : ℝ) (K j+1))
      (fun x (hx : x ∈ L.bin p K) => show L.gap p x j ∈ Set.Icc _ _ from ⟨(hx.2 _ hj).1.le,(hx.2 _ hj).2.le⟩)
      (isClosed_Icc.preimage cG) hz
    have avoid (k : ℤ) : L.gap p z j ≠ (k : ℝ) := by
      intro he
      obtain ⟨l,hl⟩ := localLevel_covers (j := ⟨j,hj⟩) h he
      have hq := q ((⟨j,hj⟩ : Fin 5),l) (mem_univ _)
      simp only [levelFactor,hl] at hq
      exact hq (wall_vanish he)
    exact ⟨lt_of_le_of_ne H.1 (avoid _).symm,lt_of_le_of_ne H.2 (by simpa using avoid (K j+1))⟩

end Benjamini

namespace Benjamini

open Set Complex Polynomial Finset Submodule

noncomputable def atTime (o w : ℂ) (t : ℝ) : ℂ := ray o (w-o) t

theorem atTime_zero (o w : ℂ) : atTime o w 0 = o := by simp [atTime,ray]
theorem atTime_one (o w : ℂ) : atTime o w 1 = w := by simp [atTime,ray]

theorem atTime_dist (o w : ℂ) (t : ℝ) : dist (atTime o w t) o = |t| * dist w o := by
  simp [atTime,ray,dist_eq_norm,Real.norm_eq_abs]

theorem degree_on_line {f : ℂ → ℝ} {d : ℕ} (h : Degree d f) (o w : ℂ) :
    ∃ P : ℝ[X], P.natDegree ≤ d ∧ ∀ t, P.eval t = f (atTime o w t) := by
  let R : ℝ[X] := C o.re + X*C (w-o).re
  let J : ℝ[X] := C o.im + X*C (w-o).im
  have rdeg : R.natDegree ≤ 1 := by unfold R; compute_degree
  have jdeg : J.natDegree ≤ 1 := by unfold J; compute_degree
  have r (t) : R.eval t = (atTime o w t).re := by simp [R,atTime,ray,Complex.real_smul,Complex.mul_re]
  have j (t) : J.eval t = (atTime o w t).im := by simp [J,atTime,ray,Complex.real_smul,Complex.mul_im]
  induction h using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := hg
    change a+b < d+1 at hab
    refine ⟨R^a*J^b,(natDegree_mul_le_of_le (natDegree_pow_le_of_le a rdeg)
      (natDegree_pow_le_of_le b jdeg)).trans (by omega),?_⟩
    intro t
    simp [r,j,powerPair]
  | zero => exact ⟨0,by simp,by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨P,hP,p⟩ := hf
    obtain ⟨Q,hQ,q⟩ := hg
    exact ⟨P+Q,natDegree_add_le_of_degree_le hP hQ,by simp [p,q]⟩
  | smul a f _ hf =>
    obtain ⟨P,hP,p⟩ := hf
    exact ⟨C a*P,by simpa using natDegree_mul_le_of_le (show (C a).natDegree ≤ 0 by simp) hP,by simp [p]⟩

theorem finite_ray_events {p : Fin 3 → ℂ} (o : ℂ) (R : ℝ) :
    ∃ B : ℕ, ∀ w : ℂ, Ordinary p w → dist w o ≤ R → ∃ E : Finset ℝ, E.card ≤ B ∧
      ∀ t ∈ Set.Icc (0:ℝ) 1, t ∉ E → Ordinary p (atTime o w t) := by
  classical
  obtain ⟨m,hm⟩ := exists_nat_ge R
  let T := SourceAxis × SourceAxis × Option (Bool × Bool × Fin (2*m+3))
  let level (i j : SourceAxis) (b c : Bool) (k : Fin (2*m+3)) : ℤ :=
    ⌊((signedFeature p j c).value o - (signedFeature p i b).value o)/2⌋ + (k.val:ℤ) - m - 1
  let poly (t : T) : ℂ → ℝ := if t.1=t.2.1 then fun _ => 1 else
    match t.2.2 with
    | none => fun z => det (numerator p t.1 z) (numerator p t.2.1 z)
    | some (b,c,k) => wall (signedFeature p t.1 b) (signedFeature p t.2.1 c) (level t.1 t.2.1 b c k)
  have pd (t : T) : Degree 4 (poly t) := by
    rcases t with ⟨i,j,_|⟨b,c,k⟩⟩ <;> dsimp [poly] <;> split
    · exact Degree.const _ _
    · exact (degree_det _ _).mono (by decide)
    · exact Degree.const _ _
    · exact wall_degree _ _ _
  refine ⟨Fintype.card T * 4,?_⟩
  intro w ow hw
  have nonzero (t : T) : poly t w ≠ 0 := by
    rcases t with ⟨i,j,_|⟨b,c,k⟩⟩ <;> dsimp [poly] <;> split
    · exact one_ne_zero
    · exact ow.1 _ _ (by assumption)
    · exact one_ne_zero
    · exact ordinary_wall ow (by assumption) _ _ _
  choose P hP eval using fun i => degree_on_line (pd i) o w
  have pne (i) : P i ≠ 0 := by
    intro h
    have H := eval i 1
    rw [atTime_one,h,eval_zero] at H
    exact nonzero _ H.symm
  let E := univ.biUnion (fun i => (P i).roots.toFinset)
  refine ⟨E,?_,?_⟩
  · calc
      _ ≤ _ := Finset.card_biUnion_le
      _ ≤ ∑ _i : T, 4 := sum_le_sum (fun i _ =>
        (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (hP i)))
      _ = _ := by simp
  intro t ht hn
  let z := atTime o w t
  have nz (i : T) : poly i z ≠ 0 := by
    intro he
    exact hn (mem_biUnion.mpr ⟨i,mem_univ _,Multiset.mem_toFinset.mpr ((mem_roots (pne i)).mpr ((eval i t).trans he))⟩)
  have distz : dist z o ≤ m := by
    rw [show z = atTime o w t from rfl,atTime_dist,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left dist_nonneg ht.2).trans (hw.trans hm)
  refine ⟨fun i j ne => ?_,?_⟩
  · simpa only [poly,if_neg ne] using nz (i,j,none)
  intro i j ne b c k he
  let n := ⌊((signedFeature p j c).value o - (signedFeature p i b).value o)/2⌋
  have lo : (n : ℝ) ≤ ((signedFeature p j c).value o - (signedFeature p i b).value o)/2 := Int.floor_le _
  have hi : ((signedFeature p j c).value o - (signedFeature p i b).value o)/2 < (n : ℝ)+1 := Int.lt_floor_add_one _
  have a := abs_le.mp ((signed_lipschitz p i b z o).trans distz)
  have e := abs_le.mp ((signed_lipschitz p j c z o).trans distz)
  have L : n-(m:ℤ)-1 ≤ k := by exact_mod_cast (show (n:ℝ)-m-1≤k by linarith [a.1,a.2,e.1,e.2])
  have H : k ≤ n+(m:ℤ)+1 := by exact_mod_cast (show (k:ℝ)≤n+m+1 by linarith [a.1,a.2,e.1,e.2])
  let s : Fin (2*m+3) := ⟨(k-n+m+1).toNat,by omega⟩
  have K : level i j b c s = k := by
    change n+((k-n+m+1).toNat : ℤ)-m-1=k
    omega
  have N := nz (i,j,some (b,c,s))
  simp only [poly,if_neg ne,K] at N
  exact N (wall_vanish (by linarith))

end Benjamini

namespace Benjamini

open Set Complex

theorem chamber_sign {p : Fin 3 → ℂ} {z : ℂ} (L : Layout)
    (H : z ∈ chamber 5 (fun k => (L.feature p k).direction)) (i : SourceAxis) :
    L.neg i = decide ((numerator p i z).im < 0) := by
  by_cases he : i = east
  · subst i
    simp [L.positive,numerator,signedFeature,axis,Feature.direction,Direction.atPoint]
  let k := L.order.symm i
  have hn : 0 < k.val := by
    by_contra! h
    have hk : k = 0 := Fin.ext (by omega)
    exact he (by rw [← L.order.apply_symm_apply i]; change L.order k = _; rw [hk,L.start])
  have ht := H 0 k.val hn k.isLt
  have E : (L.feature p 0).direction.atPoint z = 1 := by simp [L.start_feature,Feature.direction,Direction.atPoint]
  have K : L.order k = i := L.order.apply_symm_apply _
  change 0 < det ((L.feature p 0).direction.atPoint z) ((L.feature p k.val).direction.atPoint z) at ht
  rw [E] at ht
  simp only [det,Complex.one_re,Complex.one_im,one_mul,zero_mul,sub_zero,
    Layout.feature,dif_pos k.isLt,Fin.eta,K,signed_numerator] at ht
  cases e : L.neg i <;> simp [e] at ht ⊢ <;> linarith

theorem chamber_perm_strict {p : Fin 3 → ℂ} {z : ℂ} (L : Layout)
    (H : z ∈ chamber 5 (fun k => (L.feature p k).direction)) :
    StrictMono (fun k : Fin 5 => ((signedFeature p (L.order k) (L.neg (L.order k))).direction.atPoint z).arg) := by
  intro i j hij
  have E : (L.feature p 0).direction.atPoint z = 1 := by simp [L.start_feature,Feature.direction,Direction.atPoint]
  simpa only [Layout.feature,dif_pos i.isLt,dif_pos j.isLt,Fin.eta] using
    (chamber_angles (f := fun k => (L.feature p k).direction) H E (show i.val < j.val from hij) j.isLt)

theorem chamber_unique {p : Fin 3 → ℂ} {z : ℂ} {L M : Layout}
    (HL : z ∈ chamber 5 (fun k => (L.feature p k).direction))
    (HM : z ∈ chamber 5 (fun k => (M.feature p k).direction)) : L = M := by
  have hn : L.neg = M.neg := funext (fun i => (chamber_sign L HL i).trans (chamber_sign M HM i).symm)
  let a (i : SourceAxis) := ((signedFeature p i (L.neg i)).direction.atPoint z).arg
  let f := a ∘ L.order
  let σ := M.order.trans L.order.symm
  have hL : StrictMono f := chamber_perm_strict L HL
  have hM : Monotone (f ∘ σ) := by
    simpa [f,σ,a,Function.comp_def,hn] using (chamber_perm_strict M HM).monotone
  have hh : f ∘ σ = f := Tuple.unique_monotone (τ := Equiv.refl _) hM hL.monotone
  have he : L.order = M.order := by
    ext k
    have e : σ k = k := hL.injective (congrFun hh k)
    simpa [σ] using (congrArg L.order e).symm
  cases L
  cases M
  cases hn
  cases he
  rfl

theorem bin_eq_of_overlap {p : Fin 3 → ℂ} {L M : Layout} {K J : ℕ → ℤ} {z : ℂ}
    (H : z ∈ L.bin p K) (G : z ∈ M.bin p J) : L.bin p K = M.bin p J := by
  obtain rfl := chamber_unique H.1 G.1
  have labels (j : ℕ) (hj : j < 5) : K j = J j := by
    have U := H.2 j hj
    have V := G.2 j hj
    exact (Int.floor_eq_iff.mpr ⟨U.1.le,U.2⟩).symm.trans (Int.floor_eq_iff.mpr ⟨V.1.le,V.2⟩)
  ext w
  constructor
  · rintro ⟨x,h⟩; exact ⟨x, fun j hj => labels j hj ▸ h j hj⟩
  · rintro ⟨x,h⟩; exact ⟨x, fun j hj => (labels j hj).symm ▸ h j hj⟩

theorem face_unique {p : Fin 3 → ℂ} {F G : Face p} {z : ℂ} (h : z ∈ F.val) (k : z ∈ G.val) : F = G := by
  obtain ⟨L,K,x,_,E⟩ := F.property
  obtain ⟨M,J,y,_,H⟩ := G.property
  rw [E] at h
  rw [H] at k
  have eq := bin_eq_of_overlap (connectedComponentIn_subset _ _ h) (connectedComponentIn_subset _ _ k)
  rw [eq] at h
  exact Subtype.ext (by rw [E,H,eq,connectedComponentIn_eq h,connectedComponentIn_eq k])

end Benjamini

namespace Benjamini

open Set Complex

def signOf (b : Bool) : ℝ := if b then -1 else 1

theorem signed_source_angle (p : Fin 3 → ℂ) (i : Fin 3) (b : Bool) (v : ℂ) {t : ℝ}
    (ht : 0 < t) :
    ((signedFeature p (.inl i) b).direction.atPoint (ray (p i) v t)).arg =
      (if b then -v else v).arg := by
  have E : ray (p i) v t - p i = (t:ℂ)*v := by simp [ray,Complex.real_smul]
  cases b
  · simpa [signedFeature,Feature.direction,Direction.atPoint,← sub_eq_add_neg,E] using Complex.arg_real_mul v ht
  · have N : -ray (p i) v t + p i = (t:ℂ)*(-v) := by rw [mul_neg,← E]; abel
    simpa [signedFeature,Feature.direction,Direction.atPoint,N] using Complex.arg_real_mul (-v) ht

theorem cos_dir {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) (b : Bool) :
    signOf b * Real.cos (u.arg-v.arg) = Real.cos (u.arg-(if b then -v else v).arg) := by
  cases b
  · simp [signOf]
  · have H := dot_angle u v
    have N := dot_angle u (-v)
    have E : dot u (-v) = -dot u v := by simp [dot]; ring
    rw [E,H,norm_neg] at N
    simp only [signOf,if_true,neg_one_mul]
    apply (mul_left_cancel₀ (mul_ne_zero (norm_ne_zero_iff.mpr hu) (norm_ne_zero_iff.mpr hv)))
    linarith only [N]

noncomputable def Layout.cal (L : Layout) (i : Fin 3) (j : ℕ) : ℝ :=
  signOf (L.neg (.inl i))*orientation (L.order.symm (.inl i)).val j

theorem ray_calibration {p : Fin 3 → ℂ} (L : Layout) (i : Fin 3) (v : ℂ) (hv : ‖v‖=1)
    {a b : ℝ} (ha : 0 ≤ a)
    (hc : ∀ t ∈ Icc a b, ray (p i) v t ∈ chamber 5 (fun k => (L.feature p k).direction))
    {j : ℕ} (hj : j < 5) :
    MonotoneOn (fun t => L.cal i j*L.gap p (ray (p i) v t) j) (Icc a b) := by
  let f := L.feature p
  let r := L.order.symm (Sum.inl i)
  let q := signOf (L.neg (.inl i))
  let h (k : ℕ) (t : ℝ) := q * (f k).value (ray (p i) v t)
  let A (k : ℕ) (t : ℝ) := ((f k).direction.atPoint (ray (p i) v t)).arg
  have hr : f r.val = signedFeature p (.inl i) (L.neg (.inl i)) := by
    simp [f,Layout.feature,r]
  have H := ray_wall_monotone r.isLt.le hj (convex_Icc a b) h A
    (fun k _ => continuousOn_const.mul (((f k).continuous.comp (by unfold ray; fun_prop)).continuousOn))
    (by
      intro t ht k hk
      rw [interior_Icc] at ht
      have hh := hc t ⟨ht.1.le,ht.2.le⟩
      have non : (f k).direction.atPoint (ray (p i) v t) ≠ 0 := by
        rcases eq_or_lt_of_le hk with rfl | hk
        · simp [f,L.end_feature,Feature.direction,Direction.atPoint]
        rcases Nat.eq_zero_or_pos k with rfl | hk'
        · simp [f,L.start_feature,Feature.direction,Direction.atPoint]
        intro he
        have hdet := hh 0 k hk' hk
        change 0 < det _ ((f k).direction.atPoint (ray (p i) v t)) at hdet
        simp [det,he] at hdet
      have hu : (f k).unitAxis := by
        dsimp [f,Layout.feature]
        split
        · apply signed_unitAxis
        · simp [Feature.unitAxis]
      have hd := (feature_deriv (f k) (p i) v t hv hu non).const_mul q
      have hs := signed_source_angle p i (L.neg (.inl i)) v (ha.trans_lt ht.1)
      change HasDerivAt _ (Real.cos (A k t - (A r.val t))) _
      dsimp only [A]
      rw [hr,hs,← cos_dir non (by intro e; simp [e] at hv) (L.neg (.inl i))]
      exact hd)
    (fun t ht => (ordered_angles f (L.start_feature p) (L.end_feature p) _ (hc t (interior_subset ht))).1)
    (fun t ht => (ordered_angles f (L.start_feature p) (L.end_feature p) _ (hc t (interior_subset ht))).2)
  have E (t : ℝ) : orientation r.val j * halfGap (fun k => h k t) j =
      L.cal i j * L.gap p (ray (p i) v t) j := by
    unfold h Layout.cal Layout.gap halfGap
    dsimp only [q,r,f]
    ring
  simpa only [E] using H

theorem normalized_atTime (o w : ℂ) {v : ℂ} (h : w-o ≠ 0) (he : v = ‖w-o‖⁻¹ • (w-o)) (t : ℝ) :
    atTime o w t = ray o v (t*‖w-o‖) := by simp [atTime,ray,he,mul_assoc,norm_ne_zero_iff.mpr h]

theorem calibrated_labels {p : Fin 3 → ℂ} (L : Layout) (i : Fin 3) {w : ℂ} (hwo : w ≠ p i)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hA : atTime (p i) w a ∈ chamber 5 (fun k => (L.feature p k).direction))
    (hB : atTime (p i) w b ∈ chamber 5 (fun k => (L.feature p k).direction))
    {j : ℕ} (hj : j < 5) :
    L.cal i j * L.gap p (atTime (p i) w a) j ≤ L.cal i j * L.gap p (atTime (p i) w b) j := by
  let v : ℂ := ‖w-p i‖⁻¹ • (w-p i)
  have hm : w-p i ≠ 0 := sub_ne_zero.mpr hwo
  have en := normalized_atTime (p i) w hm (show v=_ from rfl)
  simp only [en] at hA hB ⊢
  have H := ray_calibration L i v (by simp [v,norm_ne_zero_iff.mpr hm]) (mul_nonneg ha (norm_nonneg _))
    (fun t ht => (ray_preimage_convex (p i) v (convex_chamber ..)).ordConnected.out hA hB ht) hj
  have ab := mul_le_mul_of_nonneg_right hab (norm_nonneg (w-p i))
  exact H (left_mem_Icc.mpr ab) (right_mem_Icc.mpr ab) ab

theorem bin_ray_convex {p : Fin 3 → ℂ} (L : Layout) (K : ℕ → ℤ) (i : Fin 3) {w : ℂ} (hwo : w ≠ p i)
    {a b : ℝ} (ha : 0 ≤ a) (hA : atTime (p i) w a ∈ L.bin p K) (hB : atTime (p i) w b ∈ L.bin p K) :
    ∀ t ∈ Icc a b, atTime (p i) w t ∈ L.bin p K := by
  intro t ht
  have C : atTime (p i) w t ∈ chamber 5 (fun k => (L.feature p k).direction) :=
    (ray_preimage_convex (p i) (w-p i) (convex_chamber ..)).ordConnected.out hA.1 hB.1 ht
  refine ⟨C,?_⟩
  intro j hj
  have H := calibrated_labels L i hwo ha ht.1 hA.1 C hj
  have J := calibrated_labels L i hwo (ha.trans ht.1) ht.2 C hB.1 hj
  have U := hA.2 j hj
  have V := hB.2 j hj
  unfold Layout.cal signOf orientation at H J
  split at H <;> split at H <;> simp_all only [Bool.false_eq_true,ite_true,ite_false,neg_one_mul,one_mul,neg_neg,neg_le_neg_iff]
  all_goals constructor <;> linarith [U.1,U.2,V.1,V.2]

theorem face_ray_convex {p : Fin 3 → ℂ} (F : Face p) (i : Fin 3) {w : ℂ} (hwo : w ≠ p i)
    {a b : ℝ} (ha : 0 ≤ a) (hA : atTime (p i) w a ∈ F.val) (hB : atTime (p i) w b ∈ F.val) :
    ∀ t ∈ Icc a b, atTime (p i) w t ∈ F.val := by
  obtain ⟨L,K,z,_,E⟩ := F.property
  rw [E] at hA hB ⊢
  intro t ht
  have sub := bin_ray_convex L K i hwo ha (connectedComponentIn_subset _ _ hA) (connectedComponentIn_subset _ _ hB)
  let g := atTime (p i) w
  have C : Continuous g := by unfold g atTime ray; fun_prop
  have pc := (isPreconnected_Icc (a := a) (b := b)).image g C.continuousOn
  have start : g a ∈ g '' Icc a b := mem_image_of_mem _ (left_mem_Icc.mpr (ht.1.trans ht.2))
  rw [connectedComponentIn_eq hA]
  exact pc.subset_connectedComponentIn start (image_subset_iff.mpr (show Icc a b ⊆ g ⁻¹' L.bin p K from fun t ht => sub t ht)) (mem_image_of_mem _ ht)

end Benjamini

/- A horizontal line meets a face in an interval. A continuous choice of left and right endpoints encloses any finite list of interior points in a band contained in the face. -/

namespace Benjamini

open Set Complex Filter
open scoped Topology

def slice (A : Set ℂ) (y : ℝ) : Set ℝ := {x | Complex.mk x y ∈ A}

theorem face_slice {p : Fin 3 → ℂ} (F : Face p) (y : ℝ) : Convex ℝ (slice F.val y) := by
  have E : slice F.val y = ray (Complex.mk 0 y) 1 ⁻¹' F.val := by
    ext x
    have H : ray (Complex.mk 0 y) 1 x = Complex.mk x y := by
      apply Complex.ext <;> simp [ray,Complex.real_smul]
    exact (congrArg (· ∈ F.val) H).symm.to_iff
  rw [E,convex_iff_ordConnected]
  exact face_horizontal F _

theorem finite_inside_open {U : Set ℝ} (hU : IsOpen U) (hne : U.Nonempty) (s : Finset ℝ)
    (hs : ∀ x ∈ s, x ∈ U) :
    ∃ a ∈ U, ∃ b ∈ U, a < b ∧ ∀ x ∈ s, a < x ∧ x < b := by
  classical
  obtain ⟨x,hx⟩ := hne
  let S := insert x s
  have hn : S.Nonempty := ⟨x,Finset.mem_insert_self ..⟩
  have H (t : ℝ) (ht : t ∈ S) : t ∈ U := by
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact hx
    · exact hs _ ht
  obtain ⟨a,hal,ha⟩ := Filter.Eventually.exists_lt (hU.mem_nhds (H _ (S.min'_mem hn)))
  obtain ⟨b,hbu,hb⟩ := Filter.Eventually.exists_gt (hU.mem_nhds (H _ (S.max'_mem hn)))
  refine ⟨a,ha,b,hb,hal.trans ((S.min'_le _ hn.choose_spec).trans_lt
    ((S.le_max' _ hn.choose_spec).trans_lt hbu)),?_⟩
  intro t ht
  have h : t ∈ S := Finset.mem_insert_of_mem ht
  exact ⟨hal.trans_le (S.min'_le _ h),(S.le_max' _ h).trans_lt hbu⟩

def endpoints (A : Set ℂ) (s : Finset ℂ) (y : ℝ) : Set (ℝ × ℝ) :=
  {v | v.1 ∈ slice A y ∧ v.2 ∈ slice A y ∧ v.1 < v.2 ∧
    ∀ z ∈ s, z.im = y → v.1 < z.re ∧ z.re < v.2}

theorem convex_endpoints (A : Set ℂ) (s : Finset ℂ) (y : ℝ) (h : Convex ℝ (slice A y)) :
    Convex ℝ (endpoints A s y) := by
  intro u hu v hv a b ha hb hab
  obtain ⟨u₁,u₂,hu',ur⟩ := hu
  obtain ⟨v₁,v₂,hv',vr⟩ := hv
  have M {i j k l : ℝ} (ij : i < j) (kl : k < l) : a*i+b*k < a*j+b*l := by
    rcases ha.eq_or_lt with rfl | ha
    · have h₁ : b = 1 := by linarith
      simpa [h₁] using kl
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left ij ha) (mul_le_mul_of_nonneg_left kl.le hb)
  refine ⟨h u₁ v₁ ha hb hab,h u₂ v₂ ha hb hab,M hu' hv',?_⟩
  intro z hz he
  have U := ur z hz he
  have V := vr z hz he
  have H : a*z.re + b*z.re = z.re := by rw [← add_mul,hab,one_mul]
  exact ⟨(M U.1 V.1).trans_eq H,H.symm.trans_lt (M U.2 V.2)⟩

theorem enclosing_bands {A : Set ℂ} (hA : IsOpen A) (hc : ∀ y, Convex ℝ (slice A y))
    (s : Finset ℂ) (hs : ∀ z ∈ s, z ∈ A) :
    ∃ g : C((Complex.im '' A), ℝ × ℝ), ∀ y, g y ∈ endpoints A s y.val := by
  classical
  apply exists_continuous_forall_mem_convex_of_local_const (t := fun y : Complex.im '' A => endpoints A s y.val) (fun y => convex_endpoints A s y.val (hc _))
  intro y
  let points := (s.filter (fun z => z.im = y.val)).image Complex.re
  have hslice : IsOpen (slice A y.val) := hA.preimage (show Continuous (fun x : ℝ => Complex.mk x y.val) by simp only [Complex.mk_eq_add_mul_I]; fun_prop)
  have hn : (slice A y.val).Nonempty := by
    obtain ⟨z,hz,he⟩ := y.property
    exact ⟨z.re, by change Complex.mk z.re y.val ∈ A; rw [← he]; exact hz⟩
  have hpoints (x : ℝ) (hx : x ∈ points) : x ∈ slice A y.val := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hz,he⟩ := Finset.mem_filter.mp hz
    change Complex.mk z.re y.val ∈ A
    rw [← he]
    exact hs _ hz
  obtain ⟨a,ha,b,hb,hab,ht⟩ := finite_inside_open hslice hn points hpoints
  refine ⟨(a,b),?_⟩
  have near (x : ℝ) (hx : x ∈ slice A y.val) :
      ∀ᶠ y' : Complex.im '' A in 𝓝 y, x ∈ slice A y'.val :=
    (show Continuous (fun y' : Complex.im '' A => Complex.mk x y'.val) by simp only [Complex.mk_eq_add_mul_I]; fun_prop).continuousAt.eventually_mem
      (hA.mem_nhds hx)
  have fixed (z : ℂ) (hz : z ∈ s) : ∀ᶠ y' : Complex.im '' A in 𝓝 y,
      z.im = y'.val → a < z.re ∧ z.re < b := by
    by_cases h : z.im = y.val
    · have H := ht _ (Finset.mem_image_of_mem Complex.re (Finset.mem_filter.mpr ⟨hz,h⟩))
      exact Eventually.of_forall (fun _ _ => H)
    · have he : ∀ᶠ y' : Complex.im '' A in 𝓝 y, y'.val ≠ z.im :=
        continuous_subtype_val.continuousAt.eventually_mem (isOpen_ne.mem_nhds (Ne.symm h))
      exact he.mono (fun _ h' eq => (h' eq.symm).elim)
  have all := (s.eventually_all.mpr fixed)
  filter_upwards [near a ha,near b hb,all] with y' ha' hb' H
  exact ⟨ha',hb',hab,H⟩

theorem face_band {p : Fin 3 → ℂ} (F : Face p) (s : Finset ℂ) (hs : ∀ z ∈ s, z ∈ F.val) :
    ∃ g : C((Complex.im '' F.val), ℝ × ℝ), ∀ y, g y ∈ endpoints F.val s y.val :=
  enclosing_bands (face_open F) (face_slice F) s hs

end Benjamini

namespace Benjamini

open Set Complex

noncomputable def stretch (a b t : ℝ) := (a+b+t*(b-a))/2
noncomputable def unStretch (a b x : ℝ) := (2*x-a-b)/(b-a)

theorem stretch_inv {a b : ℝ} (h : a < b) (t : ℝ) : unStretch a b (stretch a b t) = t := by
  unfold stretch unStretch
  field_simp [sub_ne_zero.mpr h.ne']
  ring

theorem inv_stretch {a b : ℝ} (h : a < b) (x : ℝ) : stretch a b (unStretch a b x) = x := by
  unfold stretch unStretch
  field_simp [sub_ne_zero.mpr h.ne']
  ring

theorem stretch_in {a b t : ℝ} (h : a ≤ b) (ht : |t| ≤ 1) : stretch a b t ∈ Icc a b := by
  obtain ⟨hl,hu⟩ := abs_le.mp ht
  unfold stretch
  exact ⟨by nlinarith [mul_nonneg (by linarith : 0 ≤ t+1) (sub_nonneg.mpr h)],
    by nlinarith [mul_nonneg (by linarith : 0 ≤ 1-t) (sub_nonneg.mpr h)]⟩

theorem unStretch_in {a b x : ℝ} (h : x ∈ Ioo a b) : |unStretch a b x| < 1 := by
  have H := sub_pos.mpr (h.1.trans h.2)
  rw [unStretch,abs_lt,lt_div_iff₀ H,div_lt_iff₀ H]
  constructor <;> linarith [h.1,h.2]

noncomputable def bandHomeo (a b : ℝ) (h : a < b) (l u : ℝ → ℝ)
    (hl : Continuous l) (hu : Continuous u) (gap : ∀ t, l t < u t) : (ℝ × ℝ) ≃ₜ ℂ where
  toFun p := let t := stretch a b p.1; Complex.mk (stretch (l t) (u t) p.2) t
  invFun z := (unStretch a b z.im, unStretch (l z.im) (u z.im) z.re)
  left_inv := by
    rintro ⟨x,y⟩
    simp [stretch_inv h,stretch_inv (gap _)]
  right_inv := by
    intro z
    simp [inv_stretch h,inv_stretch (gap _)]
  continuous_toFun := by simp only [stretch,Complex.mk_eq_add_mul_I]; fun_prop
  continuous_invFun := by
    unfold unStretch
    apply Continuous.prodMk
    · fun_prop
    apply Continuous.div
    · fun_prop
    · fun_prop
    · intro z
      exact sub_ne_zero.mpr (gap _).ne'

theorem face_disk {p : Fin 3 → ℂ} (F : Face p) (s : Finset ℂ) (hs : ∀ z ∈ s, z ∈ F.val) :
    ∃ e : (ℝ × ℝ) ≃ₜ ℂ, MapsTo e (Metric.closedBall 0 1) F.val ∧ ∀ z ∈ s, ‖e.symm z‖ < 1 := by
  classical
  let Y := Complex.im '' F.val
  have Yo : IsOpen Y := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨z,hz,rfl⟩
    have H : Continuous (fun t => Complex.mk z.re t) := by simp only [Complex.mk_eq_add_mul_I]; fun_prop
    exact (H.continuousAt.eventually_mem ((face_open F).mem_nhds hz)).mono
      (fun t ht => ⟨Complex.mk z.re t,ht,rfl⟩)
  have Yc : OrdConnected Y := isPreconnected_iff_ordConnected.mp
    ((face_connected F).isPreconnected.image Complex.im Complex.continuous_im.continuousOn)
  obtain ⟨a,ha,b,hb,hab,heights⟩ := finite_inside_open Yo ((face_nonempty F).image _) (s.image Complex.im)
    (by intro t ht; obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ht; exact mem_image_of_mem _ (hs _ hz))
  let clip (t : ℝ) : Y := ⟨max a (min b t),Yc.out ha hb ⟨le_max_left ..,max_le hab.le (min_le_left ..)⟩⟩
  have clip_cont : Continuous clip := by
    apply Continuous.subtype_mk
    fun_prop
  have fix {t : ℝ} (h : t ∈ Icc a b) : (clip t).val = t := by
    change max a (min b t) = t
    rw [min_eq_right h.2,max_eq_right h.1]
  obtain ⟨g,G⟩ := face_band F s hs
  let l (t : ℝ) := (g (clip t)).1
  let u (t : ℝ) := (g (clip t)).2
  have gap (t) : l t < u t := (G (clip t)).2.2.1
  let e := bandHomeo a b hab l u ((g.continuous.comp clip_cont).fst) ((g.continuous.comp clip_cont).snd) gap
  refine ⟨e,?_,?_⟩
  · intro t ht
    have bd : ‖t‖ ≤ 1 := by simpa using ht
    let y := stretch a b t.1
    have hy : y ∈ Icc a b := stretch_in hab.le ((norm_fst_le t).trans bd)
    have H := G (clip y)
    have lo := H.1
    have hi := H.2.1
    change l y ∈ slice F.val (clip y).val at lo
    change u y ∈ slice F.val (clip y).val at hi
    rw [fix hy] at lo hi
    exact (face_slice F y).ordConnected.out lo hi (stretch_in (gap y).le ((norm_snd_le t).trans bd))
  · intro z hz
    obtain ⟨h₁,h₂⟩ := heights _ (Finset.mem_image_of_mem _ hz)
    have he := fix (show z.im ∈ Icc a b from ⟨h₁.le,h₂.le⟩)
    have hx := (G (clip z.im)).2.2.2 z hz he.symm
    change max |unStretch a b z.im| |unStretch (l z.im) (u z.im) z.re| < 1
    exact max_lt (unStretch_in ⟨h₁,h₂⟩) (unStretch_in hx)

end Benjamini

namespace Benjamini

open Set unitInterval

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def Drawing {N : Set Plane} (G : SimpleGraph N) : Prop :=
  ∃ arc : ∀ u v : N, G.Adj u v → I → Plane,
    (∀ (u v : N) (h : G.Adj u v),
      Topology.IsEmbedding (arc u v h) ∧
      arc u v h 0 = u.val ∧ arc u v h 1 = v.val ∧
      range (arc u v h) = range (arc v u h.symm) ∧
      ∀ x : N, x.val ∈ range (arc u v h) → x = u ∨ x = v) ∧
    ∀ (u v a b : N) (h : G.Adj u v) (h' : G.Adj a b),
      s(u, v) ≠ s(a, b) →
      ∀ z ∈ range (arc u v h) ∩ range (arc a b h'),
        (z = u.val ∨ z = v.val) ∧ (z = a.val ∨ z = b.val)

theorem trans_injective {E : Type*} [TopologicalSpace E] {a b c : E}
    (p : Path a b) (q : Path b c) (hp : Function.Injective p) (hq : Function.Injective q)
    (hmeet : ∀ i j, p i = q j → p i = b) : Function.Injective (p.trans q) := by
  intro i j hij
  rw [Path.trans_apply, Path.trans_apply] at hij
  split_ifs at hij with hi hj hj
  · have H := congrArg Subtype.val (hp hij)
    exact Subtype.ext (by dsimp at H; linarith)
  · have H := hmeet _ _ hij
    have H₁ := congrArg Subtype.val (hp (H.trans p.target.symm))
    have H₂ := congrArg Subtype.val (hq (hij.symm.trans (H.trans q.source.symm)))
    apply Subtype.ext
    dsimp at H₁ H₂
    linarith
  · have H := hmeet _ _ hij.symm
    have H₁ := congrArg Subtype.val (hp (H.trans p.target.symm))
    have H₂ := congrArg Subtype.val (hq (hij.trans (H.trans q.source.symm)))
    apply Subtype.ext
    dsimp at H₁ H₂
    linarith
  · have H := congrArg Subtype.val (hq hij)
    exact Subtype.ext (by dsimp at H; linarith)

end Benjamini

/- Enclose the starts of disjoint boundary tails in a disk. Keep each tail after its last exit, and connect the exit points to the disk center by radii. -/

namespace Benjamini

open Set Complex unitInterval

def Accessible (A : Set ℂ) (v : ℂ) : Prop :=
  v ∉ A ∧ ∀ U : Set ℂ, IsOpen U → v ∈ U →
    ∃ a ∈ A, ∃ t : Path a v, Function.Injective t ∧ range t ⊆ U ∧ ∀ s : I, s ≠ 1 → t s ∈ A

theorem last_exit (f : I → ℝ) (hf : Continuous f) (h₀ : f 0 < 1) (h₁ : 1 < f 1) :
    ∃ t : I, t < 1 ∧ f t = 1 ∧ ∀ s : I, t < s → 1 < f s := by
  let S := {t | f t = 1}
  have meet {a : I} (ha : f a ≤ 1) : ∃ t : I, a ≤ t ∧ f t = 1 := by
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc (show a ≤ 1 from a.2.2) hf.continuousOn
      (show (1:ℝ) ∈ Icc (f a) (f 1) from ⟨ha,h₁.le⟩)
    exact ⟨t,ht.1,he⟩
  have hn := meet h₀.le
  obtain ⟨t,ht,H⟩ := (isClosed_eq hf continuous_const).isCompact.exists_isMaxOn
    (show S.Nonempty from ⟨hn.choose,hn.choose_spec.2⟩) (f := id) continuous_id.continuousOn
  have ht' : f t = 1 := ht
  refine ⟨t,lt_of_le_of_ne (show t ≤ 1 from t.2.2) (by rintro rfl; linarith),ht',?_⟩
  intro s hs
  by_contra! h
  obtain ⟨q,hq,eq⟩ := meet h
  exact (not_le_of_gt (hs.trans_le hq)) (H (show q ∈ S from eq))

theorem comb_inj (a b : I) (h : a < b) : Function.Injective (Icc.convexComb a b) := by
  intro s t H
  have E := congrArg Subtype.val H
  change (1-(s:ℝ))*a+s*b = (1-(t:ℝ))*a+t*b at E
  have eq : ((s:ℝ)-t)*((b:ℝ)-a)=0 := by linarith only [E]
  exact Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (sub_ne_zero.mpr (show (a:ℝ) < b from h).ne')))

noncomputable def innerRay (e : (ℝ × ℝ) ≃ₜ ℂ) (z : ℂ) : Path (e 0) z where
  toFun t := e ((t : ℝ) • e.symm z)
  continuous_toFun := e.continuous.comp (continuous_subtype_val.smul continuous_const)
  source' := by simp
  target' := by simp

theorem innerRay_norm (e : (ℝ × ℝ) ≃ₜ ℂ) (z : ℂ) (h : ‖e.symm z‖ = 1) (t : I) :
    ‖e.symm (innerRay e z t)‖ = t.val := by
  change ‖e.symm (e _)‖ = _
  rw [e.symm_apply_apply,norm_smul,h,mul_one,Real.norm_eq_abs,abs_of_nonneg t.2.1]

theorem innerRay_collision (e : (ℝ × ℝ) ≃ₜ ℂ) {z w : ℂ} (hz : ‖e.symm z‖ = 1)
    (hw : ‖e.symm w‖ = 1) (hn : z ≠ w) {s t : I} (eq : innerRay e z s = innerRay e w t) :
    innerRay e z s = e 0 := by
  have R := congrArg (fun x => ‖e.symm x‖) eq
  simp only [innerRay_norm e z hz,innerRay_norm e w hw] at R
  obtain rfl : s=t := Subtype.ext R
  by_cases h : s.val = 0
  · have H : s=0 := Subtype.ext h
    simp [H]
  have E := e.injective eq
  have he := (smul_right_injective _ h) E
  exact (hn (e.symm.injective he)).elim

theorem face_spokes {p : Fin 3 → ℂ} (F : Face p) {ι : Type*} [Fintype ι]
    (v : ι → ℂ) (hv : Function.Injective v) (acc : ∀ i, Accessible F.val (v i)) :
    ∃ a ∈ F.val, ∃ s : ∀ i, Path a (v i),
      (∀ i, Function.Injective (s i) ∧ ∀ t : I, t ≠ 1 → s i t ∈ F.val) ∧
      ∀ i j, i ≠ j → ∀ z ∈ range (s i) ∩ range (s j), z = a := by
  classical
  obtain ⟨U,op,sep⟩ := (finite_range v).t2_separation
  choose start hstart tail tinj Utail intail using fun i => (acc i).2 (U (v i)) (op _).2 (op _).1
  have separate {i j : ι} (h : i ≠ j) {s t : I} : tail i s ≠ tail j t := by
    intro he
    exact (Set.disjoint_left.mp (sep (mem_range_self i) (mem_range_self j) (hv.ne h)))
      (Utail i (mem_range_self s)) (he.symm ▸ Utail j (mem_range_self t))
  obtain ⟨e,inside,startin⟩ := face_disk F (Finset.univ.image start) (by
    intro x hx; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx; exact hstart i)
  let r (z : ℂ) := ‖e.symm z‖
  have ball {z : ℂ} (hr : r z ≤ 1) : z ∈ F.val := by
    rw [← e.apply_symm_apply z]
    exact inside (by simpa only [Metric.mem_closedBall,dist_zero_right] using hr)
  have rend (i : ι) : 1 < r (v i) := lt_of_not_ge (fun H => (acc i).1 (ball H))
  choose cut ltcut oncut beyond using fun i => last_exit (fun t => r (tail i t))
    (continuous_norm.comp (e.symm.continuous.comp (tail i).continuous))
    (by simpa [r] using startin (start i) (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    (by simpa using rend i)
  let exitp (i : ι) := tail i (cut i)
  let trunk (i) := innerRay e (exitp i)
  let tip (i) : Path (exitp i) (v i) := ((tail i).subpath (cut i) 1).cast rfl (tail i).target.symm
  have nt (i) (t : I) : r (trunk i t) = t.val := innerRay_norm e _ (oncut i) t
  have ht (i) (s : I) : ∃ t : I, cut i ≤ t ∧ tip i s = tail i t := by
    exact ⟨Icc.convexComb (cut i) 1 s,Icc.le_convexComb (ltcut i).le s,rfl⟩
  have onTip {i s} (H : r (tip i s) ≤ 1) : tip i s = exitp i := by
    obtain ⟨t,hh,eq⟩ := ht i s
    rcases hh.eq_or_lt with E | E
    · simpa only [E,exitp] using eq
    · exact (not_lt_of_ge H (eq ▸ beyond i t E)).elim
  have et (i) : Function.Injective (tip i) := (tinj i).comp (comb_inj _ _ (ltcut i))
  have er (i) : Function.Injective (trunk i) := by
    intro s t eq
    exact Subtype.ext (by simpa only [nt] using congrArg r eq)
  let spoke (i) := (trunk i).trans (tip i)
  refine ⟨e 0,ball (by simp [r]),spoke,?_,?_⟩
  · intro i
    have ij : Function.Injective (spoke i) := trans_injective _ _ (er i) (et i) (by
      intro s t eq
      exact eq.trans (onTip (eq ▸ (nt i s ▸ s.2.2) : r (tip i t) ≤ 1)))
    refine ⟨ij,?_⟩
    intro t hn
    have H := mem_range_self (f := spoke i) t
    rw [show range (spoke i) = _ from Path.trans_range (trunk i) (tip i)] at H
    rcases H with ⟨s,h⟩ | ⟨s,h⟩
    · exact h ▸ ball ((nt i s).trans_le s.2.2)
    · obtain ⟨q,_,hq⟩ := ht i s
      rw [hq] at h
      by_cases endq : q=1
      · rw [endq,Path.target] at h
        exact (hn (ij (h.symm.trans (spoke i).target.symm))).elim
      exact h ▸ intail i q endq
  · intro i j hij z hz
    obtain ⟨A,B⟩ := hz
    rw [show range (spoke i) = _ from Path.trans_range (trunk i) (tip i)] at A
    rw [show range (spoke j) = _ from Path.trans_range (trunk j) (tip j)] at B
    have N : exitp i ≠ exitp j := separate hij
    rcases A with ⟨s,rfl⟩ | ⟨s,rfl⟩ <;> rcases B with ⟨t,H⟩ | ⟨t,H⟩
    · exact innerRay_collision e (oncut i) (oncut j) N H.symm
    · have R : r (tip j t) ≤ 1 := H ▸ (nt i s).trans_le s.2.2
      have E := onTip R
      have V : s.val = 1 := (nt i s).symm.trans (congrArg r (H.symm.trans E) |>.trans (oncut j))
      have K : s=1 := Subtype.ext V
      exact (N (by simpa [K] using H.symm.trans E)).elim
    · have R : r (tip i s) ≤ 1 := H ▸ (nt j t).trans_le t.2.2
      have E := onTip R
      have V : t.val = 1 := (nt j t).symm.trans (congrArg r (H.trans E) |>.trans (oncut i))
      have K : t=1 := Subtype.ext V
      exact (N (by simpa [K] using (H.trans E).symm)).elim
    · obtain ⟨t₁,_,E⟩ := ht i s
      obtain ⟨t₂,_,J⟩ := ht j t
      exact (separate hij (E.symm.trans (H.symm.trans J))).elim

end Benjamini

namespace Benjamini

open Set Complex unitInterval Filter
open scoped Topology

theorem accessible_right {U : Set ℂ} (g : ℝ → ℂ) (cont : Continuous g) (inj : Function.Injective g)
    {a b : ℝ} (hab : a < b) (ha : g a ∉ U) (h : ∀ t ∈ Ioo a b, g t ∈ U) :
    Accessible U (g a) := by
  refine ⟨ha,?_⟩
  intro V oV hv
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp (oV.preimage cont) a hv
  obtain ⟨m,ham,hmb⟩ := exists_between (lt_min hab (show a < a+ε by linarith))
  have small : m < a+ε := hmb.trans_le (min_le_right ..)
  have mb : m < b := hmb.trans_le (min_le_left ..)
  let f (t : I) := a + (1-(t:ℝ))*(m-a)
  let q : Path (g m) (g a) := {
    toFun := fun t => g (f t)
    continuous_toFun := cont.comp (by unfold f; fun_prop)
    source' := by simp [f]
    target' := by simp [f] }
  have lo (t : I) : a ≤ f t := by unfold f; nlinarith [mul_nonneg (sub_nonneg.mpr t.2.2) (sub_nonneg.mpr ham.le)]
  have up (t : I) : f t ≤ m := by unfold f; nlinarith [mul_nonneg t.2.1 (sub_nonneg.mpr ham.le)]
  refine ⟨g m,h m ⟨ham,mb⟩,q,?_,?_,?_⟩
  · intro s t H
    have eq := inj H
    change a+(1-(s:ℝ))*(m-a)=a+(1-(t:ℝ))*(m-a) at eq
    have M : ((s:ℝ)-t)*(m-a)=0 := by linarith only [eq]
    exact Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp M).resolve_right (sub_ne_zero.mpr ham.ne')))
  · rintro _ ⟨t,rfl⟩
    apply he
    change dist (f t) a < ε
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (lo t))]
    linarith [up t]
  · intro t ht
    apply h
    have tt : (t:ℝ) < 1 := lt_of_le_of_ne t.2.2 (fun H => ht (Subtype.ext H))
    exact ⟨by unfold f; nlinarith [mul_pos (sub_pos.mpr tt) (sub_pos.mpr ham)],(up t).trans_lt mb⟩

theorem accessible_left {U : Set ℂ} (g : ℝ → ℂ) (cont : Continuous g) (inj : Function.Injective g)
    {a b : ℝ} (hab : a < b) (hb : g b ∉ U) (h : ∀ t ∈ Ioo a b, g t ∈ U) :
    Accessible U (g b) := by
  have H := accessible_right (fun t => g (-t)) (cont.comp continuous_neg) (inj.comp neg_injective)
    (a := -b) (b := -a) (by linarith) (by simpa using hb) (fun t ht =>
      h (-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩)
  simpa using H

theorem switch_port {p : Fin 3 → ℂ} {F G : Face p} (ne : F ≠ G) (g : ℝ → ℂ)
    (c : Continuous g) (inj : Function.Injective g) {a b : ℝ} (ab : a < b)
    (ha : g a ∈ F.val) (hb : g b ∈ G.val)
    (left : ∀ t ∈ Icc a b, g t ∈ F.val → ∀ u ∈ Icc a t, g u ∈ F.val)
    (right : ∀ t ∈ Icc a b, g t ∈ G.val → ∀ u ∈ Icc t b, g u ∈ G.val)
    (dense : ∀ u v, a ≤ u → v ≤ b → u < v →
      ∃ s ∈ Ioo u v, g s ∈ F.val ∨ g s ∈ G.val) :
    ∃ t ∈ Ioo a b, Accessible F.val (g t) ∧ Accessible G.val (g t) := by
  let A := {t ∈ Icc a b | g t ∈ F.val}
  have ba : BddAbove A := ⟨b,fun _ h => h.1.2⟩
  have hn : A.Nonempty := ⟨a,⟨le_rfl,ab.le⟩,ha⟩
  let m := sSup A
  have small {t : ℝ} (ht : t < b) (H : g t ∈ F.val) : ∃ s, t < s ∧ s < b ∧ g s ∈ F.val := by
    have E := (c.continuousAt.eventually_mem ((face_open F).mem_nhds H)).and (eventually_lt_nhds ht)
    obtain ⟨s,h₁,h₂,h₃⟩ := E.exists_gt
    exact ⟨s,h₁,h₃,h₂⟩
  have am : a < m := by
    obtain ⟨s,hs,hsb,hF⟩ := small ab ha
    exact hs.trans_le (le_csSup ba (show s ∈ A from ⟨⟨hs.le,hsb.le⟩,hF⟩))
  have mb : m < b := by
    have E := (c.continuousAt.eventually_mem ((face_open G).mem_nhds hb)).and (eventually_gt_nhds ab)
    obtain ⟨s,hsb,hG,has⟩ := E.exists_lt
    apply lt_of_le_of_lt (csSup_le hn _) hsb
    intro t ht
    by_contra! h
    exact ne (face_unique (left t ht.1 ht.2 s ⟨has.le,h.le⟩) hG)
  have first (t : ℝ) (ht : t ∈ Ioo a m) : g t ∈ F.val := by
    obtain ⟨s,hs,hst⟩ := exists_lt_of_lt_csSup hn ht.2
    exact left _ hs.1 hs.2 _ ⟨ht.1.le,hst.le⟩
  have last (t : ℝ) (ht : t ∈ Ioo m b) : g t ∈ G.val := by
    obtain ⟨s,hs,hF|hG⟩ := dense m t am.le ht.2.le ht.1
    · have hA : s ∈ A := ⟨⟨am.le.trans hs.1.le,hs.2.le.trans ht.2.le⟩,hF⟩
      exact ((not_lt_of_ge (le_csSup ba hA)) hs.1).elim
    · exact right _ ⟨am.le.trans hs.1.le,hs.2.le.trans ht.2.le⟩ hG _ ⟨hs.2.le,ht.2.le⟩
  refine ⟨m,⟨am,mb⟩,accessible_left g c inj am ?_ first,accessible_right g c inj mb ?_ last⟩
  · intro hF
    obtain ⟨s,hms,hsb,hs⟩ := small mb hF
    exact ne (face_unique hs (last s ⟨hms,hsb⟩))
  · intro hG
    have E := (c.continuousAt.eventually_mem ((face_open G).mem_nhds hG)).and (eventually_gt_nhds am)
    obtain ⟨s,hsm,hs,has⟩ := E.exists_lt
    exact ne (face_unique (first s ⟨has,hsm⟩) hs)

end Benjamini

namespace Benjamini

open Set Finset Complex

theorem component_mem_of_closure {U : Set ℂ} (oU : IsOpen U) {z x : ℂ}
    (h : x ∈ closure (connectedComponentIn U z)) (hx : x ∈ U) :
    x ∈ connectedComponentIn U z := by
  obtain ⟨y,hy,hz⟩ := mem_closure_iff.mp h _ oU.connectedComponentIn (mem_connectedComponentIn hx)
  rw [connectedComponentIn_eq hz,← connectedComponentIn_eq hy]
  exact mem_connectedComponentIn hx

theorem layout_components {p : Fin 3 → ℂ} (hp : Function.Injective p) (L : Layout) (center : ℂ)
    {ι : Type*} [Fintype ι] (F : ι → Face p) (hinj : Function.Injective F)
    (win : ∀ i, (F i).val ⊆ Metric.closedBall center 16)
    (lay : ∀ i, ∃ K z, z ∈ L.bin p K ∧ (F i).val = connectedComponentIn (L.bin p K) z) :
    Fintype.card ι ≤ 1501^2 := by
  classical
  choose K z hz eq using lay
  let A (i) := (F i).val
  have B (i) : closure (A i) ⊆ Metric.closedBall center 16 := closure_minimal (win i) Metric.isClosed_closedBall
  refine region_bound A (fun i => face_open (F i)) (fun i => (isCompact_closedBall center 16).of_isClosed_subset
    isClosed_closure (B i)) ?_ 750 (fun z => (barrier L p center z)^2) (barrier_degree L p center).sq ?_ ?_
  · intro i j w hi hj
    exact hinj (face_unique (F := F i) (G := F j) hi hj)
  · intro i x hx hnot
    suffices h : barrier L p center x = 0 by simp [h]
    by_contra hn
    have sub : A i ⊆ L.bin p (K i) := by
      change (F i).val ⊆ _
      rw [eq i]
      apply connectedComponentIn_subset
    have H := bin_of_barrier_ne (closure_mono sub hx) (B i hx) hn
    rw [show A i = connectedComponentIn (L.bin p (K i)) (z i) from eq i] at hnot hx
    exact hnot (component_mem_of_closure (bin_open L p (K i)) hx H)
  · intro i
    obtain ⟨w,hw,hA⟩ := (dense_ordinary p hp).exists_mem_open (face_open (F i)) (face_nonempty (F i))
    exact ⟨w,hA,sq_pos_of_ne_zero (barrier_nonzero L hw center)⟩

def Layout.key (L : Layout) := (L.order,L.neg)

theorem Layout.key_inj : Function.Injective Layout.key := by
  rintro ⟨a,b,_,_⟩ ⟨c,d,_,_⟩ h
  change (a,b) = (c,d) at h
  cases h
  rfl

theorem finite_face_window {p : Fin 3 → ℂ} (hp : Function.Injective p) (center : ℂ)
    {ι : Type*} [Fintype ι] (F : ι → Face p) (hinj : Function.Injective F)
    (win : ∀ i, (F i).val ⊆ Metric.closedBall center 16) :
    Fintype.card ι ≤ 8651523840 := by
  classical
  let _ : Fintype Layout := Fintype.ofInjective _ Layout.key_inj
  have hcard : Fintype.card Layout ≤ 3840 := by
    refine (Fintype.card_le_of_injective _ Layout.key_inj).trans ?_
    change Fintype.card ((Fin 5 ≃ SourceAxis) × (SourceAxis → Bool)) ≤ 3840
    rw [Fintype.card_prod,Fintype.card_equiv (Fintype.equivFinOfCardEq (by decide : Fintype.card SourceAxis = 5)).symm]
    decide
  choose L K z hz eq using fun i => (F i).property
  have fiber (l : Layout) : Fintype.card {i // L i = l} ≤ 1501^2 := by
    refine layout_components hp l center (fun i : {j // L j = l} => F i.val) (fun _ _ h => Subtype.ext (hinj h)) (fun i => win i.val) ?_
    rintro ⟨j,hj⟩
    subst l
    exact ⟨K j,z j,hz j,eq j⟩
  calc
    Fintype.card ι = ∑ l : Layout, Fintype.card {i // L i = l} := by
      rw [← Fintype.card_sigma,Fintype.card_congr (Equiv.sigmaFiberEquiv L)]
    _ ≤ ∑ _l : Layout, 1501^2 := Finset.sum_le_sum (fun l _ => fiber l)
    _ ≤ 8651523840 := by simp; omega

theorem face_window {p : Fin 3 → ℂ} (hp : Function.Injective p) (c : ℂ) :
    {F : Face p | F.val ⊆ Metric.closedBall c 16}.encard ≤ (8651523840 : ℕ) := by
  classical
  let S := {F : Face p | F.val ⊆ Metric.closedBall c 16}
  change S.encard ≤ _
  by_contra! h
  have hi := ENat.natCast_add_one_le_iff.mpr h
  obtain ⟨T,ht,hcard⟩ := Set.exists_subset_encard_eq hi
  have hc : T.encard = ((8651523841 : ℕ) : ℕ∞) := hcard
  let _ := (Set.finite_of_encard_eq_coe hc).fintype
  have H := finite_face_window hp c (fun i : T => i.val) Subtype.val_injective (fun i => ht i.property)
  rw [Set.encard_eq_coe_toFinset_card,Set.toFinset_card] at hc
  exact_mod_cast (show Fintype.card T ≠ 8651523841 by omega) (ENat.natCast_inj.mp hc)

theorem adjacent_faces_bound {p : Fin 3 → ℂ} (hp : Function.Injective p) (F : Face p) :
    {A : Face p | (closure A.val ∩ closure F.val).Nonempty}.encard ≤ (8651523840 : ℕ) := by
  apply (Set.encard_le_encard _).trans (face_window hp (facePoint F))
  intro A h x hx
  obtain ⟨z,hz,hF⟩ := h
  have ball (A : Face p) (w : ℂ) (hw : w ∈ A.val) :
      closure A.val ⊆ Metric.closedBall w 8 := closure_minimal (fun y hy => face_diameter A hy hw) Metric.isClosed_closedBall
  have H := ball A x hx hz
  have J := ball F (facePoint F) (face_nonempty F).choose_spec hF
  rw [Metric.mem_closedBall,dist_comm] at H
  exact (dist_triangle x z (facePoint F)).trans (by change dist z (facePoint F) ≤ 8 at J; linarith)

end Benjamini

namespace Benjamini

open Set Complex

theorem Accessible.mem_closure {A : Set ℂ} {v : ℂ} (h : Accessible A v) : v ∈ closure A := by
  apply mem_closure_iff.mpr
  intro U hU hmem
  obtain ⟨x,hx,t,_,ht,_⟩ := h.2 U hU hmem
  exact ⟨x,ht ⟨0,t.source⟩,hx⟩

abbrev Vertex (p : Fin 3 → ℂ) := Fin 3 ⊕ Face p

def ports {p : Fin 3 → ℂ} (F G : Face p) : Set ℂ :=
  {z | Accessible F.val z ∧ Accessible G.val z ∧ z ∉ range p}

theorem ports_symm {p : Fin 3 → ℂ} (F G : Face p) : ports F G = ports G F := by
  ext z
  exact ⟨fun ⟨h,k,v⟩ => ⟨k,h,v⟩,fun ⟨h,k,v⟩ => ⟨k,h,v⟩⟩

def coarseAdj (p : Fin 3 → ℂ) : Vertex p → Vertex p → Prop
  | .inl _, .inl _ => False
  | .inl i, .inr F | .inr F, .inl i => Accessible F.val (p i)
  | .inr F, .inr G => F ≠ G ∧ (ports F G).Infinite

def coarseGraph (p : Fin 3 → ℂ) : SimpleGraph (Vertex p) where
  Adj := coarseAdj p
  symm := by
    constructor
    rintro (i|F) (j|G) h
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm,ports_symm F G ▸ h.2⟩
  loopless := ⟨by rintro (i|F) h; exact h; exact h.1 rfl⟩

theorem closure_contact {p : Fin 3 → ℂ} {F G : Face p} (h : (coarseGraph p).Adj (.inr F) (.inr G)) :
    (closure F.val ∩ closure G.val).Nonempty := by
  obtain ⟨z,hz⟩ := h.2.nonempty
  exact ⟨z,hz.1.mem_closure,hz.2.1.mem_closure⟩

theorem coarse_degree {p : Fin 3 → ℂ} (hp : Function.Injective p) (v : Vertex p) :
    ((coarseGraph p).neighborSet v).encard ≤ (8651523843 : ℕ) := by
  classical
  have B (s : Set (Face p)) (hs : s.encard ≤ (8651523840 : ℕ))
      (h : (coarseGraph p).neighborSet v ⊆ Set.range Sum.inl ∪ (Sum.inr '' s)) :
      ((coarseGraph p).neighborSet v).encard ≤ (8651523843 : ℕ) := by
    have H₁ : (Set.range (Sum.inl : Fin 3 → Vertex p)).encard ≤ 3 := by
      rw [← Set.image_univ]
      exact (Set.encard_image_le _ _).trans (by simp [Set.encard_eq_coe_toFinset_card])
    calc
      _ ≤ _ := Set.encard_le_encard h
      _ ≤ _ := Set.encard_union_le _ _
      _ ≤ 3 + ((8651523840 : ℕ) : ℕ∞) := add_le_add H₁ ((Set.encard_image_le _ _).trans hs)
      _ = _ := by norm_num
  cases v with
  | inl i =>
    apply B {F | F.val ⊆ Metric.closedBall (p i) 16} (face_window hp _)
    rintro (j|F) hv
    · exact Or.inl ⟨j,rfl⟩
    refine Or.inr ⟨F,?_,rfl⟩
    have H : p i ∈ closure F.val := (show Accessible F.val (p i) from hv).mem_closure
    intro w hw
    have W : closure F.val ⊆ Metric.closedBall w 8 := closure_minimal
      (fun z hz => face_diameter F hz hw) Metric.isClosed_closedBall
    have hdist : dist (p i) w ≤ 8 := W H
    rw [Metric.mem_closedBall,dist_comm]
    linarith
  | inr F =>
    apply B _ (adjacent_faces_bound hp F)
    rintro (i|G) hv
    · exact Or.inl ⟨i,rfl⟩
    exact Or.inr ⟨G,closure_contact (show (coarseGraph p).Adj (.inr F) (.inr G) from hv).symm,rfl⟩

end Benjamini

namespace Benjamini

open Set Complex unitInterval

theorem distinct_ports {ι X : Type*} [Countable ι] [Nonempty X] (S : ι → Set X)
    (inf : ∀ i, (S i).Infinite) : ∃ f : ι → X, Function.Injective f ∧ ∀ i, f i ∈ S i := by
  classical
  obtain ⟨index,hinj⟩ := Countable.exists_injective_nat ι
  choose select hs fresh using fun i (T : Finset X) => (inf i).exists_notMem_finset T
  let pick (n : ℕ) (T : Finset X) := if h : ∃ i, index i=n then select h.choose T else Classical.arbitrary X
  have E (i) (T) : pick (index i) T = select i T := by
    have H : ∃ j, index j = index i := ⟨i,rfl⟩
    simp [pick,H,hinj H.choose_spec]
  let used : ℕ → Finset X := Nat.rec ∅ (fun n T => insert (pick n T) T)
  have succ (n) : used (n+1) = insert (pick n (used n)) (used n) := rfl
  have mono : Monotone used := monotone_nat_of_le_succ (fun n => by rw [succ]; exact Finset.subset_insert ..)
  let f (i) := pick (index i) (used (index i))
  have distinct (i j) (hlt : index i < index j) : f i ≠ f j := by
    have H : f i ∈ used (index i+1) := by rw [succ]; exact Finset.mem_insert_self ..
    have J := mono (Nat.succ_le_of_lt hlt) H
    intro he
    rw [he] at J
    change pick (index j) (used (index j)) ∈ used (index j) at J
    rw [E] at J
    exact fresh j _ J
  refine ⟨f,?_,fun i => by simpa only [f,E] using hs i (used (index i))⟩
  intro i j he
  rcases lt_trichotomy (index i) (index j) with H|H|H
  · exact (distinct _ _ H he).elim
  · exact hinj H
  · exact (distinct _ _ H he.symm).elim

noncomputable def edgePorts {p : Fin 3 → ℂ} : Sym2 (Face p) → Set ℂ := Sym2.lift ⟨ports,ports_symm⟩

theorem port_assignment (p : Fin 3 → ℂ) : ∃ q : Sym2 (Face p) → ℂ,
    (∀ e, (edgePorts e).Infinite → q e ∈ edgePorts e) ∧
    ∀ e f, (edgePorts e).Infinite → (edgePorts f).Infinite → q e=q f → e=f := by
  classical
  have disj : Pairwise (fun i j : Face p => Disjoint i.val j.val) :=
    fun _ _ h => Set.disjoint_left.mpr (fun _ A B => h (face_unique A B))
  let _ : Countable (Face p) := disj.countable_of_isOpen_disjoint face_open face_nonempty
  let T := {e : Sym2 (Face p) // (edgePorts e).Infinite}
  obtain ⟨f,H,K⟩ := distinct_ports (fun t : T => edgePorts t.val) (fun t => t.property)
  let q (e : Sym2 (Face p)) := if h : (edgePorts e).Infinite then f ⟨e,h⟩ else 0
  refine ⟨q,fun e h => by simpa [q,h] using K ⟨e,h⟩,?_⟩
  intro e g he hg eq
  have E : f (⟨e,he⟩ : T) = f ⟨g,hg⟩ := by simpa [q,he,hg] using eq
  exact congrArg Subtype.val (H E)

def gate {p : Fin 3 → ℂ} (q : Sym2 (Face p) → ℂ) (F : Face p) : Vertex p → ℂ
  | .inl i => p i
  | .inr G => q s(F,G)

structure SpokeSystem (p : Fin 3 → ℂ) where
  port : Sym2 (Face p) → ℂ
  port_mem : ∀ {F G : Face p}, (ports F G).Infinite → port s(F,G) ∈ ports F G
  port_inj : ∀ {F G A B : Face p}, (ports F G).Infinite → (ports A B).Infinite →
    port s(F,G) = port s(A,B) → s(F,G) = s(A,B)
  center : Face p → ℂ
  center_mem : ∀ F, center F ∈ F.val
  spoke : ∀ F u, (coarseGraph p).Adj (.inr F) u → Path (center F) (gate port F u)
  embedded : ∀ F u h, Function.Injective (spoke F u h)
  inside : ∀ F u h (t : I), t ≠ 1 → spoke F u h t ∈ F.val
  meet : ∀ F u v h k, u ≠ v → ∀ z ∈ range (spoke F u h) ∩ range (spoke F v k), z = center F

theorem spokes_exist {p : Fin 3 → ℂ} (hp : Function.Injective p) : Nonempty (SpokeSystem p) := by
  classical
  obtain ⟨q,Q,Iq⟩ := port_assignment p
  let N (F : Face p) := (coarseGraph p).neighborSet (.inr F)
  have ft (F) : (N F).Finite := Set.finite_of_encard_le_coe (coarse_degree hp (.inr F))
  have A (F : Face p) (u : N F) : Accessible F.val (gate q F u.val) := by
    rcases u with ⟨i|G,h⟩
    · exact h
    · exact (show q s(F,G) ∈ ports F G from Q s(F,G) h.2).1
  have inj (F : Face p) : Function.Injective (fun u : N F => gate q F u.val) := by
    rintro ⟨i|G,h⟩ ⟨j|B,k⟩ eq <;> apply Subtype.ext
    · exact congrArg Sum.inl (hp eq)
    · exact ((show q s(F,B) ∈ ports F B from Q s(F,B) k.2).2.2 ⟨i,eq⟩).elim
    · exact ((show q s(F,G) ∈ ports F G from Q s(F,G) h.2).2.2 ⟨j,eq.symm⟩).elim
    · have he := Iq s(F,G) s(F,B) h.2 k.2 eq
      have hh : (F,G) = (F,B) ∨ (F,G) = (F,B).swap := Sym2.mk_eq_mk_iff.mp he
      grind
  have S F := @face_spokes p F (N F) (ft F).fintype (fun u : N F => gate q F u.val) (inj F) (A F)
  choose c hc s H M using S
  exact ⟨⟨q,fun {F G} h => Q s(F,G) h,fun {F G A B} h k eq => Iq s(F,G) s(A,B) h k eq,
    c,hc,fun F u h => s F ⟨u,h⟩,fun F u h => (H F ⟨u,h⟩).1,
    fun F u h => (H F ⟨u,h⟩).2,
    fun F u v h k ne => M F ⟨u,h⟩ ⟨v,k⟩ (fun e => ne (congrArg Subtype.val e))⟩⟩

theorem source_outside {p : Fin 3 → ℂ} (i : Fin 3) (F : Face p) : p i ∉ F.val := by
  obtain ⟨L,K,z,_,E⟩ := F.property
  rw [E]
  intro hx
  have H := (connectedComponentIn_subset _ _ hx).1
  let k := L.order.symm (Sum.inl i)
  have hz : (L.feature p k.val).direction.atPoint (p i) = 0 := by
    simp only [Layout.feature,dif_pos k.isLt,Fin.eta,show L.order k = Sum.inl i from L.order.apply_symm_apply _]
    cases L.neg (Sum.inl i) <;> simp [signedFeature,Feature.direction,Direction.atPoint]
  have hk : 0 < k.val := by
    by_contra! h
    have h₁ : k=0 := Fin.ext (by omega)
    have h₂ : L.order k = Sum.inl i := L.order.apply_symm_apply _
    rw [h₁,L.start] at h₂
    contradiction
  have h := H 0 k.val hk k.isLt
  change 0 < det _ ((L.feature p k.val).direction.atPoint (p i)) at h
  simp [hz,det] at h

end Benjamini

/- Only finitely many faces occur in a bounded window. Visiting a face is an open condition on the ray endpoint. Shrinking the target neighborhood stabilizes all visits and a sample time for each face. -/

namespace Benjamini

open Set Complex Filter
open scoped Topology

def visited {p : Fin 3 → ℂ} (o w : ℂ) : Set (Face p) :=
  {F | ∃ t ∈ Ioc (0:ℝ) 1, atTime o w t ∈ F.val}

theorem visited_open {p : Fin 3 → ℂ} (o : ℂ) (F : Face p) : IsOpen {w | F ∈ visited o w} := by
  rw [isOpen_iff_mem_nhds]
  rintro w ⟨t,ht,H⟩
  have C : Continuous (fun w => atTime o w t) := by unfold atTime ray; fun_prop
  exact (C.continuousAt.eventually_mem ((face_open F).mem_nhds H)).mono (fun _ hw => ⟨t,ht,hw⟩)

theorem compact_faces {p : Fin 3 → ℂ} (hp : Function.Injective p) (o : ℂ) (R : ℝ) :
    ∃ S : Finset (Face p), ∀ w, dist w o ≤ R → visited (p := p) o w ⊆ (S : Set (Face p)) := by
  classical
  obtain ⟨c,H⟩ := (isCompact_closedBall o R).elim_finite_subcover (fun z : ℂ => Metric.ball z 1)
    (fun _ => Metric.isOpen_ball) (by intro z _; exact mem_iUnion.mpr ⟨z,Metric.mem_ball_self (by norm_num)⟩)
  let W z := {F : Face p | F.val ⊆ Metric.closedBall z 16}
  have ft (z) : (W z).Finite := Set.finite_of_encard_le_coe (face_window hp z)
  refine ⟨c.biUnion (fun z => (ft z).toFinset),?_⟩
  intro w hw F hf
  obtain ⟨t,ht,hm⟩ := hf
  let z := atTime o w t
  have hz : z ∈ Metric.closedBall o R := by
    change dist (atTime o w t) o ≤ R
    rw [atTime_dist,abs_of_pos ht.1]
    exact (mul_le_of_le_one_left dist_nonneg ht.2).trans hw
  obtain ⟨v,hv⟩ := mem_iUnion.mp (H hz)
  obtain ⟨hc,hd⟩ := mem_iUnion.mp hv
  apply Finset.mem_biUnion.mpr
  refine ⟨v,hc,(ft v).mem_toFinset.mpr ?_⟩
  intro x hx
  have B := face_diameter F hx hm
  have hd' : dist z v < 1 := hd
  exact (dist_triangle x z v).trans (by change dist x z ≤ 8 at B; linarith)

theorem uniform_open_patch {X α : Type*} [TopologicalSpace X] (S : Finset α)
    (f : α → Set X) (ofn : ∀ i, IsOpen (f i)) {U : Set X} (oU : IsOpen U) (hne : U.Nonempty) :
    ∃ V ⊆ U, IsOpen V ∧ V.Nonempty ∧ ∀ i ∈ S, V ⊆ f i ∨ Disjoint V (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨U,subset_rfl,oU,hne,by simp⟩
  | insert j s _ ih =>
    obtain ⟨V,hV,oV,nV,H⟩ := ih
    by_cases h : (V ∩ f j).Nonempty
    · refine ⟨V ∩ f j,inter_subset_left.trans hV,oV.inter (ofn j),h,?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact Or.inl inter_subset_right
      exact (H i hi).imp (fun K => inter_subset_left.trans K) (fun K => K.mono_left inter_subset_left)
    · refine ⟨V,hV,oV,nV,?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact Or.inr (Set.disjoint_left.mpr (fun x hx hy => h ⟨x,hx,hy⟩))
      exact H i hi

structure Stable {p : Fin 3 → ℂ} (i : Fin 3) (F : Face p) where
  target : ℂ
  region : Set ℂ
  openRegion : IsOpen region
  target_mem : target ∈ region
  inFace : region ⊆ F.val
  faces : Finset (Face p)
  occurs : ∀ w ∈ region, visited (p := p) (p i) w = (faces : Set (Face p))
  time : {A // A ∈ faces} → ℝ
  positive : ∀ A, time A ∈ Ioc (0:ℝ) 1
  sample : ∀ w ∈ region, ∀ A, atTime (p i) w (time A) ∈ A.val.val

theorem stable_exists {p : Fin 3 → ℂ} (hp : Function.Injective p) (i : Fin 3) (F : Face p) :
    Nonempty (Stable i F) := by
  classical
  let o := p i
  let y := facePoint F
  let U := F.val ∩ Metric.ball y 1
  have oU : IsOpen U := (face_open F).inter Metric.isOpen_ball
  have hU : U.Nonempty := ⟨y,(face_nonempty F).choose_spec,Metric.mem_ball_self (by norm_num)⟩
  obtain ⟨S,hs⟩ := compact_faces hp o (1+dist y o)
  have bound {w : ℂ} (hw : w∈U) : visited (p := p) o w ⊆ (S : Set (Face p)) :=
    hs _ ((dist_triangle w y o).trans (by linarith [show dist w y < 1 from hw.2]))
  obtain ⟨V,VU,oV,nV,pattern⟩ := uniform_open_patch S (fun A => {w | A ∈ visited o w})
    (visited_open o) oU hU
  obtain ⟨w,hw⟩ := nV
  let T := S.filter (fun A => A ∈ visited o w)
  have visits {w'} (hw' : w'∈V) : visited (p := p) o w' = (T : Set (Face p)) := by
    ext A
    constructor
    · intro H
      have ha := bound (VU hw') H
      rcases pattern A ha with all | no
      · exact Finset.mem_filter.mpr ⟨ha,all hw⟩
      exact (Set.disjoint_left.mp no hw' H).elim
    · intro ht
      obtain ⟨Ain,Aocc⟩ := Finset.mem_filter.mp ht
      rcases pattern A Ain with all | no
      · exact all hw'
      exact (Set.disjoint_left.mp no hw Aocc).elim
  have th (A : {A // A ∈ T}) : A.val ∈ visited o w := by rw [visits hw]; exact A.property
  choose time ht sample using th
  let W := V ∩ ⋂ A : {A // A ∈ T}, (fun w => atTime o w (time A)) ⁻¹' A.val.val
  have oW : IsOpen W := oV.inter (isOpen_iInter_of_finite (fun A => (face_open A.val).preimage
    (by unfold atTime ray; fun_prop)))
  exact ⟨⟨w,W,oW,⟨hw,mem_iInter.mpr sample⟩,(inter_subset_left.trans VU).trans inter_subset_left,
    T,fun _ h => visits h.1,time,ht,fun _ h A => mem_iInter.mp h.2 A⟩⟩

namespace Stable

variable {p : Fin 3 → ℂ} {i : Fin 3} {F : Face p} (S : Stable i F)
abbrev Hit := {A // A ∈ S.faces}

theorem final_hit : F ∈ S.faces := by
  have H : F ∈ visited (p i) S.target := ⟨1,by simp,by simpa only [atTime_one] using S.inFace S.target_mem⟩
  rw [S.occurs _ S.target_mem] at H
  exact H

theorem between {w : ℂ} (hw : w ∈ S.region) (A B : S.Hit) (adj :
    ∀ K : S.Hit, S.time A < S.time K → S.time K < S.time B → False)
    {t : ℝ} (ht : t ∈ Ioo (S.time A) (S.time B)) {K : Face p}
    (hit : atTime (p i) w t ∈ K.val) : K = A.val ∨ K = B.val := by
  have hwo : w ≠ p i := fun e => source_outside i F (e ▸ S.inFace hw)
  have htime := S.positive
  have Kmem : K ∈ visited (p i) w := ⟨t,⟨(htime A).1.trans ht.1,ht.2.le.trans (htime B).2⟩,hit⟩
  rw [S.occurs _ hw] at Kmem
  let K' : S.Hit := ⟨K,Kmem⟩
  rcases le_or_gt (S.time K') (S.time A) with l | l
  · have H := face_ray_convex K i hwo (htime K').1.le (S.sample _ hw K') hit _ ⟨l,ht.1.le⟩
    exact Or.inl (face_unique H (S.sample _ hw A))
  have r : S.time B ≤ S.time K' := le_of_not_gt (adj K' l)
  have H := face_ray_convex K i hwo ((htime A).1.trans ht.1).le hit (S.sample _ hw K') _ ⟨ht.2.le,r⟩
  exact Or.inr (face_unique H (S.sample _ hw B))

end Stable
end Benjamini

/- Two successive sampled faces have an accessible common boundary point. Perturbing the ray inside the stable neighborhood avoids any prescribed finite set of points, giving infinitely many choices of port. -/

namespace Benjamini

open Set Complex

theorem atTime_inj {o w : ℂ} (hn : w ≠ o) : Function.Injective (atTime o w) := by
  intro t s h
  change o + t • (w-o) = o + s • (w-o) at h
  have E := add_left_cancel h
  exact smul_left_injective ℝ (sub_ne_zero.mpr hn) E

theorem avoid_finite_ports {p : Fin 3 → ℂ} (hp : Function.Injective p) (o : ℂ) (s : Finset ℂ)
    {U : Set ℂ} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ w ∈ U, Ordinary p w ∧ ∀ t : ℝ, 0 < t → atTime o w t ∉ s := by
  classical
  let V (z : ℂ) : Set ℂ := if z=o then {w | w ≠ o} else {w | det (w-o) (z-o) ≠ 0}
  have O (z) : IsOpen (V z) := by
    unfold V
    split
    · exact isOpen_ne
    apply isOpen_ne_fun _ continuous_const
    unfold det
    fun_prop
  have D (z) : Dense (V z) := by
    unfold V
    split <;> rename_i eq
    · exact dense_compl_singleton o
    let f : Direction := ⟨1,-o⟩
    let g : Direction := ⟨0,z-o⟩
    have H (w : ℂ) : det (f.atPoint w) (g.atPoint w) = det (w-o) (z-o) := by simp [f,g,Direction.atPoint,sub_eq_add_neg]
    have hn := Complex.normSq_pos.mpr (sub_ne_zero.mpr eq)
    apply (dense_off_seam f g ?_).mono (by intro w h; simpa only [H] using h)
    refine ⟨o + Complex.I*(z-o),?_⟩
    rw [H]
    simp [det,Complex.mul_re,Complex.mul_im,Complex.normSq_apply] at hn ⊢
    nlinarith
  let W := ⋂ z : {z // z ∈ s}, V z.val
  have ow : IsOpen W := isOpen_iInter_of_finite (fun z => O z.val)
  have dw : Dense W := dense_iInter_of_isOpen (fun z => O z.val) (fun z => D z.val)
  obtain ⟨w,⟨hw,ord⟩,hu⟩ := (dw.inter_of_isOpen_left (dense_ordinary p hp) ow).exists_mem_open hU hne
  refine ⟨w,hu,ord,?_⟩
  intro t ht hs
  have v := mem_iInter.mp hw (⟨atTime o w t,hs⟩ : {z // z ∈ s})
  have he : atTime o w t - o = t • (w-o) := by simp [atTime,ray]
  by_cases eq : atTime o w t = o
  · have ne : w ≠ o := by simpa only [V,if_pos eq,mem_ofPred_eq] using v
    rw [eq,sub_self] at he
    exact (smul_ne_zero ht.ne' (sub_ne_zero.mpr ne)) he.symm
  · have N : det (w-o) (atTime o w t-o) ≠ 0 := by simpa only [V,if_neg eq,mem_ofPred_eq] using v
    apply N
    rw [he]
    simp [det,Complex.real_smul,Complex.mul_re,Complex.mul_im]
    ring

namespace Stable

variable {p : Fin 3 → ℂ} {i : Fin 3} {F : Face p} (S : Stable i F)

theorem first_edge (hp : Function.Injective p) (A : S.Hit) (first : ∀ B : S.Hit, S.time A ≤ S.time B) :
    (coarseGraph p).Adj (.inl i) (.inr A.val) := by
  classical
  obtain ⟨w,ow,hw⟩ := (dense_ordinary p hp).exists_mem_open S.openRegion ⟨S.target,S.target_mem⟩
  have hwo : w ≠ p i := fun e => source_outside i F (e ▸ S.inFace hw)
  obtain ⟨_,events⟩ := finite_ray_events (p := p) (p i) (dist w (p i))
  obtain ⟨E,_,he⟩ := events w ow le_rfl
  have no0 : (0:ℝ) ∈ (↑(E.erase 0) : Set ℝ)ᶜ := by simp
  obtain ⟨ε,pos,ball⟩ := Metric.isOpen_iff.mp (E.erase 0).finite_toSet.isClosed.isOpen_compl 0 no0
  let b := min ε (S.time A)
  have hb : 0 < b := lt_min pos (S.positive A).1
  let g := atTime (p i) w
  have C : Continuous g := by unfold g atTime ray; fun_prop
  change Accessible A.val.val (p i)
  rw [← atTime_zero (p i) w]
  apply accessible_right g C (atTime_inj hwo) hb
  · simpa only [g,atTime_zero] using source_outside i A.val
  intro t ht
  have hn : t ∉ E := by
    intro htE
    have H := ball (show t ∈ Metric.ball 0 ε by
      rw [Metric.mem_ball, Real.dist_eq,sub_zero,abs_of_pos ht.1]
      exact ht.2.trans_le (min_le_left ..))
    exact H (Finset.mem_erase.mpr ⟨ht.1.ne',htE⟩)
  have hta : t < S.time A := ht.2.trans_le (min_le_right ..)
  have ht1 := hta.le.trans (S.positive A).2
  obtain ⟨L,K,H⟩ := bin_cover (he t ⟨ht.1.le,ht1⟩ hn).1 (he t ⟨ht.1.le,ht1⟩ hn).2
  let B : Face p := ⟨connectedComponentIn (L.bin p K) (g t),L,K,g t,H,rfl⟩
  have Bmem : g t ∈ B.val := mem_connectedComponentIn H
  have hit : B ∈ visited (p i) w := ⟨t,⟨ht.1,ht1⟩,Bmem⟩
  rw [S.occurs w hw] at hit
  let B' : S.Hit := ⟨B,hit⟩
  have G := face_ray_convex B i hwo ht.1.le Bmem (S.sample _ hw B') _ ⟨hta.le,first B'⟩
  exact (face_unique G (S.sample _ hw A)) ▸ Bmem

theorem consecutive_edge (hp : Function.Injective p) (A B : S.Hit) (lt : S.time A < S.time B)
    (adj : ∀ K : S.Hit, S.time A < S.time K → S.time K < S.time B → False) :
    (coarseGraph p).Adj (.inr A.val) (.inr B.val) := by
  classical
  have ne : A.val ≠ B.val := fun H => lt.ne (congrArg S.time (Subtype.ext H))
  refine ⟨ne,?_⟩
  intro finite
  let bad := finite.toFinset ∪ Finset.univ.image p
  obtain ⟨w,hw,ow,avoid⟩ := avoid_finite_ports hp (p i) bad S.openRegion ⟨S.target,S.target_mem⟩
  have hwo : w ≠ p i := fun e => source_outside i F (e ▸ S.inFace hw)
  obtain ⟨_,events⟩ := finite_ray_events (p := p) (p i) (dist w (p i))
  obtain ⟨E,_,he⟩ := events w ow le_rfl
  let g := atTime (p i) w
  have C : Continuous g := by unfold g atTime ray; fun_prop
  obtain ⟨t,tab,a,b⟩ := switch_port ne g C (atTime_inj hwo) lt (S.sample _ hw A) (S.sample _ hw B)
    (fun s ts hs u tu => face_ray_convex A.val i hwo (S.positive A).1.le (S.sample _ hw A) hs _ tu)
    (fun s ts hs u tu => face_ray_convex B.val i hwo ((S.positive A).1.le.trans ts.1) hs (S.sample _ hw B) _ tu)
    (by
      intro u v au vb uv
      obtain ⟨s,hs,nE⟩ := (Set.Ioo_infinite uv).exists_notMem_finset E
      have hsa := au.trans_lt hs.1
      have hsb := hs.2.trans_le vb
      have ord := he s ⟨(S.positive A).1.le.trans hsa.le,hsb.le.trans (S.positive B).2⟩ nE
      obtain ⟨L,K,H⟩ := bin_cover ord.1 ord.2
      let V : Face p := ⟨connectedComponentIn (L.bin p K) (g s),L,K,g s,H,rfl⟩
      have hit : g s ∈ V.val := mem_connectedComponentIn H
      refine ⟨s,hs,?_⟩
      rcases S.between hw A B adj ⟨hsa,hsb⟩ hit with eq | eq
      · exact Or.inl (eq ▸ hit)
      · exact Or.inr (eq ▸ hit))
  have no := avoid t ((S.positive A).1.trans tab.1)
  have notSrc : g t ∉ range p := by
    rintro ⟨j,hj⟩
    apply no
    apply Finset.mem_union.mpr
    exact Or.inr (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj⟩)
  have hit : g t ∈ ports A.val B.val := ⟨a,b,notSrc⟩
  exact no (Finset.mem_union.mpr (Or.inl (finite.mem_toFinset.mpr hit)))

end Stable
end Benjamini

namespace Benjamini

open Set Complex Finset

noncomputable def Face.layout {p : Fin 3 → ℂ} (F : Face p) : Layout := F.property.choose
noncomputable def Face.labels {p : Fin 3 → ℂ} (F : Face p) : ℕ → ℤ := F.property.choose_spec.choose

theorem Face.represents {p : Fin 3 → ℂ} (F : Face p) :
    ∃ z ∈ F.layout.bin p F.labels, F.val = connectedComponentIn (F.layout.bin p F.labels) z :=
  F.property.choose_spec.choose_spec

theorem Face.in_bin {p : Fin 3 → ℂ} (F : Face p) : F.val ⊆ F.layout.bin p F.labels := by
  obtain ⟨z,_,he⟩ := F.represents
  rw [he]
  apply connectedComponentIn_subset

theorem closed_labels {p : Fin 3 → ℂ} (F : Face p) {z : ℂ} (hz : z ∈ closure F.val) {j : ℕ} (hj : j<5) :
    (F.labels j : ℝ) ≤ F.layout.gap p z j ∧ F.layout.gap p z j ≤ (F.labels j : ℝ)+1 := by
  have C : Continuous (fun w => F.layout.gap p w j) :=
    ((Feature.continuous _).sub (Feature.continuous _)).div_const 2
  exact closure_minimal (t := (fun w => F.layout.gap p w j) ⁻¹' Set.Icc (F.labels j : ℝ) (F.labels j+1))
    (fun w (hw : w ∈ F.val) => ⟨((F.in_bin hw).2 j hj).1.le,((F.in_bin hw).2 j hj).2.le⟩)
    (isClosed_Icc.preimage C) hz

noncomputable def polarity (L : Layout) (i : Fin 3) : ℝ := if L.neg (.inl i) then -1 else 1

noncomputable def facePotential {p : Fin 3 → ℂ} (F : Face p) (i : Fin 3) : ℝ :=
  polarity F.layout i * potential 5 (F.layout.order.symm (.inl i)).val F.labels

theorem face_error {p : Fin 3 → ℂ} (F : Face p) (i : Fin 3) {z : ℂ} (hz : z ∈ closure F.val) :
    |facePotential F i - dist z (p i)| ≤ 5/2 := by
  let L := F.layout
  let j := L.order.symm (.inl i)
  have H := potential_error (fun k => (L.feature p k).value z) F.labels j.isLt.le
    (by simp [L.start_feature,L.end_feature,Feature.value,dot]) (fun k hk => closed_labels F hz hk)
  have E : L.order j = .inl i := L.order.apply_symm_apply _
  simp only [Layout.feature,dif_pos j.isLt,Fin.eta,E,signedFeature,Nat.cast_ofNat] at H
  rw [dist_eq_norm]
  change |polarity L i * potential 5 j.val F.labels - ‖z-p i‖| ≤ _
  cases h : L.neg (.inl i) <;> simp only [h,polarity,Bool.false_eq_true,if_false,if_true,one_mul,neg_one_mul,Feature.value] at *
  · exact H
  · rw [show -potential 5 j.val F.labels - ‖z-p i‖ = -(potential 5 j.val F.labels - -‖z-p i‖) by ring,abs_neg]
    exact H

noncomputable def labelLength (A B : ℕ → ℤ) := ∑ j ∈ range 5, (A j-B j).natAbs

noncomputable def cost {p : Fin 3 → ℂ} (u v : Vertex p) : ℕ := by
  classical
  exact match u,v with
  | .inr F, .inr G => if F.layout = G.layout then max 1 (labelLength F.labels G.labels) else 5
  | _, _ => 3


theorem labelLength_comm (A B : ℕ → ℤ) : labelLength A B = labelLength B A := by
  unfold labelLength
  apply sum_congr rfl
  intro j _
  rw [← Int.natAbs_neg,neg_sub]

theorem cost_comm {p : Fin 3 → ℂ} (u v : Vertex p) : cost u v = cost v u := by
  classical
  cases u <;> cases v <;> simp [cost,eq_comm,labelLength_comm]

theorem cost_pos {p : Fin 3 → ℂ} (u v : Vertex p) : 0 < cost u v := by
  classical
  cases u <;> cases v <;> simp [cost]
  split <;> omega

theorem labelLength_real (A B : ℕ → ℤ) :
    (labelLength A B : ℝ) = ∑ j ∈ range 5, |(A j : ℝ)-B j| := by
  simp [labelLength,Int.cast_abs]

theorem cost_le_five {p : Fin 3 → ℂ} {u v : Vertex p} (h : (coarseGraph p).Adj u v) : cost u v ≤ 5 := by
  classical
  cases u <;> cases v <;> try { change 3 ≤ 5; decide }
  rename_i F G
  unfold cost
  dsimp only
  split <;> rename_i eq
  · apply max_le (by decide)
    obtain ⟨z,hF,hG⟩ := closure_contact h
    suffices (labelLength F.labels G.labels : ℝ) ≤ 5 by exact_mod_cast this
    rw [labelLength_real]
    calc
      _ ≤ ∑ _j ∈ range 5, (1:ℝ) := by
        apply sum_le_sum
        intro j hj
        have A := closed_labels F hF (mem_range.mp hj)
        have B := closed_labels G hG (mem_range.mp hj)
        rw [eq] at A
        exact abs_le.mpr ⟨by linarith [A.1,B.2],by linarith [A.2,B.1]⟩
      _ = _ := by simp
  · rfl

noncomputable def vertexPotential {p : Fin 3 → ℂ} (i : Fin 3) : Vertex p → ℝ
  | .inl j => dist (p j) (p i)
  | .inr F => facePotential F i

theorem potential_sum_bound (r : ℕ) (A B : ℕ → ℤ) :
    |potential 5 r A - potential 5 r B| ≤ labelLength A B := by
  rw [potential,potential,← sum_sub_distrib,labelLength_real]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j _
  rw [← mul_sub,abs_mul,abs_orientation,one_mul,add_sub_add_right_eq_sub]

theorem cost_lower {p : Fin 3 → ℂ} (i : Fin 3) {u v : Vertex p} (h : (coarseGraph p).Adj u v) :
    |vertexPotential i u - vertexPotential i v| ≤ cost u v := by
  classical
  cases u with
  | inl a =>
    cases v with
    | inl b => exact h.elim
    | inr F =>
      have A := face_error F i (show Accessible F.val (p a) from h).mem_closure
      change |dist (p a) (p i)-facePotential F i| ≤ (3:ℝ)
      rw [abs_sub_comm]; linarith
  | inr F =>
    cases v with
    | inl a =>
      have A := face_error F i (show Accessible F.val (p a) from h).mem_closure
      change |facePotential F i-dist (p a) (p i)| ≤ (3:ℝ)
      linarith
    | inr G =>
      change |facePotential F i-facePotential G i| ≤ ((if F.layout=G.layout then max 1 _ else 5 : ℕ):ℝ)
      split <;> rename_i eq
      · unfold facePotential
        rw [eq,← mul_sub,abs_mul]
        have e : |polarity G.layout i| = 1 := by unfold polarity; split <;> norm_num
        rw [e,one_mul]
        exact (potential_sum_bound _ _ _).trans (by exact_mod_cast le_max_right _ _)
      · obtain ⟨z,hF,hG⟩ := closure_contact h
        exact seam_step (face_error F i hF) (face_error G i hG)

end Benjamini

namespace Benjamini

open Set Complex Finset

theorem floor_label {p : Fin 3 → ℂ} (F : Face p) {z : ℂ} (hz : z ∈ F.val) {j : ℕ} (hj : j<5) :
    ⌊F.layout.gap p z j⌋ = F.labels j := by
  have H := (F.in_bin hz).2 j hj
  exact Int.floor_eq_iff.mpr ⟨H.1.le,H.2⟩

theorem cal_value (L : Layout) (i : Fin 3) (j : ℕ) : L.cal i j = 1 ∨ L.cal i j = -1 := by
  unfold Layout.cal signOf orientation
  split <;> split <;> norm_num

theorem calibrated_cost {p : Fin 3 → ℂ} (i : Fin 3) {w : ℂ} (hwo : w ≠ p i)
    {A B : Face p} (ne : A ≠ B) {a b : ℝ} (ha : 0 ≤ a) (ab : a < b)
    (hA : atTime (p i) w a ∈ A.val) (hB : atTime (p i) w b ∈ B.val) (eq : A.layout=B.layout) :
    (cost (Sum.inr A) (.inr B) : ℝ) = facePotential B i - facePotential A i := by
  classical
  have ca := (A.in_bin hA).1
  have cb := (B.in_bin hB).1
  rw [← eq] at cb
  have changeLabel (j : ℕ) (hj : j<5) :
      |(B.labels j:ℝ)-A.labels j| = A.layout.cal i j*((B.labels j:ℝ)-A.labels j) := by
    have H := calibrated_labels A.layout i hwo ha ab.le ca cb hj
    have fA := floor_label A hA hj
    have fB := floor_label B hB hj
    rw [← eq] at fB
    rcases cal_value A.layout i j with pos | neg
    · simp only [pos,one_mul] at H ⊢
      apply abs_of_nonneg
      exact sub_nonneg.mpr (by exact_mod_cast (fA ▸ fB ▸ Int.floor_mono H))
    · simp only [neg,neg_one_mul,neg_le_neg_iff] at H ⊢
      apply abs_of_nonpos
      exact sub_nonpos.mpr (by exact_mod_cast (fA ▸ fB ▸ Int.floor_mono H))
  have pos : 0 < labelLength A.labels B.labels := by
    by_contra! h
    have h₀ : labelLength A.labels B.labels = 0 := by omega
    have labels (j : ℕ) (hj : j<5) : A.labels j=B.labels j := by
      have := Finset.single_le_sum (f := fun j => (A.labels j-B.labels j).natAbs)
        (fun k _ => Nat.zero_le _) (mem_range.mpr hj)
      change (A.labels j-B.labels j).natAbs ≤ labelLength A.labels B.labels at this
      exact sub_eq_zero.mp (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero (h₀ ▸ this)))
    have HB : atTime (p i) w b ∈ A.layout.bin p A.labels := by
      have H := B.in_bin hB
      exact ⟨cb,fun j hj => by rw [eq,labels j hj]; exact H.2 j hj⟩
    have cover := bin_ray_convex A.layout A.labels i hwo ha (A.in_bin hA) HB
    let g := atTime (p i) w
    have C : Continuous g := by unfold g atTime ray; fun_prop
    have pc := (isPreconnected_Icc (a := a) (b := b)).image g C.continuousOn
    have hh := pc.subset_connectedComponentIn (mem_image_of_mem g (left_mem_Icc.mpr ab.le))
      (image_subset_iff.mpr (show Set.Icc a b ⊆ g ⁻¹' A.layout.bin p A.labels from fun t h => cover t h))
      (mem_image_of_mem g (right_mem_Icc.mpr ab.le))
    obtain ⟨z,_,he⟩ := A.represents
    rw [he] at hA
    rw [← connectedComponentIn_eq hA,← he] at hh
    exact ne (face_unique hh hB)
  change ((if A.layout=B.layout then max 1 (labelLength A.labels B.labels) else 5 : ℕ):ℝ) = _
  rw [if_pos eq,max_eq_right pos,labelLength_comm,labelLength_real]
  unfold facePotential
  rw [← eq,← mul_sub]
  unfold potential
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [changeLabel j (mem_range.mp hj)]
  unfold Layout.cal polarity signOf
  ring

noncomputable def seamTime (p : Fin 3 → ℂ) (o w : ℂ) (t : SourceAxis × SourceAxis) : ℝ :=
  let d (z : ℂ) := det (numerator p t.1 z) (numerator p t.2 z)
  (-(d o)) / (d w - d o)

noncomputable def seams (p : Fin 3 → ℂ) (o w : ℂ) : Finset ℝ := by
  classical
  exact (Finset.univ : Finset SourceAxis).offDiag.image (seamTime p o w)

theorem seams_card (p : Fin 3 → ℂ) (o w : ℂ) : (seams p o w).card ≤ 20 := by
  classical
  exact Finset.card_image_le.trans (by decide : (Finset.univ : Finset SourceAxis).offDiag.card ≤ 20)

theorem on_segment_det (f g : Direction) (o w : ℂ) (t : ℝ) :
    det (f.atPoint (atTime o w t)) (g.atPoint (atTime o w t)) =
      (1-t)*det (f.atPoint o) (g.atPoint o) + t*det (f.atPoint w) (g.atPoint w) := by
  have he : atTime o w t = (1-t) • o + t • w := by unfold atTime ray; simp only [smul_sub,sub_smul,one_smul]; abel
  rw [he,det_affine _ _ _ _ _ _ (by ring)]

theorem signed_det_zero_iff (p : Fin 3 → ℂ) (i j : SourceAxis) (b c : Bool) (z : ℂ) :
    det ((signedFeature p i b).direction.atPoint z) ((signedFeature p j c).direction.atPoint z) = 0 ↔
      det (numerator p i z) (numerator p j z) = 0 := by
  rw [signed_numerator,signed_numerator]
  have L (x y : ℂ) : det (-x) y = -det x y := by simp [det]; ring
  have R (x y : ℂ) : det x (-y) = -det x y := by simp [det]; ring
  cases b <;> cases c <;> simp [L,R]

theorem seam_between {p : Fin 3 → ℂ} {o w : ℂ} {A B : Face p} {a b : ℝ} (ab : a < b)
    (hA : atTime o w a ∈ A.val) (hB : atTime o w b ∈ B.val) (ne : A.layout ≠ B.layout) :
    ∃ t ∈ seams p o w, a < t ∧ t ≤ b := by
  classical
  let L := A.layout
  let g := atTime o w
  have ha := (A.in_bin hA).1
  have hb : ¬ g b ∈ chamber 5 (fun j => (L.feature p j).direction) :=
    fun h => ne (chamber_unique h (B.in_bin hB).1)
  change ¬∀ i j, i < j → j < 5 → 0 < det ((L.feature p i).direction.atPoint (g b)) ((L.feature p j).direction.atPoint (g b)) at hb
  push Not at hb
  obtain ⟨i,j,hij,hj,D⟩ := hb
  have hi : i < 5 := by omega
  let l := L.order (⟨i,hi⟩ : Fin 5)
  let r := L.order (⟨j,hj⟩ : Fin 5)
  let V (t : ℝ) := det ((L.feature p i).direction.atPoint (g t)) ((L.feature p j).direction.atPoint (g t))
  have positive : 0 < V a := ha i j hij hj
  have C : Continuous V := by unfold V det Direction.atPoint g atTime ray; fun_prop
  obtain ⟨t,ht,zero⟩ := intermediate_value_Icc' ab.le C.continuousOn (show 0 ∈ Set.Icc (V b) (V a) from ⟨D,positive.le⟩)
  have Z (s) : V s = 0 ↔ det (numerator p l (g s)) (numerator p r (g s)) = 0 := by
    simpa only [V,Layout.feature,dif_pos hi,dif_pos hj,l,r] using signed_det_zero_iff p l r (L.neg l) (L.neg r) (g s)
  let d (z : ℂ) := det (numerator p l z) (numerator p r z)
  have affine (s) : d (g s) = (1-s)*d o + s*d w := on_segment_det _ _ _ _ _
  have K : (1-t)*d o+t*d w=0 := affine t ▸ (Z t).mp zero
  have H : (1-a)*d o+a*d w ≠ 0 := (affine a) ▸ (mt (Z a).mpr positive.ne')
  have slope : d w-d o ≠ 0 := by intro e; rw [sub_eq_zero.mp e] at K H; apply H; linarith only [K]
  have root_eq : t = seamTime p o w (l,r) := by
    change t = -d o/(d w-d o)
    apply (eq_div_iff slope).mpr
    linarith only [K]
  refine ⟨t,?_,lt_of_le_of_ne ht.1 (fun e => positive.ne' (e ▸ zero)),ht.2⟩
  rw [root_eq]
  apply Finset.mem_image_of_mem
  simp [Finset.mem_offDiag,l,r,L.order.injective.eq_iff,Fin.ext_iff,hij.ne]

end Benjamini

namespace Benjamini

open Set Complex unitInterval

structure PlaneGraph {V : Type*} (G : SimpleGraph V) where
  pos : V → ℂ
  inj : Function.Injective pos
  arc : ∀ {a b}, G.Adj a b → Path (pos a) (pos b)
  simple : ∀ {a b} (h : G.Adj a b), Function.Injective (arc h)
  reverse : ∀ {a b} (h : G.Adj a b), range (arc h) = range (arc h.symm)
  vertices : ∀ {a b} (h : G.Adj a b) {x}, pos x ∈ range (arc h) → x = a ∨ x = b
  cross : ∀ {a b c d} (h : G.Adj a b) (k : G.Adj c d), s(a,b) ≠ s(c,d) →
    ∀ z ∈ range (arc h) ∩ range (arc k), z ∈ range pos

theorem accessible_outside {p : Fin 3 → ℂ} {F : Face p} {z : ℂ} (h : Accessible F.val z) (G : Face p) :
    z ∉ G.val := by
  intro hz
  obtain ⟨x,hx,t,_,ht,_⟩ := h.2 G.val (face_open G) hz
  have he := face_unique hx (ht ⟨0,t.source⟩)
  exact h.1 (he ▸ hz)

namespace SpokeSystem

variable {p : Fin 3 → ℂ} (S : SpokeSystem p)

def pos : Vertex p → ℂ := Sum.elim p S.center

theorem pos_inj (hp : Function.Injective p) : Function.Injective S.pos := by
  rintro (i|F) (j|G) eq
  · exact congrArg Sum.inl (hp eq)
  · change p i = S.center G at eq
    exact (source_outside i G (eq.symm ▸ S.center_mem G)).elim
  · change S.center F = p j at eq
    exact (source_outside j F (eq ▸ S.center_mem F)).elim
  · have H : S.center F = S.center G := eq
    exact congrArg Sum.inr (face_unique (S.center_mem F) (H.symm ▸ S.center_mem G))

theorem gate_outside {F : Face p} {u : Vertex p} (h : (coarseGraph p).Adj (.inr F) u) (G : Face p) :
    gate S.port F u ∉ G.val := by
  cases u with
  | inl i => exact source_outside i G
  | inr V => exact accessible_outside (S.port_mem h.2).1 G

noncomputable def backSpoke {F G : Face p} (h : (coarseGraph p).Adj (.inr F) (.inr G)) :
    Path (S.port s(F,G)) (S.center G) :=
  (S.spoke G (.inr F) h.symm).symm.cast (congrArg S.port Sym2.eq_swap) rfl

noncomputable def curve : ∀ {u v : Vertex p}, (coarseGraph p).Adj u v → Path (S.pos u) (S.pos v)
  | .inl _, .inl _, h => h.elim
  | .inl i, .inr F, h => (S.spoke F (.inl i) h.symm).symm
  | .inr F, .inl i, h => S.spoke F (.inl i) h
  | .inr F, .inr G, h => (S.spoke F (.inr G) h).trans (S.backSpoke h)

theorem face_curve_range {F G : Face p} (h : (coarseGraph p).Adj (.inr F) (.inr G)) :
    range (S.curve h) = range (S.spoke F (.inr G) h) ∪ range (S.spoke G (.inr F) h.symm) := by
  calc
    _ = _ := Path.trans_range (S.spoke F (.inr G) h) (S.backSpoke h)
    _ = _ := congrArg (fun A => range (S.spoke F (.inr G) h) ∪ A) (Path.symm_range (S.spoke G (.inr F) h.symm))

theorem curve_inj {a b : Vertex p} (h : (coarseGraph p).Adj a b) : Function.Injective (S.curve h) := by
  cases a <;> cases b
  · exact h.elim
  · exact (S.embedded _ _ h.symm).comp unitInterval.symm_involutive.injective
  · exact S.embedded _ _ h
  · rename_i F G
    apply trans_injective
    · exact S.embedded _ _ h
    · exact (S.embedded _ _ h.symm).comp unitInterval.symm_involutive.injective
    · intro s t H
      change S.spoke F (.inr G) h s = S.spoke G (.inr F) h.symm (unitInterval.symm t) at H
      by_cases hs : s=1
      · simp [hs]
      by_cases ht : unitInterval.symm t=1
      · rw [ht,Path.target] at H
        exact H.trans (congrArg S.port Sym2.eq_swap)
      exact (h.1 (face_unique (S.inside F _ h s hs) (H.symm ▸ S.inside G _ h.symm _ ht))).elim

theorem curve_reverse {a b : Vertex p} (h : (coarseGraph p).Adj a b) : range (S.curve h) = range (S.curve h.symm) := by
  cases a <;> cases b
  · exact h.elim
  · exact Path.symm_range _
  · exact (Path.symm_range _).symm
  · rw [S.face_curve_range h,S.face_curve_range h.symm,union_comm]

theorem decompose {a b : Vertex p} (h : (coarseGraph p).Adj a b) {z : ℂ} (hz : z ∈ range (S.curve h)) :
    ∃ (F : Face p) (u : Vertex p) (k : (coarseGraph p).Adj (.inr F) u), s(Sum.inr F,u)=s(a,b) ∧ z ∈ range (S.spoke F u k) := by
  cases a <;> cases b
  · exact h.elim
  · rename_i i F
    refine ⟨F,.inl i,h.symm,Sym2.eq_swap,?_⟩
    exact (Path.symm_range (S.spoke F (.inl i) h.symm)) ▸ hz
  · exact ⟨_,_,h,rfl,hz⟩
  · rw [S.face_curve_range h] at hz
    exact hz.elim (fun H => ⟨_,_,h,rfl,H⟩) (fun H => ⟨_,_,h.symm,Sym2.eq_swap,H⟩)

theorem spoke_vertex (hp : Function.Injective p) {F : Face p} {u x : Vertex p}
    (h : (coarseGraph p).Adj (.inr F) u) (hit : S.pos x ∈ range (S.spoke F u h)) : x ∈ s(.inr F,u) := by
  obtain ⟨t,eq⟩ := hit
  rw [Sym2.mem_iff]
  by_cases ht : t=1
  · rw [ht,Path.target] at eq
    cases x with
    | inr G => exact (S.gate_outside h G (eq.symm ▸ S.center_mem G)).elim
    | inl i =>
      cases u with
      | inl j => exact Or.inr (congrArg Sum.inl (hp eq.symm))
      | inr G => exact ((S.port_mem h.2).2.2 ⟨i,eq.symm⟩).elim
  · have H := eq ▸ S.inside F _ h t ht
    cases x with
    | inl i => exact (source_outside i F H).elim
    | inr G => exact Or.inl (congrArg Sum.inr (face_unique (S.center_mem G) H))

theorem spoke_cross {F G : Face p} {u v : Vertex p} (h : (coarseGraph p).Adj (.inr F) u)
    (k : (coarseGraph p).Adj (.inr G) v) (hd : s(Sum.inr F,u) ≠ s(Sum.inr G,v))
    {z : ℂ} (hit : z ∈ range (S.spoke F u h)) (hit' : z ∈ range (S.spoke G v k)) : z ∈ range S.pos := by
  obtain ⟨s,rfl⟩ := hit
  obtain ⟨t,H⟩ := hit'
  by_cases hs : s=1
  · rw [hs,Path.target] at H ⊢
    by_cases ht : t=1
    · rw [ht,Path.target] at H
      cases u with
      | inl i => exact ⟨.inl i,rfl⟩
      | inr A =>
        cases v with
        | inl i => exact ⟨.inl i,H⟩
        | inr B =>
          have he := S.port_inj h.2 k.2 H.symm
          exact (hd (congrArg (Sym2.map (Sum.inr : Face p → Vertex p)) he)).elim
    · exact (S.gate_outside h G (H ▸ S.inside G _ k t ht)).elim
  by_cases ht : t=1
  · rw [ht,Path.target] at H
    exact (S.gate_outside k F (H.symm ▸ S.inside F _ h s hs)).elim
  have E := face_unique (S.inside F _ h s hs) (H ▸ S.inside G _ k t ht)
  subst G
  exact ⟨.inr F,(S.meet F u v h k (by rintro rfl; exact hd rfl) _ ⟨mem_range_self s,⟨t,H⟩⟩).symm⟩

noncomputable def drawn (hp : Function.Injective p) : PlaneGraph (coarseGraph p) where
  pos := S.pos
  inj := S.pos_inj hp
  arc := S.curve
  simple := S.curve_inj
  reverse := S.curve_reverse
  vertices := by
    intro a b h x H
    obtain ⟨F,u,k,E,K⟩ := S.decompose h H
    exact Sym2.mem_iff.mp (E ▸ S.spoke_vertex hp k K)
  cross h k hd z hits := by
    obtain ⟨F,u,f,E,H⟩ := S.decompose h hits.1
    obtain ⟨G,v,g,J,K⟩ := S.decompose k hits.2
    exact S.spoke_cross f g (by rwa [E,J]) H K

end SpokeSystem

end Benjamini

namespace Benjamini

open Set Complex unitInterval

structure EdgeFamily (V : Type*) (E : Type*) where
  first : E → V
  last : E → V
  distinct : ∀ e, first e ≠ last e
  ext : ∀ {e f}, s(first e,last e) = s(first f,last f) → e=f
  len : E → ℕ
  positive : ∀ e, 0 < len e

namespace EdgeFamily

variable {V E : Type*} (B : EdgeFamily V E)

abbrev Nodes := V ⊕ Σ e : E, {k : ℕ // 0 < k ∧ k < B.len e}

def node (e : E) (k : ℕ) : B.Nodes :=
  if h : k=0 then .inl (B.first e) else if h' : k < B.len e then
    .inr ⟨e,⟨k,Nat.pos_of_ne_zero h,h'⟩⟩ else .inl (B.last e)

theorem node_zero (e : E) : B.node e 0 = .inl (B.first e) := by simp [node]
theorem node_last (e : E) : B.node e (B.len e) = .inl (B.last e) := by simp [node,(B.positive e).ne']
theorem node_inner (e : E) (k : ℕ) (h : 0 < k) (hl : k < B.len e) :
    B.node e k = .inr ⟨e,⟨k,h,hl⟩⟩ := by simp [node,h.ne',hl]

theorem node_base_iff {e : E} {k : ℕ} (hk : k ≤ B.len e) (u : V) :
    B.node e k = .inl u ↔ (k=0 ∧ B.first e=u) ∨ (k=B.len e ∧ B.last e=u) := by
  rcases Nat.eq_zero_or_pos k with rfl | h
  · simp [B.node_zero,(B.positive e).ne]
  rcases hk.eq_or_lt with rfl | hl
  · simp [B.node_last,(B.positive e).ne']
  · simp [B.node_inner _ _ h hl,h.ne',hl.ne]

theorem node_inj {e : E} {k l : ℕ} (hk : k ≤ B.len e) (hl : l ≤ B.len e)
    (H : B.node e k = B.node e l) : k=l := by
  by_cases k₀ : k=0
  · subst k
    rw [B.node_zero] at H
    rcases (B.node_base_iff hl _).mp H.symm with ⟨rfl,_⟩ | ⟨_,h⟩
    · rfl
    · exact (B.distinct e h.symm).elim
  by_cases k₁ : k=B.len e
  · subst k
    rw [B.node_last] at H
    rcases (B.node_base_iff hl _).mp H.symm with ⟨_,h⟩ | ⟨he,_⟩
    · exact (B.distinct e h).elim
    · exact he.symm
  rw [B.node_inner e k (by omega) (by omega)] at H
  unfold node at H
  split at H <;> try contradiction
  split at H <;> try contradiction
  cases H
  rfl

theorem node_inner_edge {e f : E} {k : ℕ} {l : {j : ℕ // 0 < j ∧ j < B.len f}}
    (H : B.node e k = .inr ⟨f,l⟩) : e = f := by
  unfold node at H
  split at H <;> try contradiction
  split at H <;> try contradiction
  exact congrArg Sigma.fst (Sum.inr.inj H)

def graph : SimpleGraph B.Nodes where
  Adj x y := ∃ e k, k < B.len e ∧ s(x,y) = s(B.node e k,B.node e (k+1))
  symm := ⟨by rintro x y ⟨e,k,h,H⟩; exact ⟨e,k,h,Sym2.eq_swap.trans H⟩⟩
  loopless := ⟨by
    rintro x ⟨e,k,h,H⟩
    rcases Sym2.eq_iff.mp H with ⟨rfl,hx⟩ | ⟨rfl,hx⟩
    · exact (show k ≠ k+1 by omega) (B.node_inj h.le h hx)
    · exact (show k ≠ k+1 by omega) (B.node_inj h.le h hx.symm)⟩

theorem adjacent (e : E) {k : ℕ} (hk : k < B.len e) :
    B.graph.Adj (B.node e k) (B.node e (k+1)) := ⟨e,k,hk,rfl⟩

noncomputable def prefixWalk (e : E) (k : ℕ) (hk : k ≤ B.len e) :
    B.graph.Walk (B.node e 0) (B.node e k) :=
  match k with
  | 0 => .nil
  | k+1 => (prefixWalk e k (by omega)).concat (B.adjacent e hk)

theorem prefix_length (e : E) (k : ℕ) (hk : k ≤ B.len e) : (B.prefixWalk e k hk).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [prefixWalk] using ih (by omega)

theorem edge_walk (e : E) : ∃ w : B.graph.Walk (.inl (B.first e)) (.inl (B.last e)), w.length = B.len e := by
  let W := (B.prefixWalk e (B.len e) le_rfl).copy (B.node_zero e) (B.node_last e)
  exact ⟨W,by simpa [W] using B.prefix_length e (B.len e) le_rfl⟩

theorem interior_degree (e : E) (i : {k : ℕ // 0 < k ∧ k < B.len e}) :
    (B.graph.neighborSet (.inr ⟨e,i⟩)).encard ≤ 2 := by
  have H : B.graph.neighborSet (.inr ⟨e,i⟩) ⊆ {B.node e (i.val-1),B.node e (i.val+1)} := by
    rintro v ⟨f,k,hk,H⟩
    rcases Sym2.eq_iff.mp H with ⟨he,rfl⟩ | ⟨he,rfl⟩
    · obtain rfl := B.node_inner_edge he.symm
      have N := B.node_inj hk.le i.property.2.le (he.symm.trans (B.node_inner _ _ i.property.1 i.property.2).symm)
      simp [N]
    · obtain rfl := B.node_inner_edge he.symm
      have N := B.node_inj hk i.property.2.le (he.symm.trans (B.node_inner _ _ i.property.1 i.property.2).symm)
      simp [show i.val-1=k by omega]
  exact (encard_le_encard H).trans (by simpa only [Set.encard_singleton,one_add_one_eq_two] using Set.encard_insert_le {B.node e (i.val+1)} (B.node e (i.val-1)))

theorem base_neighbors {u : V} {v : B.Nodes} (h : B.graph.Adj (.inl u) v) :
    ∃ e, (u = B.first e ∧ v = B.node e 1) ∨ (u = B.last e ∧ v = B.node e (B.len e-1)) := by
  obtain ⟨e,k,hk,eq⟩ := h
  use e
  rcases Sym2.eq_iff.mp eq with ⟨he,rfl⟩ | ⟨he,rfl⟩
  · rcases (B.node_base_iff hk.le u).mp he.symm with ⟨rfl,hu⟩ | ⟨h,_⟩
    · exact Or.inl ⟨hu.symm,rfl⟩
    · omega
  · rcases (B.node_base_iff hk u).mp he.symm with ⟨h,_⟩ | ⟨h,hu⟩
    · omega
    · exact Or.inr ⟨hu.symm,by rw [← h]; simp⟩

end EdgeFamily

noncomputable def edgeFamily {V : Type*} (G : SimpleGraph V) (w : V → V → ℕ) (hp : ∀ u v, 0<w u v) :
    EdgeFamily V G.edgeSet where
  first e := e.val.out.1
  last e := e.val.out.2
  distinct e := by
    have H := e.property
    rw [← e.val.out_eq] at H
    exact (show G.Adj _ _ from H).ne
  ext := by
    intro e f eq
    exact Subtype.ext (e.val.out_eq.symm.trans (eq.trans f.val.out_eq))
  len e := w e.val.out.1 e.val.out.2
  positive e := hp _ _

end Benjamini

namespace Benjamini

open Set Complex

variable {V : Type*} {G : SimpleGraph V} (w : V → V → ℕ) (wp : ∀ a b, 0<w a b) (ws : ∀ a b, w a b=w b a)

theorem family_endpoints (e : G.edgeSet) : s(e.val.out.1,e.val.out.2) = e.val := e.val.out_eq

theorem family_adj (e : G.edgeSet) : G.Adj e.val.out.1 e.val.out.2 := by
  change s(e.val.out.1,e.val.out.2) ∈ G.edgeSet
  rw [family_endpoints]
  exact e.property

include ws in
theorem lift_edge {a b : V} (h : G.Adj a b) : ∃ W : (edgeFamily G w wp).graph.Walk (.inl a) (.inl b),
    W.length = w a b := by
  let e : G.edgeSet := ⟨s(a,b),h⟩
  let B := edgeFamily G w wp
  obtain ⟨W,l⟩ := B.edge_walk e
  have E : s(B.first e,B.last e) = s(a,b) := family_endpoints e
  rcases Sym2.eq_iff.mp E with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact ⟨W.copy (congrArg Sum.inl ha) (congrArg Sum.inl hb),by rw [SimpleGraph.Walk.length_copy]; exact l.trans (congrArg₂ w ha hb)⟩
  · refine ⟨W.reverse.copy (congrArg Sum.inl hb) (congrArg Sum.inl ha),?_⟩
    rw [SimpleGraph.Walk.length_copy,SimpleGraph.Walk.length_reverse]
    exact l.trans ((congrArg₂ w ha hb).trans (ws b a))

theorem lifted_base_degree (v : V) :
    ((edgeFamily G w wp).graph.neighborSet (.inl v)).encard ≤ (G.neighborSet v).encard := by
  classical
  let B := edgeFamily G w wp
  let step (u : G.neighborSet v) : B.Nodes :=
    let e : G.edgeSet := ⟨s(v,u.val),u.property⟩
    if v=B.first e then B.node e 1 else B.node e (B.len e-1)
  have H : B.graph.neighborSet (.inl v) ⊆ Set.range step := by
    intro x hx
    obtain ⟨e,⟨he,hx⟩ | ⟨he,hx⟩⟩ := B.base_neighbors hx
    · let u : G.neighborSet v := ⟨B.last e,he.symm ▸ family_adj e⟩
      have E : s(v,u.val) = e.val := (congrArg (fun x => s(x,B.last e)) he).trans (family_endpoints e)
      have EE : (⟨s(v,u.val),u.property⟩ : G.edgeSet)=e := Subtype.ext E
      refine ⟨u,?_⟩
      simp only [step,EE,if_pos he,hx]
    · let u : G.neighborSet v := ⟨B.first e,he.symm ▸ (family_adj e).symm⟩
      have E : s(v,u.val) = e.val := (congrArg (fun x => s(x,B.first e)) he).trans (Sym2.eq_swap.trans (family_endpoints e))
      have EE : (⟨s(v,u.val),u.property⟩ : G.edgeSet)=e := Subtype.ext E
      have ne : v ≠ B.first e := he ▸ (B.distinct e).symm
      exact ⟨u,by simp only [step,EE,if_neg ne,hx]⟩
  exact (Set.encard_le_encard H).trans (by simpa using Set.encard_image_le step Set.univ)

namespace EdgeFamily

variable {E : Type*} (B : EdgeFamily V E)

noncomputable def interpolate (P : V → ℝ) : B.Nodes → ℝ
  | .inl v => P v
  | .inr ⟨e,k⟩ => P (B.first e) + (k.val:ℝ)*(P (B.last e)-P (B.first e))/(B.len e)

theorem value_node (P : V → ℝ) (e : E) (k : ℕ) (hk : k≤B.len e) :
    B.interpolate P (B.node e k) = P (B.first e)+(k:ℝ)*(P (B.last e)-P (B.first e))/(B.len e) := by
  rcases Nat.eq_zero_or_pos k with rfl | h
  · simp [B.node_zero,interpolate]
  rcases hk.eq_or_lt with rfl | hl
  · rw [B.node_last,interpolate]
    have hn : (B.len e : ℝ) ≠ 0 := by exact_mod_cast (B.positive e).ne'
    field_simp
    ring
  · rw [B.node_inner _ _ h hl]
    rfl

theorem unit_step (P : V → ℝ) (H : ∀ e, |P (B.first e)-P (B.last e)| ≤ B.len e)
    {a b : B.Nodes} (h : B.graph.Adj a b) : |B.interpolate P a-B.interpolate P b| ≤ 1 := by
  obtain ⟨e,k,hk,E⟩ := h
  have step : |B.interpolate P (B.node e k)-B.interpolate P (B.node e (k+1))| ≤ 1 := by
    rw [B.value_node _ _ _ hk.le,B.value_node _ _ _ hk]
    have eq (a b : ℝ) : a+(k:ℝ)*(b-a)/(B.len e) - (a+((k+1:ℕ):ℝ)*(b-a)/(B.len e)) = (a-b)/(B.len e) := by push_cast; ring
    rw [eq,abs_div,abs_of_nonneg (a := (B.len e : ℝ)) (by positivity),div_le_one (by exact_mod_cast B.positive e)]
    exact H e
  rcases Sym2.eq_iff.mp E with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact step
  · rwa [abs_sub_comm]

end EdgeFamily

end Benjamini

/- Within a chamber, the length of a step along a source ray equals the increase in its rounded source potential. At a chamber change the excess is at most ten, and each change crosses a different seam parameter. -/

namespace Benjamini

open Set Complex Finset

noncomputable def family (p : Fin 3 → ℂ) := edgeFamily (coarseGraph p) cost cost_pos

theorem walk_edge {p : Fin 3 → ℂ} {a b : Vertex p} (h : (coarseGraph p).Adj a b) :
    ∃ W : (family p).graph.Walk (.inl a) (.inl b), W.length = cost a b :=
  lift_edge cost cost_pos cost_comm h

theorem reach_face {p : Fin 3 → ℂ} (hp : Function.Injective p) (i : Fin 3) (F : Face p) :
    ∃ W : (family p).graph.Walk (.inl (.inl i)) (.inl (.inr F)), (W.length : ℝ) ≤ facePotential F i + 206 := by
  classical
  obtain ⟨S⟩ := stable_exists hp i F
  let o := p i
  let w := S.target
  have hw : w ≠ p i := fun e => source_outside i F (e ▸ S.inFace S.target_mem)
  let cuts := seams p o w
  let before (A : S.Hit) := Finset.univ.filter (fun B : S.Hit => S.time B < S.time A)
  let toll (A : S.Hit) := (cuts.filter (fun t => t≤S.time A)).card
  have spent (A B : S.Hit) (lt : S.time A < S.time B) (ne : A.val ≠ B.val) :
      (cost (.inr A.val) (.inr B.val) : ℝ) ≤ facePotential B.val i - facePotential A.val i +
        10*((toll B:ℝ)-toll A) := by
    have inc : cuts.filter (fun t => t≤S.time A) ⊆ cuts.filter (fun t => t≤S.time B) :=
      fun _ ht => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1,(Finset.mem_filter.mp ht).2.trans lt.le⟩
    by_cases h : A.val.layout=B.val.layout
    · have eq := calibrated_cost i hw ne (S.positive A).1.le lt (S.sample _ S.target_mem A) (S.sample _ S.target_mem B) h
      rw [eq]
      have htl : (toll A:ℝ) ≤ toll B := by exact_mod_cast Finset.card_le_card inc
      linarith
    · obtain ⟨s,hc,sl,sr⟩ := seam_between lt (S.sample _ S.target_mem A) (S.sample _ S.target_mem B) h
      have more := Finset.card_lt_card ((Finset.ssubset_iff_of_subset inc).mpr
        ⟨s,Finset.mem_filter.mpr ⟨hc,sr⟩,fun H => sl.not_ge (Finset.mem_filter.mp H).2⟩)
      have ht : (toll A:ℝ)+1 ≤ toll B := by exact_mod_cast (show toll A+1≤toll B from more)
      have ea := abs_le.mp (face_error A.val i (subset_closure (S.sample _ S.target_mem A)))
      have eb := abs_le.mp (face_error B.val i (subset_closure (S.sample _ S.target_mem B)))
      simp only [atTime_dist,abs_of_pos (S.positive A).1,abs_of_pos (S.positive B).1] at ea eb
      have d := mul_le_mul_of_nonneg_right lt.le (dist_nonneg (x := S.target) (y := p i))
      change ((if A.val.layout=B.val.layout then _ else 5 : ℕ):ℝ) ≤ _
      rw [if_neg h]
      norm_num only [Nat.cast_ofNat]
      linarith [ea.2,eb.1]
  have reach (A : S.Hit) :
      ∃ W : (family p).graph.Walk (.inl (.inl i)) (.inl (.inr A.val)),
        (W.length : ℝ) ≤ facePotential A.val i + 6 + 10*toll A := by
    induction A using (measure (fun A => (before A).card)).wf.induction with
    | h A ih =>
      by_cases existsB : (before A).Nonempty
      · obtain ⟨B,hB,maxB⟩ := (before A).exists_max_image S.time existsB
        have lt := (Finset.mem_filter.mp hB).2
        have smaller : (before B).card < (before A).card := by
          apply Finset.card_lt_card
          apply (Finset.ssubset_iff_of_subset (show before B ⊆ before A from fun _ h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2.trans lt⟩)).mpr
          exact ⟨B,hB,by simp [before]⟩
        obtain ⟨W,lW⟩ := ih B smaller
        have H := S.consecutive_edge hp B A lt (fun K h₁ h₂ =>
          h₁.not_ge (maxB K (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h₂⟩)))
        obtain ⟨J,E⟩ := walk_edge H
        refine ⟨W.append J,?_⟩
        rw [SimpleGraph.Walk.length_append,Nat.cast_add,E]
        linarith [spent B A lt (fun he => lt.ne (congrArg S.time (Subtype.ext he)))]
      · have first : ∀ B, S.time A ≤ S.time B := fun B => le_of_not_gt
          (fun h => existsB ⟨B,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩)
        obtain ⟨W,H⟩ := walk_edge (S.first_edge hp A first)
        refine ⟨W,?_⟩
        have E := (abs_le.mp (face_error A.val i (subset_closure (S.sample _ S.target_mem A)))).1
        rw [H]
        change (3:ℝ) ≤ _
        linarith [dist_nonneg (x := atTime (p i) w (S.time A)) (y := p i),Nat.cast_nonneg (α := ℝ) (toll A)]
  let A : S.Hit := ⟨F,S.final_hit⟩
  obtain ⟨W,H⟩ := reach A
  refine ⟨W,?_⟩
  have bound : toll A ≤ 20 := (Finset.card_le_card (Finset.filter_subset _ _)).trans (seams_card p o w)
  change (W.length : ℝ) ≤ facePotential F i + 6 + 10*toll A at H
  linarith [show (toll A:ℝ)≤20 by exact_mod_cast bound]

end Benjamini

namespace Benjamini

open Set Complex unitInterval

structure EdgeCurves {V E : Type*} (B : EdgeFamily V E) where
  pos : V → ℂ
  inj : Function.Injective pos
  curve : ∀ e, Path (pos (B.first e)) (pos (B.last e))
  simple : ∀ e, Function.Injective (curve e)
  vertex : ∀ e u, pos u ∈ range (curve e) → u=B.first e ∨ u=B.last e
  cross : ∀ {e f}, e ≠ f → ∀ z ∈ range (curve e) ∩ range (curve f), z ∈ range pos

namespace EdgeFamily

variable {V E : Type*} (B : EdgeFamily V E)

noncomputable def frac (e : E) (k : ℕ) (hk : k≤B.len e) : I :=
  ⟨(k:ℝ)/(B.len e),div_nonneg (by positivity) (by positivity),
    (div_le_one (by exact_mod_cast B.positive e)).mpr (by exact_mod_cast hk)⟩

theorem frac_zero (e : E) : B.frac e 0 (Nat.zero_le _) = 0 := Subtype.ext (by simp [frac])
theorem frac_end (e : E) : B.frac e (B.len e) le_rfl = 1 :=
  Subtype.ext (by simp [frac,(B.positive e).ne'])
theorem frac_le {e : E} {k l : ℕ} (hk : k≤B.len e) (hl : l≤B.len e) :
    B.frac e k hk ≤ B.frac e l hl ↔ k≤l := by
  change (k:ℝ)/(B.len e) ≤ (l:ℝ)/(B.len e) ↔ _
  rw [div_le_div_iff_of_pos_right (by exact_mod_cast B.positive e)]
  exact_mod_cast Iff.rfl
theorem frac_lt {e : E} {k l : ℕ} (hk : k≤B.len e) (hl : l≤B.len e) :
    B.frac e k hk < B.frac e l hl ↔ k<l := lt_iff_lt_of_le_iff_le (B.frac_le hl hk)

end EdgeFamily

namespace EdgeCurves

variable {V E : Type*} {B : EdgeFamily V E} (D : EdgeCurves B)

noncomputable def nodePos : B.Nodes → ℂ
  | .inl u => D.pos u
  | .inr ⟨e,k⟩ => D.curve e (B.frac e k.val k.property.2.le)

theorem at_node (e : E) (k : ℕ) (hk : k≤B.len e) :
    D.nodePos (B.node e k) = D.curve e (B.frac e k hk) := by
  rcases Nat.eq_zero_or_pos k with rfl | h
  · rw [B.node_zero,B.frac_zero,Path.source]; rfl
  rcases hk.eq_or_lt with rfl | hl
  · rw [B.node_last,B.frac_end,Path.target]; rfl
  · rw [B.node_inner _ _ h hl]; rfl

theorem interior_not_base (e : E) {t : I} (ht : 0 < t) (h₁ : t < 1) (u : V) :
    D.curve e t ≠ D.pos u := by
  intro eq
  rcases D.vertex e u ⟨t,eq⟩ with rfl | rfl
  · exact ht.ne' (D.simple e (eq.trans (D.curve e).source.symm))
  · exact h₁.ne (D.simple e (eq.trans (D.curve e).target.symm))

theorem nodePos_inj : Function.Injective D.nodePos := by
  have inside (e : E) (k : {n : ℕ // 0<n ∧ n<B.len e}) : 0 < B.frac e k.val k.property.2.le ∧
      B.frac e k.val k.property.2.le < 1 := by
    constructor
    · rw [← B.frac_zero e]; exact (B.frac_lt _ _).mpr k.property.1
    · rw [← B.frac_end e]; exact (B.frac_lt _ _).mpr k.property.2
  rintro (u|⟨e,k⟩) (v|⟨f,l⟩) eq
  · exact congrArg Sum.inl (D.inj eq)
  · exact (D.interior_not_base f (inside f l).1 (inside f l).2 u eq.symm).elim
  · exact (D.interior_not_base e (inside e k).1 (inside e k).2 v eq).elim
  · by_cases ef : e=f
    · subst f
      have K := D.simple e eq
      have H : k.val=l.val := le_antisymm ((B.frac_le _ _).mp K.le) ((B.frac_le _ _).mp K.ge)
      obtain rfl : k=l := Subtype.ext H
      rfl
    obtain ⟨v,hv⟩ := D.cross ef _ ⟨mem_range_self _,⟨_,eq.symm⟩⟩
    exact (D.interior_not_base e (inside e k).1 (inside e k).2 v hv.symm).elim

noncomputable def piece (e : E) (k : ℕ) (hk : k<B.len e) :
    Path (D.nodePos (B.node e k)) (D.nodePos (B.node e (k+1))) :=
  ((D.curve e).subpath (B.frac e k hk.le) (B.frac e (k+1) hk)).cast (D.at_node _ _ _) (D.at_node _ _ _)

theorem piece_simple (e : E) (k : ℕ) (hk : k<B.len e) : Function.Injective (D.piece e k hk) :=
  (D.simple e).comp (comb_inj _ _ ((B.frac_lt _ _).mpr (Nat.lt_succ_self k)))

theorem piece_range (e : E) (k : ℕ) (hk : k<B.len e) :
    range (D.piece e k hk) = D.curve e '' Icc (B.frac e k hk.le) (B.frac e (k+1) hk) :=
  Path.range_subpath_of_le _ _ _ ((B.frac_le _ _).mpr (Nat.le_succ k))

theorem point_on_curve (u : B.Nodes) (e : E) {t : I} (h : D.nodePos u = D.curve e t) :
    ∃ (k : ℕ) (hk : k ≤ B.len e), u=B.node e k ∧ B.frac e k hk=t := by
  cases u with
  | inl v =>
    rcases D.vertex e v ⟨t,h.symm⟩ with rfl | rfl
    · exact ⟨0,Nat.zero_le _,(B.node_zero e).symm,(B.frac_zero e).trans
        (D.simple e ((D.curve e).source.trans h))⟩
    · exact ⟨B.len e,le_rfl,(B.node_last e).symm,(B.frac_end e).trans
        (D.simple e ((D.curve e).target.trans h))⟩
  | inr v =>
    rcases v with ⟨f,k⟩
    by_cases eq : f=e
    · subst f
      exact ⟨k.val,k.property.2.le,(B.node_inner _ _ k.property.1 k.property.2).symm,D.simple e h⟩
    obtain ⟨a,ha⟩ := D.cross eq _ ⟨mem_range_self _,⟨t,h.symm⟩⟩
    have H := D.nodePos_inj (a₁ := Sum.inl a) (a₂ := Sum.inr ⟨f,k⟩) ha
    contradiction

theorem piece_vertices {e : E} {k : ℕ} (hk : k<B.len e) {u : B.Nodes} (hu : D.nodePos u ∈ range (D.piece e k hk)) :
    u = B.node e k ∨ u = B.node e (k+1) := by
  rw [D.piece_range] at hu
  obtain ⟨t,ht,eq⟩ := hu
  obtain ⟨j,hj,H,E⟩ := D.point_on_curve u e eq.symm
  rw [← E] at ht
  have lb := (B.frac_le _ _).mp ht.1
  have ub := (B.frac_le _ _).mp ht.2
  rcases (show j=k ∨ j=k+1 by omega) with rfl | rfl <;> simp [H]

theorem piece_cross {e f : E} {k l : ℕ} (hk : k<B.len e) (hl : l<B.len f)
    (ne : s(B.node e k,B.node e (k+1)) ≠ s(B.node f l,B.node f (l+1))) {z : ℂ}
    (h₁ : z ∈ range (D.piece e k hk)) (h₂ : z ∈ range (D.piece f l hl)) : z ∈ range D.nodePos := by
  rw [D.piece_range] at h₁ h₂
  obtain ⟨s,hs,rfl⟩ := h₁
  obtain ⟨t,ht,H⟩ := h₂
  by_cases ef : e=f
  · subst f
    obtain rfl := D.simple e H
    have kl : k≠l := by rintro rfl; exact ne rfl
    rcases lt_or_gt_of_ne kl with lt | gt
    · have E := (B.frac_le (e := e) hk hl.le).mpr (show k+1≤l by omega)
      have eq := le_antisymm hs.2 (E.trans ht.1)
      exact ⟨B.node e (k+1),(D.at_node e _ _).trans (congrArg (D.curve e) eq.symm)⟩
    · have E := (B.frac_le (e := e) hl hk.le).mpr (show l+1≤k by omega)
      have eq := le_antisymm ht.2 (E.trans hs.1)
      exact ⟨B.node e (l+1),(D.at_node e _ _).trans (congrArg (D.curve e) eq.symm)⟩
  · obtain ⟨v,hv⟩ := D.cross ef _ ⟨mem_range_self _,⟨t,H⟩⟩
    exact ⟨.inl v,hv⟩

end EdgeCurves
end Benjamini

namespace Benjamini

open Set Complex unitInterval

namespace EdgeCurves

variable {V E : Type*} {B : EdgeFamily V E} (D : EdgeCurves B)

theorem edge_index (d : B.graph.edgeSet) : ∃ e k, k < B.len e ∧ d.val = s(B.node e k,B.node e (k+1)) := by
  obtain ⟨e,k,hk,H⟩ := (show B.graph.Adj d.val.out.1 d.val.out.2 from family_adj d)
  exact ⟨e,k,hk,(family_endpoints d).symm.trans H⟩

noncomputable def parentEdge (d : B.graph.edgeSet) := (edge_index d).choose
noncomputable def edgeIndex (d : B.graph.edgeSet) := (edge_index d).choose_spec.choose

theorem index_spec (d : B.graph.edgeSet) :
    edgeIndex d < B.len (parentEdge d) ∧ d.val = s(B.node (parentEdge d) (edgeIndex d),B.node (parentEdge d) (edgeIndex d+1)) :=
  (edge_index d).choose_spec.choose_spec

noncomputable def carrier (d : B.graph.edgeSet) := range (D.piece _ _ (index_spec d).1)

theorem directed_piece {a b : B.Nodes} (h : B.graph.Adj a b) :
    ∃ P : Path (D.nodePos a) (D.nodePos b), Function.Injective P ∧ range P = D.carrier ⟨s(a,b),h⟩ := by
  let d : B.graph.edgeSet := ⟨s(a,b),h⟩
  let f := D.piece _ _ (index_spec d).1
  obtain he | he := Sym2.eq_iff.mp (index_spec d).2
  · exact ⟨f.cast (congrArg D.nodePos he.1) (congrArg D.nodePos he.2),D.piece_simple ..,rfl⟩
  · exact ⟨f.symm.cast (congrArg D.nodePos he.1) (congrArg D.nodePos he.2),
      (D.piece_simple _ _ _).comp unitInterval.symm_involutive.injective,Path.symm_range f⟩

noncomputable def draw : PlaneGraph B.graph where
  pos := D.nodePos
  inj := D.nodePos_inj
  arc h := (D.directed_piece h).choose
  simple h := (D.directed_piece h).choose_spec.1
  reverse := by
    intro a b h
    rw [(D.directed_piece h).choose_spec.2,(D.directed_piece h.symm).choose_spec.2]
    exact congrArg D.carrier (Subtype.ext Sym2.eq_swap)
  vertices := by
    intro a b h x hx
    let d : B.graph.edgeSet := ⟨s(a,b),h⟩
    rw [(D.directed_piece h).choose_spec.2] at hx
    have H := D.piece_vertices (index_spec d).1 hx
    have E : x ∈ d.val := (index_spec d).2.symm ▸ Sym2.mem_iff.mpr H
    exact Sym2.mem_iff.mp E
  cross := by
    intro a b c f h k ne z hz
    let e : B.graph.edgeSet := ⟨s(a,b),h⟩
    let g : B.graph.edgeSet := ⟨s(c,f),k⟩
    obtain ⟨H,K⟩ := hz
    rw [(D.directed_piece h).choose_spec.2] at H
    rw [(D.directed_piece k).choose_spec.2] at K
    exact D.piece_cross (index_spec e).1 (index_spec g).1
      (fun he => ne ((index_spec e).2.trans (he.trans (index_spec g).2.symm))) H K

end EdgeCurves

noncomputable def PlaneGraph.edgeCurves {V : Type*} {G : SimpleGraph V} (D : PlaneGraph G)
    (w : V → V → ℕ) (wp : ∀ a b, 0<w a b) : EdgeCurves (edgeFamily G w wp) where
  pos := D.pos
  inj := D.inj
  curve e := D.arc (family_adj e)
  simple e := D.simple (family_adj e)
  vertex e u H := D.vertices (family_adj e) H
  cross := by
    intro e f ne
    exact D.cross (family_adj e) (family_adj f) (by rw [family_endpoints e,family_endpoints f]; exact fun h => ne (Subtype.ext h))

end Benjamini

namespace Benjamini

open Set Complex unitInterval

noncomputable def coordinates : ℂ ≃ₗᵢ[ℝ] Plane := Complex.orthonormalBasisOneI.repr

theorem iso_dist {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (conn : G.Connected) (v w : V) : H.dist (e v) (e w) = G.dist v w := by
  obtain ⟨p,hp⟩ := conn.exists_walk_length_eq_dist v w
  have hc := e.connected_iff.mp conn
  obtain ⟨q,hq⟩ := hc.exists_walk_length_eq_dist (e v) (e w)
  apply le_antisymm
  · exact (H.dist_le (p.map e.toHom)).trans_eq ((p.length_map _).trans hp)
  · have h := G.dist_le (q.map e.symm.toHom)
    rw [q.length_map,hq] at h
    simpa using h

theorem transport {V : Type*} {G : SimpleGraph V} (D : PlaneGraph G) (s : Fin 3 → V)
    (p : Fin 3 → Plane) (src : ∀ i, coordinates (D.pos (s i)) = p i)
    (net : ∀ y : ℂ, ∃ v, dist y (D.pos v) ≤ 10) (conn : G.Connected)
    (degree : ∀ v, (G.neighborSet v).encard ≤ (10^10 : ℕ))
    (bounds : ∀ i v, |(G.dist (s i) v : ℝ)-dist (D.pos (s i)) (D.pos v)| ≤ 250) :
    ∃ (N : Set Plane) (H : SimpleGraph N) (t : Fin 3 → N),
      (∀ i, (t i).val = p i) ∧ (∀ y : Plane, ∃ x : N, dist y x.val ≤ 10) ∧
      H.Connected ∧ (∀ x, (H.neighborSet x).encard ≤ (10^10 : ℕ)) ∧ Drawing H ∧
      ∀ i x, |(H.dist (t i) x : ℝ)-dist (p i) x.val| ≤ 250 := by
  classical
  let f (v : V) := coordinates (D.pos v)
  let N := range f
  let e : V ≃ N := Equiv.ofInjective f (coordinates.injective.comp D.inj)
  let H := G.comap e.symm
  let Igraph : H ≃g G := SimpleGraph.Iso.comap e.symm G
  have he (v : V) : (e v).val = f v := rfl
  have he' (v : N) : coordinates (D.pos (e.symm v)) = v.val := congrArg Subtype.val (e.apply_symm_apply v)
  have hc : H.Connected := Igraph.connected_iff.mpr conn
  refine ⟨N,H,fun i => e (s i),fun i => src i,?_,hc,?_,?_,?_⟩
  · intro y
    obtain ⟨v,hv⟩ := net (coordinates.symm y)
    refine ⟨e v,?_⟩
    rwa [he,show f v = coordinates (D.pos v) from rfl,← coordinates.apply_symm_apply y,coordinates.dist_map]
  · intro v
    exact (ENat.card_congr (Igraph.mapNeighborSet v)).le.trans (degree (e.symm v))
  · let arc (u v : N) (h : H.Adj u v) (t : I) := coordinates (D.arc (show G.Adj (e.symm u) (e.symm v) from h) t)
    have mem {u v : N} (h : H.Adj u v) {z : Plane} (hz : z ∈ range (arc u v h)) :
        coordinates.symm z ∈ range (D.arc (show G.Adj (e.symm u) (e.symm v) from h)) := by
      obtain ⟨t,rfl⟩ := hz
      exact ⟨t,(coordinates.symm_apply_apply _).symm⟩
    have vertex {u v : N} (h : H.Adj u v) {x : V} (hit : D.pos x ∈ range (D.arc (show G.Adj (e.symm u) (e.symm v) from h))) :
        e x=u ∨ e x=v := by
      rcases D.vertices _ hit with rfl|rfl <;> simp
    refine ⟨arc,?_,?_⟩
    · intro u v h
      have ha : G.Adj (e.symm u) (e.symm v) := h
      refine ⟨(coordinates.continuous.comp (D.arc ha).continuous).isClosedEmbedding (coordinates.injective.comp (D.simple ha)) |>.isEmbedding,
        (congrArg coordinates (D.arc ha).source).trans (he' u),
        (congrArg coordinates (D.arc ha).target).trans (he' v),?_,?_⟩
      · exact (Set.range_comp coordinates (D.arc ha)).trans ((congrArg (fun A => coordinates '' A) (D.reverse ha)).trans (Set.range_comp coordinates (D.arc ha.symm)).symm)
      · intro x hx
        have hx' := mem h hx
        rw [← he' x,coordinates.symm_apply_apply] at hx'
        simpa using vertex h hx'
    · intro u v a b h k hn z hz
      have H := mem h hz.1
      have K := mem k hz.2
      have ne : s(e.symm u,e.symm v) ≠ s(e.symm a,e.symm b) := by
        intro heq
        have E := congrArg (Sym2.map e) heq
        exact hn (by simpa using E)
      obtain ⟨x,hx⟩ := D.cross _ _ ne _ ⟨H,K⟩
      rw [← hx] at H K
      have pos : z=(e x).val := (coordinates.apply_symm_apply z).symm.trans (congrArg coordinates hx.symm)
      rw [pos]
      exact ⟨(vertex h H).imp (congrArg Subtype.val) (congrArg Subtype.val),
        (vertex k K).imp (congrArg Subtype.val) (congrArg Subtype.val)⟩
  · intro i x
    have ds := iso_dist Igraph hc (e (s i)) x
    change G.dist (e.symm (e (s i))) (e.symm x) = H.dist (e (s i)) x at ds
    rw [← ds,e.symm_apply_apply,← src i,← he' x,coordinates.dist_map]
    exact bounds i (e.symm x)

end Benjamini

namespace Benjamini

theorem potential_walk {V : Type*} {G : SimpleGraph V} (f : V → ℝ)
    (hf : ∀ ⦃x y⦄, G.Adj x y → |f x - f y| ≤ 1) {u v : V} (w : G.Walk u v) :
    |f u - f v| ≤ w.length := by
  induction w with
  | nil => simp
  | @cons u z v h w ih =>
    have hsum := abs_sub_le (f u) (f z) (f v)
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    linarith [hf h]

theorem potential_dist {V : Type*} {G : SimpleGraph V} (f : V → ℝ)
    (hf : ∀ ⦃x y⦄, G.Adj x y → |f x - f y| ≤ 1) {u v : V} (hc : G.Reachable u v) :
    |f u - f v| ≤ G.dist u v := by
  obtain ⟨w, hw⟩ := hc.exists_walk_length_eq_dist
  rw [← hw]
  exact potential_walk f hf w

end Benjamini

/- Subdivision turns the integer costs into unit edges. Every vertex is within ten graph steps and eight Euclidean units of a face center. -/

namespace Benjamini

open Set Complex

noncomputable def curves {p : Fin 3 → ℂ} (S : SpokeSystem p) (hp : Function.Injective p) :
    EdgeCurves (family p) := (S.drawn hp).edgeCurves cost cost_pos

theorem point_near {p : Fin 3 → ℂ} (S : SpokeSystem p) (F : Face p) {z : ℂ} (hz : z ∈ closure F.val) :
    dist (S.center F) z ≤ 8 := by
  have H : closure F.val ⊆ Metric.closedBall (S.center F) 8 := closure_minimal
    (fun w hw => face_diameter F hw (S.center_mem F)) Metric.isClosed_closedBall
  rw [dist_comm]
  exact H hz

theorem source_face {p : Fin 3 → ℂ} (hp : Function.Injective p) (i : Fin 3) :
    ∃ F : Face p, (coarseGraph p).Adj (.inl i) (.inr F) := by
  classical
  obtain ⟨F,_⟩ := face_net p hp (p i)
  obtain ⟨S⟩ := stable_exists hp i F
  obtain ⟨A,_,H⟩ := Finset.univ.exists_min_image S.time (show (Finset.univ : Finset S.Hit).Nonempty from
    ⟨⟨F,S.final_hit⟩,Finset.mem_univ _⟩)
  exact ⟨A.val,S.first_edge hp A (fun B => H B (Finset.mem_univ _))⟩

theorem curve_owner {p : Fin 3 → ℂ} (S : SpokeSystem p) {u v : Vertex p} (h : (coarseGraph p).Adj u v)
    {z : ℂ} (hz : z ∈ range (S.curve h)) :
    ∃ F : Face p, (Sum.inr F = u ∨ Sum.inr F = v) ∧ z ∈ closure F.val := by
  obtain ⟨F,w,k,E,t,rfl⟩ := S.decompose h hz
  have ends : Sum.inr F ∈ s(u,v) := E ▸ Sym2.mem_mk_left (.inr F) w
  refine ⟨F,Sym2.mem_iff.mp ends,?_⟩
  by_cases ht : t=1
  · rw [ht,Path.target]
    cases w with
    | inl i => exact (show Accessible F.val (p i) from k).mem_closure
    | inr G => exact (S.port_mem k.2).1.mem_closure
  exact subset_closure (S.inside F w k t ht)

theorem close_face {p : Fin 3 → ℂ} (S : SpokeSystem p) (hp : Function.Injective p) (x : (family p).Nodes) :
    ∃ (F : Face p) (V : (family p).graph.Walk (.inl (.inr F)) x), V.length ≤ 10 ∧
      dist (S.center F) ((curves S hp).nodePos x) ≤ 8 := by
  let B := family p
  cases x with
  | inl u =>
    cases u with
    | inl i =>
      obtain ⟨F,h⟩ := source_face hp i
      obtain ⟨V,l⟩ := walk_edge h.symm
      exact ⟨F,V,by rw [l]; change 3 ≤ 10; decide,point_near S F (show Accessible F.val (p i) from h).mem_closure⟩
    | inr F =>
      exact ⟨F,.nil,by change 0 ≤ 10; decide,by change dist (S.center F) (S.center F) ≤ 8; simp⟩
  | inr u =>
    rcases u with ⟨e,k⟩
    have H := family_adj e
    have five : B.len e ≤ 5 := cost_le_five H
    let x : B.Nodes := Sum.inr ⟨e,k⟩
    let z := (curves S hp).nodePos x
    have hit : z ∈ range (S.curve H) := mem_range_self _
    obtain ⟨F,E,hF⟩ := curve_owner S H hit
    let W := (B.prefixWalk e k.val k.property.2.le).copy (B.node_zero e) (B.node_inner e _ k.property.1 k.property.2)
    have len : W.length=k.val := by rw [show W.length = _ from SimpleGraph.Walk.length_copy ..]; exact B.prefix_length ..
    have small : k.val ≤ 5 := k.property.2.le.trans five
    rcases E with eq | eq
    · refine ⟨F,W.copy (congrArg Sum.inl eq.symm) rfl,?_,point_near S F hF⟩
      rw [SimpleGraph.Walk.length_copy,len]; omega
    · obtain ⟨V,l⟩ := B.edge_walk e
      refine ⟨F,(V.reverse.append W).copy (congrArg Sum.inl eq.symm) rfl,?_,point_near S F hF⟩
      rw [SimpleGraph.Walk.length_copy,SimpleGraph.Walk.length_append,SimpleGraph.Walk.length_reverse,l,len]
      omega

theorem center_net {p : Fin 3 → ℂ} (S : SpokeSystem p) (hp : Function.Injective p) (y : ℂ) :
    ∃ x : (family p).Nodes, dist y ((curves S hp).nodePos x) ≤ 10 := by
  obtain ⟨z,hz,hd⟩ := (dense_ordinary p hp).exists_mem_open (Metric.isOpen_ball (x := y) (ε := 1))
    ⟨y,Metric.mem_ball_self (by norm_num)⟩
  obtain ⟨L,K,H⟩ := bin_cover hz.1 hz.2
  let F : Face p := ⟨connectedComponentIn (L.bin p K) z,L,K,z,H,rfl⟩
  have hF : z ∈ F.val := mem_connectedComponentIn H
  refine ⟨.inl (.inr F),?_⟩
  change dist y (S.center F) ≤ 10
  have he := face_diameter F hF (S.center_mem F)
  rw [Metric.mem_ball,dist_comm] at hd
  linarith [dist_triangle y z (S.center F)]

theorem full_bounds {p : Fin 3 → ℂ} (S : SpokeSystem p) (hp : Function.Injective p) :
    (family p).graph.Connected ∧
    ∀ i (x : (family p).Nodes), |((family p).graph.dist (.inl (.inl i)) x : ℝ) -
        dist (p i) ((curves S hp).nodePos x)| ≤ 250 := by
  let B := family p
  let G := B.graph
  let c := (curves S hp).nodePos
  have upper (i : Fin 3) (x : B.Nodes) :
      ∃ V : G.Walk (.inl (.inl i)) x, (V.length:ℝ) ≤ dist (p i) (c x) + 230 := by
    obtain ⟨F,T,t,ed⟩ := close_face S hp x
    obtain ⟨W,l⟩ := reach_face hp i F
    have E := (abs_le.mp (face_error F i (subset_closure (S.center_mem F)))).2
    have d := dist_triangle (S.center F) (c x) (p i)
    rw [dist_comm (c x) (p i)] at d
    refine ⟨W.append T,?_⟩
    rw [SimpleGraph.Walk.length_append,Nat.cast_add]
    change dist (S.center F) (c x) ≤ 8 at ed
    linarith [show (T.length:ℝ)≤10 by exact_mod_cast t]
  have conn : G.Connected := G.connected_iff_exists_forall_reachable.mpr
    ⟨.inl (.inl 0),fun x => ⟨(upper 0 x).choose⟩⟩
  refine ⟨conn,?_⟩
  intro i x
  obtain ⟨V,lV⟩ := upper i x
  obtain ⟨F,T,lT,ed⟩ := close_face S hp x
  let P := B.interpolate (vertexPotential i)
  have step {a b : B.Nodes} (h : G.Adj a b) : |P a - P b| ≤ 1 :=
    B.unit_step (vertexPotential i) (fun e => cost_lower i (family_adj e)) h
  have M := abs_le.mp (potential_dist P (fun {_ _} h => step h) (conn (.inl (.inl i)) x))
  have J := abs_le.mp (potential_walk P (fun {_ _} h => step h) T)
  change -(G.dist (.inl (.inl i)) x : ℝ) ≤ dist (p i) (p i) - P x ∧ _ at M
  rw [dist_self,zero_sub] at M
  have E := (abs_le.mp (face_error F i (subset_closure (S.center_mem F)))).1
  have K : facePotential F i - P x ≤ T.length := J.2
  have d := dist_triangle (p i) (S.center F) (c x)
  rw [dist_comm (p i) (S.center F)] at d
  change dist (S.center F) (c x) ≤ 8 at ed
  change |(G.dist (.inl (.inl i)) x : ℝ)-dist (p i) (c x)| ≤ _
  rw [abs_le]
  have U : (G.dist (.inl (.inl i)) x : ℝ) ≤ V.length := by exact_mod_cast G.dist_le V
  constructor <;> linarith [M.1,show (T.length:ℝ) ≤ 10 by exact_mod_cast lT]

theorem full_degree (p : Fin 3 → ℂ) (hp : Function.Injective p) (x : (family p).Nodes) :
    ((family p).graph.neighborSet x).encard ≤ (10^10 : ℕ) := by
  cases x with
  | inl u =>
    exact ((lifted_base_degree (G := coarseGraph p) cost cost_pos u).trans (coarse_degree hp u)).trans
      (by exact_mod_cast (show 8651523843 ≤ 10^10 by decide))
  | inr u =>
    exact ((family p).interior_degree u.1 u.2).trans (by norm_num)

end Benjamini

open Benjamini in
theorem OMA.solution : type_of% @OMA.S_arxiv_2606_13271.main := by
  refine ⟨10^10,250,by norm_num,?_⟩
  intro pts independent
  let p (i : Fin 3) := coordinates.symm (pts i)
  have hp : Function.Injective p := coordinates.symm.injective.comp independent.injective
  obtain ⟨S⟩ := spokes_exist hp
  let D := (curves S hp).draw
  let s (i : Fin 3) : (family p).Nodes := .inl (.inl i)
  obtain ⟨conn,metric⟩ := full_bounds S hp
  exact transport D s pts (fun i => coordinates.apply_symm_apply (pts i))
    (center_net S hp) conn (full_degree p hp) metric
