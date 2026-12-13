import OMAStatements.S_arxiv_1810_03175

open OMA.S_arxiv_1810_03175 Filter
open scoped Topology
namespace TakagiProof

private lemma tent_pos (x : ℝ) : 0 ≤ tent x := abs_nonneg _
private lemma tent_le (x : ℝ) (m : ℤ) : tent x ≤ |x-(m:ℝ)| := round_le _ _
private lemma tent_add (x y : ℝ) : tent (x+y) ≤ tent x + tent y := by
  calc
    _ ≤ |x+y-((round x+round y:ℤ):ℝ)| := tent_le _ _
    _ = |(x-(round x:ℝ))+(y-(round y:ℝ))| := by push_cast; ring_nf
    _ ≤ _ := abs_add_le _ _
private lemma tent_abs (x : ℝ) : tent x ≤ |x| := by simpa using tent_le x 0
private lemma tent_per (x : ℝ) (k : ℤ) : tent (x+k) = tent x := by
  simp [tent, round_add_intCast]
private lemma tent_neg (x : ℝ) : tent (-x) = tent x := by
  have aux (z : ℝ) : tent (-z) ≤ tent z := by
    calc
      _ ≤ |-z - ((-round z : ℤ) : ℝ)| := tent_le _ _
      _ = |-(z-(round z:ℝ))| := by push_cast; ring_nf
      _ = _ := abs_neg _
  exact le_antisymm (aux x) (by simpa using aux (-x))

private noncomputable def P (n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, tent (2^i*x)/2^i
private lemma p_succ (n : ℕ) (x : ℝ) : P (n+1) x = tent x + P n (2*x)/2 := by
  rw [P, Finset.sum_range_succ', P, Finset.sum_div]
  simp only [pow_zero, one_mul, div_one]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [pow_succ]
  ring_nf
private lemma p_mono (n : ℕ) (x : ℝ) : P n x ≤ P (n+1) x := by
  simp only [P, Finset.sum_range_succ, le_add_iff_nonneg_right]
  exact div_nonneg (tent_pos _) (by positivity)
private lemma p_add (n : ℕ) (x y : ℝ) : P n (x+y) ≤ P n x + P n y := by
  simp only [P, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_add, ← add_div]
  exact div_le_div_of_nonneg_right (tent_add _ _) (by positivity)

-- The doubled midpoint term is bounded by the two endpoints plus a single tent.
private lemma mid (n : ℕ) (x h : ℝ) :
    2*P n x ≤ P n (x-h) + P n (x+h) + 2*tent x := by
  cases n with
  | zero => simpa [P] using tent_pos x
  | succ n =>
    have hs := p_add (n+1) (x-h) (x+h)
    rw [show x-h+(x+h)=2*x by ring] at hs
    have hm := p_mono n (2*x)
    rw [p_succ n x]
    linarith

private lemma p_bound (n : ℕ) (x h : ℝ) (hh : 0 ≤ h) :
    2*P n x ≤ P n (x-h) + P n (x+h) + 4*h := by
  induction n generalizing x h with
  | zero => simp [P]; linarith
  | succ n ih =>
    let l := round (x-h)
    let r := round (x+h)
    have hl := abs_sub_round (x-h)
    have hr := abs_sub_round (x+h)
    change |x-h-(l:ℝ)| ≤ _ at hl
    change |x+h-(r:ℝ)| ≤ _ at hr
    rw [abs_le] at hl hr
    simp only [p_succ n, mul_sub, mul_add]
    by_cases hlr : l = r
    · have hm := tent_le x l
      have h1 := le_abs_self (x-h-(l:ℝ))
      have h2 := le_abs_self (x+h-(r:ℝ))
      have h3 := neg_le_abs (x-h-(l:ℝ))
      have h4 := neg_le_abs (x+h-(r:ℝ))
      have hi := ih (2*x) (2*h) (by positivity)
      rw [show tent (x-h) = |x-h-(l:ℝ)| from rfl, show tent (x+h) = |x+h-(r:ℝ)| from rfl]
      rw [hlr] at *
      rcases le_total 0 (x-(r:ℝ)) with hz|hz
      · rw [abs_of_nonneg hz] at hm; linarith
      · rw [abs_of_nonpos hz] at hm; linarith
    · have hlt : l < r := lt_of_le_of_ne (by dsimp [l,r]; rw [round_eq, round_eq]; apply Int.floor_mono; linarith) hlr
      have hdiff : (l:ℝ)+1 ≤ r := by exact_mod_cast hlt
      have hm := tent_le (2*x) (2*l+1)
      push_cast at hm
      have ht : tent (2*x) ≤ 2*h := hm.trans (abs_le.mpr ⟨by linarith, by linarith⟩)
      have hi := mid n (2*x) (2*h)
      have hu := tent_add (x-h) h
      have hv := tent_add (x+h) (-h)
      rw [sub_add_cancel] at hu
      rw [show x+h+-h=x by ring] at hv
      have h1 := tent_abs h
      have h2 := tent_abs (-h)
      rw [abs_neg, abs_of_nonneg hh] at h2
      rw [abs_of_nonneg hh] at h1
      linarith

private lemma summ (x : ℝ) : Summable (fun n : ℕ => tent (2^n*x)/2^n) := by
  apply Summable.of_nonneg_of_le (fun _ => div_nonneg (tent_pos _) (by positivity))
    (f := fun n : ℕ => (1/2:ℝ)^n)
  · intro n
    rw [div_pow, one_pow]
    exact div_le_div_of_nonneg_right ((abs_sub_round _).trans (by norm_num)) (by positivity)
  · exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
private lemma p_lim (x : ℝ) : Tendsto (fun n => P n x) atTop (𝓝 (takagi x)) :=
  (summ x).hasSum.tendsto_sum_nat
private lemma bound (x h : ℝ) : 2 * takagi x ≤ takagi (x-h) + takagi (x+h) + 4*|h| := by
  have aux (u : ℝ) (hu : 0 ≤ u) : 2*takagi x ≤ takagi (x-u)+takagi (x+u)+4*u :=
    le_of_tendsto_of_tendsto' (tendsto_const_nhds.mul (p_lim x))
      (((p_lim _).add (p_lim _)).add tendsto_const_nhds) (fun n => p_bound n x u hu)
  rcases le_total 0 h with hh|hh
  · simpa [abs_of_nonneg hh] using aux h hh
  · simpa [abs_of_nonpos hh, ← sub_eq_add_neg, add_comm (takagi (x+h))] using aux (-h) (by linarith)
private lemma split_at (n : ℕ) (x : ℝ) :
    takagi x = P n x + takagi (2^n*x)/2^n := by
  rw [takagi, ← (summ x).sum_add_tsum_nat_add n]
  congr 1
  rw [takagi, ← tsum_div_const]
  apply tsum_congr
  intro i
  rw [pow_add]
  ring_nf
private lemma t_per (x : ℝ) (k : ℤ) : takagi (x+k) = takagi x := by
  apply tsum_congr
  intro i
  rw [mul_add]
  have h := tent_per (2^i*x) ((2:ℤ)^i*k)
  push_cast at h
  rw [h]
private lemma t_neg (x : ℝ) : takagi (-x) = takagi x := by
  apply tsum_congr
  intro i
  rw [mul_neg, tent_neg]
private lemma t_zero : takagi 0 = 0 := by simp [takagi,tent]
private lemma peak (K : ℕ) : ∃ u : ℝ, 0 < u ∧ u ≤ 1/2 ∧ K*u ≤ takagi u := by
  let u : ℝ := 1/2^(K+1)
  have hu : 0 < u := by dsimp [u]; positivity
  have hhalf : u ≤ 1/2 := by
    dsimp [u]
    gcongr
    rw [pow_succ]; linarith [(one_le_pow₀ (by norm_num : 1 ≤ (2:ℝ)) : 1 ≤ (2:ℝ)^K)]
  refine ⟨u,hu,hhalf,?_⟩
  have hp : P K u = K*u := by
    unfold P
    calc
      _ = ∑ _i ∈ Finset.range K, u := by
        apply Finset.sum_congr rfl
        intro i hi
        have hlt := Finset.mem_range.mp hi
        have hp : (2:ℝ)^i < 2^K := pow_lt_pow_right₀ (by norm_num) hlt
        have hiu : 2^i*u < 1/2 := by
          dsimp [u]; rw [pow_succ]; field_simp; linarith
        have hz : 0 ≤ 2^i*u := by positivity
        rw [tent, round_eq_zero_iff.mpr ⟨by linarith, hiu⟩]
        simp [abs_of_nonneg hz]
      _ = _ := by simp
  rw [← hp]
  exact (summ u).sum_le_tsum _ (fun _ _ => div_nonneg (tent_pos _) (by positivity))

-- A symmetric difference at any dyadic center retains its entire repeated tent cusp.
private lemma cusp (n : ℕ) (k : ℤ) (u : ℝ) (hu : 0 ≤ u) :
    let d := (2:ℝ)^n
    2*takagi ((k:ℝ)/d) + (2*takagi u-4*u)/d ≤
      takagi ((k:ℝ)/d-u/d) + takagi ((k:ℝ)/d+u/d) := by
  dsimp only
  let d : ℝ := 2^n
  have hd : 0 < d := by dsimp [d]; positivity
  change 2*takagi ((k:ℝ)/d) + (2*takagi u-4*u)/d ≤ _
  have hc (z : ℝ) : takagi ((k:ℝ)/d+z/d) = P n ((k:ℝ)/d+z/d) + takagi z/d := by
    rw [split_at n]
    change _ + takagi (d*(_/d+z/d))/d = _
    rw [show d*((k:ℝ)/d+z/d)=z+k by field_simp; ring, t_per]
  have h0 := hc 0
  have hm := hc (-u)
  simp [t_zero] at h0
  simp [neg_div, ← sub_eq_add_neg, t_neg] at hm
  rw [h0, hm, hc u]
  have h := p_bound n ((k:ℝ)/d) (u/d) (div_nonneg hu hd.le)
  linarith [show (2*takagi u-4*u)/d = 2*(takagi u/d)-4*(u/d) by ring]

private def D (x y a b : ℝ) : Prop := ∃ L : ℝ, ∀ ε > (0:ℝ),
    ∃ δ > (0:ℝ), ∀ t ∈ Set.Ioo 0 δ,
      |takagi (x+t*a) + takagi (y+t*b) - (takagi x + takagi y) - L*t| ≤ ε*t

private lemma horizontal (x y b : ℝ) : ¬ D x y 1 b := by
  rintro ⟨L,hL⟩
  obtain ⟨K,hK⟩ := exists_nat_gt (3+2*|b|)
  obtain ⟨u,hu,hu',hKu⟩ := peak K
  obtain ⟨δ,hδ,h⟩ := hL (u/16) (by positivity)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (3/δ) (by norm_num : 1 < (2:ℝ))
  let d : ℝ := 2^n
  have hd : 0 < d := by dsimp [d]; positivity
  have hdδ : 3 < δ*d := by simpa [mul_comm,d] using (div_lt_iff₀ hδ).mp hn
  let k : ℤ := ⌈d*x⌉+1
  let r : ℝ := (k:ℝ)/d - x
  let s : ℝ := u/d
  have hdr : d*r = (k:ℝ)-d*x := by dsimp [r]; field_simp
  have hds : d*s = u := by dsimp [s]; field_simp
  have hr₁ : 1 ≤ d*r := by rw [hdr]; dsimp [k]; push_cast; linarith [Int.le_ceil (d*x)]
  have hr₂ : d*r ≤ 2 := by rw [hdr]; dsimp [k]; push_cast; linarith [Int.ceil_lt_add_one (d*x)]
  have hs : 0 < s := div_pos hu hd
  have hrm : 0 < r-s := (mul_pos_iff_of_pos_left hd).mp (by rw [mul_sub]; linarith)
  have hrp : r+s < δ := (mul_lt_mul_iff_right₀ hd).mp (by rw [mul_add]; linarith)
  have hm := abs_le.mp (h (r-s) ⟨hrm,by linarith⟩)
  have hp := abs_le.mp (h (r+s) ⟨by linarith,hrp⟩)
  have hc := abs_le.mp (h r ⟨by linarith,by linarith⟩)
  simp only [mul_one] at hm hp hc
  let f := fun t : ℝ => takagi (x+t) + takagi (y+t*b)
  have upper : f (r-s) + f (r+s) - 2*f r ≤ 4*(u/16)*r := by
    dsimp [f]; linarith [hm.2, hp.2, hc.1]
  have hxp : x+r = (k:ℝ)/d := by dsimp [r]; ring
  have lower := cusp n k u hu.le
  change 2*takagi ((k:ℝ)/d) + (2*takagi u-4*u)/d ≤
    takagi ((k:ℝ)/d-s) + takagi ((k:ℝ)/d+s) at lower
  rw [← hxp] at lower
  have second := bound (y+r*b) (s*b)
  rw [abs_mul, abs_of_pos hs] at second
  have tot : (2*takagi u-4*u)/d - 4*(s*|b|) ≤ 4*(u/16)*r := by
    dsimp [f] at upper
    rw [show x+(r-s)=x+r-s by ring, show x+(r+s)=x+r+s by ring,
      show y+(r-s)*b=y+r*b-s*b by ring, show y+(r+s)*b=y+r*b+s*b by ring] at upper
    linarith
  have ht := mul_le_mul_of_nonneg_right tot hd.le
  rw [sub_mul, div_mul_cancel₀ _ hd.ne'] at ht
  have hbd := mul_le_mul_of_nonneg_left hr₂ hu.le
  have hk := mul_lt_mul_of_pos_right hK hu
  nlinarith [show s * |b| * d=u*|b| by rw [← hds]; ring,
    show u*r*d=u*(d*r) by ring]

private lemma positive_first (x y a b : ℝ) (ha : 0 < a) : ¬ D x y a b := by
  rintro ⟨L,hL⟩
  apply horizontal x y (b/a)
  refine ⟨L/a,fun ε hε => ?_⟩
  obtain ⟨δ,hδ,h⟩ := hL (ε*a) (mul_pos hε ha)
  refine ⟨δ*a,mul_pos hδ ha,fun t ht => ?_⟩
  have q := h (t/a) ⟨div_pos ht.1 ha,(div_lt_iff₀ ha).mpr ht.2⟩
  rw [div_mul_cancel₀ _ ha.ne', show t/a*b=t*(b/a) by ring,
    show L*(t/a)=(L/a)*t by ring, show ε*a*(t/a)=ε*t by field_simp] at q
  simpa using q

private lemma first (x y a b : ℝ) (ha : a ≠ 0) : ¬ D x y a b := by
  rcases lt_or_gt_of_ne ha with hn|hp
  · rintro ⟨L,hL⟩
    apply positive_first (-x) y (-a) b (by linarith)
    refine ⟨L,fun ε he => ?_⟩
    obtain ⟨δ,hd,h⟩ := hL ε he
    refine ⟨δ,hd,fun t ht => ?_⟩
    rw [show -x+t*(-a)=-(x+t*a) by ring,t_neg,t_neg]
    exact h t ht
  · exact positive_first _ _ _ _ hp

end TakagiProof
theorem OMA.solution : type_of% @OMA.S_arxiv_1810_03175.main := by
  intro x y _ _ a b hab _
  rcases hab with ha|hb
  · exact TakagiProof.first x y a b ha
  · rintro ⟨L,hL⟩
    apply TakagiProof.first y x b a hb
    refine ⟨L,fun ε he => ?_⟩
    obtain ⟨δ,hd,h⟩ := hL ε he
    refine ⟨δ,hd,fun t ht => ?_⟩
    simpa only [add_comm (takagi (x+t*a)), add_comm (takagi x)] using h t ht
