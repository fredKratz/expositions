import OMAStatements.S_mo_164167

open Matrix
open OMA.S_mo_164167 (Mat G)

namespace OMA.Mo164167Aux

private theorem compact_unitary :
    IsCompact (unitaryGroup (Fin 2) ℂ : Set Mat) := by
  let K : Set Mat := Set.univ.pi fun _ : Fin 2 =>
    Set.univ.pi fun _ : Fin 2 => Metric.closedBall (0 : ℂ) 1
  have hK : IsCompact K :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine hK.of_isClosed_subset isClosed_unitary ?_
  intro A hA
  have h := mem_unitaryGroup_iff.mp hA
  intro i hi j hj
  have he := congrArg (fun B : Mat => B i i) h
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Complex.star_def, Complex.mul_conj, Fin.sum_univ_two, Matrix.one_apply_eq,
    ← Complex.ofReal_add] at he
  have hsum : Complex.normSq (A i 0) + Complex.normSq (A i 1) = 1 := by exact_mod_cast he
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hsum
  rw [Metric.mem_closedBall, dist_zero_right]
  fin_cases j
  · change ‖A i 0‖ ≤ 1
    nlinarith [norm_nonneg (A i 0), sq_nonneg ‖A i 1‖]
  · change ‖A i 1‖ ≤ 1
    nlinarith [norm_nonneg (A i 1), sq_nonneg ‖A i 0‖]

/- The two components are recovered from the sum and difference with its star. -/
private theorem decomposition (Z : Mat) :
    ∃! P : Mat × Mat, star P.1 = -P.1 ∧ star P.2 = -P.2 ∧
      Z = P.1 + Complex.I • P.2 := by
  let c : ℂ := 1 / 2
  let d : ℂ := -Complex.I / 2
  have hc : star c = c := by simp [c]
  have hd : star d = -d := by simp [d, neg_div]
  have hI : star Complex.I = -Complex.I := Complex.conj_I
  have hsq := Complex.I_mul_I
  refine ⟨(c • (Z - star Z), d • (Z + star Z)), ⟨?_, ?_, ?_⟩, ?_⟩
  · change star (c • (Z - star Z)) = _
    rw [star_smul, hc, star_sub, star_star]
    module
  · change star (d • (Z + star Z)) = _
    rw [star_smul, hd, star_add, star_star]
    module
  · change Z = c • (Z - star Z) + Complex.I • (d • (Z + star Z))
    have hh : Complex.I * d = c := by dsimp [c, d]; linear_combination (-1 / 2 : ℂ) * hsq
    rw [smul_smul, hh]
    dsimp [c]
    module
  · rintro ⟨U, V⟩ ⟨hU, hV, hZ⟩
    change star U = -U at hU
    change star V = -V at hV
    change Z = U + Complex.I • V at hZ
    have hZ' : star Z = -U + Complex.I • V := by
      rw [hZ, star_add, star_smul, hU, hV, hI, neg_smul, smul_neg, neg_neg]
    apply Prod.ext
    · change U = c • (Z - star Z)
      rw [hZ', hZ]
      dsimp [c]
      module
    · change V = d • (Z + star Z)
      rw [hZ', hZ]
      have hh : d * Complex.I = c := by
        dsimp [c, d]
        linear_combination (-1 / 2 : ℂ) * hsq
      have hf : (U + Complex.I • V) + (-U + Complex.I • V) =
          Complex.I • (V + V) := by module
      rw [hf, smul_smul, hh]
      dsimp [c]
      module

private noncomputable def affine (n : ℕ) (z : ℂ) : G :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(2 : ℂ)^n, 0; z, 1]
    (by simp [Matrix.det_fin_two_of])

private theorem affine_zero : affine 0 0 = 1 := by
  apply Units.ext
  change !![(2 : ℂ)^0, 0; 0, 1] = (1 : Mat)
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private theorem affine_mul (n m : ℕ) (z w : ℂ) :
    affine n z * affine m w = affine (n + m) (z * 2^m + w) := by
  apply Units.ext
  change !![(2 : ℂ)^n, 0; z, 1] * !![(2 : ℂ)^m, 0; w, 1] =
    !![(2 : ℂ)^(n+m), 0; z * 2^m + w, 1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, pow_add]

private theorem affine_entry (n : ℕ) (z : ℂ) : (affine n z : Mat) 1 0 = z := by
  rfl

private def Geodesic (M : Type) [MetricSpace M] : Prop :=
  ∀ x y : M, ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 →
    ∃ p : M, dist x p = t * dist x y ∧ dist p y = (1 - t) * dist x y

private def Comparison (M : Type) [MetricSpace M] : Prop :=
  ∀ x y z p : M, ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 →
    dist x p = t * dist x y → dist p y = (1 - t) * dist x y →
    (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 -
      t * (1 - t) * dist x y ^ 2 ≤ dist z p ^ 2

/- Applying comparison on both sides from the common origin bounds radial separation. -/
private theorem radial {M : Type} [MetricSpace M] (h : Comparison M)
    {o x y p q : M} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hp : dist o p = t * dist o x) (hpx : dist p x = (1-t) * dist o x)
    (hq : dist o q = t * dist o y) (hqy : dist q y = (1-t) * dist o y) :
    t * dist x y ≤ dist p q := by
  have h₁ := h o x q p t ht hp hpx
  have h₂ := h o y x q t ht hq hqy
  rw [dist_comm q o, hq, dist_comm q x, dist_comm q p] at h₁
  rw [dist_comm x o] at h₂
  apply (sq_le_sq₀ (mul_nonneg ht.1 dist_nonneg) dist_nonneg).mp
  have h₃ := mul_le_mul_of_nonneg_left h₂ ht.1
  nlinarith only [h₁, h₃]

private noncomputable def pulled {M : Type} [MetricSpace M] (e : G ≃ₜ M) (x y : G) : ℝ :=
  dist (e x) (e y)

private theorem local_compact_G : WeaklyLocallyCompactSpace G := by
  let : WeaklyLocallyCompactSpace Mat := by
    change WeaklyLocallyCompactSpace (Fin 2 → Fin 2 → ℂ)
    infer_instance
  change WeaklyLocallyCompactSpace Matˣ
  infer_instance

/- A finite cover near the identity controls balls of every larger radius. -/
private theorem uniform_cover {M : Type} [MetricSpace M] (e : G ≃ₜ M)
    (left : ∀ a x y : G, pulled e (a*x) (a*y) = pulled e x y)
    (geo : Geodesic M) (cmp : Comparison M) {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε) :
    ∃ s : Finset M, ∀ R : ℝ, L ≤ R → ∀ c : G, ∃ v : s → G,
      ∀ x : G, pulled e c x ≤ R → ∃ j : s,
        pulled e (v j) x < R / 2 ∧ (R = L → pulled e (v j) x < ε / 2) := by
  classical
  let : WeaklyLocallyCompactSpace G := local_compact_G
  let : WeaklyLocallyCompactSpace M := e.symm.isClosedEmbedding.weaklyLocallyCompactSpace
  obtain ⟨r₀, hr₀, hc₀⟩ := Metric.exists_isCompact_closedBall (e 1)
  let r := min r₀ L
  have hr : 0 < r := lt_min hr₀ hL
  have hrL : r ≤ L := min_le_right _ _
  have hc : IsCompact (Metric.closedBall (e 1) r) :=
    hc₀.of_isClosed_subset Metric.isClosed_closedBall
      (Metric.closedBall_subset_closedBall (min_le_left _ _))
  let δ := min (r / 4) ((r / L) * (ε / 4))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  obtain ⟨s, _, hs, hcov⟩ := hc.finite_cover_balls hδ
  refine ⟨hs.toFinset, ?_⟩
  intro R hR c
  have hR₀ : 0 < R := hL.trans_le hR
  let t := r / R
  have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hR₀).mpr (hrL.trans hR)⟩
  have htr : t * R = r := div_mul_cancel₀ _ hR₀.ne'
  let B := {x : G // pulled e 1 x ≤ R}
  have hgeo (x : B) : ∃ p, dist (e 1) p = t * dist (e 1) (e x.1) ∧
      dist p (e x.1) = (1 - t) * dist (e 1) (e x.1) := geo _ _ _ ht
  choose p hp hpx using hgeo
  have hlabel (x : B) : ∃ j : hs.toFinset, dist (p x) j.1 < δ := by
    have hm : p x ∈ Metric.closedBall (e 1) r := by
      rw [Metric.mem_closedBall, dist_comm, hp, ← htr]
      exact mul_le_mul_of_nonneg_left x.2 ht.1
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov hm)
    obtain ⟨hjs, hj⟩ := Set.mem_iUnion.mp hj
    exact ⟨⟨j, hs.mem_toFinset.mpr hjs⟩, hj⟩
  choose label hl using hlabel
  let b₀ : B := ⟨1, by simpa [pulled] using hR₀.le⟩
  let v (j : hs.toFinset) : B :=
    if h : ∃ x, label x = j then h.choose else b₀
  refine ⟨fun j => c * (v j).1, ?_⟩
  intro x hx
  have heq : c * (c⁻¹ * x) = x := by simp
  have hx' : pulled e 1 (c⁻¹ * x) ≤ R := by
    rw [← left c 1 (c⁻¹ * x), mul_one, heq]
    exact hx
  let y : B := ⟨c⁻¹ * x, hx'⟩
  let j := label y
  have hv : label (v j) = j := by
    have hh : ∃ x, label x = j := ⟨y, rfl⟩
    dsimp only [v]
    rw [dif_pos hh]
    exact hh.choose_spec
  refine ⟨j, ?_⟩
  have hd : pulled e (c * (v j).1) x = pulled e (v j).1 y.1 := by
    simpa [y, heq] using left c (v j).1 (c⁻¹ * x)
  rw [hd]
  have hclose : t * pulled e (v j).1 y.1 < 2 * δ := by
    have h₁ := hl (v j)
    rw [hv] at h₁
    have h₂ := hl y
    have h₃ := dist_triangle (p (v j)) j.1 (p y)
    rw [dist_comm j.1 (p y)] at h₃
    exact (radial cmp ht (hp (v j)) (hpx (v j)) (hp y) (hpx y)).trans_lt
      (h₃.trans_lt (by linarith))
  have ht₀ : 0 < t := div_pos hr hR₀
  constructor
  · apply (mul_lt_mul_iff_right₀ ht₀).mp
    calc
      _ < 2 * δ := hclose
      _ ≤ 2 * (r / 4) := mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
      _ = t * (R / 2) := by rw [show t * (R / 2) = (t * R) / 2 by ring, htr]; ring
  · intro hRL
    apply (mul_lt_mul_iff_right₀ ht₀).mp
    calc
      _ < 2 * δ := hclose
      _ ≤ 2 * ((r / L) * (ε / 4)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
      _ = t * (ε / 2) := by dsimp [t]; rw [hRL]; ring

/- Distinct integer entries at the same level differ by a nonzero integer translation. -/
private theorem affine_separation {M : Type} [MetricSpace M] (e : G ≃ₜ M)
    (left : ∀ a x y : G, pulled e (a*x) (a*y) = pulled e x y) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (n i j : ℕ), i ≠ j →
      ε ≤ pulled e (affine n i) (affine n j) := by
  have hv : Continuous (Units.val : G → Mat) := Units.continuous_val
  have h1 : Continuous (fun A : Mat => A 1 0) :=
    (continuous_apply 0).comp (continuous_apply 1)
  have hc : Continuous (fun x : M => ‖(e.symm x : Mat) 1 0‖) :=
    (h1.comp (hv.comp e.symm.continuous)).norm
  have ho : IsOpen {x : M | ‖(e.symm x : Mat) 1 0‖ < 1} :=
    isOpen_lt hc continuous_const
  have hm : e 1 ∈ {x : M | ‖(e.symm x : Mat) 1 0‖ < 1} := by
    change ‖(e.symm (e 1) : Mat) 1 0‖ < 1
    norm_num [Matrix.one_apply]
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp ho (e 1) hm
  refine ⟨ε, hε, ?_⟩
  have htrans (z : ℤ) (hz : z ≠ 0) : ε ≤ pulled e 1 (affine 0 z) := by
    by_contra! hh
    have hh' : e (affine 0 z) ∈ Metric.ball (e 1) ε :=
      Metric.mem_ball.mpr (by simpa [pulled, dist_comm] using hh)
    have h := hb hh'
    change ‖(e.symm (e (affine 0 z)) : Mat) 1 0‖ < 1 at h
    rw [e.symm_apply_apply, affine_entry, Complex.norm_intCast] at h
    have hz' : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
    exact (not_lt_of_ge hz') h
  intro n i j hij
  let z : ℤ := (j : ℤ) - (i : ℤ)
  have hz : z ≠ 0 := by dsimp [z]; omega
  have heq : affine n (i : ℂ) * affine 0 (z : ℂ) = affine n (j : ℂ) := by
    rw [affine_mul, Nat.add_zero, pow_zero, mul_one]
    congr 1
    dsimp [z]
    push_cast
    ring
  simpa only [← left (affine n i) 1 (affine 0 z), mul_one, heq] using htrans z hz

private theorem affine_radius {M : Type} [MetricSpace M] (e : G ≃ₜ M)
    (left : ∀ a x y : G, pulled e (a*x) (a*y) = pulled e x y)
    {L : ℝ} (h0 : pulled e 1 (affine 1 0) ≤ L) (h1 : pulled e 1 (affine 1 1) ≤ L) :
    ∀ n k : ℕ, k < 2^n → pulled e 1 (affine n k) ≤ (n : ℝ)*L := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have : k = 0 := by simpa using hk
    subst k
    simp [affine_zero, pulled]
  | succ n ih =>
    intro k hk
    have hq : k / 2 < 2^n := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by
      simpa only [pow_succ] using hk)
    have hm : pulled e 1 (affine 1 ((k % 2 : ℕ) : ℂ)) ≤ L := by
      have : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases this with h | h <;> simp [h, h0, h1]
    have hk' : (k : ℂ) = ((k / 2 : ℕ) : ℂ) * 2 + ((k % 2 : ℕ) : ℂ) := by
      exact_mod_cast (show k = k / 2 * 2 + k % 2 by omega)
    let a := affine n ((k / 2 : ℕ) : ℂ)
    let b := affine 1 ((k % 2 : ℕ) : ℂ)
    have heq : a * b = affine (n + 1) (k : ℂ) := by
      simp only [a, b, affine_mul, pow_one, ← hk']
    calc
      pulled e 1 (affine (n+1) k) = pulled e 1 (a * b) := by rw [heq]
      _ ≤ pulled e 1 a + pulled e a (a * b) := dist_triangle _ _ _
      _ = pulled e 1 a + pulled e 1 b := by rw [← left a 1 b, mul_one]
      _ ≤ (n : ℝ) * L + L := add_le_add (ih _ hq) hm
      _ = ((n+1 : ℕ) : ℝ) * L := by push_cast; ring

private theorem iterated_cover {M : Type} [MetricSpace M] (e : G ≃ₜ M)
    {L ε : ℝ} (hL : 0 < L) (s : Finset M)
    (cover : ∀ R : ℝ, L ≤ R → ∀ c : G, ∃ v : s → G,
      ∀ x : G, pulled e c x ≤ R → ∃ j : s,
        pulled e (v j) x < R / 2 ∧ (R = L → pulled e (v j) x < ε / 2)) :
    ∀ k (c : G), ∃ f : (Fin (k+1) → s) → G,
      ∀ x : G, pulled e c x ≤ (2 : ℝ)^k * L →
        ∃ j, pulled e (f j) x < ε / 2 := by
  intro k
  induction k with
  | zero =>
    intro c
    obtain ⟨v, hv⟩ := cover L le_rfl c
    refine ⟨fun u => v (u 0), ?_⟩
    intro x hx
    obtain ⟨j, _, hj⟩ := hv x (by simpa using hx)
    exact ⟨fun _ => j, hj rfl⟩
  | succ k ih =>
    intro c
    let R := (2 : ℝ)^(k+1) * L
    have hR : L ≤ R := le_mul_of_one_le_left hL.le (one_le_pow₀ (by norm_num))
    obtain ⟨v, hv⟩ := cover R hR c
    choose f hf using fun j : s => ih (v j)
    refine ⟨fun u => f (u 0) (fun i => u i.succ), ?_⟩
    intro x hx
    obtain ⟨j, hj, _⟩ := hv x hx
    have hR' : R / 2 = (2 : ℝ)^k * L := by dsimp [R]; rw [pow_succ]; ring
    obtain ⟨u, hu⟩ := hf j x (hR' ▸ hj.le)
    exact ⟨Fin.cons j u, by simpa using hu⟩

private theorem growth_contradiction (N k : ℕ) (hk : k = 2 * (N + 1)) :
    N^(k+1) < 2^(2^k) := by
  have hn : N ≤ 2^N := (Nat.lt_pow_self (by decide : 1 < 2)).le
  have hm : N * (k + 1) < 2^k := by
    have h := Nat.two_mul_sq_add_one_le_two_pow_two_mul (N + 1)
    rw [← hk] at h
    calc
      N * (k + 1) < 2 * (N + 1)^2 + 1 := by rw [hk]; nlinarith
      _ ≤ 2^k := h
  calc
    N^(k+1) ≤ (2^N)^(k+1) := Nat.pow_le_pow_left hn _
    _ = 2^(N*(k+1)) := (pow_mul ..).symm
    _ < 2^(2^k) := Nat.pow_lt_pow_right (by decide) hm

private theorem no_comparison {M : Type} [MetricSpace M] (e : G ≃ₜ M)
    (left : ∀ a x y : G, pulled e (a*x) (a*y) = pulled e x y)
    (geo : Geodesic M) : ¬ Comparison M := by
  classical
  intro cmp
  obtain ⟨ε, hε, separate⟩ := affine_separation e left
  let L := max 1 (max (pulled e 1 (affine 1 0)) (pulled e 1 (affine 1 1)))
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  have h0 : pulled e 1 (affine 1 0) ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have h1 : pulled e 1 (affine 1 1) ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨s, cover⟩ := uniform_cover e left geo cmp hL hε
  let N := s.card
  let k := 2 * (N + 1)
  let n := 2^k
  obtain ⟨f, hf⟩ := iterated_cover e hL s cover k 1
  let point (i : Fin (2^n)) := affine n (i.val : ℂ)
  have hn : (n : ℝ) = (2 : ℝ)^k := by simp [n]
  have hpoint (i : Fin (2^n)) : ∃ j, pulled e (f j) (point i) < ε / 2 := by
    apply hf
    rw [← hn]
    exact affine_radius e left h0 h1 n i.val i.isLt
  choose index hi using hpoint
  have hi_inj : Function.Injective index := by
    intro i j hij
    by_contra hne
    have hu := hi i
    have hv := hi j
    rw [← hij] at hv
    have hdist : pulled e (point i) (point j) < ε := calc
      _ ≤ pulled e (point i) (f (index i)) + pulled e (f (index i)) (point j) :=
        dist_triangle _ _ _
      _ < ε := by
        rw [show pulled e (point i) (f (index i)) = pulled e (f (index i)) (point i)
          from dist_comm _ _]
        linarith
    exact (not_lt_of_ge (separate n i.val j.val (fun h => hne (Fin.ext h)))) hdist
  have hcard := Fintype.card_le_of_injective index hi_inj
  have h' : 2^(2^k) ≤ N^(k+1) := by simpa [n, N] using hcard
  exact (not_le_of_gt (growth_contradiction N k rfl)) h'

end OMA.Mo164167Aux

theorem OMA.solution : type_of% @OMA.S_mo_164167.main := by
  refine ⟨OMA.Mo164167Aux.compact_unitary, OMA.Mo164167Aux.decomposition, ?_⟩
  intro M _ e left geo
  exact OMA.Mo164167Aux.no_comparison e left geo
