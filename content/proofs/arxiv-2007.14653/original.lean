import OMAStatements.S_arxiv_2007_14653

open Filter Set OMA.S_arxiv_2007_14653
open scoped Topology

private noncomputable def L1 : Vec 2 × Vec 1 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (0 : Fin 2)).comp (ContinuousLinearMap.fst ℝ (Vec 2) (Vec 1)) -
  (ContinuousLinearMap.proj (0 : Fin 1)).comp (ContinuousLinearMap.snd ℝ (Vec 2) (Vec 1))

private noncomputable def Lsw : Vec 2 × Vec 1 →L[ℝ] Vec 1 :=
  ContinuousLinearMap.pi fun _ =>
    (ContinuousLinearMap.proj (1 : Fin 2)).comp (ContinuousLinearMap.fst ℝ (Vec 2) (Vec 1))

private noncomputable def cexP : Problem 2 1 0 2 where
  decisionDomain := Set.univ
  switchDomain := Set.univ
  decisionOpen := isOpen_univ
  switchOpen := isOpen_univ
  switchSymmetric := fun _ _ _ _ => Set.mem_univ _
  eqs := fun _ => 0
  ineqs := fun a i => if i = 0 then L1 a else -(L1 a) ^ 2
  switches := fun a => Lsw a
  eqsSmooth := contDiffOn_const
  ineqsSmooth := by
    refine contDiffOn_pi.mpr fun i => ?_
    fin_cases i
    · exact L1.contDiff.contDiffOn
    · exact (L1.contDiff.pow 2).neg.contDiffOn
  switchesSmooth := Lsw.contDiff.contDiffOn
  triangular := by
    intro a _ i j _
    rw [Lsw.hasFDerivAt.fderiv]
    simp [Lsw]

private lemma cex_L1_apply (a : Vec 2 × Vec 1) : L1 a = a.1 0 - a.2 0 := rfl

private lemma cex_Lsw_apply (a : Vec 2 × Vec 1) (i : Fin 1) : Lsw a i = a.1 1 := rfl

private lemma cex_fderiv_switches (a : Vec 2 × Vec 1) :
    fderiv ℝ cexP.switches a = Lsw :=
  Lsw.hasFDerivAt.fderiv

private lemma cex_fderiv_ineqs_zero (d : Vec 2 × Vec 1) (i : Fin 2) :
    fderiv ℝ cexP.ineqs (0, 0) d i = if i = 0 then L1 d else 0 := by
  have hL1z : L1 (0, 0) = 0 := map_zero L1
  have hpi : HasFDerivAt cexP.ineqs
      (ContinuousLinearMap.pi fun j : Fin 2 =>
        if j = 0 then L1 else (0 : Vec 2 × Vec 1 →L[ℝ] ℝ)) (0, 0) := by
    refine hasFDerivAt_pi.mpr fun j => ?_
    fin_cases j
    · change HasFDerivAt (fun a => L1 a) L1 (0, 0)
      exact L1.hasFDerivAt
    · have hsq : HasFDerivAt (fun a => -(L1 a * L1 a))
          (-(L1 (0, 0) • L1 + L1 (0, 0) • L1)) (0, 0) :=
        (L1.hasFDerivAt.mul L1.hasFDerivAt).neg
      simp only [hL1z, zero_smul, add_zero, neg_zero] at hsq
      change HasFDerivAt (fun a => -(L1 a) ^ 2) 0 (0, 0)
      simpa only [sq] using hsq
  rw [hpi.fderiv]
  fin_cases i <;> simp

private lemma cex_feasible_iff (q : Vec 2 × Vec 1) :
    q ∈ cexP.feasible ↔ q.2 0 = q.1 1 ∧ q.1 0 = |q.2 0| := by
  constructor
  · rintro ⟨_, _, _, hineq, hsw⟩
    have hsw0 : q.1 1 = q.2 0 := by
      have := congr_fun hsw 0
      simpa [cexP, Lsw] using this
    have h0 : 0 ≤ q.1 0 - |q.2 0| := by
      have := hineq 0
      simpa [cexP, L1, absVec] using this
    have h1 : 0 ≤ -(q.1 0 - |q.2 0|) ^ 2 := by
      have := hineq 1
      simpa [cexP, L1, absVec] using this
    have hsq : (q.1 0 - |q.2 0|) ^ 2 = 0 := by nlinarith
    have heq : q.1 0 - |q.2 0| = 0 := sq_eq_zero_iff.mp hsq
    exact ⟨hsw0.symm, sub_eq_zero.mp heq⟩
  · rintro ⟨hsw, heq⟩
    refine ⟨Set.mem_univ _, Set.mem_univ _, ?_, ?_, ?_⟩
    · ext i; exact Fin.elim0 i
    · intro i
      fin_cases i
      · simp [cexP, L1, absVec, heq]
      · simp [cexP, L1, absVec, heq]
    · ext i
      fin_cases i
      simp [cexP, Lsw, hsw]

private lemma cex_p_mem :
    (((0 : Vec 2), (0 : Vec 1)), ((0 : Vec 2), (0 : Vec 2))) ∈ cexP.slackFeasible := by
  refine ⟨?_, ?_, rfl⟩
  · rw [cex_feasible_iff]
    simp
  · ext i
    fin_cases i <;> simp [cexP, L1, absVec]

private lemma cex_ray_mem_tangent (s : ℝ) (hs : s = 1 ∨ s = -1) :
    (fun i : Fin 2 => if i = 0 then (1 : ℝ) else s, fun _ : Fin 1 => s) ∈
      tangent cexP.feasible ((0 : Vec 2), (0 : Vec 1)) := by
  refine ⟨fun k => (1 : ℝ) / ((k : ℝ) + 1),
    fun k => (fun i : Fin 2 => if i = 0 then 1 / ((k : ℝ) + 1) else s / ((k : ℝ) + 1),
              fun _ : Fin 1 => s / ((k : ℝ) + 1)),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; positivity
  · intro a b hab
    have ha : (0 : ℝ) < (a : ℝ) + 1 := by positivity
    have hlt : (a : ℝ) + 1 < (b : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ hab
    exact one_div_lt_one_div_of_lt ha hlt
  · exact tendsto_one_div_add_atTop_nhds_zero_nat
  · intro k
    rw [cex_feasible_iff]
    refine ⟨rfl, ?_⟩
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rcases hs with rfl | rfl
    · simp [abs_of_pos hk]
    · simp [abs_div, abs_of_pos hk]
  · rw [nhds_prod_eq]
    have ht : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hts : Tendsto (fun k : ℕ => s / ((k : ℝ) + 1)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv, mul_zero] using (tendsto_const_nhds (x := s)).mul ht
    refine (tendsto_pi_nhds.mpr fun i => ?_).prodMk (tendsto_pi_nhds.mpr fun _ => hts)
    fin_cases i
    · exact ht
    · exact hts
  · have hconst : ∀ k : ℕ,
        ((1 / ((k : ℝ) + 1))⁻¹ •
          ((fun i : Fin 2 => if i = 0 then 1 / ((k : ℝ) + 1) else s / ((k : ℝ) + 1),
            fun _ : Fin 1 => s / ((k : ℝ) + 1)) - ((0 : Vec 2), (0 : Vec 1)))) =
        (fun i : Fin 2 => if i = 0 then (1 : ℝ) else s, fun _ : Fin 1 => s) := by
      intro k
      have hk : (k : ℝ) + 1 ≠ 0 := by positivity
      ext i
      · fin_cases i <;> simp <;> field_simp [hk]
      · simp; field_simp [hk]
    simp only [hconst]
    exact tendsto_const_nhds

private lemma cex_gcq :
    positiveDual (tangent cexP.feasible ((0 : Vec 2), (0 : Vec 1))) =
    positiveDual (cexP.linearized ((0 : Vec 2), (0 : Vec 1))) := by
  ext f
  constructor
  · intro hf v hv
    rcases hv with ⟨heq, hineq, hsw⟩
    have hsw0 : v.1 1 = v.2 0 := by
      have := congr_fun hsw 0
      rw [cex_fderiv_switches] at this
      simpa [Lsw] using this
    have hineq0 : 0 ≤ v.1 0 - |v.2 0| := by
      have h0 := hineq 0 (by simp [cexP, L1, absVec])
      have ha : ((0 : Vec 2), absVec (0 : Vec 1)) = (0, 0) :=
        Prod.ext rfl (funext fun _ => abs_zero)
      rw [ha, cex_fderiv_ineqs_zero] at h0
      simpa [L1, absDir] using h0
    set a := v.1 0
    set b := v.2 0
    have hab1 : 0 ≤ (a + b) / 2 := by
      have := abs_le.mp (sub_nonneg.mp hineq0)
      linarith
    have hab2 : 0 ≤ (a - b) / 2 := by
      have := abs_le.mp (sub_nonneg.mp hineq0)
      linarith
    let t1 : Vec 2 × Vec 1 := (fun i => if i = 0 then 1 else 1, fun _ => 1)
    let t2 : Vec 2 × Vec 1 := (fun i => if i = 0 then 1 else -1, fun _ => -1)
    have ht1 : t1 ∈ tangent cexP.feasible (0, 0) := cex_ray_mem_tangent 1 (Or.inl rfl)
    have ht2 : t2 ∈ tangent cexP.feasible (0, 0) := cex_ray_mem_tangent (-1) (Or.inr rfl)
    have hv_eq : v = ((a + b) / 2) • t1 + ((a - b) / 2) • t2 := by
      ext i
      · fin_cases i
        · simp [t1, t2, a]; ring
        · simp [t1, t2, hsw0, b]; ring
      · fin_cases i; simp [t1, t2, b]; ring
    rw [hv_eq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact add_nonneg (mul_nonneg hab1 (hf t1 ht1)) (mul_nonneg hab2 (hf t2 ht2))
  · intro hf v hv
    rcases hv with ⟨τ, q, hτpos, _, _, hqmem, _, hlim⟩
    have hv_mem : v ∈ cexP.linearized (0, 0) := by
      have hsw_seq : ∀ k, ((τ k)⁻¹ • (q k - (0, 0))).1 1 = ((τ k)⁻¹ • (q k - (0, 0))).2 0 := by
        intro k
        have hk := (cex_feasible_iff (q k)).mp (hqmem k)
        simp [hk.1]
      have hineq_seq : ∀ k, |((τ k)⁻¹ • (q k - (0, 0))).2 0| ≤ ((τ k)⁻¹ • (q k - (0, 0))).1 0 := by
        intro k
        have hk := (cex_feasible_iff (q k)).mp (hqmem k)
        have hpos : 0 < (τ k)⁻¹ := inv_pos.mpr (hτpos k)
        simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
          sub_zero, Pi.smul_apply, smul_eq_mul]
        rw [abs_mul, abs_of_pos hpos, hk.2]
      have hlim1 : Tendsto (fun k => ((τ k)⁻¹ • (q k - (0, 0))).1 1) atTop (𝓝 (v.1 1)) :=
        (continuous_apply 1).continuousAt.tendsto.comp
          (continuous_fst.continuousAt.tendsto.comp hlim)
      have hlim2 : Tendsto (fun k => ((τ k)⁻¹ • (q k - (0, 0))).2 0) atTop (𝓝 (v.2 0)) :=
        (continuous_apply 0).continuousAt.tendsto.comp
          (continuous_snd.continuousAt.tendsto.comp hlim)
      have hlim0 : Tendsto (fun k => ((τ k)⁻¹ • (q k - (0, 0))).1 0) atTop (𝓝 (v.1 0)) :=
        (continuous_apply 0).continuousAt.tendsto.comp
          (continuous_fst.continuousAt.tendsto.comp hlim)
      have hsw_eq : v.1 1 = v.2 0 :=
        tendsto_nhds_unique hlim1 (hlim2.congr' (Eventually.of_forall fun k => (hsw_seq k).symm))
      have hineq_le : |v.2 0| ≤ v.1 0 :=
        le_of_tendsto_of_tendsto (continuous_abs.continuousAt.tendsto.comp hlim2) hlim0
          (Eventually.of_forall hineq_seq)
      have ha : ((0 : Vec 2), absVec (0 : Vec 1)) = (0, 0) :=
        Prod.ext rfl (funext fun _ => abs_zero)
      refine ⟨?_, ?_, ?_⟩
      · ext i; exact Fin.elim0 i
      · intro i _
        rw [ha, cex_fderiv_ineqs_zero]
        fin_cases i
        · simp [L1, absDir]; linarith
        · simp
      · rw [ha, cex_fderiv_switches]
        ext i; fin_cases i; simp [Lsw, hsw_eq]
    exact hf v hv_mem

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2007_14653.main) := by
  intro hmain
  have h := hmain 2 1 0 2 cexP
    (((0 : Vec 2), (0 : Vec 1)), ((0 : Vec 2), (0 : Vec 2)))
    cex_p_mem cex_gcq
  let f : ((Vec 2 × Vec 1) × (Vec 2 × Vec 2)) →ₗ[ℝ] ℝ :=
    { toFun := fun u => -(u.2.2 0)
      map_add' := fun u v => by simp; ring
      map_smul' := fun c u => by simp }
  have hf_tang : f ∈ positiveDual (tangent cexP.slackFeasible
      (((0 : Vec 2), (0 : Vec 1)), ((0 : Vec 2), (0 : Vec 2)))) := by
    intro v hv
    rcases hv with ⟨τ, q, _, _, _, hqmem, _, hlim⟩
    have hq0 : ∀ k, (q k).2.2 0 = 0 := by
      intro k
      rcases hqmem k with ⟨hqf, hqeq, _⟩
      have hfeas := (cex_feasible_iff (q k).1).mp hqf
      have h0 := congr_fun hqeq 0
      change (q k).1.1 0 - |(q k).1.2 0| = |(q k).2.2 0| at h0
      rw [hfeas.2, sub_self] at h0
      exact abs_eq_zero.mp h0.symm
    have hlim_zero : Tendsto (fun k => ((τ k)⁻¹ • (q k - (((0 : Vec 2), (0 : Vec 1)), ((0 : Vec 2), (0 : Vec 2))))).2.2 0)
        atTop (𝓝 (v.2.2 0)) :=
      (continuous_apply 0).continuousAt.tendsto.comp
        (continuous_snd.continuousAt.tendsto.comp
          (continuous_snd.continuousAt.tendsto.comp hlim))
    have hconst_zero : ∀ k, ((τ k)⁻¹ • (q k - (((0 : Vec 2), (0 : Vec 1)), ((0 : Vec 2), (0 : Vec 2))))).2.2 0 = 0 := by
      intro k
      simp [hq0 k]
    have hv0 : v.2.2 0 = 0 :=
      tendsto_nhds_unique hlim_zero
        (tendsto_const_nhds.congr' (Eventually.of_forall fun k => (hconst_zero k).symm))
    change 0 ≤ -(v.2.2 0)
    rw [hv0, neg_zero]
  rw [h] at hf_tang
  let w0 : (Vec 2 × Vec 1) × (Vec 2 × Vec 2) :=
    ((fun i => if i = 0 then (1 : ℝ) else 0, 0),
     (fun i => if i = 0 then (1 : ℝ) else 0, fun i => if i = 0 then (1 : ℝ) else 0))
  have hw0_lin : w0 ∈ cexP.slackLinearized
      (((0 : Vec 2), (0 : Vec 1)), ((0 : Vec 2), (0 : Vec 2))) := by
    have ha : ((0 : Vec 2), absVec (0 : Vec 1)) = (0, 0) :=
      Prod.ext rfl (funext fun _ => abs_zero)
    refine ⟨⟨?_, ?_, ?_⟩, rfl, ?_⟩
    · ext i; exact Fin.elim0 i
    · intro i _
      rw [ha, cex_fderiv_ineqs_zero]
      fin_cases i <;> simp [w0, L1, absDir]
    · rw [ha, cex_fderiv_switches]
      ext i; fin_cases i; simp [w0, Lsw]
    · rw [ha]
      ext i
      rw [cex_fderiv_ineqs_zero]
      fin_cases i <;> simp [w0, L1, absDir]
  have hneg := hf_tang w0 hw0_lin
  change 0 ≤ -(w0.2.2 0) at hneg
  simp [w0] at hneg
  linarith
