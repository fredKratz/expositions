import OMAStatements.S_aist_hebbian_antihebbian_global_stability

section
namespace HebbianConditionalKernelTrace

open Matrix
open scoped Kronecker

variable {k n : ℕ}
abbrev Mat (a b : ℕ) := Matrix (Fin a) (Fin b) ℝ
abbrev Index (k n : ℕ) := Fin k × Fin n

noncomputable def leftRight (P : Mat k k) (Q : Mat n n) :
    Matrix (Index k n) (Index k n) ℝ := P ⊗ₖ Qᵀ

def flatten (H : Mat k n) (ij : Index k n) : ℝ := H ij.1 ij.2

theorem leftRight_mulVec (P : Mat k k) (Q : Mat n n) (H : Mat k n) :
    (leftRight P Q) *ᵥ flatten H = flatten (P*H*Q) := by
  funext ⟨i,j⟩
  rw [Matrix.mul_assoc]
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,leftRight,Matrix.kronecker_apply,
    Matrix.transpose_apply,flatten,Matrix.mul_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  ring

theorem hs_trace (P : Mat k k) {Q : Mat n n} (hs : Qᵀ=Q) (hi : Q*Q=Q) :
    ((leftRight P Q)ᵀ * leftRight P Q).trace = (Pᵀ * P).trace * Q.trace := by
  have htr : (leftRight P Q)ᵀ = Pᵀ ⊗ₖ Q := by
    ext ⟨i,j⟩ ⟨a,b⟩
    rfl
  rw [htr,leftRight,hs,← Matrix.mul_kronecker_mul,hi,Matrix.trace_kronecker]

theorem exists_kernel_projection (F : Mat k n) :
    ∃ Q : Mat n n, F*Q = 0 ∧ Qᵀ = Q ∧ Q*Q = Q ∧
      Q.trace = (Module.finrank ℝ (LinearMap.ker F.toEuclideanLin) : ℝ) ∧
      (n : ℝ) - k ≤ Q.trace := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let c := EuclideanSpace.basisFun (Fin k) ℝ
  let f := F.toEuclideanLin
  let K := LinearMap.ker f
  let q := K.starProjection.toLinearMap
  let Q := LinearMap.toMatrix b.toBasis b.toBasis q
  have hq : LinearMap.IsProj K q :=
    ⟨fun x => K.starProjection_apply_mem x, fun _ hx => Submodule.starProjection_eq_self_iff.mpr hx⟩
  have htr : Q.trace = (Module.finrank ℝ K : ℝ) := by
    rw [← hq.trace]
    exact (LinearMap.trace_eq_matrix_trace ℝ b.toBasis q).symm
  refine ⟨Q,?_,?_,?_,htr,?_⟩
  · have he : LinearMap.toMatrix b.toBasis c.toBasis f = F :=
      LinearMap.toMatrix_toLin _ _ _
    have hz : f.comp q = 0 := LinearMap.ext fun x => hq.map_mem x
    rw [← he,show Q = LinearMap.toMatrix b.toBasis b.toBasis q from rfl,
      ← LinearMap.toMatrix_comp b.toBasis b.toBasis c.toBasis, hz,map_zero]
  · have h := LinearMap.toMatrix_adjoint b b q
    rw [K.starProjection_isSymmetric.adjoint_eq, Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact h.symm
  · have hz : q.comp q = q := LinearMap.ext fun x => hq.map_id _ (hq.map_mem x)
    change LinearMap.toMatrix b.toBasis b.toBasis q * LinearMap.toMatrix b.toBasis b.toBasis q = _
    rw [← LinearMap.toMatrix_comp b.toBasis b.toBasis b.toBasis,hz]
  · rw [htr]
    have hn := f.finrank_range_add_finrank_ker
    have hk := f.range.finrank_le
    simp only [finrank_euclideanSpace_fin] at hn hk
    have hnat : n ≤ Module.finrank ℝ K + k := by dsimp only [K]; omega
    exact sub_le_iff_le_add.mpr (by exact_mod_cast hnat)

theorem exists_hs_lower (F : Mat k n) (P : Mat k k) :
    ∃ Q : Mat n n, F*Q = 0 ∧ Qᵀ=Q ∧ Q*Q=Q ∧
      ((n : ℝ)-k) * (Pᵀ*P).trace ≤ ((leftRight P Q)ᵀ*leftRight P Q).trace := by
  obtain ⟨Q,hF,hs,hi,_,ht⟩ := exists_kernel_projection F
  refine ⟨Q,hF,hs,hi,?_⟩
  rw [hs_trace P hs hi,mul_comm ((n : ℝ)-k)]
  exact mul_le_mul_of_nonneg_left ht
    (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_conjTranspose_mul_self P).trace_nonneg)

open scoped MatrixOrder

theorem exists_feedback_factor {M : Mat k k} (hm : M.PosDef) :
    ∃ P : Mat k k, Pᵀ * P = M⁻¹ := by
  obtain ⟨P,hP⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hm.inv.posSemidef.nonneg
  exact ⟨P,by simpa only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial]
    using hP.symm⟩

private theorem psd_pair_trace {M C : Mat k k} (hm : M.PosSemidef) (hc : C.PosSemidef) :
    0 ≤ (M*C).trace := by
  obtain ⟨U,hU⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hm.nonneg
  rw [hU, Matrix.star_eq_conjTranspose, Matrix.mul_assoc, Matrix.trace_mul_comm Uᴴ]
  exact (hc.mul_mul_conjTranspose_same U).trace_nonneg

theorem projected_drive {A : Mat n n} {M P Y : Mat k k} {F D X : Mat k n} {Q : Mat n n}
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hA : (A-ℓ • 1).PosSemidef) (hm : M.PosDef)
    (hP : Pᵀ*P=M⁻¹) (hs : Qᵀ=Q) (hi : Q*Q=Q) (hF : F*Q=0) (hx : X=M*D+Y*F) :
    ℓ * ((P*X*Q)*(P*X*Q)ᵀ).trace ≤ (M*(D*A*Dᵀ)).trace := by
  have hp : (1-Q).PosSemidef := by
    have h := Matrix.posSemidef_self_mul_conjTranspose (1-Q)
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.transpose_sub,
      Matrix.transpose_one,hs,Matrix.mul_sub,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_one,
      hi,sub_self,sub_zero] using h
  have hAQ : (A-ℓ • Q).PosSemidef := by
    convert (hA.add (hp.smul hℓ)) using 1
    rw [smul_sub]
    abel
  have hcong : (D*(A-ℓ • Q)*Dᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hAQ.mul_mul_conjTranspose_same D
  have henergy := psd_pair_trace hm.posSemidef hcong
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_sub,
    Matrix.trace_smul,smul_eq_mul,sub_nonneg] at henergy
  have hXQ : P*X*Q=(P*M)*(D*Q) := by
    rw [hx,Matrix.mul_add,Matrix.add_mul]
    simp only [Matrix.mul_assoc,hF,Matrix.mul_zero,add_zero]
  have hTM : (P*M)ᵀ*(P*M)=M := by
    calc (P*M)ᵀ*(P*M) = M*(Pᵀ*P)*M := by
           simp only [Matrix.transpose_mul,(Matrix.isHermitian_iff_isSymm.mp hm.isHermitian).eq,Matrix.mul_assoc]
         _ = M := by rw [hP,M.mul_nonsing_inv ((M.isUnit_iff_isUnit_det).mp hm.isUnit),Matrix.one_mul]
  have hDQ : (D*Q)*(D*Q)ᵀ=D*Q*Dᵀ := by
    calc (D*Q)*(D*Q)ᵀ = D*(Q*Q)*Dᵀ := by simp only [Matrix.transpose_mul,hs,Matrix.mul_assoc]
         _ = _ := by rw [hi]
  have he : ((P*X*Q)*(P*X*Q)ᵀ).trace = (M*(D*Q*Dᵀ)).trace := by
    rw [hXQ]
    calc
      _ = ((P*M)*((D*Q)*(D*Q)ᵀ)*(P*M)ᵀ).trace := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = _ := by rw [Matrix.trace_mul_cycle (P*M) _ (P*M)ᵀ,hTM,hDQ]
  exact he ▸ henergy

theorem kernel_drive_and_trace {A : Mat n n} {M : Mat k k} (F : Mat k n)
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hA : (A-ℓ • 1).PosSemidef) (hm : M.PosDef) :
    ∃ (P : Mat k k) (Q : Mat n n), Pᵀ*P=M⁻¹ ∧ F*Q=0 ∧ Qᵀ=Q ∧ Q*Q=Q ∧
      ((n:ℝ)-k)*M⁻¹.trace ≤ ((leftRight P Q)ᵀ*leftRight P Q).trace ∧
      ∀ (X D : Mat k n) (Y : Mat k k), X=M*D+Y*F →
        ℓ*((P*X*Q)*(P*X*Q)ᵀ).trace ≤ (M*(D*A*Dᵀ)).trace := by
  obtain ⟨P,hP⟩ := exists_feedback_factor hm
  obtain ⟨Q,hF,hs,hi,ht⟩ := exists_hs_lower F P
  rw [hP] at ht
  exact ⟨P,Q,hP,hF,hs,hi,ht,fun _ _ _ hx => projected_drive hℓ hA hm hP hs hi hF hx⟩

end HebbianConditionalKernelTrace
end

section
namespace HebbianPhysicalPullback

open Matrix Set MeasureTheory TopologicalSpace OMA.S_aist_hebbian_antihebbian_global_stability
open scoped Topology NNReal

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem reverse_dist {F : E → E} {S : Set E} {K : ℝ≥0} (hF : LipschitzOnWith K F S)
    {T : ℝ} (hT : 0 ≤ T) {f g : ℝ → E}
    (hf : ∀ t ≥ 0, HasDerivWithinAt f (F (f t)) (Ici 0) t)
    (hg : ∀ t ≥ 0, HasDerivWithinAt g (F (g t)) (Ici 0) t)
    (hfs : MapsTo f (Icc 0 T) S) (hgs : MapsTo g (Icc 0 T) S) :
    dist (f 0) (g 0) ≤ Real.exp (K*T)*dist (f T) (g T) := by
  let r (u : ℝ) := T-u
  have hr : MapsTo r (Icc 0 T) (Icc 0 T) := fun u hu => ⟨sub_nonneg.mpr hu.2,sub_le_self _ hu.1⟩
  have hrc : Continuous r := continuous_const.sub continuous_id
  have hc {p : ℝ → E} (hp : ∀ t ≥ 0, HasDerivWithinAt p (F (p t)) (Ici 0) t) :
      ContinuousOn (p ∘ r) (Icc 0 T) := by
    have hh : ContinuousOn p (Ici 0) := fun x hx => (hp x hx).continuousWithinAt
    exact hh.comp hrc.continuousOn fun u hu => (hr hu).1
  have hd {p : ℝ → E} (hp : ∀ t ≥ 0, HasDerivWithinAt p (F (p t)) (Ici 0) t)
      (u : ℝ) (hu : u ∈ Ico 0 T) : HasDerivWithinAt (p ∘ r) (-F (p (r u))) (Ici u) u := by
    have hpos : 0 < r u := sub_pos.mpr hu.2
    have hr' : HasDerivAt r (-1) u := (hasDerivAt_id u).const_sub T
    have hh := (hp (r u) hpos.le).hasDerivAt (Ici_mem_nhds hpos)
    simpa only [neg_one_smul] using (hh.scomp u hr').hasDerivWithinAt (s := Ici u)
  have hh := dist_le_of_trajectories_ODE_of_mem (s := fun _ => S) (v := fun _ x => -F x)
    (fun _ _ => hF.neg) (hc hf) (hd hf) (fun u hu => hfs (hr (Ico_subset_Icc_self hu)))
    (hc hg) (hd hg) (fun u hu => hgs (hr (Ico_subset_Icc_self hu))) le_rfl T ⟨hT,le_rfl⟩
  simpa only [Function.comp_apply,r,sub_self,sub_zero,mul_comm] using hh

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem null_lipschitz_image (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {S : Set E} (hS : μ S = 0) {f : E → E} {K : ℝ≥0} (hf : LipschitzOnWith K f S) :
    μ (f '' S) = 0 := by
  let H := Measure.hausdorffMeasure (Module.finrank ℝ E : ℝ) (X := E)
  have hH : H S = 0 := (Measure.absolutelyContinuous_isAddHaarMeasure H μ) hS
  apply Measure.absolutelyContinuous_isAddHaarMeasure μ H
  exact le_antisymm ((hf.hausdorffMeasure_image_le (d := (Module.finrank ℝ E : ℝ)) (by positivity)).trans
    (by change _ * H S ≤ 0; rw [hH,mul_zero])) bot_le

theorem null_predecessors_on (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {S Z : Set E} (hZ : μ Z = 0) {F : E → E} {K : ℝ≥0} (hF : LipschitzOnWith K F S)
    {T : ℝ} (hT : 0 ≤ T) :
    μ {x | ∃ f : ℝ → E, f 0 = x ∧ f T ∈ Z ∧ MapsTo f (Icc 0 T) S ∧
      ∀ t ≥ 0, HasDerivWithinAt f (F (f t)) (Ici 0) t} = 0 := by
  classical
  let P (y : E) (f : ℝ → E) := f T = y ∧ MapsTo f (Icc 0 T) S ∧
    ∀ t ≥ 0, HasDerivWithinAt f (F (f t)) (Ici 0) t
  let D : Set E := {y | y ∈ Z ∧ ∃ f, P y f}
  let p (y : E) : ℝ → E := if h : ∃ f, P y f then h.choose else 0
  have hp {y : E} (hy : y ∈ D) : P y (p y) := by
    dsimp only [p]
    rw [dif_pos hy.2]
    exact hy.2.choose_spec
  let back (y : E) := p y 0
  let L : ℝ≥0 := ⟨Real.exp (K*T),(Real.exp_pos _).le⟩
  have hlip : LipschitzOnWith L back D := by
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    have H := reverse_dist hF hT (hp hy).2.2 (hp hz).2.2 (hp hy).2.1 (hp hz).2.1
    change dist (p y 0) (p z 0) ≤ Real.exp (K*T)*dist y z
    simpa only [(hp hy).1,(hp hz).1] using H
  apply measure_mono_null _ (null_lipschitz_image μ (measure_mono_null (fun y h => h.1 : D ⊆ Z) hZ) hlip)
  rintro x ⟨f,hx,hz,hs,hd⟩
  have hy : f T ∈ D := ⟨hz,f,rfl,hs,hd⟩
  refine ⟨f T,hy,?_⟩
  have H := reverse_dist hF hT (hp hy).2.2 hd (hp hy).2.1 hs
  rw [(hp hy).1,dist_self,mul_zero,dist_le_zero] at H
  exact H.trans hx

end Geometry

abbrev State (k n : ℕ) := (Fin k → Fin n → ℝ) × (UT k → ℝ)

def upper {k : ℕ} (Y : Matrix (Fin k) (Fin k) ℝ) (ij : UT k) : ℝ := Y ij.1.1 ij.1.2

def state {k n : ℕ} (W : ℝ → Fin k → Fin n → ℝ) (M : ℝ → Fin k → Fin k → ℝ) (t : ℝ) : State k n :=
  (W t,upper (Matrix.of (M t)))

noncomputable def field {k n : ℕ} (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (x : State k n) : State k n :=
  (Matrix.of.symm (rhsW A (Matrix.of x.1) (symOf x.2)), upper (rhsM τ A (Matrix.of x.1) (symOf x.2)))

private theorem sym_of_upper {k : ℕ} {Y : Matrix (Fin k) (Fin k) ℝ} (h : Y.IsHermitian) :
    symOf (upper Y) = Y := by
  ext i j
  by_cases hij : i ≤ j
  · simp [symOf,upper,hij]
  · simpa [symOf,upper,hij] using congrFun (congrFun (Matrix.isHermitian_iff_isSymm.mp h).eq i) j

private theorem packed_deriv {k n : ℕ} {τ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ} (sol : IsSolution τ A W M)
    {t : ℝ} (ht : 0 ≤ t) : HasDerivWithinAt (state W M) (field τ A (state W M t)) (Ici 0) t := by
  obtain ⟨hp,hw,hm⟩ := sol t ht
  unfold field state
  simp only [sym_of_upper hp.isHermitian]
  apply hw.prodMk
  apply hasDerivWithinAt_pi.mpr
  intro ij
  exact hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp hm ij.1.1) ij.1.2

open scoped Matrix.Norms.Elementwise

private theorem smooth_sym {k n : ℕ} : ContDiff ℝ 1 (fun x : State k n => symOf x.2) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  by_cases h : i ≤ j <;> simp only [symOf,of_apply,h,reduceDIte] <;> fun_prop

private theorem smooth_det_entries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {D : E → Matrix (Fin k) (Fin k) ℝ} {x : E}
    (hd : ∀ i j, ContDiffAt ℝ 1 (fun y => D y i j) x) : ContDiffAt ℝ 1 (fun y => (D y).det) x := by
  simp only [Matrix.det_apply']
  fun_prop

private theorem smooth_inverse {k : ℕ} (Y : Matrix (Fin k) (Fin k) ℝ) (h : IsUnit Y) :
    ContDiffAt ℝ 1 (fun B : Matrix (Fin k) (Fin k) ℝ => B⁻¹) Y := by
  have hdet : ContDiffAt ℝ 1 (fun B : Matrix (Fin k) (Fin k) ℝ => B.det) Y :=
    smooth_det_entries (fun i j => by fun_prop)
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
  apply ContDiffAt.mul (hdet.inv (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp h)))
  apply smooth_det_entries
  intro u v
  by_cases huv : u=j <;> simp only [Matrix.updateRow_apply,huv,reduceIte] <;> fun_prop

private theorem smooth_mul_entries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c : ℕ} {F : E → Matrix (Fin a) (Fin b) ℝ} {G : E → Matrix (Fin b) (Fin c) ℝ} {x : E}
    (hf : ∀ i j, ContDiffAt ℝ 1 (fun y => F y i j) x)
    (hg : ∀ i j, ContDiffAt ℝ 1 (fun y => G y i j) x) (i : Fin a) (j : Fin c) :
    ContDiffAt ℝ 1 (fun y => (F y*G y) i j) x := by
  simp only [Matrix.mul_apply]
  fun_prop

private theorem smooth_field {k n : ℕ} (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) {x : State k n}
    (hx : (symOf x.2).det ≠ 0) : ContDiffAt ℝ 1 (field τ A) x := by
  have hi := (smooth_inverse (symOf x.2) ((Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr hx))).comp x (smooth_sym (n := n)).contDiffAt
  have hinv : ContDiffAt ℝ 1 (fun y : State k n => (symOf y.2)⁻¹) x := hi
  have hm := (smooth_sym (k := k) (n := n)).contDiffAt (x := x)
  have hij (i j : Fin k) := contDiffAt_pi.mp (contDiffAt_pi.mp hinv i) j
  have hmij (i j : Fin k) := contDiffAt_pi.mp (contDiffAt_pi.mp hm i) j
  have hw (i : Fin k) (j : Fin n) : ContDiffAt ℝ 1 (fun y : State k n => Matrix.of y.1 i j) x := by
    change ContDiffAt ℝ 1 (fun y : State k n => y.1 i j) x
    fun_prop
  have hwT (i : Fin n) (j : Fin k) : ContDiffAt ℝ 1 (fun y : State k n => (Matrix.of y.1)ᵀ i j) x := hw j i
  have ha (i j : Fin n) : ContDiffAt ℝ 1 (fun _ : State k n => A i j) x := contDiffAt_const
  have hwa := smooth_mul_entries (smooth_mul_entries hij hw) ha
  have hdrive := smooth_mul_entries (smooth_mul_entries hwa hwT) hij
  apply ContDiffAt.prodMk
  · apply contDiffAt_pi.mpr
    intro i
    apply contDiffAt_pi.mpr
    intro j
    exact contDiffAt_const.mul ((hwa i j).sub (hw i j))
  · apply contDiffAt_pi.mpr
    intro ij
    exact contDiffAt_const.mul ((hdrive ij.1.1 ij.1.2).sub (hmij ij.1.1 ij.1.2))

private def block (k n j : ℕ) : Set (State k n) := Metric.closedBall 0 j ∩
  {x | 1 ≤ ((j:ℝ)+1)*|(symOf x.2).det|}

private theorem block_compact {k n j : ℕ} : IsCompact (block k n j) := by
  have hc : Continuous (fun x : State k n => (symOf x.2).det) :=
    continuous_id.matrix_det.comp (smooth_sym (n := n)).continuous
  exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (continuous_const.mul hc.abs))

private theorem block_lipschitz {k n j : ℕ} (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ L, LipschitzOnWith L (field (k := k) τ A) (block k n j) := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact block_compact
  intro x hx
  have hn : (symOf x.2).det ≠ 0 := by
    intro he
    have hh := hx.2
    norm_num [he] at hh
  obtain ⟨L,V,hV,hlip⟩ := (smooth_field τ A hn).exists_lipschitzOnWith
  exact ⟨L,V,mem_nhdsWithin_of_mem_nhds hV,hlip⟩

private theorem path_in_block {k n : ℕ} {τ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ} (sol : IsSolution τ A W M)
    {T : ℝ} (_hT : 0 ≤ T) : ∃ j : ℕ, MapsTo (state W M) (Icc 0 T) (block k n j) := by
  let f := state W M
  have hf : ContinuousOn f (Icc 0 T) := fun t ht =>
    (packed_deriv sol ht.1).continuousWithinAt.mono (fun _ hu => hu.1)
  let d (t : ℝ) := |(symOf (f t).2).det|
  have hc : Continuous (fun x : State k n => (symOf x.2).det) :=
    continuous_id.matrix_det.comp (smooth_sym (n := n)).continuous
  have hd : ContinuousOn d (Icc 0 T) := hc.abs.comp_continuousOn hf
  have hp (t : ℝ) (ht : t ∈ Icc 0 T) : 0 < d t := by
    dsimp only [d,f,state]
    rw [sym_of_upper (sol t ht.1).1.isHermitian,abs_pos]
    exact (sol t ht.1).1.det_pos.ne'
  have hb := hf.norm.add (hd.inv₀ fun u hu => (hp u hu).ne')
  obtain ⟨R,hR⟩ := isCompact_Icc.bddAbove_image hb
  obtain ⟨j,hj⟩ := exists_nat_ge R
  refine ⟨j,?_⟩
  intro t ht
  have hbound : ‖f t‖+(d t)⁻¹ ≤ (j:ℝ) := (hR ⟨t,ht,rfl⟩).trans hj
  refine ⟨?_,?_⟩
  · rw [Metric.mem_closedBall,dist_zero_right]
    linarith [inv_pos.mpr (hp t ht)]
  · change 1 ≤ ((j:ℝ)+1)*d t
    have hle : (d t)⁻¹ ≤ (j:ℝ)+1 := by linarith [norm_nonneg (f t)]
    simpa only [inv_mul_cancel₀ (hp t ht).ne'] using mul_le_mul_of_nonneg_right hle (hp t ht).le

theorem official_volume_haar {k n : ℕ} : Measure.IsAddHaarMeasure (volume : Measure (State k n)) := by
  have htr : Measure.IsAddHaarMeasure (volume : Measure (Fin n → ℝ)) := isAddHaarMeasure_volume_pi (Fin n)
  have hut : Measure.IsAddHaarMeasure (volume : Measure (UT k → ℝ)) := isAddHaarMeasure_volume_pi (UT k)
  have hw : Measure.IsAddHaarMeasure (volume : Measure (Fin k → Fin n → ℝ)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin k => (volume : Measure (Fin n → ℝ)))
  exact Measure.prod.instIsAddHaarMeasure (volume : Measure (Fin k → Fin n → ℝ)) (volume : Measure (UT k → ℝ))

theorem physical_null_pullback {k n : ℕ} (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    {Z : Set (State k n)} (hZ : volume Z = 0) {T : ℝ} (hT : 0 ≤ T) :
    volume {x : State k n | ∃ (W : ℝ → Fin k → Fin n → ℝ) (M : ℝ → Fin k → Fin k → ℝ),
      IsSolution τ A W M ∧ W 0 = x.1 ∧ Matrix.of (M 0) = symOf x.2 ∧ state W M T ∈ Z} = 0 := by
  let H (j : ℕ) : Set (State k n) := {x | ∃ f : ℝ → State k n, f 0 = x ∧ f T ∈ Z ∧
    MapsTo f (Icc 0 T) (block k n j) ∧ ∀ t ≥ 0, HasDerivWithinAt f (field τ A (f t)) (Ici 0) t}
  have hV := official_volume_haar (k := k) (n := n)
  have hnull (j : ℕ) : volume (H j) = 0 := by
    obtain ⟨L,hL⟩ := block_lipschitz (j := j) (k := k) τ A
    exact null_predecessors_on volume hZ hL hT
  apply measure_mono_null _ (measure_iUnion_null hnull)
  rintro x ⟨W,M,sol,hW,hM,hZt⟩
  obtain ⟨j,hj⟩ := path_in_block sol hT
  refine mem_iUnion.mpr ⟨j,state W M,?_,hZt,hj,fun _ ht => packed_deriv sol ht⟩
  apply Prod.ext hW
  funext ij
  change upper (Matrix.of (M 0)) ij = _
  rw [hM]
  simp [upper,symOf,ij.2]

theorem countable_terminal_exclusion {k n : ℕ} (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (Z : ℕ → Set (State k n)) (hZ : ∀ j, volume (Z j) = 0)
    (T : ℕ → ℝ) (hT : ∀ j, 0 ≤ T j) :
    ∃ B : Set (State k n), volume B = 0 ∧ ∀ x ∉ B,
      ∀ (W : ℝ → Fin k → Fin n → ℝ) (M : ℝ → Fin k → Fin k → ℝ),
        IsSolution τ A W M → W 0 = x.1 → Matrix.of (M 0) = symOf x.2 →
        ∀ j, state W M (T j) ∉ Z j := by
  let Bad (j : ℕ) : Set (State k n) := {x | ∃ W M, IsSolution τ A W M ∧
    W 0 = x.1 ∧ Matrix.of (M 0) = symOf x.2 ∧ state W M (T j) ∈ Z j}
  refine ⟨⋃ j, Bad j,measure_iUnion_null (fun j => physical_null_pullback τ A (hZ j) (hT j)),?_⟩
  intro x hx W M sol hW hM j hj
  exact hx (mem_iUnion.mpr ⟨j,W,M,sol,hW,hM,hj⟩)

def trappedStates {k n : ℕ} (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (S : Set (State k n)) : Set (State k n) :=
  {x | ∃ f : ℝ → State k n, f 0 = x ∧ ∀ t ≥ 0,
    f t ∈ S ∧ HasDerivWithinAt f (field τ A (f t)) (Ici 0) t}

theorem null_local_traps_exclude_limits {k n : ℕ} (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (P : Set (State k n)) (hP : ∀ p ∈ P, ∃ S : Set (State k n), IsOpen S ∧ p ∈ S ∧
      volume (trappedStates τ A S) = 0) :
    ∃ Z : Set (State k n), volume Z = 0 ∧ ∀ x ∉ Z,
      ∀ (W : ℝ → Fin k → Fin n → ℝ) (M : ℝ → Fin k → Fin k → ℝ),
        IsSolution τ A W M → W 0 = x.1 → Matrix.of (M 0) = symOf x.2 →
        ∀ p ∈ P, ¬ Filter.Tendsto (state W M) Filter.atTop (𝓝 p) := by
  let G := {S ∈ countableBasis (State k n) | volume (trappedStates τ A S) = 0}
  let N := ⋃ S ∈ G, trappedStates τ A S
  have hc : G.Countable := (countable_countableBasis _).mono fun _ h => h.1
  have hN : volume N = 0 := (measure_biUnion_null_iff hc).mpr fun _ h => h.2
  obtain ⟨Z,hZ,havoid⟩ := countable_terminal_exclusion τ A (fun _ => N) (fun _ => hN)
    (fun j => (j:ℝ)) (fun j => Nat.cast_nonneg j)
  refine ⟨Z,hZ,?_⟩
  intro x hx W M sol hW hM p hp hlim
  obtain ⟨S,hopen,hpS,hnull⟩ := hP p hp
  obtain ⟨U,hU,hpU,hUS⟩ := (isBasis_countableBasis _).exists_subset_of_mem_open hpS hopen
  have hUG : U ∈ G := by
    refine ⟨hU,measure_mono_null ?_ hnull⟩
    rintro q ⟨f,h0,hf⟩
    exact ⟨f,h0,fun t ht => ⟨hUS (hf t ht).1,(hf t ht).2⟩⟩
  obtain ⟨R,hR⟩ := Filter.eventually_atTop.mp (hlim (((isBasis_countableBasis _).isOpen hU).mem_nhds hpU))
  obtain ⟨j,hj⟩ := exists_nat_ge R
  apply havoid x hx W M sol hW hM j
  apply mem_biUnion hUG
  refine ⟨fun t => state W M ((j:ℝ)+t),by simp,?_⟩
  intro t ht
  have htn : 0 ≤ (j:ℝ)+t := add_nonneg (Nat.cast_nonneg _) ht
  have hd : HasDerivWithinAt (fun s : ℝ => (j:ℝ)+s) 1 (Ici 0) t := (hasDerivWithinAt_id _ _).const_add _
  have hmap : MapsTo (fun s : ℝ => (j:ℝ)+s) (Ici 0) (Ici 0) := fun u hu => show (0:ℝ) ≤ (j:ℝ)+u from add_nonneg (Nat.cast_nonneg j) hu
  exact ⟨hR _ (by linarith),by simpa only [Function.comp_def,one_smul] using (packed_deriv sol htn).scomp t hd hmap⟩

end HebbianPhysicalPullback
end

section
namespace HebbianEndpointSecant

open Matrix Filter Topology OMA.S_aist_hebbian_antihebbian_global_stability
open HebbianPhysicalPullback (State upper)
open scoped Matrix.Norms.Elementwise
variable {k n : ℕ}
abbrev Mat (a b : ℕ) := Matrix (Fin a) (Fin b) ℝ

theorem filter_difference {N N' : Mat k k} (hN : IsUnit N) (hN' : IsUnit N')
    (R R' : Mat k n) :
    N'⁻¹ * R' - N⁻¹ * R = N'⁻¹ * ((R' - R) - (N' - N) * (N⁻¹ * R)) := by
  have hNF : N * (N⁻¹ * R) = R := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hN),
      Matrix.one_mul]
  have he : R' - R - (N' - N) * (N⁻¹ * R) = R' - N' * (N⁻¹ * R) := by
    rw [Matrix.sub_mul, hNF]
    abel
  rw [he, Matrix.mul_sub, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp hN'), Matrix.one_mul]

noncomputable def midpoint (F F' : Mat k n) : Mat k n := (2 : ℝ)⁻¹ • (F + F')

theorem gram_difference (A : Mat n n) (F F' : Mat k n) :
    F' * A * F'ᵀ - F * A * Fᵀ =
    (F' - F) * A * (midpoint F F')ᵀ + midpoint F F' * A * (F' - F)ᵀ := by
  simp only [midpoint, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_sub,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private def symLinear : (UT k → ℝ) →ₗ[ℝ] Mat k k where
  toFun := symOf
  map_add' := by
    intro x y
    ext i j
    by_cases h : i ≤ j <;> simp [symOf,h]
  map_smul' := by
    intro a x
    ext i j
    by_cases h : i ≤ j <;> simp [symOf,h]

private noncomputable def deltaLinear (P : Mat k k) (F : Mat k n) : State k n →ₗ[ℝ] Mat k n :=
  let rect : State k n →ₗ[ℝ] Mat k n :=
    { toFun := fun H => of H.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let fb := symLinear.comp (LinearMap.snd ℝ (Fin k → Fin n → ℝ) (UT k → ℝ))
  (mulLeftLinearMap (Fin n) ℝ P).comp (rect - (mulRightLinearMap (Fin k) ℝ F).comp fb)

noncomputable def filterAt (z : State k n) : Mat k n := (symOf z.2)⁻¹ * of z.1

noncomputable def scaledField (A : Mat n n) (z : State k n) : State k n :=
  let F := filterAt z
  (of.symm (F * A), upper (F * A * Fᵀ))

noncomputable def secant (A : Mat n n) (z z' : State k n) : State k n →L[ℝ] State k n :=
  let G := midpoint (filterAt z) (filterAt z')
  let dF := deltaLinear (symOf z'.2)⁻¹ (filterAt z)
  let r := (mulRightLinearMap (Fin k) ℝ A).comp dF
  let unpackR : Mat k n →ₗ[ℝ] (Fin k → Fin n → ℝ) :=
    { toFun := of.symm, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let proj : Mat k k →ₗ[ℝ] (UT k → ℝ) :=
    { toFun := upper, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let dFT := (Matrix.transposeLinearEquiv (Fin k) (Fin n) ℝ ℝ).toLinearMap.comp dF
  let v := (mulRightLinearMap (Fin k) ℝ Gᵀ).comp r + (mulLeftLinearMap (Fin k) ℝ (G * A)).comp dFT
  ((unpackR.comp r).prod (proj.comp v)).toContinuousLinearMap

theorem secant_apply (A : Mat n n) (z z' H : State k n) :
    secant A z z' H =
    let U := (symOf z'.2)⁻¹ * (of H.1 - symOf H.2 * filterAt z)
    let G := midpoint (filterAt z) (filterAt z')
    (of.symm (U * A), upper (U * A * Gᵀ + G * A * Uᵀ)) := rfl

theorem field_difference (A : Mat n n) {z z' : State k n}
    (h : IsUnit (symOf z.2)) (h' : IsUnit (symOf z'.2)) :
    scaledField A z' - scaledField A z = secant A z z' (z' - z) := by
  have hs : symOf (z'.2 - z.2) = symOf z'.2 - symOf z.2 := map_sub symLinear _ _
  have hu := filter_difference h h' (of z.1) (of z'.1)
  have hd : filterAt z' - filterAt z =
      (symOf z'.2)⁻¹ * (of (z' - z).1 - symOf (z' - z).2 * filterAt z) := by
    change _ = (symOf z'.2)⁻¹ * ((of z'.1 - of z.1) - symOf (z'.2 - z.2) * filterAt z)
    rw [hs]
    exact hu
  rw [secant_apply]
  dsimp only
  rw [← hd]
  apply Prod.ext
  · exact congrArg of.symm (Matrix.sub_mul (filterAt z') (filterAt z) A).symm
  · exact congrArg upper (gram_difference A (filterAt z) (filterAt z'))

private theorem continuousAt_inv_feedback {z : State k n} (h : IsUnit (symOf z.2)) :
    ContinuousAt (fun x : State k n => (symOf x.2)⁻¹) z := by
  have hi : ContinuousAt (Inv.inv : Mat k k → Mat k k) (symOf z.2) :=
    continuousAt_matrix_inv _ (by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp h)))
  have hs : Continuous (fun x : State k n => symOf x.2) :=
    symLinear.toContinuousLinearMap.continuous.comp continuous_snd
  exact hi.comp (f := fun x : State k n => symOf x.2) (hs.continuousAt (x := z))

private theorem mul_at {E : Type*} [TopologicalSpace E] {a b c : ℕ} {x : E}
    {f : E → Mat a b} {g : E → Mat b c} (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (fun y => f y * g y) x :=
  (continuous_fst.matrix_mul continuous_snd).continuousAt.comp (hf.prodMk hg)

private theorem transpose_at {E : Type*} [TopologicalSpace E] {a b : ℕ} {x : E}
    {f : E → Mat a b} (hf : ContinuousAt f x) : ContinuousAt (fun y => (f y)ᵀ) x :=
  continuous_id.matrix_transpose.continuousAt.comp hf

private theorem continuousAt_filterAt {z : State k n} (h : IsUnit (symOf z.2)) :
    ContinuousAt (filterAt (k := k) (n := n)) z :=
  mul_at (continuousAt_inv_feedback h) (show ContinuousAt (fun x : State k n => of x.1) z
    from continuous_fst.continuousAt)

theorem continuousAt_secant (A : Mat n n) {z z' : State k n}
    (h : IsUnit (symOf z.2)) (h' : IsUnit (symOf z'.2)) :
    ContinuousAt (fun p : State k n × State k n => secant A p.1 p.2) (z,z') := by
  apply continuousAt_clm_apply.mpr
  intro H
  let G (p : State k n × State k n) := midpoint (filterAt p.1) (filterAt p.2)
  let U (p : State k n × State k n) :=
    (symOf p.2.2)⁻¹ * (of H.1 - symOf H.2 * filterAt p.1)
  have hf := (continuousAt_filterAt h).comp (f := Prod.fst) (continuous_fst.continuousAt (x := (z,z')))
  have hf' := (continuousAt_filterAt h').comp (f := Prod.snd) (continuous_snd.continuousAt (x := (z,z')))
  have hp := (continuousAt_inv_feedback h').comp (f := Prod.snd)
    (continuous_snd.continuousAt (x := (z,z')))
  have hg : ContinuousAt G (z,z') := (hf.add hf').const_smul (2 : ℝ)⁻¹
  have hu : ContinuousAt U (z,z') :=
    mul_at hp (continuousAt_const.sub (mul_at continuousAt_const hf))
  have hr := mul_at (g := fun _ => A) hu continuousAt_const
  have hq := (mul_at hr (transpose_at hg)).add
    (mul_at (mul_at (g := fun _ => A) hg continuousAt_const) (transpose_at hu))
  change ContinuousAt (fun p => (of.symm (U p * A), upper (U p * A * (G p)ᵀ + G p * A * (U p)ᵀ))) _
  apply ContinuousAt.prodMk (show ContinuousAt (fun p => of.symm (U p * A)) _ from hr)
  apply continuousAt_pi.mpr
  intro e
  exact continuousAt_pi.mp (continuousAt_pi.mp hq e.1.1) e.1.2

theorem strict_of_secants {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : E → E) (L : E × E → E →L[ℝ] E) (x : E)
    (hL : ContinuousAt L (x,x))
    (he : ∀ᶠ p : E × E in nhds (x,x), V p.1 - V p.2 = L p (p.1-p.2)) :
    HasStrictFDerivAt V (L (x,x)) x := by
  apply hasStrictFDerivAt_iff_isLittleO.mpr
  apply Asymptotics.isLittleO_iff.mpr
  intro c hc
  have hb := Metric.tendsto_nhds.mp hL.tendsto c hc
  filter_upwards [hb,he] with p hp heq
  change ‖V p.1 - V p.2 - L (x,x) (p.1-p.2)‖ ≤ c * ‖p.1-p.2‖
  rw [heq]
  have hnorm : ‖L p - L (x,x)‖ ≤ c := by simpa only [dist_eq_norm] using hp.le
  exact ((L p - L (x,x)).le_opNorm (p.1-p.2)).trans
    (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))

private theorem open_invertible : IsOpen {x : State k n | IsUnit (symOf x.2)} := by
  have hs : Continuous (fun x : State k n => symOf x.2) :=
    symLinear.toContinuousLinearMap.continuous.comp continuous_snd
  have he : {x : State k n | IsUnit (symOf x.2)} = {x | (symOf x.2).det ≠ 0} := by
    ext x
    exact (Matrix.isUnit_iff_isUnit_det _).trans isUnit_iff_ne_zero
  rw [he]
  exact isOpen_ne_fun hs.matrix_det continuous_const

private theorem valid_pair {z : State k n} (h : IsUnit (symOf z.2)) :
    ∀ᶠ p : State k n × State k n in nhds (z,z), IsUnit (symOf p.1.2) ∧ IsUnit (symOf p.2.2) := by
  let S : Set (State k n) := {x | IsUnit (symOf x.2)}
  have ho : IsOpen S := open_invertible
  exact (ho.prod ho).mem_nhds (show (z,z) ∈ S ×ˢ S from ⟨h,h⟩)

private theorem swapped_continuous (A : Mat n n) {z : State k n} (h : IsUnit (symOf z.2)) :
    ContinuousAt (fun p : State k n × State k n => secant A p.2 p.1) (z,z) := by
  let B := fun p : State k n × State k n => secant A p.1 p.2
  have hc : ContinuousAt B (Prod.swap (z,z)) := continuousAt_secant A h h
  exact hc.comp (f := Prod.swap) (continuous_swap.continuousAt (x := (z,z)))

theorem hasStrictFDerivAt_scaledField (A : Mat n n) {z : State k n} (h : IsUnit (symOf z.2)) :
    HasStrictFDerivAt (scaledField A) (secant A z z) z := by
  let L := fun p : State k n × State k n => secant A p.2 p.1
  change HasStrictFDerivAt (scaledField A) (L (z,z)) z
  refine strict_of_secants (scaledField A) L z (swapped_continuous A h) ?_
  filter_upwards [valid_pair h] with p hp
  exact field_difference A hp.2 hp.1

end HebbianEndpointSecant
end

section
namespace HebbianFlowSecant

open Set Filter Asymptotics
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem derivative_of_secants {f : E → E} {x : E} {S : Set E} {L : E → E →L[ℝ] E}
    (hl : ContinuousWithinAt L S x)
    (he : ∀ᶠ y in 𝓝[S] x, f y - f x = L y (y-x)) : HasFDerivWithinAt f (L x) S x := by
  apply HasFDerivWithinAt.of_isLittleO
  rw [isLittleO_iff]
  intro ε hε
  have hdist := (Metric.tendsto_nhds.mp hl ε hε)
  filter_upwards [he, hdist] with y hy hsmall
  change ‖f y - f x - L x (y-x)‖ ≤ ε * ‖y-x‖
  rw [hy, ← sub_apply]
  exact ((L y - L x).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (by simpa only [dist_eq_norm] using hsmall.le) (norm_nonneg _))

theorem propagate_secant {a b : ℝ} (hab : a ≤ b) {u v : ℝ → E}
    {B J : ℝ → E →L[ℝ] E} {F : E → E} {K : ℝ}
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (F (u t)) (Icc a b) t)
    (hv : ∀ t ∈ Icc a b, HasDerivWithinAt v (F (v t)) (Icc a b) t)
    (hj : ∀ t ∈ Icc a b, HasDerivWithinAt J ((B t).comp (J t)) (Icc a b) t)
    (hja : J a = ContinuousLinearMap.id ℝ E) (hbound : ∀ t ∈ Ico a b, ‖B t‖ ≤ K)
    (he : ∀ t ∈ Ico a b, F (v t) - F (u t) = B t (v t-u t)) :
    v b - u b = J b (v a-u a) := by
  let d := v a-u a
  let w (t : ℝ) := v t-u t-J t d
  have hw (t : ℝ) (ht : t ∈ Icc a b) : HasDerivWithinAt w
      (F (v t)-F (u t)-B t (J t d)) (Icc a b) t := by
    have hconst : HasDerivWithinAt (fun _ : ℝ => d) 0 (Icc a b) t := hasDerivWithinAt_const _ _ _
    simpa only [w,Pi.sub_def,ContinuousLinearMap.comp_apply,map_zero,add_zero,zero_add] using
      ((hv t ht).sub (hu t ht)).sub ((hj t ht).clm_apply hconst)
  have wzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K:=K)
    (f:=w) (f':=fun t => F (v t)-F (u t)-B t (J t d))
    (fun t ht => (hw t ht).continuousWithinAt)
    (fun t ht => (hw t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)] with u htu hub
      exact ⟨ht.1.trans htu, hub.le⟩))
    (by simp [w,d,hja]) (fun t ht => by
      rw [he t ht,← map_sub]
      exact ((B t).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hbound t ht) (norm_nonneg _)))
  exact sub_eq_zero.mp (wzero b ⟨hab,le_rfl⟩)

theorem derivative_of_lift {a b : ℝ} (hab : a ≤ b) {S : Set E} {x : E} (hx : x ∈ S)
    {φ : E → ℝ → E} {F : E → E} {B J : E → ℝ → E →L[ℝ] E}
    (hinit : ∀ y ∈ S, φ y a = y)
    (hφ : ∀ y ∈ S, ∀ t ∈ Icc a b, HasDerivWithinAt (φ y) (F (φ y t)) (Icc a b) t)
    (hj : ∀ y ∈ S, ∀ t ∈ Icc a b, HasDerivWithinAt (J y)
      ((B y t).comp (J y t)) (Icc a b) t)
    (hja : ∀ y ∈ S, J y a = ContinuousLinearMap.id ℝ E)
    (hb : ∀ y ∈ S, ∃ K : ℝ, ∀ t ∈ Ico a b, ‖B y t‖ ≤ K)
    (he : ∀ y ∈ S, ∀ t ∈ Ico a b, F (φ y t) - F (φ x t) = B y t (φ y t-φ x t))
    (hc : ContinuousWithinAt (fun y => J y b) S x) :
    HasFDerivWithinAt (fun y => φ y b) (J x b) S x := by
  apply derivative_of_secants hc
  filter_upwards [self_mem_nhdsWithin] with y hy
  obtain ⟨K,hK⟩ := hb y hy
  simpa only [hinit x hx,hinit y hy] using
    propagate_secant hab (hφ x hx) (hφ y hy) (hj y hy) (hja y hy) hK (he y hy)

end HebbianFlowSecant
end

section
namespace HebbianLinearFlowDependence

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem gronwall_forcing (K ε t : ℝ) :
    gronwallBound 0 K ε t = ε * gronwallBound 0 K 1 t := by
  by_cases h : K = 0
  · simp [h, gronwallBound_K0]
  · simp only [gronwallBound_of_K_ne_0 h, zero_mul, zero_add]
    ring

theorem path_error {a b K M δ : ℝ} {u v : ℝ → E} {A B : ℝ → E →L[ℝ] E}
    (hv : ∀ t ∈ Icc a b, HasDerivWithinAt v (B t (v t)) (Icc a b) t)
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (A t (u t)) (Icc a b) t)
    (hi : v a = u a) (hK : ∀ t ∈ Ico a b, ‖B t‖ ≤ K)
    (hM : ∀ t ∈ Ico a b, ‖u t‖ ≤ M)
    (hδ : ∀ t ∈ Ico a b, ‖B t - A t‖ ≤ δ) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖v t - u t‖ ≤ gronwallBound 0 K (δ * M) (t-a) := by
  let d := fun s => v s - u s
  have hd (s : ℝ) (hs : s ∈ Icc a b) : HasDerivWithinAt d
      (B s (v s) - A s (u s)) (Icc a b) s := (hv s hs).sub (hu s hs)
  apply norm_le_gronwallBound_of_norm_deriv_right_le (f := d)
    (f' := fun s => B s (v s) - A s (u s))
    (fun s hs => (hd s hs).continuousWithinAt) _ (by simp [d, hi]) _ t ht
  · intro s hs
    apply (hd s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs.2)] with x hx hxb
    exact ⟨hs.1.trans hx, hxb.le⟩
  · intro s hs
    have hsplit : B s (v s) - A s (u s) = B s (d s) + (B s - A s) (u s) := by
      simp only [d, map_sub, sub_apply]
      abel
    rw [hsplit]
    apply (norm_add_le _ _).trans (add_le_add _ _)
    · exact ((B s).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hK s hs) (norm_nonneg _))
    · exact ((B s - A s).le_opNorm _).trans
        (mul_le_mul (hδ s hs) (hM s hs) (norm_nonneg _) ((norm_nonneg _).trans (hδ s hs)))

theorem solutions_tendstoUniformlyOn {ι : Type*} {l : Filter ι}
    {a b K M : ℝ} {u : ℝ → E} {v : ι → ℝ → E}
    {A : ℝ → E →L[ℝ] E} {B : ι → ℝ → E →L[ℝ] E}
    (hK₀ : 0 ≤ K) (hM₀ : 0 ≤ M)
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (A t (u t)) (Icc a b) t)
    (hv : ∀ᶠ y in l, ∀ t ∈ Icc a b, HasDerivWithinAt (v y)
      (B y t (v y t)) (Icc a b) t)
    (hi : ∀ᶠ y in l, v y a = u a)
    (hK : ∀ᶠ y in l, ∀ t ∈ Ico a b, ‖B y t‖ ≤ K)
    (hM : ∀ t ∈ Ico a b, ‖u t‖ ≤ M)
    (hB : TendstoUniformlyOn B A l (Ico a b)) :
    TendstoUniformlyOn v u l (Icc a b) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  let C := max (M * gronwallBound 0 K 1 (b-a)) 0 + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  let δ := ε / C
  have hδ : 0 < δ := div_pos hε hC
  filter_upwards [hv, hi, hK, Metric.tendstoUniformlyOn_iff.mp hB δ hδ] with y hy hyi hyK hyB
  intro t ht
  rw [dist_comm, dist_eq_norm]
  have h := path_error hy hu hyi hyK hM (δ := δ) (fun s hs =>
    by simpa only [← dist_eq_norm, dist_comm (B y s)] using (hyB s hs).le) ht
  calc
    ‖v y t - u t‖ ≤ gronwallBound 0 K (δ * M) (t-a) := h
    _ ≤ gronwallBound 0 K (δ * M) (b-a) :=
      gronwallBound_mono le_rfl (mul_nonneg hδ.le hM₀) hK₀ (sub_le_sub_right ht.2 a)
    _ = δ * (M * gronwallBound 0 K 1 (b-a)) := by rw [gronwall_forcing K (δ*M), mul_assoc]
    _ < δ * C := mul_lt_mul_of_pos_left
      (lt_of_le_of_lt (le_max_left _ _) (lt_add_of_pos_right _ zero_lt_one)) hδ
    _ = ε := div_mul_cancel₀ ε hC.ne'

private theorem norm_left_comp_le (B : E →L[ℝ] E) :
    ‖ContinuousLinearMap.compL ℝ E E E B‖ ≤ ‖B‖ :=
  (ContinuousLinearMap.compL ℝ E E E B).opNorm_le_bound (norm_nonneg _) fun J =>
    B.opNorm_comp_le J

theorem fundamental_tendstoUniformlyOn {ι : Type*} {l : Filter ι}
    {a b K M : ℝ} {J : ℝ → E →L[ℝ] E} {V : ι → ℝ → E →L[ℝ] E}
    {A : ℝ → E →L[ℝ] E} {B : ι → ℝ → E →L[ℝ] E}
    (hK₀ : 0 ≤ K) (hM₀ : 0 ≤ M)
    (hJ : ∀ t ∈ Icc a b, HasDerivWithinAt J ((A t).comp (J t)) (Icc a b) t)
    (hV : ∀ᶠ y in l, ∀ t ∈ Icc a b, HasDerivWithinAt (V y)
      ((B y t).comp (V y t)) (Icc a b) t)
    (hi : ∀ᶠ y in l, V y a = J a)
    (hK : ∀ᶠ y in l, ∀ t ∈ Ico a b, ‖B y t‖ ≤ K)
    (hM : ∀ t ∈ Ico a b, ‖J t‖ ≤ M)
    (hB : TendstoUniformlyOn B A l (Ico a b)) :
    TendstoUniformlyOn V J l (Icc a b) := by
  let L := ContinuousLinearMap.compL ℝ E E E
  refine solutions_tendstoUniformlyOn (A := fun t => L (A t)) (B := fun y t => L (B y t))
    hK₀ hM₀ hJ hV hi ?_ hM ?_
  · filter_upwards [hK] with y hy
    exact fun t ht => (norm_left_comp_le _).trans (hy t ht)
  · refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hB ε hε] with y hy t ht
    rw [dist_eq_norm, ← map_sub L]
    exact lt_of_le_of_lt (norm_left_comp_le _) (by simpa only [dist_eq_norm] using hy t ht)

theorem fundamental_endpoint {ι : Type*} {l : Filter ι} {a b : ℝ} (hab : a ≤ b)
    {J : ℝ → E →L[ℝ] E} {V : ι → ℝ → E →L[ℝ] E}
    {A : ℝ → E →L[ℝ] E} {B : ι → ℝ → E →L[ℝ] E}
    (hA : ContinuousOn A (Icc a b))
    (hJ : ∀ t ∈ Icc a b, HasDerivWithinAt J ((A t).comp (J t)) (Icc a b) t)
    (hV : ∀ᶠ y in l, ∀ t ∈ Icc a b, HasDerivWithinAt (V y)
      ((B y t).comp (V y t)) (Icc a b) t)
    (hi : ∀ᶠ y in l, V y a = J a)
    (hB : TendstoUniformlyOn B A l (Ico a b)) :
    Tendsto (fun y => V y b) l (𝓝 (J b)) := by
  obtain ⟨KA, hKA⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  have hc : ContinuousOn J (Icc a b) := fun t ht => (hJ t ht).continuousWithinAt
  obtain ⟨MJ, hMJ⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  apply (fundamental_tendstoUniformlyOn (K := max (KA+1) 0) (M := max MJ 0)
    (le_max_right _ _) (le_max_right _ _) hJ hV hi _
    (fun t ht => (hMJ t (Ico_subset_Icc_self ht)).trans (le_max_left _ _)) hB).tendsto_at
    (show b ∈ Icc a b from ⟨hab, le_rfl⟩)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hB 1 zero_lt_one] with y hy t ht
  have hd : ‖B y t - A t‖ ≤ 1 := by
    simpa only [← dist_eq_norm, dist_comm (B y t)] using (hy t ht).le
  exact (norm_le_norm_add_norm_sub' (B y t) (A t)).trans
    ((add_le_add (hKA t (Ico_subset_Icc_self ht)) hd).trans (le_max_left _ _))

end HebbianLinearFlowDependence
end

section
namespace HebbianLinearFlowExistence

open Set Metric Filter ODE
open scoped NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_linear_path {a b : ℝ} (hab : a ≤ b) (x₀ : E) {B : ℝ → E →L[ℝ] E}
    (hB : ContinuousOn B (Icc a b)) : ∃ u : ℝ → E, u a = x₀ ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt u (B t (u t)) (Icc a b) t := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨K', hK'⟩ := isCompact_Icc.exists_bound_of_continuousOn hB
  let K : ℝ≥0 := ⟨max K' 0,le_max_right _ _⟩
  have hK (t : ℝ) (ht : t ∈ Icc a b) : ‖B t‖ ≤ K := (hK' t ht).trans (le_max_left _ _)
  let R := ‖x₀‖ * Real.exp (K * (b-a)) + 1
  let χ : ContDiffBump (0:E) := ⟨R,R+1,by dsimp [R]; positivity,by linarith⟩
  let g (x : E) := χ x • x
  have hcg : ContDiff ℝ 1 g := χ.contDiff.smul contDiff_id
  have hsg : HasCompactSupport g := χ.hasCompactSupport.smul_right (f':=id)
  obtain ⟨C,hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hsg hcg (by decide)
  obtain ⟨D',hD'⟩ := hsg.exists_bound_of_continuous hcg.continuous
  let D : ℝ≥0 := ⟨max D' 0,le_max_right _ _⟩
  have hD (x : E) : ‖g x‖ ≤ D := (hD' x).trans (le_max_left _ _)
  let v (t : ℝ) (x : E) := B t (g x)
  let δ : ℝ≥0 := ⟨b-a,sub_nonneg.mpr hab⟩
  let ta : Icc a b := ⟨a,le_rfl,hab⟩
  have pic : IsPicardLindelof v ta x₀ (K*D*δ) 0 (K*D) (K*C) := by
    constructor
    · intro t ht
      have hL : LipschitzWith K (B t) := (B t).lipschitz.weaken (hK t ht)
      exact (hL.comp hC).lipschitzOnWith
    · intro y _
      exact hB.clm_apply continuousOn_const
    · intro t ht x _
      exact ((B t).le_opNorm _).trans (mul_le_mul (hK t ht) (hD x) (norm_nonneg _) K.coe_nonneg)
    · simp [ta,δ, max_eq_left (sub_nonneg.mpr hab)]
      exact le_rfl
  obtain ⟨u,hu,hd⟩ := pic.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hg (x : E) : ‖g x‖ ≤ ‖x‖ := by
    dsimp only [g]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg χ.nonneg]
    exact mul_le_of_le_one_left (norm_nonneg _) χ.le_one
  have hs (t : ℝ) (ht : t ∈ Ico a b) :
      HasDerivWithinAt u (v t (u t)) (Ici t) t := by
    apply (hd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)] with x htx hxb
    exact ⟨ht.1.trans htx, hxb.le⟩
  have hbnd (t : ℝ) (ht : t ∈ Icc a b) : ‖u t‖ ≤ ‖x₀‖ * Real.exp (K*(t-a)) := by
    have q := norm_le_gronwallBound_of_norm_deriv_right_le (K:=(K:ℝ)) (ε:=0)
      (fun t ht => (hd t ht).continuousWithinAt) hs (by rw [show u a = x₀ from hu])
      (fun s hs' => by
        change ‖B s (g (u s))‖ ≤ _
        rw [add_zero]
        exact ((B s).le_opNorm _).trans
          (mul_le_mul (hK s (Ico_subset_Icc_self hs')) (hg _) (norm_nonneg _) K.coe_nonneg)) t ht
    simpa only [gronwallBound_ε0] using q
  refine ⟨u,hu,fun t ht => ?_⟩
  have hc : u t ∈ closedBall 0 χ.rIn := by
    rw [mem_closedBall,dist_zero_right]
    calc ‖u t‖ ≤ ‖x₀‖ * Real.exp (K*(t-a)) := hbnd t ht
         _ ≤ ‖x₀‖ * Real.exp (K*(b-a)) := mul_le_mul_of_nonneg_left
           (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) K.coe_nonneg)) (norm_nonneg _)
         _ ≤ R := by dsimp only [R]; linarith
  simpa only [v,g,χ.one_of_mem_closedBall hc,one_smul] using hd t ht

theorem exists_fundamental {a b : ℝ} (hab : a ≤ b) {B : ℝ → E →L[ℝ] E}
    (hB : ContinuousOn B (Icc a b)) : ∃ J : ℝ → E →L[ℝ] E,
      J a = ContinuousLinearMap.id ℝ E ∧ ∀ t ∈ Icc a b,
        HasDerivWithinAt J ((B t).comp (J t)) (Icc a b) t := by
  exact exists_linear_path hab (ContinuousLinearMap.id ℝ E)
    ((ContinuousLinearMap.compL ℝ E E E).continuous.comp_continuousOn hB)

end HebbianLinearFlowExistence
end

section
namespace HebbianEndpointTimeDerivative

open Set Filter
open scoped Topology
open HebbianPhysicalPullback (State)
open HebbianEndpointSecant (secant scaledField Mat)
open OMA.S_aist_hebbian_antihebbian_global_stability (symOf)

section Uniformity
variable {X T Y : Type*} [TopologicalSpace X] [TopologicalSpace T] [PseudoMetricSpace Y]

theorem uniform_at_compact_time {K : Set X} {I : Set T} {x : X} (hx : x ∈ K)
    (hI : IsCompact I) {B : X → T → Y} (hB : ContinuousOn B.uncurry (K ×ˢ I)) :
    TendstoUniformlyOn B (B x) (𝓝[K] x) I := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  let d := fun p : X × T => dist (B x p.2) (B p.1 p.2)
  have href := ContinuousOn.uncurry_left x hx hB
  have hr : ContinuousOn (fun p : X × T => B x p.2) (K ×ˢ I) :=
    href.comp continuous_snd.continuousOn fun _p hp => hp.2
  have hd : ContinuousOn d (K ×ˢ I) :=
    continuous_dist.comp_continuousOn (hr.prodMk hB)
  obtain ⟨W, hW, he⟩ := continuousOn_iff'.mp hd (Iio ε) isOpen_Iio
  have hsub : ({x} : Set X) ×ˢ I ⊆ W := by
    rintro ⟨y,t⟩ ⟨hy,ht⟩
    have hy' : y=x := hy
    subst y
    have hm : (x,t) ∈ d ⁻¹' Iio ε ∩ (K ×ˢ I) := ⟨by simpa [d] using hε, hx, ht⟩
    exact (he ▸ hm).1
  obtain ⟨u,v,hu,_hv,hxu,hIv,huv⟩ := generalized_tube_lemma isCompact_singleton hI hW hsub
  have hux : u ∈ 𝓝[K] x := mem_nhdsWithin_of_mem_nhds (hu.mem_nhds (hxu (mem_singleton x)))
  filter_upwards [hux,self_mem_nhdsWithin] with y hy hyK
  intro t ht
  have hm : (y,t) ∈ W ∩ (K ×ˢ I) := ⟨huv ⟨hy,hIv ht⟩,hyK,ht⟩
  exact (he.symm ▸ hm).1

end Uniformity

section General
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem actual_derivative_of_joint_secants {a b : ℝ} (hab : a ≤ b) {K : Set E} {x : E}
    (hx : x ∈ K) {φ : E → ℝ → E} {F : E → E} {B : E → ℝ → E →L[ℝ] E}
    (hinit : ∀ y ∈ K, φ y a = y)
    (hφ : ∀ y ∈ K, ∀ t ∈ Icc a b, HasDerivWithinAt (φ y) (F (φ y t)) (Icc a b) t)
    (hB : ContinuousOn B.uncurry (K ×ˢ Icc a b))
    (he : ∀ y ∈ K, ∀ t ∈ Ico a b, F (φ y t) - F (φ x t) = B y t (φ y t - φ x t)) :
    ∃ J : ℝ → E →L[ℝ] E, J a = ContinuousLinearMap.id ℝ E ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt J ((B x t).comp (J t)) (Icc a b) t) ∧
      HasFDerivWithinAt (fun y => φ y b) (J b) K x := by
  classical
  have hcont (y : E) (hy : y ∈ K) : ContinuousOn (B y) (Icc a b) :=
    ContinuousOn.uncurry_left y hy hB
  have hex (y : E) (hy : y ∈ K) := HebbianLinearFlowExistence.exists_fundamental hab (hcont y hy)
  let L (y : E) : ℝ → E →L[ℝ] E := if hy : y ∈ K then (hex y hy).choose else 0
  have hL (y : E) (hy : y ∈ K) : L y a = ContinuousLinearMap.id ℝ E ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt (L y) ((B y t).comp (L y t)) (Icc a b) t := by
    simpa only [L,dif_pos hy] using (hex y hy).choose_spec
  have hclose : ContinuousWithinAt (fun y => L y b) K x := by
    apply HebbianLinearFlowDependence.fundamental_endpoint (A := B x) (B := B)
      hab (hcont x hx) (hL x hx).2
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact (hL y hy).2
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact (hL y hy).1.trans (hL x hx).1.symm
    · exact (uniform_at_compact_time hx isCompact_Icc hB).mono Ico_subset_Icc_self
  refine ⟨L x,(hL x hx).1,(hL x hx).2,?_⟩
  refine HebbianFlowSecant.derivative_of_lift hab hx hinit hφ (fun y hy => (hL y hy).2)
    (fun y hy => (hL y hy).1) ?_ he hclose
  intro y hy
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont y hy)
  exact ⟨C,fun t ht => hC t (Ico_subset_Icc_self ht)⟩

end General

end HebbianEndpointTimeDerivative
end

section
namespace HebbianCutoffFlow

open Set Metric ODE
open scoped NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem continuous_family {a b : ℝ} (hab : a ≤ b) (x₀ : E) (r : ℝ≥0)
    {F : E → E} {K L : ℝ≥0} (hk : LipschitzWith K F) (hl : ∀ x, ‖F x‖ ≤ L) :
    ∃ φ : E × ℝ → E, (∀ x ∈ closedBall x₀ r, φ (x,a) = x ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt (fun s => φ (x,s)) (F (φ (x,t))) (Icc a b) t) ∧
      ContinuousOn φ (closedBall x₀ r ×ˢ Icc a b) := by
  let δ : ℝ≥0 := ⟨b-a,sub_nonneg.mpr hab⟩
  let ta : Icc a b := ⟨a,le_rfl,hab⟩
  have pic : IsPicardLindelof (fun _ => F) ta x₀ (r+L*δ) r L K := by
    constructor
    · exact fun _ _ => hk.lipschitzOnWith
    · exact fun _ _ => continuousOn_const
    · exact fun _ _ x _ => hl x
    · change (L:ℝ) * max (b-a) (a-a) ≤ (r:ℝ)+(L:ℝ)*(b-a)-(r:ℝ)
      rw [sub_self, max_eq_left (sub_nonneg.mpr hab)]
      linarith
  exact pic.exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn

theorem smooth_family {a b : ℝ} (hab : a ≤ b) (x₀ : E) (r : ℝ≥0)
    {F : E → E} (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) :
    ∃ φ : E × ℝ → E, (∀ x ∈ closedBall x₀ r, φ (x,a) = x ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt (fun s => φ (x,s)) (F (φ (x,t))) (Icc a b) t) ∧
      ContinuousOn φ (closedBall x₀ r ×ˢ Icc a b) := by
  obtain ⟨K,hk⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hF (by decide)
  obtain ⟨L,hL⟩ := hc.exists_bound_of_continuous hF.continuous
  exact continuous_family hab x₀ r hk (L:=⟨max L 0,le_max_right _ _⟩)
    (fun x => (hL x).trans (le_max_left _ _))

end HebbianCutoffFlow
end

section
namespace HebbianCutoffPatch

open Set Filter Metric Function
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem scalar_cutoff {K U : Set E} (hK : IsCompact K) (hn : K.Nonempty) (hU : IsOpen U)
    (hsub : K ⊆ U) : ∃ χ : E → ℝ, ContDiff ℝ 1 χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ U ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ ∀ x ∈ K, χ x = 1 := by
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_ball (0:E)).mp hK.isBounded
  let V := U ∩ ball 0 R
  obtain ⟨f,hf,hs,hr⟩ := (hU.inter Metric.isOpen_ball).exists_contDiff_support_eq (n:=1)
  obtain ⟨x,hx,hmin⟩ := hK.exists_isMinOn hn hs.continuous.continuousOn
  have hxv : x ∈ support f := hf.symm ▸ (show x ∈ V from ⟨hsub hx,hR hx⟩)
  have hm : 0 < f x := lt_of_le_of_ne (hr (mem_range_self x)).1 (Ne.symm hxv)
  let χ (y : E) := Real.smoothTransition (2 * f y / f x - 1)
  let D := {y : E | f x / 2 ≤ f y}
  have hD : IsClosed D := isClosed_le continuous_const hs.continuous
  have hsupport : tsupport χ ⊆ D := by
    apply closure_minimal _ hD
    intro y hy
    by_contra! h
    apply hy
    apply Real.smoothTransition.zero_of_nonpos
    apply sub_nonpos.mpr
    apply (div_le_iff₀ hm).mpr
    change ¬ (f x / 2 ≤ f y) at h
    linarith
  have hdv : D ⊆ V := by
    intro y hy
    change y ∈ U ∩ ball 0 R
    rw [← hf]
    change f y ≠ 0
    have hxy : f x / 2 ≤ f y := hy
    linarith
  have ht : tsupport χ ⊆ closedBall 0 R :=
    hsupport.trans (hdv.trans fun _ hy => ball_subset_closedBall hy.2)
  refine ⟨χ,Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul hs).div_const _).sub contDiff_const),
    (isCompact_closedBall (0:E) R).of_isClosed_subset isClosed_closure ht,
    hsupport.trans (hdv.trans inter_subset_left),
    fun _ => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,?_⟩
  intro y hy
  apply Real.smoothTransition.one_of_one_le
  have hh : f x ≤ f y := hmin hy
  have hq := (le_div_iff₀ hm).mpr (show 2 * f x ≤ 2 * f y by linarith)
  linarith

omit [FiniteDimensional ℝ E] in

theorem smooth_cutoff_field {U : Set E} (hU : IsOpen U) {F : E → E}
    (hF : ContDiffOn ℝ 1 F U) {χ : E → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U) :
    ContDiff ℝ 1 (fun x => χ x • F x) ∧ HasCompactSupport (fun x => χ x • F x) := by
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_,hχc.smul_right (f':=F)⟩
  by_cases hx : x ∈ tsupport χ
  · exact hχ.contDiffAt.smul ((hF x (hχU hx)).contDiffAt (hU.mem_nhds (hχU hx)))
  · apply (contDiffAt_const (c:=(0:E))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp only [hy,Pi.zero_apply,zero_smul]

end HebbianCutoffPatch
end

section
namespace HebbianEndpointTube

open Matrix Set Metric Filter
open HebbianPhysicalPullback (State)
open HebbianEndpointSecant (Mat secant scaledField)
open OMA.S_aist_hebbian_antihebbian_global_stability (symOf)
open scoped Topology Matrix.Norms.Elementwise
variable {k n : ℕ}

def tube (R ε : ℝ) : Set (State k n) := closedBall 0 R ∩
  ⋂ v : Fin k → ℝ, {x | ε * (v ⬝ᵥ v) ≤ v ⬝ᵥ (symOf x.2 *ᵥ v)}

private theorem continuous_feedback : Continuous (fun x : State k n => symOf x.2) := by
  apply continuous_matrix
  intro i j
  by_cases hij : i ≤ j <;> simp only [symOf,Matrix.of_apply,hij,reduceDIte] <;> fun_prop

private theorem symmetric_feedback (z : State k n) : (symOf z.2).IsHermitian := by
  apply Matrix.isHermitian_iff_isSymm.mpr
  ext i j
  simp only [Matrix.transpose_apply,symOf,Matrix.of_apply]
  split_ifs <;> grind

theorem compact_tube (R ε : ℝ) : IsCompact (tube (k:=k) (n:=n) R ε) := by
  apply (isCompact_closedBall _ R).inter_right
  apply isClosed_iInter
  intro v
  exact isClosed_le continuous_const (continuous_const.dotProduct (continuous_feedback.matrix_mulVec continuous_const))

theorem positive_on_tube {R ε : ℝ} (hε : 0 < ε) {z : State k n} (hz : z ∈ tube R ε) :
    (symOf z.2).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos (symmetric_feedback z)
  intro v hv
  have hs := mem_iInter.mp hz.2 v
  have hp := (Matrix.PosDef.one : (1 : Mat k k).PosDef).dotProduct_mulVec_pos hv
  simp only [star_trivial,Matrix.one_mulVec] at hp
  exact (mul_pos hε hp).trans_le hs

private theorem isOpen_invertible : IsOpen {z : State k n | IsUnit (symOf z.2)} := by
  have e : {z : State k n | IsUnit (symOf z.2)} =
      {z : State k n | (symOf z.2).det ≠ 0} := Set.ext fun z =>
    (Matrix.isUnit_iff_isUnit_det (symOf z.2)).trans isUnit_iff_ne_zero
  rw [e]
  exact isOpen_ne_fun continuous_feedback.matrix_det continuous_const

private theorem continuous_diagonal {z : State k n} (A : Mat n n) (hz : IsUnit (symOf z.2)) :
    ContinuousAt (fun y : State k n => secant A y y) z := by
  have hp : ContinuousAt (fun y : State k n => (y,y)) z := continuousAt_id.prodMk continuousAt_id
  exact (HebbianEndpointSecant.continuousAt_secant (z:=z) (z':=z) A hz hz).comp
    (f:=fun y : State k n => (y,y)) hp

theorem smooth_invertible (A : Mat n n) : ContDiffOn ℝ 1 (scaledField (k:=k) A)
    {z : State k n | IsUnit (symOf z.2)} := by
  let U := {z : State k n | IsUnit (symOf z.2)}
  have hc : ContinuousOn (fun y : State k n => secant A y y) U :=
    fun y hy => (continuous_diagonal A hy).continuousWithinAt
  have hd : ∀ y ∈ U, HasFDerivAt (scaledField A) (secant A y y) y :=
    fun y hy => (HebbianEndpointSecant.hasStrictFDerivAt_scaledField (z:=y) A hy).hasFDerivAt
  intro z hz
  have hlocal : ContDiffAt ℝ 1 (scaledField A) z := contDiffAt_one_iff.mpr
    ⟨fun y : State k n => secant A y y, U, isOpen_invertible.mem_nhds hz, hc, hd⟩
  exact hlocal.contDiffWithinAt

end HebbianEndpointTube
end

section
namespace HebbianPhysicalTimeDerivative

open Set Filter Matrix
open HebbianPhysicalPullback (State field upper)
open HebbianEndpointSecant (Mat secant scaledField filterAt)
open OMA.S_aist_hebbian_antihebbian_global_stability
open scoped Topology Matrix.Norms.Elementwise
variable {k n : ℕ}

noncomputable def rates (τ : ℝ) : State k n →L[ℝ] State k n :=
  ((2 : ℝ) • ContinuousLinearMap.fst ℝ _ _).prod (τ⁻¹ • ContinuousLinearMap.snd ℝ _ _)

noncomputable def coeff (τ : ℝ) (A : Mat n n) (x y : State k n) : State k n →L[ℝ] State k n :=
  (rates τ).comp (secant A x y - ContinuousLinearMap.id ℝ _)

private theorem sym_unpack (x : State k n) : (symOf x.2)ᵀ = symOf x.2 := by
  ext i j
  simp only [Matrix.transpose_apply,symOf,Matrix.of_apply]
  split_ifs <;> grind

theorem field_eq (τ : ℝ) (A : Mat n n) (x : State k n) :
    field τ A x = rates τ (scaledField A x - x) := by
  apply Prod.ext
  · rfl
  · funext e
    change τ⁻¹ * (( (symOf x.2)⁻¹ * of x.1 * A * (of x.1)ᵀ * (symOf x.2)⁻¹) e.1.1 e.1.2 -
      symOf x.2 e.1.1 e.1.2) = τ⁻¹ * (((symOf x.2)⁻¹ * of x.1 * A * ((symOf x.2)⁻¹ * of x.1)ᵀ) e.1.1 e.1.2 - x.2 e)
    rw [Matrix.transpose_mul,Matrix.transpose_nonsing_inv,sym_unpack x,← Matrix.mul_assoc]
    simp only [symOf,Matrix.of_apply,e.2,reduceDIte]

theorem smooth_field (τ : ℝ) (A : Mat n n) : ContDiffOn ℝ 1 (field (k:=k) τ A)
    {x : State k n | IsUnit (symOf x.2)} := by
  have h := (rates (k:=k) (n:=n) τ).contDiff.comp_contDiffOn
    ((HebbianEndpointTube.smooth_invertible (k:=k) A).sub contDiffOn_id)
  exact h.congr fun x _ => field_eq τ A x

theorem field_difference (τ : ℝ) (A : Mat n n) {x y : State k n}
    (hx : IsUnit (symOf x.2)) (hy : IsUnit (symOf y.2)) :
    field τ A y - field τ A x = coeff τ A x y (y - x) := by
  rw [field_eq,field_eq,← map_sub]
  change rates τ ((scaledField A y-y)-(scaledField A x-x)) =
    rates τ ((secant A x y) (y-x)-(y-x))
  rw [← HebbianEndpointSecant.field_difference A hx hy]
  congr 1
  abel

private theorem cont_coeff (τ : ℝ) (A : Mat n n) {x y : State k n}
    (hx : IsUnit (symOf x.2)) (hy : IsUnit (symOf y.2)) :
    ContinuousAt (fun p : State k n × State k n => coeff τ A p.1 p.2) (x,y) :=
  continuousAt_const.clm_comp ((HebbianEndpointSecant.continuousAt_secant A hx hy).sub continuousAt_const)

theorem actual_derivative (τ : ℝ) (A : Mat n n) {a b : ℝ} (hab : a ≤ b)
    {K : Set (State k n)} {φ : State k n → ℝ → State k n}
    (hjoint : ContinuousOn φ.uncurry (K ×ˢ Icc a b))
    (hinit : ∀ y ∈ K, φ y a = y)
    (hφ : ∀ y ∈ K, ∀ t ∈ Icc a b, HasDerivWithinAt (φ y) (field τ A (φ y t)) (Icc a b) t)
    (hinv : ∀ y ∈ K, ∀ t ∈ Icc a b, IsUnit (symOf (φ y t).2)) {x : State k n} (hx : x ∈ K) :
    ∃ J : ℝ → State k n →L[ℝ] State k n, J a = ContinuousLinearMap.id ℝ _ ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt J ((coeff τ A (φ x t) (φ x t)).comp (J t)) (Icc a b) t) ∧
      HasFDerivWithinAt (fun y => φ y b) (J b) K x := by
  let B := fun (y : State k n) (t : ℝ) => coeff τ A (φ x t) (φ y t)
  have hbase := ContinuousOn.uncurry_left x hx hjoint
  have hpair : ContinuousOn (fun p : State k n × ℝ => (φ x p.2, φ p.1 p.2)) (K ×ˢ Icc a b) :=
    (hbase.comp continuous_snd.continuousOn fun _p hp => hp.2).prodMk hjoint
  have hc : ContinuousOn B.uncurry (K ×ˢ Icc a b) := by
    intro p hp
    exact (cont_coeff τ A (hinv x hx p.2 hp.2) (hinv p.1 hp.1 p.2 hp.2)).comp_continuousWithinAt
      (f := fun q : State k n × ℝ => (φ x q.2,φ q.1 q.2)) (hpair p hp)
  apply HebbianEndpointTimeDerivative.actual_derivative_of_joint_secants hab hx hinit hφ hc
  intro y hy t ht
  exact field_difference τ A (hinv x hx t (Ico_subset_Icc_self ht)) (hinv y hy t (Ico_subset_Icc_self ht))

end HebbianPhysicalTimeDerivative
end

section
namespace HebbianConditionalCoordinates

open Matrix Set Module
open HebbianPhysicalPullback (State)
open OMA.S_aist_hebbian_antihebbian_global_stability (UT symOf)
open scoped Matrix.Norms.Elementwise
variable {k n : ℕ}
abbrev Index (k n : ℕ) := Fin k × Fin n
abbrev Rct (k n : ℕ) := Fin k → Fin n → ℝ
abbrev EndState (k n : ℕ) := State k n →L[ℝ] State k n

noncomputable def weightMatrix (J : EndState k n) : Matrix (Index k n) (Index k n) ℝ :=
  of fun i j => (J (of.symm (single j.1 j.2 (1:ℝ)),0)).1 i.1 i.2

noncomputable def feedbackMatrix (J : EndState k n) : Matrix (Index k k) (Index k n) ℝ :=
  of fun i j => symOf (J (of.symm (single j.1 j.2 (1:ℝ)),0)).2 i.1 i.2

noncomputable def holdFeedback (J : EndState k n) : EndState k n :=
  ((ContinuousLinearMap.fst ℝ _ _).comp J).prod (ContinuousLinearMap.snd ℝ _ _)

theorem held_derivative {K : Set (State k n)} {x : State k n} {f : State k n → State k n}
    {J : EndState k n} (h : HasFDerivWithinAt f J K x) :
    HasFDerivWithinAt (fun y => ((f y).1,y.2)) (holdFeedback J) K x :=
  ((ContinuousLinearMap.fst ℝ (Rct k n) (UT k → ℝ)).hasFDerivAt.comp_hasFDerivWithinAt x h).prodMk
    (ContinuousLinearMap.snd ℝ (Rct k n) (UT k → ℝ)).hasFDerivAt.hasFDerivWithinAt

theorem held_det (J : EndState k n) : (holdFeedback J).det = (weightMatrix J).det := by
  classical
  let b : Basis (Index k n) ℝ (Rct k n) := Matrix.stdBasis ℝ (Fin k) (Fin n)
  let c := Pi.basisFun ℝ (UT k)
  let D : Matrix (Index k n) (UT k) ℝ := of fun i j => (J (0,c j)).1 i.1 i.2
  have hmat : LinearMap.toMatrix (b.prod c) (b.prod c) (holdFeedback J).toLinearMap =
      Matrix.fromBlocks (weightMatrix J) D 0 1 := by
    ext (i | i) (j | j)
    · rw [LinearMap.toMatrix_apply,Basis.prod_repr_inl,Basis.prod_apply,Sum.elim_inl,
        Function.comp_apply,LinearMap.inl_apply]
      change (J (b j,0)).1 i.1 i.2 = (J (of.symm (single j.1 j.2 (1:ℝ)),0)).1 i.1 i.2
      rw [show b j = of.symm (single j.1 j.2 (1:ℝ)) from Matrix.stdBasis_eq_single ℝ j.1 j.2]
    · rw [LinearMap.toMatrix_apply,Basis.prod_repr_inl,Basis.prod_apply,Sum.elim_inr,
        Function.comp_apply,LinearMap.inr_apply]
      rfl
    · rw [LinearMap.toMatrix_apply,Basis.prod_repr_inr,Basis.prod_apply,Sum.elim_inl,
        Function.comp_apply,LinearMap.inl_apply]
      change c.repr 0 i = 0
      simp
    · rw [LinearMap.toMatrix_apply,Basis.prod_repr_inr,Basis.prod_apply,Sum.elim_inr,
        Function.comp_apply,LinearMap.inr_apply]
      change c.repr (c j) i = (1 : Matrix (UT k) (UT k) ℝ) i j
      rw [Basis.repr_self,Finsupp.single_apply,Matrix.one_apply]
      split_ifs <;> grind
  change LinearMap.det (holdFeedback J).toLinearMap = _
  rw [← LinearMap.det_toMatrix (b.prod c),hmat,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,mul_one]

end HebbianConditionalCoordinates
end

section
namespace HebbianConditionalEnergy

open Matrix Set Filter
open OMA.S_aist_hebbian_antihebbian_global_stability
open HebbianEndpointSecant (Mat)
open scoped MatrixOrder
variable {k n : ℕ}

def pair {i j : ℕ} (X Y : Mat i j) : ℝ := (X*Yᵀ).trace

def energy (τ : ℝ) (X : Mat k n) (Y : Mat k k) : ℝ := pair X X-τ*pair Y Y

theorem pair_eq_sum {i j : ℕ} (X Y : Mat i j) :
    pair X Y = ∑ a, ∑ b, X a b * Y a b := by
  simp [pair,Matrix.trace,Matrix.mul_apply]

theorem pair_self_nonneg {i j : ℕ} (X : Mat i j) : 0 ≤ pair X X := by
  rw [pair_eq_sum]
  exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => mul_self_nonneg _

theorem self_deriv {i j : ℕ} {K : Set ℝ} {t : ℝ} {X : ℝ → Mat i j} (V : Mat i j)
    (hd : ∀ a b, HasDerivWithinAt (fun u => X u a b) (V a b) K t) :
    HasDerivWithinAt (fun u => pair (X u) (X u)) (2*pair (X t) V) K t := by
  simp only [pair_eq_sum,Finset.mul_sum]
  apply HasDerivWithinAt.fun_sum
  intro a _
  apply HasDerivWithinAt.fun_sum
  intro b _
  apply ((hd a b).mul (hd a b)).congr_deriv
  ring

theorem cross_balance {A : Mat n n} {Y B : Mat k k} (hA : A.IsSymm) (hY : Y.IsSymm)
    (D F : Mat k n) :
    2*pair (B*D+Y*F) (D*A) - pair Y (D*A*Fᵀ+F*A*Dᵀ) =
      2*(B*(D*A*Dᵀ)).trace := by
  have h : (Y*(D*A*Fᵀ)).trace = (Y*(F*A*Dᵀ)).trace := by
    calc
      _ = ((Y*(D*A*Fᵀ))ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = _ := by
        simp only [Matrix.transpose_mul,Matrix.transpose_transpose,hA.eq,hY.eq]
        rw [Matrix.trace_mul_comm _ Y]
        simp only [Matrix.mul_assoc]
  simp only [pair,Matrix.transpose_mul,Matrix.transpose_add,Matrix.transpose_transpose,hA.eq,
    Matrix.add_mul,Matrix.mul_add,Matrix.trace_add,Matrix.mul_assoc] at h ⊢
  linarith

theorem energy_rate {τ : ℝ} (hτ : 0 < τ) {A : Mat n n} {X D F : Mat k n} {Y B : Mat k k}
    (hA : A.IsSymm) (hY : Y.IsSymm) (hX : X=B*D+Y*F) :
    2*pair X ((2:ℝ) • (D*A-X)) - τ*(2*pair Y (τ⁻¹ • ((D*A*Fᵀ+F*A*Dᵀ)-Y))) +
        4*energy τ X Y =
      4*(B*(D*A*Dᵀ)).trace+2*(1-2*τ)*pair Y Y := by
  have hh := cross_balance (B:=B) hA hY D F
  rw [← hX] at hh
  have expand {i j : ℕ} (c : ℝ) (U V T : Mat i j) :
      pair U (c • (V-T)) = c*(pair U V-pair U T) := by
    simp [pair,Matrix.transpose_smul,Matrix.transpose_sub,Matrix.mul_smul,Matrix.mul_sub]
  rw [expand,expand]
  unfold energy
  field_simp [hτ.ne'] at ⊢
  nlinarith only [hh]

theorem drive_nonneg {A : Mat n n} {B : Mat k k} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (D : Mat k n) : 0 ≤ (B*(D*A*Dᵀ)).trace := by
  have hc : (D*A*Dᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.mul_mul_conjTranspose_same D
  obtain ⟨C,hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  rw [hC,Matrix.star_eq_conjTranspose,Matrix.mul_assoc,Matrix.trace_mul_comm Cᴴ]
  exact (hc.mul_mul_conjTranspose_same C).trace_nonneg

end HebbianConditionalEnergy
end

section
namespace HebbianConditionalGramPath
open Matrix Set

variable {ι κ η : Type*} [Fintype ι] [Fintype κ] [Fintype η]

noncomputable def weightedGram (τ : ℝ) (X : Matrix κ ι ℝ) (Y : Matrix η ι ℝ) :
    Matrix ι ι ℝ := Xᵀ*X-τ • (Yᵀ*Y)

noncomputable def gramVelocity (τ : ℝ) (X : Matrix κ ι ℝ) (Y : Matrix η ι ℝ)
    (U : Matrix κ ι ℝ) (V : Matrix η ι ℝ) : Matrix ι ι ℝ :=
  Uᵀ*X+Xᵀ*U-τ • (Vᵀ*Y+Yᵀ*V)

omit [Fintype ι] in
theorem gram_isHermitian (τ : ℝ) (X : Matrix κ ι ℝ) (Y : Matrix η ι ℝ) :
    (weightedGram τ X Y).IsHermitian := by
  apply Matrix.isHermitian_iff_isSymm.mpr
  simp only [Matrix.IsSymm,weightedGram,Matrix.transpose_sub,Matrix.transpose_smul,
    Matrix.transpose_mul,Matrix.transpose_transpose]

omit [Fintype ι] in
theorem velocity_isHermitian (τ : ℝ) (X : Matrix κ ι ℝ) (Y : Matrix η ι ℝ)
    (U : Matrix κ ι ℝ) (V : Matrix η ι ℝ) : (gramVelocity τ X Y U V).IsHermitian := by
  apply Matrix.isHermitian_iff_isSymm.mpr
  simp only [Matrix.IsSymm,gramVelocity,Matrix.transpose_sub,Matrix.transpose_smul,
    Matrix.transpose_add,Matrix.transpose_mul,Matrix.transpose_transpose]
  rw [add_comm (Xᵀ*U),add_comm (Yᵀ*V)]

theorem gram_quad (τ : ℝ) (X : Matrix κ ι ℝ) (Y : Matrix η ι ℝ) (v : ι → ℝ) :
    v ⬝ᵥ (weightedGram τ X Y *ᵥ v) =
      ((X*ᵥv) ⬝ᵥ (X*ᵥv))-τ*((Y*ᵥv) ⬝ᵥ (Y*ᵥv)) := by
  simp only [weightedGram,Matrix.sub_mulVec,Matrix.smul_mulVec,dotProduct_sub,dotProduct_smul,
    ← Matrix.mulVec_mulVec,Matrix.dotProduct_transpose_mulVec,smul_eq_mul]

theorem velocity_quad (τ : ℝ) (X : Matrix κ ι ℝ) (Y : Matrix η ι ℝ)
    (U : Matrix κ ι ℝ) (V : Matrix η ι ℝ) (v : ι → ℝ) :
    v ⬝ᵥ (gramVelocity τ X Y U V *ᵥ v) =
      2*((X*ᵥv) ⬝ᵥ (U*ᵥv))-τ*(2*((Y*ᵥv) ⬝ᵥ (V*ᵥv))) := by
  simp only [gramVelocity,Matrix.sub_mulVec,Matrix.add_mulVec,Matrix.smul_mulVec,
    dotProduct_sub,dotProduct_add,dotProduct_smul,← Matrix.mulVec_mulVec,
    Matrix.dotProduct_transpose_mulVec,smul_eq_mul]
  rw [dotProduct_comm (U*ᵥv) (X*ᵥv),dotProduct_comm (V*ᵥv) (Y*ᵥv)]
  ring

omit [Fintype ι] in
private theorem square_entries {X : ℝ → Matrix κ ι ℝ} {U : Matrix κ ι ℝ}
    {S : Set ℝ} {t : ℝ}
    (hx : ∀ i j, HasDerivWithinAt (fun s => X s i j) (U i j) S t) (i j : ι) :
    HasDerivWithinAt (fun s => ((X s)ᵀ*(X s)) i j) ((Uᵀ*X t+(X t)ᵀ*U) i j) S t := by
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.add_apply,← Finset.sum_add_distrib]
  exact HasDerivWithinAt.fun_sum fun l _ => (hx l i).mul (hx l j)

omit [Fintype ι] in

theorem gram_entries_deriv (τ : ℝ) {X : ℝ → Matrix κ ι ℝ} {Y : ℝ → Matrix η ι ℝ}
    {U : Matrix κ ι ℝ} {V : Matrix η ι ℝ} {S : Set ℝ} {t : ℝ}
    (hx : ∀ i j, HasDerivWithinAt (fun s => X s i j) (U i j) S t)
    (hy : ∀ i j, HasDerivWithinAt (fun s => Y s i j) (V i j) S t) (i j : ι) :
    HasDerivWithinAt (fun s => weightedGram τ (X s) (Y s) i j)
      (gramVelocity τ (X t) (Y t) U V i j) S t :=
  (square_entries hx i j).sub ((square_entries hy i j).const_mul τ)

variable {G H : ℝ → Matrix ι ι ℝ} {T t : ℝ}

theorem exponential_quad_lower
    (hd : ∀ s ∈ Icc 0 T, ∀ i j, HasDerivWithinAt (fun u => G u i j) (H s i j) (Icc 0 T) s)
    (hshift : ∀ s ∈ Icc 0 T, (H s+(4:ℝ) • G s).PosSemidef)
    (ht : t ∈ Icc 0 T) (v : ι → ℝ) :
    v ⬝ᵥ (G 0 *ᵥ v) ≤ Real.exp (4*t)*(v ⬝ᵥ (G t *ᵥ v)) := by
  let f (s : ℝ) := v ⬝ᵥ (G s *ᵥ v)
  let g (s : ℝ) := v ⬝ᵥ (H s *ᵥ v)
  have hf (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivWithinAt f (g s) (Icc 0 T) s := by
    dsimp only [f,g,Matrix.mulVec,dotProduct]
    apply HasDerivWithinAt.fun_sum
    intro i _
    apply HasDerivWithinAt.const_mul
    apply HasDerivWithinAt.fun_sum
    intro j _
    exact (hd s hs i j).mul_const _
  have hq (s : ℝ) (hs : s ∈ Icc 0 T) : 0 ≤ g s + 4*f s := by
    simpa only [f,g,star_trivial,Matrix.add_mulVec,Matrix.smul_mulVec,dotProduct_add,dotProduct_smul,
      smul_eq_mul] using (hshift s hs).dotProduct_mulVec_nonneg v
  have hder (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivWithinAt (fun u => Real.exp (4*u)*f u)
      (Real.exp (4*s)*(g s+4*f s)) (Icc 0 T) s := by
    apply ((((hasDerivWithinAt_id s (Icc 0 T)).const_mul 4).exp).mul (hf s hs)).congr_deriv
    dsimp
    ring
  have hm : MonotoneOn (fun u => Real.exp (4*u)*f u) (Icc 0 T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun s hs => (hder s hs).continuousWithinAt)
      (fun s hs => (hder s (interior_subset hs)).mono interior_subset)
      (fun s hs => mul_nonneg (Real.exp_pos _).le (hq s (interior_subset hs)))
  simpa only [f,mul_zero,Real.exp_zero,one_mul] using hm (show (0:ℝ) ∈ Icc 0 T from
    ⟨le_rfl,ht.1.trans ht.2⟩) ht ht.1

theorem posDef_of_shifted_nonneg (h0 : (G 0).PosDef)
    (hsym : ∀ s ∈ Icc 0 T, (G s).IsHermitian)
    (hd : ∀ s ∈ Icc 0 T, ∀ i j, HasDerivWithinAt (fun u => G u i j) (H s i j) (Icc 0 T) s)
    (hshift : ∀ s ∈ Icc 0 T, (H s+(4:ℝ) • G s).PosSemidef)
    (ht : t ∈ Icc 0 T) : (G t).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos (hsym t ht)
  intro v hv
  have h := exponential_quad_lower hd hshift ht v
  have hpos := h0.dotProduct_mulVec_pos hv
  simp only [star_trivial] at hpos ⊢
  exact pos_of_mul_pos_right (hpos.trans_le h) (Real.exp_pos _).le

end HebbianConditionalGramPath
end

section
namespace HebbianEigenvolume

open Matrix Set OMA.S_aist_hebbian_antihebbian_global_stability

variable {k n : ℕ}

private def rowDet : ContinuousMultilinearMap ℝ (fun _ : Fin k => Fin k → ℝ) ℝ where
  toMultilinearMap := Matrix.detRowAlternating.toMultilinearMap
  cont := (continuous_id : Continuous (id : Matrix (Fin k) (Fin k) ℝ → _)).matrix_det

theorem det_deriv_of_left_mul {B : ℝ → Matrix (Fin k) (Fin k) ℝ}
    {L : Matrix (Fin k) (Fin k) ℝ} {s : Set ℝ} {t : ℝ}
    (hB : ∀ i j, HasDerivWithinAt (fun u => B u i j) ((L * B t) i j) s t) :
    HasDerivWithinAt (fun u => (B u).det) (L.trace * (B t).det) s t := by
  have hpath : HasDerivWithinAt (fun u => Matrix.of.symm (B u))
      (Matrix.of.symm (L * B t)) s t :=
    hasDerivWithinAt_pi.mpr fun i => hasDerivWithinAt_pi.mpr (hB i)
  have hd := (rowDet.hasFDerivAt (Matrix.of.symm (B t))).comp_hasDerivWithinAt t hpath
  apply hd.congr_deriv
  rw [ContinuousMultilinearMap.linearDeriv_apply]
  change (∑ i, ((B t).updateRow i ((L * B t) i)).det) = L.trace * (B t).det
  rw [Matrix.trace, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  have hrow : (L * B t) i = ∑ j, (L i j) • (B t) j := by
    ext a
    simp [Matrix.mul_apply, Finset.sum_apply]
  rw [hrow, Matrix.det_updateRow_sum]
  rfl

variable {τ μ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}

end HebbianEigenvolume
end

section
namespace HebbianConditionalGram
open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X G : Matrix ι ι ℝ}

theorem isUnit_det (hg : G.PosDef) (hX : (Xᵀ*X-G).PosSemidef) : IsUnit X.det := by
  have h : (Xᵀ*X).PosDef := by simpa using Matrix.PosDef.posSemidef_add hX hg
  have hn := h.det_pos.ne'
  rw [Matrix.det_mul,Matrix.det_transpose] at hn
  exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hn)

theorem weighted_inverse_lower (hg : G.PosDef) (hX : (Xᵀ*X-G).PosSemidef) :
    (X*G⁻¹*Xᵀ-1).PosSemidef := by
  let D := Xᵀ*X-G
  have hDs : Dᴴ=D := hX.1.eq
  have hD : (D*G⁻¹*D+D).PosSemidef := by
    have hp := hg.inv.posSemidef.mul_mul_conjTranspose_same D
    rw [hDs] at hp
    exact hp.add hX
  have hx : IsUnit X := X.isUnit_iff_isUnit_det.mpr (isUnit_det hg hX)
  apply hx.posSemidef_star_left_conjugate_iff.mp
  have hi := G.isUnit_iff_isUnit_det.mp hg.isUnit
  have eq : Xᵀ*X = D+G := (sub_add_cancel _ _).symm
  have h :
      (Xᵀ*X)*G⁻¹*(Xᵀ*X)-(Xᵀ*X) = D*G⁻¹*D+D := by
    rw [eq,Matrix.add_mul,G.mul_nonsing_inv hi,Matrix.mul_add,Matrix.add_mul,Matrix.add_mul,
      G.nonsing_inv_mul_cancel_right D hi,Matrix.one_mul,Matrix.one_mul]
    abel
  convert hD using 1
  rw [← h]
  simp only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.mul_assoc]

theorem one_le_det_one_add {H : Matrix ι ι ℝ} (hH : H.PosSemidef) : 1 ≤ (1+H).det := by
  let U := Unitary.conjStarAlgAut ℝ _ hH.1.eigenvectorUnitary
  let D := diagonal hH.1.eigenvalues
  have he : H=U D := by
    simpa only [U,D,Function.comp_def,RCLike.ofReal_real_eq_id,id_eq] using hH.1.spectral_theorem
  have he' : 1+H=U (1+D) := by rw [map_add,map_one,← he]
  rw [he']
  simp only [U,Unitary.conjStarAlgAut_apply,Matrix.det_mul_right_comm _ (1+D),
    ← Unitary.coe_star,Unitary.coe_mul_star_self,Matrix.one_mul]
  rw [show 1+D = diagonal (fun i => 1+hH.1.eigenvalues i) by
    rw [← Matrix.diagonal_add,Matrix.diagonal_one],Matrix.det_diagonal]
  exact Finset.one_le_prod (fun i _ => by linarith [hH.eigenvalues_nonneg i])

theorem sqrt_det_le_abs_det (hg : G.PosDef) (hX : (Xᵀ*X-G).PosSemidef) :
    Real.sqrt G.det ≤ |X.det| := by
  have hb := one_le_det_one_add (weighted_inverse_lower hg hX)
  rw [add_sub_cancel, Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,
    Matrix.det_nonsing_inv,Ring.inverse_eq_inv] at hb
  apply Real.sqrt_le_iff.mpr
  refine ⟨abs_nonneg _,?_⟩
  rw [sq_abs]
  have hg' := hg.det_pos
  field_simp [hg'.ne'] at hb
  nlinarith only [hb]

end HebbianConditionalGram
end

section
namespace HebbianConditionalGramDerivative

open Matrix Set
open scoped MatrixOrder
variable {ι κ η : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

theorem det_deriv_of_left_mul {G : ℝ → Matrix ι ι ℝ} {L : Matrix ι ι ℝ} {I : Set ℝ} {t : ℝ}
    (h : ∀ i j, HasDerivWithinAt (fun s => G s i j) ((L * G t) i j) I t) :
    HasDerivWithinAt (fun s => (G s).det) (L.trace * (G t).det) I t := by
  classical
  let e := (Fintype.equivFin ι).symm
  have htrace : (L.submatrix e e).trace = L.trace := e.sum_comp (fun i => L i i)
  have hnew := HebbianEigenvolume.det_deriv_of_left_mul
    (B := fun s => (G s).submatrix e e) (L := L.submatrix e e) (s := I) (t := t)
    (fun i j => by rw [Matrix.submatrix_mul_equiv]; exact h (e i) (e j))
  simpa only [Matrix.det_submatrix_equiv_self,htrace] using hnew

theorem log_det_gram {G : ℝ → Matrix ι ι ℝ} {V : Matrix ι ι ℝ} {I : Set ℝ} {t : ℝ}
    (hg : (G t).PosDef) (hd : ∀ i j, HasDerivWithinAt (fun s => G s i j) (V i j) I t) :
    HasDerivWithinAt (fun s => Real.log (G s).det) (((G t)⁻¹ * V).trace) I t := by
  have hi := Matrix.nonsing_inv_mul (G t) ((Matrix.isUnit_iff_isUnit_det _).mp hg.isUnit)
  have h := det_deriv_of_left_mul (G := G) (L := V * (G t)⁻¹) (I := I) (t := t)
    (fun i j => by rw [Matrix.mul_assoc,hi,Matrix.mul_one]; exact hd i j)
  apply (h.log hg.det_pos.ne').congr_deriv
  rw [mul_div_cancel_right₀ _ hg.det_pos.ne',Matrix.trace_mul_comm]

omit [DecidableEq ι] in

theorem gram_dominated [Fintype η] (τ : ℝ) (hτ : 0 ≤ τ) (X : Matrix ι ι ℝ) (Y : Matrix η ι ℝ) :
    (Xᵀ*X-(Xᵀ*X-τ • (Yᵀ*Y))).PosSemidef := by
  rw [sub_sub_cancel]
  have hy : (Yᵀ*Y).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_conjTranspose_mul_self Y
  exact hy.smul hτ

private theorem psd_product {U V : Matrix ι ι ℝ} (hu : U.PosSemidef) (hv : V.PosSemidef) :
    0 ≤ (U*V).trace := by
  obtain ⟨C,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hu.nonneg
  rw [Matrix.star_eq_conjTranspose,Matrix.mul_assoc,Matrix.trace_mul_comm]
  exact (hv.mul_mul_conjTranspose_same C).trace_nonneg

theorem projected_trace_lower {G X : Matrix ι ι ℝ} (B : Matrix κ ι ℝ)
    (hi : (X*G⁻¹*Xᵀ-1).PosSemidef) :
    (Bᵀ*B).trace ≤ (G⁻¹*((B*X)ᵀ*(B*X))).trace := by
  have hp := (hi.mul_mul_conjTranspose_same B).trace_nonneg
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub,Matrix.sub_mul,
    Matrix.mul_one,Matrix.trace_sub,sub_nonneg] at hp
  have he : (G⁻¹*((B*X)ᵀ*(B*X))).trace = (B*(X*G⁻¹*Xᵀ)*Bᵀ).trace := by
    rw [← Matrix.mul_assoc,Matrix.trace_mul_comm (G⁻¹*(B*X)ᵀ)]
    simp only [Matrix.transpose_mul,Matrix.mul_assoc]
  rw [he,Matrix.trace_mul_comm Bᵀ]
  exact hp

theorem pointwise_rate {G V X : Matrix ι ι ℝ} {B : Matrix κ ι ℝ} {ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) (hg : G.PosDef) (hi : (X*G⁻¹*Xᵀ-1).PosSemidef)
    (hd : (V + (4:ℝ) • G - (4*ℓ) • ((B*X)ᵀ*(B*X))).PosSemidef) :
    4*ℓ*(Bᵀ*B).trace ≤ (G⁻¹*V).trace + 4*(Fintype.card ι : ℝ) := by
  have h := psd_product hg.inv.posSemidef hd
  have hG := Matrix.nonsing_inv_mul G ((Matrix.isUnit_iff_isUnit_det _).mp hg.isUnit)
  simp only [Matrix.mul_sub,Matrix.mul_add,Matrix.mul_smul,hG,Matrix.trace_sub,Matrix.trace_add,
    Matrix.trace_smul,Matrix.trace_one,smul_eq_mul] at h
  exact (mul_le_mul_of_nonneg_left (projected_trace_lower B hi) (by positivity : 0 ≤ 4*ℓ)).trans
    (sub_nonneg.mp h)

theorem conditional_gram_estimate {G : ℝ → Matrix ι ι ℝ} {V X : Matrix ι ι ℝ}
    {B : Matrix κ ι ℝ} {ℓ : ℝ} {I : Set ℝ} {t : ℝ} (hℓ : 0 ≤ ℓ)
    (hg : (G t).PosDef) (hX : (Xᵀ*X-G t).PosSemidef)
    (hG : ∀ i j, HasDerivWithinAt (fun s => G s i j) (V i j) I t)
    (hd : (V + (4:ℝ) • G t - (4*ℓ) • ((B*X)ᵀ*(B*X))).PosSemidef) :
    HasDerivWithinAt (fun s => Real.log (G s).det) (((G t)⁻¹ * V).trace) I t ∧
    4*ℓ*(Bᵀ*B).trace ≤ ((G t)⁻¹ * V).trace + 4*(Fintype.card ι : ℝ) ∧
    Real.sqrt (G t).det ≤ |X.det| :=
  ⟨log_det_gram hg hG,pointwise_rate hℓ hg (HebbianConditionalGram.weighted_inverse_lower hg hX) hd,
    HebbianConditionalGram.sqrt_det_le_abs_det hg hX⟩

theorem finite_time_det_of_trace {a b : ℝ} (hab : a ≤ b)
    {G V X : ℝ → Matrix ι ι ℝ}
    (hinit : (G a).det = 1) (hg : ∀ t ∈ Icc a b, (G t).PosDef)
    (hX : ((X b)ᵀ*X b-G b).PosSemidef)
    (hG : ∀ t ∈ Icc a b, ∀ i j, HasDerivWithinAt (fun s => G s i j) (V t i j) (Icc a b) t)
    {q : ℝ → ℝ} (hq : MeasureTheory.IntegrableOn q (Icc a b))
    (hminor : ∀ t ∈ Ioo a b, 2*q t ≤ ((G t)⁻¹*V t).trace) :
    Real.exp (∫ t in a..b, q t) ≤ |(X b).det| := by
  let f := fun t => Real.log (G t).det / 2
  let df := fun t => ((G t)⁻¹ * V t).trace / 2
  have hf (t : ℝ) (ht : t ∈ Icc a b) : HasDerivWithinAt f (df t) (Icc a b) t :=
    (log_det_gram (hg t ht) (hG t ht)).div_const 2
  have hi := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hab
    (g := f) (g' := df) (fun t ht => (hf t ht).continuousWithinAt)
    (fun t ht => ((hf t (Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt) hq (fun t ht => by
      dsimp only [df]
      linarith only [hminor t ht])
  have he : Real.exp (Real.log (G b).det / 2) = Real.sqrt (G b).det := by
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos (hg b (right_mem_Icc.mpr hab)).det_pos]
    congr 1
    ring
  calc Real.exp (∫ t in a..b, q t) ≤ Real.exp (Real.log (G b).det / 2) :=
         Real.exp_le_exp.mpr (by simpa only [f,hinit,Real.log_one,zero_div,sub_zero] using hi)
       _ = Real.sqrt (G b).det := he
       _ ≤ |(X b).det| := HebbianConditionalGram.sqrt_det_le_abs_det (hg b (right_mem_Icc.mpr hab)) hX

theorem finite_time_det_lower {a b ℓ : ℝ} (hab : a ≤ b) (hℓ : 0 ≤ ℓ)
    {G V X : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix κ ι ℝ}
    (hinit : (G a).det = 1) (hg : ∀ t ∈ Icc a b, (G t).PosDef)
    (hX : ∀ t ∈ Icc a b, ((X t)ᵀ*X t-G t).PosSemidef)
    (hG : ∀ t ∈ Icc a b, ∀ i j, HasDerivWithinAt (fun s => G s i j) (V t i j) (Icc a b) t)
    (hd : ∀ t ∈ Icc a b, (V t + (4:ℝ) • G t - (4*ℓ) •
      ((B t*X t)ᵀ*(B t*X t))).PosSemidef)
    {q : ℝ → ℝ} (hq : MeasureTheory.IntegrableOn q (Icc a b))
    (hminor : ∀ t ∈ Ioo a b,
      2*q t ≤ 4*ℓ*((B t)ᵀ*B t).trace - 4*(Fintype.card ι : ℝ)) :
    Real.exp (∫ t in a..b, q t) ≤ |(X b).det| := by
  apply finite_time_det_of_trace hab hinit hg (hX b (right_mem_Icc.mpr hab)) hG hq
  intro t ht
  have ht' := Ioo_subset_Icc_self ht
  have h := (conditional_gram_estimate hℓ (hg t ht') (hX t ht') (hG t ht') (hd t ht')).2.1
  linarith only [hminor t ht,h]

end HebbianConditionalGramDerivative
end

section
namespace HebbianConditionalVariations

open Matrix Set Filter
open OMA.S_aist_hebbian_antihebbian_global_stability (UT symOf)
open HebbianPhysicalPullback (State upper)
open HebbianEndpointSecant (Mat filterAt secant)
open HebbianConditionalCoordinates (Index EndState weightMatrix feedbackMatrix)
open HebbianConditionalKernelTrace (flatten leftRight)
open HebbianConditionalEnergy (pair energy)
open HebbianPhysicalTimeDerivative (coeff)

variable {k n : ℕ}

private abbrev basisInput (j : Index k n) : State k n := (of.symm (single j.1 j.2 (1:ℝ)),0)
private noncomputable def input (u : Index k n → ℝ) : State k n := ∑ j, u j • basisInput j

private theorem on_input (J : EndState k n) (u : Index k n → ℝ) :
    (weightMatrix J) *ᵥ u = flatten (of (J (input u)).1) ∧
    (feedbackMatrix J) *ᵥ u = flatten (symOf (J (input u)).2) := by
  have he : J (input u) = ∑ j, u j • J (basisInput j) := by simp only [input,map_sum,map_smul]
  constructor
  · funext ⟨i,j⟩
    simp only [he,weightMatrix,Matrix.mulVec,dotProduct,Matrix.of_apply,flatten,
      Prod.fst_sum,Finset.sum_apply,Prod.smul_fst,Pi.smul_apply,smul_eq_mul,basisInput]
    apply Finset.sum_congr rfl
    intro l _
    ring
  · funext ⟨i,j⟩
    by_cases hij : i ≤ j <;>
      simp only [he,feedbackMatrix,Matrix.mulVec,dotProduct,Matrix.of_apply,flatten,
        symOf,hij,reduceDIte,Prod.snd_sum,Finset.sum_apply,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,basisInput] <;>
      apply Finset.sum_congr rfl <;> intro l _ <;> ring

private theorem symm_fb (u : UT k → ℝ) : (symOf u).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply,symOf,Matrix.of_apply]
  split_ifs <;> grind

private theorem diag_mid (F : Mat k n) : HebbianEndpointSecant.midpoint F F = F := by
  ext i j
  simp only [HebbianEndpointSecant.midpoint,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
  ring

theorem coefficient_action (τ : ℝ) {A : Mat n n} (hA : A.IsSymm) (z v : State k n) :
    let X := of v.1
    let Y := symOf v.2
    let F := filterAt z
    let D := (symOf z.2)⁻¹ * (X-Y*F)
    of (coeff τ A z z v).1 = (2:ℝ) • (D*A-X) ∧
    symOf (coeff τ A z z v).2 = τ⁻¹ • (D*A*Fᵀ + F*A*Dᵀ-Y) := by
  intro X Y F D
  have hc : coeff τ A z z v = HebbianPhysicalTimeDerivative.rates τ (secant A z z v-v) := rfl
  rw [hc,HebbianEndpointSecant.secant_apply]
  dsimp only
  rw [diag_mid]
  refine ⟨rfl,?_⟩
  let T := D*A*Fᵀ + F*A*Dᵀ
  have hT : T.IsSymm := by
    change (D*A*Fᵀ + F*A*Dᵀ)ᵀ = _
    simp only [Matrix.transpose_add,Matrix.transpose_mul,Matrix.transpose_transpose,
      hA.eq,Matrix.mul_assoc,add_comm,T]
  ext i j
  change symOf (τ⁻¹ • (upper T-v.2)) i j = (τ⁻¹ • (T-Y)) i j
  by_cases h : i ≤ j
  · simp [Y,symOf,upper,h]
  · simp only [Y,symOf,Matrix.of_apply,h,reduceDIte,upper,Pi.smul_apply,Pi.sub_apply,
      Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
    rw [hT.apply i j]

theorem coordinate_derivs {J : ℝ → EndState k n} {L : EndState k n} {I : Set ℝ} {t : ℝ}
    (hd : HasDerivWithinAt J L I t) :
    (∀ i j, HasDerivWithinAt (fun s => weightMatrix (J s) i j) (weightMatrix L i j) I t) ∧
    (∀ i j, HasDerivWithinAt (fun s => feedbackMatrix (J s) i j) (feedbackMatrix L i j) I t) := by
  have h (j : Index k n) : HasDerivWithinAt (fun s => J s (basisInput j)) (L (basisInput j)) I t := by
    have hc : HasDerivWithinAt (fun _ : ℝ => basisInput j) 0 I t := hasDerivWithinAt_const _ _ _
    simpa only [map_zero,add_zero,zero_add] using hd.clm_apply hc
  constructor
  · exact fun i j => hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp (h j).fst i.1) i.2
  · intro ⟨i,i'⟩ j
    by_cases hi : i ≤ i' <;>
      simp only [feedbackMatrix,Matrix.of_apply,symOf,hi,reduceDIte] <;>
      exact hasDerivWithinAt_pi.mp (h j).snd _

theorem coordinate_initial :
    weightMatrix (ContinuousLinearMap.id ℝ (State k n)) = 1 ∧
    feedbackMatrix (ContinuousLinearMap.id ℝ (State k n)) = 0 := by
  constructor
  · ext ⟨i,j⟩ ⟨a,b⟩
    simp [weightMatrix,Matrix.single,Matrix.one_apply,Prod.ext_iff,eq_comm]
  · ext ⟨i,j⟩ ⟨a,b⟩
    simp [feedbackMatrix,symOf]

open HebbianConditionalGramPath (weightedGram gramVelocity)

private theorem flatten_dot {l m : ℕ} (X Y : Mat l m) :
    flatten X ⬝ᵥ flatten Y = pair X Y := by
  simp only [flatten,dotProduct,Fintype.sum_prod_type,HebbianConditionalEnergy.pair_eq_sum]

abbrev Sq (k n : ℕ) := Matrix (Index k n) (Index k n) ℝ

theorem strong_shift {τ ℓ : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1/2) (hℓ : 0 ≤ ℓ)
    {A : Mat n n} (hA : A.IsSymm) (hfloor : (A-ℓ • 1).PosSemidef)
    (z : State k n) (hm : (symOf z.2).PosDef) (J : EndState k n) :
    let X := weightMatrix J
    let Y := feedbackMatrix J
    let L := (coeff τ A z z).comp J
    let G := weightedGram τ X Y
    let V := gramVelocity τ X Y (weightMatrix L) (feedbackMatrix L)
    ∃ B : Sq k n, (V+(4:ℝ) • G-(4*ℓ) • ((B*X)ᵀ*(B*X))).PosSemidef ∧
      ((n:ℝ)-k)*(symOf z.2)⁻¹.trace ≤ (Bᵀ*B).trace := by
  intro X Y L G V
  let M := symOf z.2
  let F := filterAt z
  obtain ⟨P,Q,_,_,_,_,htrace,hgain⟩ :=
    HebbianConditionalKernelTrace.kernel_drive_and_trace F hℓ hfloor hm
  let B := leftRight P Q
  refine ⟨B,?_,htrace⟩
  have hsym : (V+(4:ℝ) • G-(4*ℓ) • ((B*X)ᵀ*(B*X))).IsHermitian := by
    apply Matrix.isHermitian_iff_isSymm.mpr
    have hV := (Matrix.isHermitian_iff_isSymm.mp (HebbianConditionalGramPath.velocity_isHermitian
      τ X Y (weightMatrix L) (feedbackMatrix L))).eq
    have hG := (Matrix.isHermitian_iff_isSymm.mp
      (HebbianConditionalGramPath.gram_isHermitian τ X Y)).eq
    change (V+_ - _)ᵀ = _
    simp only [Matrix.transpose_sub,Matrix.transpose_add,Matrix.transpose_smul,Matrix.transpose_mul,
      Matrix.transpose_transpose,show Vᵀ=V from hV,show Gᵀ=G from hG]
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsym
  intro u
  let v := J (input u)
  let R := of v.1
  let N := symOf v.2
  let D := M⁻¹*(R-N*F)
  have hx : R=M*D+N*F := by
    dsimp only [D]
    rw [← Matrix.mul_assoc, M.mul_nonsing_inv ((M.isUnit_iff_isUnit_det).mp hm.isUnit),Matrix.one_mul,sub_add_cancel]
  have en := HebbianConditionalEnergy.energy_rate (D:=D) hτ hA (symm_fb v.2) hx
  have hn := mul_nonneg (show 0 ≤ 2*(1-2*τ) by linarith)
    (HebbianConditionalEnergy.pair_self_nonneg N)
  have hbound := hgain R D N hx
  have hj := on_input J u
  have hl := on_input L u
  have act := coefficient_action τ hA z v
  have hxr : X *ᵥ u = flatten R := hj.1
  have hyn : Y *ᵥ u = flatten N := hj.2
  have hul : weightMatrix L *ᵥ u = flatten ((2:ℝ) • (D*A-R)) := hl.1.trans (congrArg flatten act.1)
  have hvl : feedbackMatrix L *ᵥ u = flatten (τ⁻¹ • (D*A*Fᵀ+F*A*Dᵀ-N)) :=
    hl.2.trans (congrArg flatten act.2)
  have hb : B *ᵥ flatten R = flatten (P*R*Q) := by
    exact HebbianConditionalKernelTrace.leftRight_mulVec _ _ _
  simp only [star_trivial,Matrix.sub_mulVec,Matrix.add_mulVec,Matrix.smul_mulVec,
    dotProduct_sub,dotProduct_add,dotProduct_smul,smul_eq_mul,sub_nonneg,
    ← Matrix.mulVec_mulVec,Matrix.dotProduct_transpose_mulVec,hb,
    G,V,HebbianConditionalGramPath.gram_quad,HebbianConditionalGramPath.velocity_quad,
    hxr,hyn,hul,hvl,flatten_dot]
  change 4*ℓ*((P*R*Q)*(P*R*Q)ᵀ).trace ≤ _
  dsimp only [energy] at en
  linarith only [en,hn,hbound]

theorem path_gram {τ ℓ T : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1/2) (hℓ : 0 ≤ ℓ)
    {A : Mat n n} (hA : A.IsSymm) (hfloor : (A-ℓ • 1).PosSemidef)
    {z : ℝ → State k n} (hm : ∀ t ∈ Icc 0 T, (symOf (z t).2).PosDef)
    {J : ℝ → EndState k n} (hJ₀ : J 0 = ContinuousLinearMap.id ℝ _)
    (hJ : ∀ t ∈ Icc 0 T, HasDerivWithinAt J ((coeff τ A (z t) (z t)).comp (J t)) (Icc 0 T) t) :
    ∃ G V B : ℝ → Sq k n, (G 0).det = 1 ∧ ∀ t ∈ Icc 0 T,
      (G t).PosDef ∧ ((weightMatrix (J t))ᵀ*weightMatrix (J t)-G t).PosSemidef ∧
      (∀ i j, HasDerivWithinAt (fun r => G r i j) (V t i j) (Icc 0 T) t) ∧
      (V t+(4:ℝ) • G t-(4*ℓ) • ((B t*weightMatrix (J t))ᵀ*(B t*weightMatrix (J t)))).PosSemidef ∧
      ((n:ℝ)-k)*(symOf (z t).2)⁻¹.trace ≤ ((B t)ᵀ*B t).trace := by
  classical
  let X := fun t => weightMatrix (J t)
  let Y := fun t => feedbackMatrix (J t)
  let L := fun t => (coeff τ A (z t) (z t)).comp (J t)
  let G := fun t => weightedGram τ (X t) (Y t)
  let V := fun t => gramVelocity τ (X t) (Y t) (weightMatrix (L t)) (feedbackMatrix (L t))
  have h0 : G 0 = 1 := by
    simp only [G,X,Y,weightedGram,hJ₀,coordinate_initial.1,coordinate_initial.2,
      Matrix.transpose_one,Matrix.transpose_zero,Matrix.mul_one,Matrix.mul_zero,smul_zero,sub_zero]
  have hd (t) (ht : t ∈ Icc 0 T) (i j) : HasDerivWithinAt (fun r => G r i j) (V t i j) (Icc 0 T) t :=
    HebbianConditionalGramPath.gram_entries_deriv τ (coordinate_derivs (hJ t ht)).1
      (coordinate_derivs (hJ t ht)).2 i j
  have hpt (t) (ht : t ∈ Icc 0 T) : ∃ B : Sq k n,
      (V t+(4:ℝ) • G t-(4*ℓ) • ((B*X t)ᵀ*(B*X t))).PosSemidef ∧
      ((n:ℝ)-k)*(symOf (z t).2)⁻¹.trace ≤ (Bᵀ*B).trace :=
    strong_shift hτ hhalf hℓ hA hfloor (z t) (hm t ht) (J t)
  let B (t : ℝ) := if ht : t ∈ Icc 0 T then (hpt t ht).choose else 0
  have hB (t) (ht : t ∈ Icc 0 T) :
      (V t+(4:ℝ) • G t-(4*ℓ) • ((B t*X t)ᵀ*(B t*X t))).PosSemidef ∧
      ((n:ℝ)-k)*(symOf (z t).2)⁻¹.trace ≤ ((B t)ᵀ*B t).trace := by
    simpa only [B,dif_pos ht] using (hpt t ht).choose_spec
  have hshift (t) (ht : t ∈ Icc 0 T) : (V t+(4:ℝ) • G t).PosSemidef := by
    have hp : ((B t*X t)ᵀ*(B t*X t)).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self (B t*X t)
    simpa only [sub_add_cancel] using (hB t ht).1.add (hp.smul (show 0 ≤ 4*ℓ by positivity))
  refine ⟨G,V,B,by rw [h0,Matrix.det_one],fun t ht => ?_⟩
  exact ⟨HebbianConditionalGramPath.posDef_of_shifted_nonneg (h0 ▸ Matrix.PosDef.one)
    (fun r _ => HebbianConditionalGramPath.gram_isHermitian τ (X r) (Y r)) hd hshift ht,
    HebbianConditionalGramDerivative.gram_dominated τ hτ.le (X t) (Y t),hd t ht,hB t ht⟩

end HebbianConditionalVariations
end

section
namespace HebbianGlobalBounds

open Matrix Set
open OMA.S_aist_hebbian_antihebbian_global_stability

private theorem monotone_of_deriv_on_Ici {a : ℝ} {f g : ℝ → ℝ}
    (h : ∀ t, a ≤ t → HasDerivWithinAt f (g t) (Ici a) t)
    (hg : ∀ t, a ≤ t → 0 ≤ g t) : MonotoneOn f (Ici a) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici a)
    (fun t ht => (h t ht).continuousWithinAt)
    (fun t ht => (h t (interior_subset ht)).mono interior_subset)
    (fun t ht => hg t (interior_subset ht))

private theorem mul_entry_deriv {a b c : ℕ}
    {U : ℝ → Matrix (Fin a) (Fin b) ℝ} {V : ℝ → Matrix (Fin b) (Fin c) ℝ}
    {U' : Matrix (Fin a) (Fin b) ℝ} {V' : Matrix (Fin b) (Fin c) ℝ}
    {s : Set ℝ} {t : ℝ}
    (hU : ∀ i j, HasDerivWithinAt (fun u => U u i j) (U' i j) s t)
    (hV : ∀ i j, HasDerivWithinAt (fun u => V u i j) (V' i j) s t)
    (i : Fin a) (j : Fin c) :
    HasDerivWithinAt (fun u => (U u * V u) i j) ((U' * V t + U t * V') i j) s t := by
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  apply HasDerivWithinAt.fun_sum
  intro l _
  exact (hU i l).mul (hV l j)

private theorem quad_deriv {k : ℕ} {D : ℝ → Matrix (Fin k) (Fin k) ℝ}
    {D' : Matrix (Fin k) (Fin k) ℝ} {s : Set ℝ} {t : ℝ}
    (h : ∀ i j, HasDerivWithinAt (fun u => D u i j) (D' i j) s t) (v : Fin k → ℝ) :
    HasDerivWithinAt (fun u => star v ⬝ᵥ (D u *ᵥ v)) (star v ⬝ᵥ (D' *ᵥ v)) s t := by
  unfold Matrix.mulVec dotProduct
  apply HasDerivWithinAt.fun_sum
  intro i _
  apply HasDerivWithinAt.const_mul
  apply HasDerivWithinAt.fun_sum
  intro j _
  exact (h i j).mul_const (v j)

private theorem trace_deriv {k : ℕ} {D : ℝ → Matrix (Fin k) (Fin k) ℝ}
    {D' : Matrix (Fin k) (Fin k) ℝ} {s : Set ℝ} {t : ℝ}
    (h : ∀ i j, HasDerivWithinAt (fun u => D u i j) (D' i j) s t) :
    HasDerivWithinAt (fun u => (D u).trace) D'.trace s t := by
  unfold Matrix.trace Matrix.diag
  apply HasDerivWithinAt.fun_sum
  intro i _
  exact h i i

private theorem dot_mulVec_adjoint {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (u : Fin m → ℝ) (v : Fin n → ℝ) :
    u ⬝ᵥ (M *ᵥ v) = (Mᵀ *ᵥ u) ⬝ᵥ v := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro i _
  ring

private theorem F_A_FT_quad_nonneg {k n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (F : Matrix (Fin k) (Fin n) ℝ) (v : Fin k → ℝ) :
    0 ≤ star v ⬝ᵥ ((F * A * Fᵀ) *ᵥ v) := by
  have h1 : star v ⬝ᵥ ((F * A * Fᵀ) *ᵥ v) = star (Fᵀ *ᵥ v) ⬝ᵥ (A *ᵥ (Fᵀ *ᵥ v)) := by
    simp only [star_trivial]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dot_mulVec_adjoint, ← Matrix.mulVec_mulVec]
  rw [h1]
  exact hA.posSemidef.dotProduct_mulVec_nonneg (Fᵀ *ᵥ v)

theorem M_exp_lower_bound {k n : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M) (v : Fin k → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t / τ) * (star v ⬝ᵥ (Matrix.of (M 0) *ᵥ v)) ≤
      star v ⬝ᵥ (Matrix.of (M t) *ᵥ v) := by
  let f (u : ℝ) := Real.exp (u / τ) * (star v ⬝ᵥ (Matrix.of (M u) *ᵥ v))
  have hmon : MonotoneOn f (Ici 0) := by
    apply monotone_of_deriv_on_Ici
      (g := fun u => τ⁻¹ * Real.exp (u / τ) *
        (star v ⬝ᵥ (((Matrix.of (M u))⁻¹ * Matrix.of (W u) * A *
          (Matrix.of (W u))ᵀ * (Matrix.of (M u))⁻¹) *ᵥ v)))
    · intro u hu
      obtain ⟨hM, _, dM⟩ := sol u hu
      have hy (a b) : HasDerivWithinAt (fun s => Matrix.of (M s) a b)
          (rhsM τ A (Matrix.of (W u)) (Matrix.of (M u)) a b) (Ici 0) u :=
        hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp dM a) b
      have hq := quad_deriv hy v
      have he : HasDerivWithinAt (fun s : ℝ => Real.exp (s / τ))
          (Real.exp (u / τ) * τ⁻¹) (Ici 0) u := by
        simpa [div_eq_mul_inv] using
          (((hasDerivWithinAt_id u (Ici 0)).mul_const τ⁻¹).exp)
      apply (he.mul hq).congr_deriv
      simp only [rhsM, Matrix.smul_mulVec, Matrix.sub_mulVec, dotProduct_smul, dotProduct_sub,
        smul_eq_mul]
      ring
    · intro u hu
      obtain ⟨hM, _, _⟩ := sol u hu
      have hMT : (Matrix.of (M u))ᵀ = Matrix.of (M u) :=
        (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian).eq
      have hMinvT : ((Matrix.of (M u))⁻¹)ᵀ = (Matrix.of (M u))⁻¹ := by
        rw [Matrix.transpose_nonsing_inv, hMT]
      have hF : (Matrix.of (M u))⁻¹ * Matrix.of (W u) * A *
          (Matrix.of (W u))ᵀ * (Matrix.of (M u))⁻¹ =
          ((Matrix.of (M u))⁻¹ * Matrix.of (W u)) * A *
          ((Matrix.of (M u))⁻¹ * Matrix.of (W u))ᵀ := by
        simp only [Matrix.transpose_mul, hMinvT, Matrix.mul_assoc]
      rw [hF]
      exact mul_nonneg (by positivity) (F_A_FT_quad_nonneg hA _ v)
  have hle := hmon (show (0 : ℝ) ∈ Ici 0 by simp) ht ht
  dsimp only [f] at hle
  simp only [zero_div, Real.exp_zero, one_mul] at hle
  have hpos : 0 < Real.exp (t / τ) := Real.exp_pos _
  have hinv : Real.exp (-t / τ) = (Real.exp (t / τ))⁻¹ := by
    rw [← Real.exp_neg, neg_div]
  rw [hinv, inv_mul_le_iff₀ hpos]
  exact hle

private theorem sq_quad_ge_of_quad_ge {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hMT : Mᵀ = M) {c : ℝ} (hc : 0 ≤ c)
    (hM : ∀ v : Fin k → ℝ, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v)) (v : Fin k → ℝ) :
    c ^ 2 * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((M * M) *ᵥ v) := by
  have h1 : v ⬝ᵥ ((M * M) *ᵥ v) = (M *ᵥ v) ⬝ᵥ (M *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec, dot_mulVec_adjoint, hMT]
  rw [h1]

  have hnn : 0 ≤ (M *ᵥ v - c • v) ⬝ᵥ (M *ᵥ v - c • v) :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hexp : (M *ᵥ v - c • v) ⬝ᵥ (M *ᵥ v - c • v) =
      (M *ᵥ v) ⬝ᵥ (M *ᵥ v) - 2 * c * (v ⬝ᵥ (M *ᵥ v)) + c ^ 2 * (v ⬝ᵥ v) := by
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm (M *ᵥ v) v]
    ring
  rw [hexp] at hnn
  have hv := hM v
  nlinarith

def defect {k n : ℕ} (τ : ℝ) (W : Matrix (Fin k) (Fin n) ℝ) (M : Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  W * Wᵀ - (2 * τ) • (M * M)

private theorem hebbian_symm_diff_id {k n : ℕ} (τ : ℝ) (hτ : τ ≠ 0)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = A)
    (W : Matrix (Fin k) (Fin n) ℝ) (M : Matrix (Fin k) (Fin k) ℝ) (hM : M.PosDef) :
    rhsW A W M * Wᵀ + W * (rhsW A W M)ᵀ -
      (2 * τ) • (rhsM τ A W M * M + M * rhsM τ A W M) =
      (-4 : ℝ) • (W * Wᵀ - M * M) := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hMT : Mᵀ = M := (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian).eq
  have hMinvT : (M⁻¹)ᵀ = M⁻¹ := by rw [Matrix.transpose_nonsing_inv, hMT]
  have hMinvM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hdet
  have hMMinv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
  have h1 : rhsW A W M * Wᵀ = (2 : ℝ) • (M⁻¹ * W * A * Wᵀ - W * Wᵀ) := by
    simp only [rhsW, Matrix.smul_mul, Matrix.sub_mul]
  have h2 : W * (rhsW A W M)ᵀ = (2 : ℝ) • (W * A * Wᵀ * M⁻¹ - W * Wᵀ) := by
    simp only [rhsW, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul,
      hA, hMinvT, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_assoc]
  have h3 : (2 * τ) • (rhsM τ A W M * M) = (2 : ℝ) • (M⁻¹ * W * A * Wᵀ - M * M) := by
    simp only [rhsM, Matrix.smul_mul, smul_smul, mul_assoc, mul_inv_cancel₀ hτ, mul_one,
      Matrix.sub_mul, hMinvM]
  have h4 : (2 * τ) • (M * rhsM τ A W M) = (2 : ℝ) • (W * A * Wᵀ * M⁻¹ - M * M) := by
    simp only [rhsM, Matrix.mul_smul, smul_smul, mul_assoc, mul_inv_cancel₀ hτ, mul_one,
      Matrix.mul_sub]
    have hL : M * (M⁻¹ * W * A * Wᵀ * M⁻¹) = W * A * Wᵀ * M⁻¹ := by
      simp only [← Matrix.mul_assoc, hMMinv, Matrix.one_mul]
    rw [hL]
  rw [smul_add, h1, h2, h3, h4]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem weighted_defect_deriv {k n : ℕ}
    {τ : ℝ} (hτ : 0 < τ) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M) {t : ℝ} (ht : 0 ≤ t) (i j : Fin k) :
    HasDerivWithinAt (fun u => Real.exp (4 * u) * defect τ (Matrix.of (W u)) (Matrix.of (M u)) i j)
      (4 * (1 - 2 * τ) * Real.exp (4 * t) * (Matrix.of (M t) * Matrix.of (M t)) i j)
      (Ici 0) t := by
  obtain ⟨hM, dW, dM⟩ := sol t ht
  let X (u : ℝ) := Matrix.of (W u)
  let Y (u : ℝ) := Matrix.of (M u)
  let P := rhsW A (X t) (Y t)
  let Q := rhsM τ A (X t) (Y t)
  have hx (a b) : HasDerivWithinAt (fun u => X u a b) (P a b) (Ici 0) t :=
    hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp dW a) b
  have hy (a b) : HasDerivWithinAt (fun u => Y u a b) (Q a b) (Ici 0) t :=
    hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp dM a) b
  have hg := mul_entry_deriv (U := X) (V := fun u => (X u)ᵀ) (V' := Pᵀ) hx (fun a b => hx b a) i j
  have hh := mul_entry_deriv (U := Y) (V := Y) hy hy i j
  have hd := hg.sub (hh.const_mul (2 * τ))
  have he : HasDerivWithinAt (fun u : ℝ => Real.exp (4 * u)) (Real.exp (4 * t) * 4) (Ici 0) t := by
    simpa using (((hasDerivWithinAt_id t (Ici 0)).const_mul (4 : ℝ)).exp)
  have hid := congrArg (fun B : Matrix (Fin k) (Fin k) ℝ => B i j)
    (hebbian_symm_diff_id τ hτ.ne' A (isHermitian_iff_isSymm.mp hA.isHermitian).eq (X t) (Y t) hM)
  change (P * (X t)ᵀ + X t * Pᵀ) i j - (2 * τ) * ((Q * Y t + Y t * Q) i j) =
    (-4) * ((X t * (X t)ᵀ) i j - (Y t * Y t) i j) at hid
  apply (he.mul hd).congr_deriv
  symm
  change _ = Real.exp (4 * t) * 4 * ((X t * (X t)ᵀ) i j - (2 * τ) * (Y t * Y t) i j) +
    Real.exp (4 * t) * ((P * (X t)ᵀ + X t * Pᵀ) i j - (2 * τ) * ((Q * Y t + Y t * Q) i j))
  rw [hid]
  change 4 * (1 - 2 * τ) * Real.exp (4 * t) * (Y t * Y t) i j = _
  ring

theorem cone_finite_time_lower_bound {k n : ℕ}
    {τ : ℝ} (hτ : 0 < τ) (hτ_lt : τ < 1 / 2)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M)
    {m₀ δ : ℝ} (hm₀ : 0 ≤ m₀)
    (hM0 : ∀ v : Fin k → ℝ, m₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Matrix.of (M 0) *ᵥ v))
    (hδ : ∀ v : Fin k → ℝ,
      δ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (defect τ (Matrix.of (W 0)) (Matrix.of (M 0)) *ᵥ v) +
        2 * τ * m₀ ^ 2 * (v ⬝ᵥ v))
    (v : Fin k → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-4 * t) * (δ - 2 * τ * m₀ ^ 2 * Real.exp (-(2 / τ - 4) * t)) * (v ⬝ᵥ v) ≤
      v ⬝ᵥ (defect τ (Matrix.of (W t)) (Matrix.of (M t)) *ᵥ v) := by
  let b : ℝ := 2 / τ - 4
  have hb : 0 < b := by
    dsimp only [b]
    rw [sub_pos, lt_div_iff₀ hτ]
    linarith
  have hcoef : 4 * (1 - 2 * τ) = 2 * τ * b := by
    dsimp only [b]
    field_simp [hτ.ne']
    ring

  let g (u : ℝ) := Real.exp (4 * u) * (v ⬝ᵥ (defect τ (Matrix.of (W u)) (Matrix.of (M u)) *ᵥ v)) +
    2 * τ * m₀ ^ 2 * Real.exp (-b * u) * (v ⬝ᵥ v)
  have hmon : MonotoneOn g (Ici 0) := by
    apply monotone_of_deriv_on_Ici
      (g := fun u => 4 * (1 - 2 * τ) * Real.exp (4 * u) *
        (v ⬝ᵥ ((Matrix.of (M u) * Matrix.of (M u)) *ᵥ v) -
          (Real.exp (-u / τ) * m₀) ^ 2 * (v ⬝ᵥ v)))
    · intro u hu
      have hq := quad_deriv (weighted_defect_deriv hτ hA sol hu) v
      have hq' : HasDerivWithinAt
          (fun s => Real.exp (4 * s) * (v ⬝ᵥ (defect τ (Matrix.of (W s)) (Matrix.of (M s)) *ᵥ v)))
          (4 * (1 - 2 * τ) * Real.exp (4 * u) * (v ⬝ᵥ ((Matrix.of (M u) * Matrix.of (M u)) *ᵥ v)))
          (Ici 0) u := by
        convert hq using 1
        · funext s
          simp only [star_trivial, Matrix.mulVec, dotProduct, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          ring
        · simp only [star_trivial, Matrix.mulVec, dotProduct, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          ring
      have he2 : HasDerivWithinAt
          (fun s => 2 * τ * m₀ ^ 2 * Real.exp (-b * s) * (v ⬝ᵥ v))
          (2 * τ * m₀ ^ 2 * (Real.exp (-b * u) * (-b)) * (v ⬝ᵥ v)) (Ici 0) u := by
        have h1 : HasDerivWithinAt (fun s : ℝ => Real.exp (-b * s))
            (Real.exp (-b * u) * (-b)) (Ici 0) u := by
          simpa using (((hasDerivWithinAt_id u (Ici 0)).const_mul (-b)).exp)
        exact (h1.const_mul (2 * τ * m₀ ^ 2)).mul_const (v ⬝ᵥ v)
      apply (hq'.add he2).congr_deriv
      have hexp : Real.exp (4 * u) * (Real.exp (-u / τ)) ^ 2 = Real.exp (-b * u) := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]
        congr 1
        dsimp only [b]
        field_simp [hτ.ne']
        ring
      rw [hcoef]
      symm
      calc 2 * τ * b * Real.exp (4 * u) *
            (v ⬝ᵥ ((Matrix.of (M u) * Matrix.of (M u)) *ᵥ v) -
              (Real.exp (-u / τ) * m₀) ^ 2 * (v ⬝ᵥ v))
          = 2 * τ * b * Real.exp (4 * u) * (v ⬝ᵥ ((Matrix.of (M u) * Matrix.of (M u)) *ᵥ v)) -
            2 * τ * b * m₀ ^ 2 * (Real.exp (4 * u) * (Real.exp (-u / τ)) ^ 2) * (v ⬝ᵥ v) := by ring
        _ = 2 * τ * b * Real.exp (4 * u) * (v ⬝ᵥ ((Matrix.of (M u) * Matrix.of (M u)) *ᵥ v)) -
            2 * τ * b * m₀ ^ 2 * Real.exp (-b * u) * (v ⬝ᵥ v) := by rw [hexp]
        _ = 2 * τ * b * Real.exp (4 * u) * (v ⬝ᵥ ((Matrix.of (M u) * Matrix.of (M u)) *ᵥ v)) +
            2 * τ * m₀ ^ 2 * (Real.exp (-b * u) * -b) * (v ⬝ᵥ v) := by ring
    · intro u hu
      have hMu := (sol u hu).1
      have hMT : (Matrix.of (M u))ᵀ = Matrix.of (M u) :=
        (Matrix.isHermitian_iff_isSymm.mp hMu.isHermitian).eq
      have hlow : ∀ w : Fin k → ℝ, (Real.exp (-u / τ) * m₀) * (w ⬝ᵥ w) ≤
          w ⬝ᵥ (Matrix.of (M u) *ᵥ w) := fun w => by
        have hm := M_exp_lower_bound hτ hA sol w hu
        simp only [star_trivial] at hm
        calc (Real.exp (-u / τ) * m₀) * (w ⬝ᵥ w)
            = Real.exp (-u / τ) * (m₀ * (w ⬝ᵥ w)) := by ring
          _ ≤ Real.exp (-u / τ) * (w ⬝ᵥ (Matrix.of (M 0) *ᵥ w)) :=
              mul_le_mul_of_nonneg_left (hM0 w) (Real.exp_pos _).le
          _ ≤ w ⬝ᵥ (Matrix.of (M u) *ᵥ w) := hm
      have hsq := sq_quad_ge_of_quad_ge hMT (mul_nonneg (Real.exp_pos _).le hm₀) hlow v
      have h12 : 0 ≤ 1 - 2 * τ := by linarith
      exact mul_nonneg (by positivity) (sub_nonneg.mpr hsq)
  have hle := hmon (show (0 : ℝ) ∈ Ici 0 by simp) ht ht
  dsimp only [g] at hle
  simp only [mul_zero, Real.exp_zero, one_mul, mul_one] at hle
  have hpos : 0 < Real.exp (4 * t) := Real.exp_pos _
  have hinv : Real.exp (-4 * t) = (Real.exp (4 * t))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  rw [hinv, mul_assoc, inv_mul_le_iff₀ hpos]
  linarith [hδ v]

theorem cone_finite_time_entry {k n : ℕ}
    {τ : ℝ} (hτ : 0 < τ) (hτ_lt : τ < 1 / 2)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M)
    {m₀ δ : ℝ} (hm₀ : 0 < m₀) (hδ_pos : 0 < δ)
    (hM0 : ∀ v : Fin k → ℝ, m₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Matrix.of (M 0) *ᵥ v))
    (hδ : ∀ v : Fin k → ℝ,
      δ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (defect τ (Matrix.of (W 0)) (Matrix.of (M 0)) *ᵥ v) +
        2 * τ * m₀ ^ 2 * (v ⬝ᵥ v))
    {t : ℝ} (ht : 0 ≤ t)
    (htT : Real.log (2 * τ * m₀ ^ 2 / δ) / (2 / τ - 4) ≤ t) :
    (defect τ (Matrix.of (W t)) (Matrix.of (M t))).PosSemidef := by
  have hb : 0 < 2 / τ - 4 := by rw [sub_pos, lt_div_iff₀ hτ]; linarith
  have hratio_pos : 0 < 2 * τ * m₀ ^ 2 / δ := by positivity
  have hbt : Real.log (2 * τ * m₀ ^ 2 / δ) ≤ (2 / τ - 4) * t := by
    have h1 := (div_le_iff₀ hb).mp htT
    linarith
  have hexp : 2 * τ * m₀ ^ 2 * Real.exp (-(2 / τ - 4) * t) ≤ δ := by
    have h1 : 2 * τ * m₀ ^ 2 / δ ≤ Real.exp ((2 / τ - 4) * t) := by
      calc 2 * τ * m₀ ^ 2 / δ = Real.exp (Real.log (2 * τ * m₀ ^ 2 / δ)) :=
            (Real.exp_log hratio_pos).symm
        _ ≤ Real.exp ((2 / τ - 4) * t) := Real.exp_le_exp.mpr hbt
    have h2 : 2 * τ * m₀ ^ 2 ≤ δ * Real.exp ((2 / τ - 4) * t) := by
      have h' := (div_le_iff₀ hδ_pos).mp h1
      linarith
    have hinv : Real.exp (-(2 / τ - 4) * t) = (Real.exp ((2 / τ - 4) * t))⁻¹ := by
      rw [← Real.exp_neg]; ring_nf
    rw [hinv, mul_inv_le_iff₀ (Real.exp_pos _)]
    linarith
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · apply isHermitian_iff_isSymm.mpr
    change _ᵀ = _
    simp only [defect, transpose_sub, transpose_smul, transpose_mul, transpose_transpose,
      (isHermitian_iff_isSymm.mp (sol t ht).1.isHermitian).eq]
  · intro v
    simp only [star_trivial]
    have hlow := cone_finite_time_lower_bound hτ hτ_lt hA sol hm₀.le hM0 hδ v ht
    have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hnn : 0 ≤ Real.exp (-4 * t) * (δ - 2 * τ * m₀ ^ 2 * Real.exp (-(2 / τ - 4) * t)) *
        (v ⬝ᵥ v) :=
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hexp)) hvv
    exact hnn.trans hlow

theorem M_cone_lower_floor {k n : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {A : Matrix (Fin n) (Fin n) ℝ}
    {lam_min : ℝ} (hlam_nn : 0 ≤ lam_min)
    (hlam : ∀ x : Fin n → ℝ, lam_min * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x))
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M)
    {T : ℝ} (hT : 0 ≤ T)
    (hcone : ∀ u, T ≤ u → (defect τ (Matrix.of (W u)) (Matrix.of (M u))).PosSemidef)
    (v : Fin k → ℝ) {t : ℝ} (ht : T ≤ t) :
    Real.exp (-(t - T) / τ) * (v ⬝ᵥ (Matrix.of (M T) *ᵥ v)) +
      2 * τ * lam_min * (1 - Real.exp (-(t - T) / τ)) * (v ⬝ᵥ v) ≤
      v ⬝ᵥ (Matrix.of (M t) *ᵥ v) := by
  let f (u : ℝ) := Real.exp ((u - T) / τ) *
    (v ⬝ᵥ (Matrix.of (M u) *ᵥ v) - 2 * τ * lam_min * (v ⬝ᵥ v))
  have hmon : MonotoneOn f (Ici T) := by
    apply monotone_of_deriv_on_Ici
      (g := fun u => τ⁻¹ * Real.exp ((u - T) / τ) *
        (v ⬝ᵥ (((Matrix.of (M u))⁻¹ * Matrix.of (W u) * A *
          (Matrix.of (W u))ᵀ * (Matrix.of (M u))⁻¹) *ᵥ v) - 2 * τ * lam_min * (v ⬝ᵥ v)))
    · intro u hu
      have hu0 : 0 ≤ u := hT.trans hu
      obtain ⟨_, _, dM⟩ := sol u hu0
      have hy (a b) : HasDerivWithinAt (fun s => Matrix.of (M s) a b)
          (rhsM τ A (Matrix.of (W u)) (Matrix.of (M u)) a b) (Ici T) u :=
        (hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp dM a) b).mono (Ici_subset_Ici.mpr hT)
      have hq := (quad_deriv hy v).sub_const (2 * τ * lam_min * (v ⬝ᵥ v))
      have he : HasDerivWithinAt (fun s : ℝ => Real.exp ((s - T) / τ))
          (Real.exp ((u - T) / τ) * τ⁻¹) (Ici T) u := by
        simpa [div_eq_mul_inv] using
          ((((hasDerivWithinAt_id u (Ici T)).sub_const T).mul_const τ⁻¹).exp)
      apply (he.mul hq).congr_deriv
      simp only [star_trivial, rhsM, Matrix.smul_mulVec, Matrix.sub_mulVec, dotProduct_smul,
        dotProduct_sub, smul_eq_mul]
      ring
    · intro u hu
      have hu0 : 0 ≤ u := hT.trans hu
      obtain ⟨hM, _, _⟩ := sol u hu0
      have hdet : IsUnit (Matrix.of (M u)).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit
      have hMT : (Matrix.of (M u))ᵀ = Matrix.of (M u) :=
        (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian).eq
      have hMinvT : ((Matrix.of (M u))⁻¹)ᵀ = (Matrix.of (M u))⁻¹ := by
        rw [Matrix.transpose_nonsing_inv, hMT]
      have hMinvM : (Matrix.of (M u))⁻¹ * Matrix.of (M u) = 1 :=
        Matrix.nonsing_inv_mul _ hdet
      let y := (Matrix.of (M u))⁻¹ *ᵥ v
      let x := (Matrix.of (W u))ᵀ *ᵥ y
      have hquad : v ⬝ᵥ (((Matrix.of (M u))⁻¹ * Matrix.of (W u) * A *
          (Matrix.of (W u))ᵀ * (Matrix.of (M u))⁻¹) *ᵥ v) = x ⬝ᵥ (A *ᵥ x) := by
        dsimp only [x, y]
        rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
          dot_mulVec_adjoint, hMinvT, ← Matrix.mulVec_mulVec, dot_mulVec_adjoint,
          ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hxx : x ⬝ᵥ x = y ⬝ᵥ ((Matrix.of (W u) * (Matrix.of (W u))ᵀ) *ᵥ y) := by
        dsimp only [x]
        rw [← Matrix.mulVec_mulVec, dot_mulVec_adjoint, Matrix.transpose_transpose, dotProduct_comm]
      have hcone_y := (hcone u hu).dotProduct_mulVec_nonneg y
      simp only [star_trivial, defect, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, sub_nonneg] at hcone_y
      have hM2y : y ⬝ᵥ ((Matrix.of (M u) * Matrix.of (M u)) *ᵥ y) = v ⬝ᵥ v := by
        dsimp only [y]
        rw [← Matrix.mulVec_mulVec, dot_mulVec_adjoint, hMT, Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
      rw [hM2y] at hcone_y
      have hstep : 2 * τ * lam_min * (v ⬝ᵥ v) ≤ x ⬝ᵥ (A *ᵥ x) := by
        calc 2 * τ * lam_min * (v ⬝ᵥ v)
            = lam_min * (2 * τ * (v ⬝ᵥ v)) := by ring
          _ ≤ lam_min * (x ⬝ᵥ x) := by
              rw [hxx]
              exact mul_le_mul_of_nonneg_left hcone_y hlam_nn
          _ ≤ x ⬝ᵥ (A *ᵥ x) := hlam x
      rw [hquad]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr hstep)
  have hle := hmon (show T ∈ Ici T by simp) ht ht
  dsimp only [f] at hle
  simp only [sub_self, zero_div, Real.exp_zero, one_mul] at hle
  have hpos : 0 < Real.exp ((t - T) / τ) := Real.exp_pos _
  have hinv : Real.exp (-(t - T) / τ) = (Real.exp ((t - T) / τ))⁻¹ := by
    rw [← Real.exp_neg, neg_div]
  have h1 : Real.exp (-(t - T) / τ) * (v ⬝ᵥ (Matrix.of (M T) *ᵥ v) - 2 * τ * lam_min * (v ⬝ᵥ v)) ≤
      v ⬝ᵥ (Matrix.of (M t) *ᵥ v) - 2 * τ * lam_min * (v ⬝ᵥ v) := by
    rw [hinv, inv_mul_le_iff₀ hpos]
    exact hle
  linarith

noncomputable def barrier {k n : ℕ} (τ L : ℝ) (W : Matrix (Fin k) (Fin n) ℝ)
    (M : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  (W * Wᵀ).trace - 2 * τ * (M * M).trace + (2 * τ / (3 * L)) * (M * M * M).trace

theorem barrier_hasDerivWithinAt {k n : ℕ} {τ L : ℝ} (hτ : 0 < τ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun u => barrier τ L (Matrix.of (W u)) (Matrix.of (M u)))
      ((-4 : ℝ) * ((Matrix.of (W t) * (Matrix.of (W t))ᵀ).trace -
          (Matrix.of (M t) * Matrix.of (M t)).trace) +
        (2 / L) * ((Matrix.of (W t) * A * (Matrix.of (W t))ᵀ).trace -
          (Matrix.of (M t) * Matrix.of (M t) * Matrix.of (M t)).trace))
      (Ici 0) t := by
  obtain ⟨hM, dW, dM⟩ := sol t ht
  let X (u : ℝ) := Matrix.of (W u)
  let Y (u : ℝ) := Matrix.of (M u)
  let P := rhsW A (X t) (Y t)
  let Q := rhsM τ A (X t) (Y t)
  have hx (a b) : HasDerivWithinAt (fun u => X u a b) (P a b) (Ici 0) t :=
    hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp dW a) b
  have hy (a b) : HasDerivWithinAt (fun u => Y u a b) (Q a b) (Ici 0) t :=
    hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp dM a) b
  have h1 := trace_deriv (mul_entry_deriv (U := X) (V := fun u => (X u)ᵀ) (V' := Pᵀ)
    hx (fun a b => hx b a))
  have h2 := trace_deriv (mul_entry_deriv (U := Y) (V := Y) hy hy)
  have hY2 (a b) := mul_entry_deriv (U := Y) (V := Y) hy hy a b
  have h3 := trace_deriv (mul_entry_deriv (U := fun u => Y u * Y u) (V := Y) hY2 hy)
  have hB := (h1.sub (h2.const_mul (2 * τ))).add (h3.const_mul (2 * τ / (3 * L)))
  apply hB.congr_deriv
  have hsym := congrArg Matrix.trace
    (hebbian_symm_diff_id τ hτ.ne' A (isHermitian_iff_isSymm.mp hA.isHermitian).eq (X t) (Y t) hM)
  simp only [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul] at hsym

  have hcyc1 : (Q * Y t * Y t).trace = (Y t * Y t * Q).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm Q (Y t * Y t)]
  have hcyc2 : (Y t * Q * Y t).trace = (Y t * Y t * Q).trace := by
    calc (Y t * Q * Y t).trace
        = (Y t * (Y t * Q)).trace := Matrix.trace_mul_comm (Y t * Q) (Y t)
      _ = (Y t * Y t * Q).trace := by rw [Matrix.mul_assoc]
  have h3tr : (((Q * Y t + Y t * Q) * Y t + Y t * Y t * Q)).trace = 3 * (Y t * Y t * Q).trace := by
    rw [Matrix.add_mul, Matrix.trace_add, Matrix.trace_add, hcyc1, hcyc2]
    ring
  have hdet : IsUnit (Y t).det := (Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit
  have hMinvM : (Y t)⁻¹ * Y t = 1 := Matrix.nonsing_inv_mul _ hdet
  have hMMinv : Y t * (Y t)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have hYYQ : (Y t * Y t * Q).trace =
      τ⁻¹ * ((X t * A * (X t)ᵀ).trace - (Y t * Y t * Y t).trace) := by
    dsimp only [Q, rhsM]
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sub, Matrix.trace_sub]
    congr 1
    have h1' : Y t * Y t * ((Y t)⁻¹ * X t * A * (X t)ᵀ * (Y t)⁻¹) =
        Y t * (X t * A * (X t)ᵀ) * (Y t)⁻¹ := by
      calc Y t * Y t * ((Y t)⁻¹ * X t * A * (X t)ᵀ * (Y t)⁻¹)
          = Y t * (Y t * (Y t)⁻¹) * (X t * A * (X t)ᵀ) * (Y t)⁻¹ := by simp only [Matrix.mul_assoc]
        _ = Y t * (X t * A * (X t)ᵀ) * (Y t)⁻¹ := by rw [hMMinv, Matrix.mul_one]
    rw [h1', Matrix.trace_mul_cycle]
    simp only [← Matrix.mul_assoc, hMinvM, Matrix.one_mul]
  rw [h3tr, hYYQ]
  have htau_cancel : 2 * τ / (3 * L) * (3 * (τ⁻¹ * ((X t * A * (X t)ᵀ).trace -
      (Y t * Y t * Y t).trace))) =
      (2 / L) * ((X t * A * (X t)ᵀ).trace - (Y t * Y t * Y t).trace) := by
    by_cases hL : L = 0
    · simp [hL]
    · field_simp [hτ.ne', hL]
  rw [htau_cancel, Matrix.trace_add, Matrix.trace_add]
  dsimp only [X, Y, P, Q] at hsym ⊢
  linarith

theorem barrier_deriv_le {k n : ℕ} {L : ℝ} (hL : 0 < L)
    {A : Matrix (Fin n) (Fin n) ℝ}
    (hA_le : ∀ x : Fin n → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ L * (x ⬝ᵥ x))
    (W : Matrix (Fin k) (Fin n) ℝ) (M : Matrix (Fin k) (Fin k) ℝ) :
    (-4 : ℝ) * ((W * Wᵀ).trace - (M * M).trace) +
      (2 / L) * ((W * A * Wᵀ).trace - (M * M * M).trace) ≤
      -2 * (W * Wᵀ).trace + 4 * (M * M).trace - (2 / L) * (M * M * M).trace := by
  have htr_le : (W * A * Wᵀ).trace ≤ L * (W * Wᵀ).trace := by
    have h1 : (W * A * Wᵀ).trace = ∑ i : Fin k, (W i) ⬝ᵥ (A *ᵥ W i) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
        dotProduct, Matrix.mulVec]
      apply Finset.sum_congr rfl; intro i _
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro l _
      ring
    have h2 : (W * Wᵀ).trace = ∑ i : Fin k, (W i) ⬝ᵥ (W i) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, dotProduct]
    rw [h1, h2, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hA_le (W i)
  have h2L : 0 ≤ 2 / L := by positivity
  have hmul : (2 / L) * (W * A * Wᵀ).trace ≤ (2 / L) * (L * (W * Wᵀ).trace) :=
    mul_le_mul_of_nonneg_left htr_le h2L
  have hsimp : (2 / L) * (L * (W * Wᵀ).trace) = 2 * (W * Wᵀ).trace := by
    field_simp [hL.ne']
  linarith

end HebbianGlobalBounds
end

section
namespace CodexHebbianUniformBounds

open Matrix Set OMA.S_aist_hebbian_antihebbian_global_stability HebbianGlobalBounds

private theorem trace_power {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (h : M.IsHermitian) (s : ℕ) : (M^s).trace = ∑ i, (h.eigenvalues i)^s := by
  conv_lhs => rw [h.spectral_theorem, ← map_pow, Matrix.diagonal_pow, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal]
  simp

private theorem cubic_cap {k : ℕ} (p q : ℝ) (hp : 0 ≤ p) (hq : 0 < q)
    {M : Matrix (Fin k) (Fin k) ℝ} (h : M.PosDef) :
    p*(M*M).trace - q*(M*M*M).trace ≤ (k : ℝ)*(p*(p/q)^2) := by
  have tr2 := trace_power h.isHermitian 2
  have tr3 := trace_power h.isHermitian 3
  simp only [pow_succ, pow_zero, one_mul] at tr2 tr3
  rw [tr2, tr3, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have point (i : Fin k) : let x := h.isHermitian.eigenvalues i
                           p*(x*x) - q*(x*x*x) ≤ p*(p/q)^2 := by
    intro x
    have hx : 0 ≤ x := h.posSemidef.eigenvalues_nonneg i
    have hpq : 0 ≤ p/q := div_nonneg hp hq.le
    by_cases hsmall : x ≤ p/q
    · have h2 := mul_le_mul hsmall hsmall hx hpq
      nlinarith [mul_le_mul_of_nonneg_left h2 hp, mul_nonneg hq.le (pow_nonneg hx 3)]
    · have hlarge : p ≤ q*x := by
        have := (div_lt_iff₀ hq).mp (lt_of_not_ge hsmall)
        linarith
      nlinarith [mul_nonneg (sub_nonneg.mpr hlarge) (sq_nonneg x),
        mul_nonneg hp (sq_nonneg (p/q))]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => point i)

private theorem gram_trace_nonneg {k n : ℕ} (W : Matrix (Fin k) (Fin n) ℝ) :
    0 ≤ (W*Wᵀ).trace := by
  unfold Matrix.trace
  apply Finset.sum_nonneg
  intro i _
  change 0 ≤ ∑ j, W i j * W i j
  exact Finset.sum_nonneg fun j _ => mul_self_nonneg _

private theorem exists_quadratic_upper {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ x : Fin n → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ L * (x ⬝ᵥ x) := by
  let H := ∑ i, ∑ j, |A i j|
  have hH : 0 ≤ H := by dsimp [H]; positivity
  refine ⟨H+1, by linarith, ?_⟩
  intro x
  let Q := x ⬝ᵥ x
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hi (i : Fin n) : x i * x i ≤ Q :=
    Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
  have hij (i j : Fin n) : |x i| * |x j| ≤ Q := by
    nlinarith [sq_abs (x i), sq_abs (x j), hi i, hi j, sq_nonneg (|x i| - |x j|)]
  have hentry (i j : Fin n) : x i * (A i j * x j) ≤ |A i j| * Q := by
    calc x i * (A i j * x j) ≤ |x i * (A i j * x j)| := le_abs_self _
      _ = |A i j| * (|x i| * |x j|) := by simp only [abs_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hij i j) (abs_nonneg _)
  calc x ⬝ᵥ (A *ᵥ x) = ∑ i, ∑ j, x i * (A i j * x j) := by
         simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
       _ ≤ ∑ i, ∑ j, |A i j| * Q := Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hentry i j))
       _ = H * Q := by simp only [H, Finset.sum_mul]
       _ ≤ _ := by change H*Q ≤ (H+1)*Q; linarith

private theorem exp_comparison {f g : ℝ → ℝ} {C : ℝ}
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt f (g t) (Ici 0) t)
    (hle : ∀ t, 0 ≤ t → g t + f t ≤ C) :
    ∀ t, 0 ≤ t → f t ≤ C + max (f 0 - C) 0 := by
  have hm : AntitoneOn (fun x => Real.exp x * (f x-C)) (Ici 0) := by
    have hh (t : ℝ) (ht : 0 ≤ t) :=
      (Real.hasDerivAt_exp t).hasDerivWithinAt.mul ((hd t ht).sub_const C)
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun t ht => (hh t ht).continuousWithinAt)
      (fun t ht => (hh t (interior_subset ht)).mono interior_subset)
    intro t ht
    have H := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos t).le
      (sub_nonpos.mpr (hle t (interior_subset ht)))
    linarith
  intro t ht
  have H := hm (show (0:ℝ) ∈ Ici 0 by simp) ht ht
  simp only [Real.exp_zero, one_mul] at H
  by_cases hpos : 0 ≤ f t-C
  · have hh := mul_le_mul_of_nonneg_right ((Real.one_le_exp_iff).mpr ht) hpos
    linarith [le_max_left (f 0-C) 0]
  · linarith [le_max_right (f 0-C) 0]

theorem uniform_trace_bounds {k n : ℕ} {τ : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1/2)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t →
      (Matrix.of (W t) * (Matrix.of (W t))ᵀ).trace ≤ C ∧
      (Matrix.of (M t) * Matrix.of (M t)).trace ≤ C := by
  obtain ⟨L,hL,hLA⟩ := exists_quadratic_upper A
  let X (t : ℝ) := Matrix.of (W t)
  let Y (t : ℝ) := Matrix.of (M t)
  let B (t : ℝ) := barrier τ L (X t) (Y t)
  let g (t : ℝ) := -4*((X t * (X t)ᵀ).trace - (Y t * Y t).trace) +
    (2/L)*((X t*A*(X t)ᵀ).trace - (Y t*Y t*Y t).trace)
  let p := 4-2*τ
  let q := 2/L - 2*τ/(3*L)
  let D := (k:ℝ) * (p*(p/q)^2)
  have hq : 0 < q := by
    dsimp [q]; field_simp [hL.ne']; nlinarith
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt B (g t) (Ici 0) t :=
    barrier_hasDerivWithinAt hτ hA sol ht
  have hle (t : ℝ) (ht : 0 ≤ t) : g t + B t ≤ D := by
    have h1 := barrier_deriv_le hL hLA (X t) (Y t)
    have h2 := cubic_cap p q (by dsimp [p]; linarith) hq (sol t ht).1
    change p * (Y t * Y t).trace - q*(Y t * Y t * Y t).trace ≤ D at h2
    dsimp only [B, barrier, g, p, q] at *
    nlinarith [gram_trace_nonneg (X t)]
  let P := 1+2*τ
  let Q := 2*τ/(3*L)
  let K := (k:ℝ)*(P*(P/Q)^2)
  let C := D + max (B 0-D) 0 + K
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro t ht
  have hM := (sol t ht).1
  have hY : (Y t)ᵀ = Y t := (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian).eq
  have hy := gram_trace_nonneg (Y t)
  rw [hY] at hy
  have hx := gram_trace_nonneg (X t)
  have hbound := exp_comparison hd hle t ht
  have hpol := cubic_cap P Q (by dsimp [P]; positivity) (by dsimp [Q]; positivity) hM
  change P*(Y t*Y t).trace - Q*(Y t*Y t*Y t).trace ≤ K at hpol
  have hsum : (X t * (X t)ᵀ).trace + (Y t * Y t).trace ≤ C := by
    dsimp only [C, B, barrier, P, Q] at hbound hpol ⊢
    nlinarith
  exact ⟨(le_trans (by linarith : (X t*(X t)ᵀ).trace ≤ C) (le_max_left C 0)),
    (le_trans (by linarith : (Y t*Y t).trace ≤ C) (le_max_left C 0))⟩

end CodexHebbianUniformBounds
end

section
namespace HebbianEigenvolumePersistence

open Matrix Set OMA.S_aist_hebbian_antihebbian_global_stability
open HebbianGlobalBounds HebbianEigenvolume
open scoped MatrixOrder

variable {k n : ℕ}

private theorem trace_cap {X : Matrix (Fin k) (Fin k) ℝ} (hX : X.PosSemidef)
    {c : ℝ} (hc : X.trace ≤ c) : (c • 1 - X).PosSemidef := by
  let h := hX.isHermitian
  let D : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal (RCLike.ofReal ∘ h.eigenvalues)
  let U := Unitary.conjStarAlgAut ℝ _ h.eigenvectorUnitary
  have heq : X = U D := h.spectral_theorem
  have hdiag : (c • (1 : Matrix (Fin k) (Fin k) ℝ) - D).PosSemidef := by
    have hd : c • (1 : Matrix (Fin k) (Fin k) ℝ) = Matrix.diagonal (fun _ => c) := by
      ext i j
      by_cases hij : i = j <;> simp [hij, Matrix.diagonal]
    rw [hd, show D = Matrix.diagonal (RCLike.ofReal ∘ h.eigenvalues) from rfl, Matrix.diagonal_sub,
      Matrix.posSemidef_diagonal_iff]
    intro i
    have hi : h.eigenvalues i ≤ ∑ j, h.eigenvalues j :=
      Finset.single_le_sum (fun j _ => hX.eigenvalues_nonneg j) (Finset.mem_univ i)
    have ht := h.trace_eq_sum_eigenvalues
    simpa using sub_nonneg.mpr (hi.trans (by simpa using ht ▸ hc))
  have he : U (c • 1 - D) = c • 1 - X := by
    rw [map_sub, map_smul, map_one, ← heq]
  rw [← he]
  exact hdiag.mul_mul_conjTranspose_same _

private theorem floor_from_inverse {X : Matrix (Fin k) (Fin k) ℝ} (hX : X.PosDef)
    {b : ℝ} (hb : 0 < b) (htr : X⁻¹.trace ≤ b⁻¹) (v : Fin k → ℝ) :
    b * (v ⬝ᵥ v) ≤ v ⬝ᵥ (X *ᵥ v) := by
  have hd := (Matrix.isUnit_iff_isUnit_det X).mp hX.isUnit
  have hcap := trace_cap hX.inv.posSemidef htr
  have hcomm : Commute X (b⁻¹ • 1 - X⁻¹) := by
    show X * _ = _ * X
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_one, Matrix.nonsing_inv_mul X hd, Matrix.mul_nonsing_inv X hd]
  have hp := (Commute.mul_nonneg hX.posSemidef.nonneg hcap.nonneg hcomm).posSemidef
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_nonsing_inv X hd] at hp
  have hq := hp.dotProduct_mulVec_nonneg v
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul] at hq
  have hh := mul_le_mul_of_nonneg_left (sub_nonneg.mp hq) hb.le
  simpa only [← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul] using hh

theorem exists_positive_floor {X : Matrix (Fin k) (Fin k) ℝ} (hX : X.PosDef) :
    ∃ b : ℝ, 0 < b ∧ ∀ v, b*(v ⬝ᵥ v) ≤ v ⬝ᵥ (X *ᵥ v) := by
  have ht := hX.inv.posSemidef.trace_nonneg
  have hb : 0 < (X⁻¹.trace+1)⁻¹ := inv_pos.mpr (by linarith)
  refine ⟨_, hb, floor_from_inverse hX hb ?_⟩
  rw [inv_inv]
  linarith

variable {τ μ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}

theorem shifted_solution (sol : IsSolution τ A W M) {t : ℝ} (ht : 0 ≤ t) :
    IsSolution τ A (fun u => W (t+u)) (fun u => M (t+u)) := by
  intro u hu
  obtain ⟨hp,hW,hM⟩ := sol (t+u) (add_nonneg ht hu)
  have maps : MapsTo (fun s : ℝ => t+s) (Ici 0) (Ici 0) :=
    fun _ h => add_nonneg ht h
  have hd : HasDerivWithinAt (fun s : ℝ => t+s) 1 (Ici 0) u :=
    (hasDerivWithinAt_id u (Ici 0)).const_add t
  refine ⟨hp, ?_, ?_⟩
  · simpa only [Function.comp_def, one_smul] using hW.scomp u hd maps
  · simpa only [Function.comp_def, one_smul] using hM.scomp u hd maps

theorem defect_initial_lower (sol : IsSolution τ A W M) (hτ : 0 < τ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v : Fin k → ℝ, -K * (v ⬝ᵥ v) ≤
      v ⬝ᵥ (defect τ (Matrix.of (W 0)) (Matrix.of (M 0)) *ᵥ v) := by
  let X := Matrix.of (W 0)
  let Y := Matrix.of (M 0)
  have hY : Yᴴ = Y := (sol 0 le_rfl).1.isHermitian.eq
  have hs := Matrix.posSemidef_conjTranspose_mul_self Y
  rw [hY] at hs
  have hg := Matrix.posSemidef_self_mul_conjTranspose X
  have hcap := trace_cap hs (le_refl _)
  refine ⟨2*τ*(Y*Y).trace, mul_nonneg (by positivity) hs.trace_nonneg, ?_⟩
  intro v
  have hc := hcap.dotProduct_mulVec_nonneg v
  have hn := hg.dotProduct_mulVec_nonneg v
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul] at hc hn
  change -(2*τ*(Y*Y).trace) * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((X*Xᵀ - (2*τ) • (Y*Y)) *ᵥ v)
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  change 0 ≤ v ⬝ᵥ ((X*Xᵀ) *ᵥ v) at hn
  nlinarith [mul_nonneg hτ.le hc]

open MeasureTheory

end HebbianEigenvolumePersistence
end

section
namespace HebbianCone
open Matrix OMA.S_aist_hebbian_antihebbian_global_stability

theorem hebbian_diff_identity {k n : ℕ} (τ : ℝ) (hτ : τ ≠ 0)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = A)
    (W : Matrix (Fin k) (Fin n) ℝ)
    (M : Matrix (Fin k) (Fin k) ℝ) (hM : M.PosDef) :
    rhsW A W M * Wᵀ + W * (rhsW A W M)ᵀ -
      (2 * τ) • (rhsM τ A W M * M + M * rhsM τ A W M) =
      (-4 : ℝ) • (W * Wᵀ - M * M) := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hMT : Mᵀ = M := (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian).eq
  have hMinvT : (M⁻¹)ᵀ = M⁻¹ := by rw [Matrix.transpose_nonsing_inv, hMT]
  have hMinvM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hdet
  have hMMinv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
  have h1 : (rhsW A W M) * Wᵀ = (2 : ℝ) • (M⁻¹ * W * A * Wᵀ - W * Wᵀ) := by
    simp only [rhsW, Matrix.smul_mul, Matrix.sub_mul]
  have h2 : W * (rhsW A W M)ᵀ = (2 : ℝ) • (W * A * Wᵀ * M⁻¹ - W * Wᵀ) := by
    simp only [rhsW, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul,
      hA, hMinvT, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_assoc]
  have h3 : (2 * τ) • (rhsM τ A W M * M) = (2 : ℝ) • (M⁻¹ * W * A * Wᵀ - M * M) := by
    simp only [rhsM, Matrix.smul_mul, smul_smul, mul_assoc, mul_inv_cancel₀ hτ, mul_one,
      Matrix.sub_mul, hMinvM]
  have h4 : (2 * τ) • (M * rhsM τ A W M) = (2 : ℝ) • (W * A * Wᵀ * M⁻¹ - M * M) := by
    simp only [rhsM, Matrix.mul_smul, smul_smul, mul_assoc, mul_inv_cancel₀ hτ, mul_one,
      Matrix.mul_sub]
    have hL : M * (M⁻¹ * W * A * Wᵀ * M⁻¹) = W * A * Wᵀ * M⁻¹ := by
      simp only [← Matrix.mul_assoc, hMMinv, Matrix.one_mul]
    rw [hL]
  rw [smul_add, h1, h2, h3, h4]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

variable {k n : ℕ}

def defect (τ : ℝ) (W : Matrix (Fin k) (Fin n) ℝ) (M : Matrix (Fin k) (Fin k) ℝ) :=
  W * Wᵀ - (2 * τ) • (M * M)

private theorem mul_entry_deriv {a b c : ℕ}
    {U : ℝ → Matrix (Fin a) (Fin b) ℝ} {V : ℝ → Matrix (Fin b) (Fin c) ℝ}
    {U' : Matrix (Fin a) (Fin b) ℝ} {V' : Matrix (Fin b) (Fin c) ℝ}
    {s : Set ℝ} {t : ℝ}
    (hU : ∀ i j, HasDerivWithinAt (fun u => U u i j) (U' i j) s t)
    (hV : ∀ i j, HasDerivWithinAt (fun u => V u i j) (V' i j) s t)
    (i : Fin a) (j : Fin c) :
    HasDerivWithinAt (fun u => (U u * V u) i j) ((U' * V t + U t * V') i j) s t := by
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  apply HasDerivWithinAt.fun_sum
  intro l _
  exact (hU i l).mul (hV l j)

theorem weighted_defect_deriv
    {τ : ℝ} (hτ : 0 < τ) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M) {t : ℝ} (ht : 0 ≤ t) (i j : Fin k) :
    HasDerivWithinAt (fun u => Real.exp (4*u) * defect τ (Matrix.of (W u)) (Matrix.of (M u)) i j)
      (4*(1-2*τ)*Real.exp (4*t)*(Matrix.of (M t) * Matrix.of (M t)) i j) (Set.Ici 0) t := by
  obtain ⟨hM, dW, dM⟩ := sol t ht
  let X (u : ℝ) := Matrix.of (W u)
  let Y (u : ℝ) := Matrix.of (M u)
  let P := rhsW A (X t) (Y t)
  let Q := rhsM τ A (X t) (Y t)
  have hx (a b) : HasDerivWithinAt (fun u => X u a b) (P a b) (Set.Ici 0) t :=
    hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp dW a) b
  have hy (a b) : HasDerivWithinAt (fun u => Y u a b) (Q a b) (Set.Ici 0) t :=
    hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp dM a) b
  have hg := mul_entry_deriv (U := X) (V := fun u => (X u)ᵀ) (V' := Pᵀ) hx
    (fun a b => hx b a) i j
  have hh := mul_entry_deriv (U := Y) (V := Y) hy hy i j
  have hd := hg.sub (hh.const_mul (2*τ))
  have he : HasDerivWithinAt (fun u : ℝ => Real.exp (4*u)) (Real.exp (4*t)*4) (Set.Ici 0) t := by
    simpa using (((hasDerivWithinAt_id t (Set.Ici 0)).const_mul (4:ℝ)).exp)
  have hid := congrArg (fun B : Matrix (Fin k) (Fin k) ℝ => B i j)
    (hebbian_diff_identity τ hτ.ne' A (isHermitian_iff_isSymm.mp hA.isHermitian).eq (X t) (Y t) hM)
  change (P * (X t)ᵀ + X t * Pᵀ) i j - (2*τ)*((Q * Y t + Y t * Q) i j) =
    (-4)*((X t * (X t)ᵀ) i j - (Y t * Y t) i j) at hid
  apply (he.mul hd).congr_deriv
  symm
  change _ = Real.exp (4*t)*4*((X t * (X t)ᵀ) i j - (2*τ)*(Y t * Y t) i j) +
    Real.exp (4*t)*((P * (X t)ᵀ + X t * Pᵀ) i j - (2*τ)*((Q * Y t + Y t * Q) i j))
  rw [hid]
  change 4*(1-2*τ)*Real.exp (4*t)*(Y t * Y t) i j = _
  ring

private theorem quad_deriv {D : ℝ → Matrix (Fin k) (Fin k) ℝ}
    {D' : Matrix (Fin k) (Fin k) ℝ} {s : Set ℝ} {t : ℝ}
    (h : ∀ i j, HasDerivWithinAt (fun u => D u i j) (D' i j) s t) (v : Fin k → ℝ) :
    HasDerivWithinAt (fun u => star v ⬝ᵥ (D u *ᵥ v)) (star v ⬝ᵥ (D' *ᵥ v)) s t := by
  unfold Matrix.mulVec dotProduct
  apply HasDerivWithinAt.fun_sum
  intro i _
  apply HasDerivWithinAt.const_mul
  apply HasDerivWithinAt.fun_sum
  intro j _
  exact (h i j).mul_const (v j)

private theorem monotone_of_deriv_on_ray {f g : ℝ → ℝ}
    (h : ∀ t, 0 ≤ t → HasDerivWithinAt f (g t) (Set.Ici 0) t)
    (hg : ∀ t, 0 ≤ t → 0 ≤ g t) : MonotoneOn f (Set.Ici 0) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun t ht => (h t ht).continuousWithinAt)
    (fun t ht => (h t (interior_subset ht)).mono interior_subset)
    (fun t ht => hg t (interior_subset ht))

theorem weighted_defect_monotone
    {τ : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1 / 2)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M) (v : Fin k → ℝ) :
    MonotoneOn (fun u => star v ⬝ᵥ ((Real.exp (4*u) •
      defect τ (Matrix.of (W u)) (Matrix.of (M u))) *ᵥ v)) (Set.Ici 0) := by
  let Y (u : ℝ) := Matrix.of (M u)
  let g (u : ℝ) := 4*(1-2*τ)*Real.exp (4*u)
  apply monotone_of_deriv_on_ray (g := fun u => star v ⬝ᵥ ((g u • (Y u * Y u)) *ᵥ v))
  · intro t ht
    apply quad_deriv
    exact weighted_defect_deriv hτ hA sol ht
  · intro t ht
    have hm := (sol t ht).1
    have hy : (Y t)ᴴ = Y t := hm.isHermitian.eq
    have hp := posSemidef_conjTranspose_mul_self (Y t)
    rw [hy] at hp
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hg : 0 ≤ g t := by
      dsimp [g]
      have : 0 ≤ 1-2*τ := by linarith
      positivity
    exact mul_nonneg hg (hp.dotProduct_mulVec_nonneg v)

theorem half_defect_exact
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution (1/2) A W M) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (4*t) • defect (1/2) (Matrix.of (W t)) (Matrix.of (M t)) =
      defect (1/2) (Matrix.of (W 0)) (Matrix.of (M 0)) := by
  ext i j
  let f (u : ℝ) := Real.exp (4*u) * defect (1/2) (Matrix.of (W u)) (Matrix.of (M u)) i j
  have hd (u : ℝ) (hu : 0 ≤ u) : HasDerivWithinAt f 0 (Set.Ici 0) u := by
    simpa [f] using weighted_defect_deriv (by norm_num : (0:ℝ) < 1/2) hA sol hu i j
  have hp := monotone_of_deriv_on_ray hd (by intros; exact le_rfl)
  have hn := monotone_of_deriv_on_ray (f := fun u => -f u) (g := fun _ => 0)
    (fun u hu => by
      apply (hd u hu).neg.congr_deriv
      exact neg_zero) (by intros; exact le_rfl)
  have hz : (0:ℝ) ∈ Set.Ici 0 := by simp
  have hEq : f t = f 0 := le_antisymm (neg_le_neg_iff.mp (hn hz ht ht)) (hp hz ht ht)
  simpa [f] using hEq

end HebbianCone
end

section
namespace HebbianEndpointComparison

open Matrix Set OMA.S_aist_hebbian_antihebbian_global_stability

variable {k n : ℕ}

private theorem sq_norm_nonneg (v : Fin k → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

private theorem adjoint_pair (B : Matrix (Fin k) (Fin n) ℝ)
    (v : Fin k → ℝ) (x : Fin n → ℝ) :
    v ⬝ᵥ (B *ᵥ x) = (Bᵀ *ᵥ v) ⬝ᵥ x := by
  rw [← Matrix.dotProduct_transpose_mulVec B, dotProduct_comm]

private theorem square_floor {Y : Matrix (Fin k) (Fin k) ℝ} (hs : Yᵀ = Y)
    {c : ℝ} (hc : 0 ≤ c) (hf : ∀ v, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Y *ᵥ v))
    (v : Fin k → ℝ) : c^2 * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((Y*Y) *ᵥ v) := by
  rw [← Matrix.mulVec_mulVec, adjoint_pair, hs]
  have h := sq_norm_nonneg (Y *ᵥ v - c • v)
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, dotProduct_comm (Y *ᵥ v) v] at h
  nlinarith [mul_le_mul_of_nonneg_left (hf v) hc]

variable {A : Matrix (Fin n) (Fin n) ℝ}
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}

noncomputable def feedbackDrive (A : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin k) (Fin n) ℝ) (Y : Matrix (Fin k) (Fin k) ℝ) :=
  Y⁻¹ * X * A * Xᵀ * Y⁻¹

theorem input_gain_floor {X : Matrix (Fin k) (Fin n) ℝ} {Y : Matrix (Fin k) (Fin k) ℝ}
    (hY : Y.PosDef) {ℓ ρ : ℝ} (hℓ : 0 ≤ ℓ)
    (hA : ∀ x, ℓ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x))
    (hgram : ∀ y, ρ * (y ⬝ᵥ ((Y*Y) *ᵥ y)) ≤ y ⬝ᵥ ((X*Xᵀ) *ᵥ y))
    (v : Fin k → ℝ) : (ℓ*ρ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (feedbackDrive A X Y *ᵥ v) := by
  let y := Y⁻¹ *ᵥ v
  let x := Xᵀ *ᵥ y
  have hs := (Matrix.isHermitian_iff_isSymm.mp hY.isHermitian).eq
  have hsi := (Matrix.isHermitian_iff_isSymm.mp hY.inv.isHermitian).eq
  have hi := (Matrix.isUnit_iff_isUnit_det Y).mp hY.isUnit
  have hy : Y *ᵥ y = v := by
    simp only [y, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Y hi, Matrix.one_mulVec]
  have hsq : y ⬝ᵥ ((Y*Y) *ᵥ y) = v ⬝ᵥ v := by rw [← Matrix.mulVec_mulVec, adjoint_pair, hs, hy]
  have hxx : y ⬝ᵥ ((X*Xᵀ) *ᵥ y) = x ⬝ᵥ x := by rw [← Matrix.mulVec_mulVec, adjoint_pair]
  have hd : v ⬝ᵥ (feedbackDrive A X Y *ᵥ v) = x ⬝ᵥ (A *ᵥ x) := by
    simp only [feedbackDrive, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, adjoint_pair Y⁻¹,
      hsi, adjoint_pair X, x, y]
  rw [hd, mul_assoc]
  apply le_trans _ (hA x)
  apply mul_le_mul_of_nonneg_left _ hℓ
  simpa only [hsq, hxx] using hgram y

theorem half_defect_ray (sol : IsSolution (1/2) A W M) (hA : A.PosDef)
    {t : ℝ} (ht : 0 ≤ t) (v : Fin k → ℝ) :
    v ⬝ᵥ (HebbianGlobalBounds.defect (1/2) (Matrix.of (W t)) (Matrix.of (M t)) *ᵥ v) =
      Real.exp (-2*t)^2 *
      (v ⬝ᵥ (HebbianGlobalBounds.defect (1/2) (Matrix.of (W 0)) (Matrix.of (M 0)) *ᵥ v)) := by
  have he := congrArg (fun X : Matrix (Fin k) (Fin k) ℝ => v ⬝ᵥ (X *ᵥ v))
    (HebbianCone.half_defect_exact hA sol ht)
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at he
  change _ = Real.exp (-2*t)^2 * (v ⬝ᵥ (HebbianCone.defect _ _ _ *ᵥ v))
  rw [← he, ← mul_assoc, pow_two, ← Real.exp_add, ← Real.exp_add]
  ring_nf
  simp [HebbianGlobalBounds.defect, HebbianCone.defect]

private theorem gram_loss (sol : IsSolution (1/2) A W M) (hA : A.PosDef)
    {q : ℝ} (h0 : ∀ y, -q * (y ⬝ᵥ y) ≤ y ⬝ᵥ
      (HebbianGlobalBounds.defect (1/2) (Matrix.of (W 0)) (Matrix.of (M 0)) *ᵥ y))
    {t : ℝ} (ht : 0 ≤ t) (y : Fin k → ℝ) :
    y ⬝ᵥ ((Matrix.of (M t)*Matrix.of (M t)) *ᵥ y) -
      (q*Real.exp (-2*t)^2)*(y ⬝ᵥ y) ≤ y ⬝ᵥ ((Matrix.of (W t)*(Matrix.of (W t))ᵀ) *ᵥ y) := by
  have h := (mul_le_mul_of_nonneg_left (h0 y) (sq_nonneg (Real.exp (-2*t)))).trans
    (half_defect_ray sol hA ht y).symm.le
  norm_num [HebbianGlobalBounds.defect, Matrix.sub_mulVec, dotProduct_sub] at h
  simp only [neg_mul] at *
  linarith

private theorem compare (sol : IsSolution (1/2) A W M) (v : Fin k → ℝ)
    {f g : ℝ → ℝ} (h0 : f 0 ≤ v ⬝ᵥ (Matrix.of (M 0) *ᵥ v))
    (hf : ∀ t, 0 ≤ t → HasDerivWithinAt f (2*(g t - f t)) (Ici 0) t)
    (hg : ∀ t, 0 ≤ t → g t ≤ v ⬝ᵥ (feedbackDrive A (Matrix.of (W t)) (Matrix.of (M t)) *ᵥ v))
    {t : ℝ} (ht : 0 ≤ t) : f t ≤ v ⬝ᵥ (Matrix.of (M t) *ᵥ v) := by
  let Q (u : ℝ) := v ⬝ᵥ (Matrix.of (M u) *ᵥ v)
  let J (u : ℝ) := v ⬝ᵥ (feedbackDrive A (Matrix.of (W u)) (Matrix.of (M u)) *ᵥ v)
  have hQ (u : ℝ) (hu : 0 ≤ u) : HasDerivWithinAt Q (2*(J u-Q u)) (Ici 0) u := by
    have hh : HasDerivWithinAt Q (v ⬝ᵥ (rhsM (1/2) A (Matrix.of (W u)) (Matrix.of (M u)) *ᵥ v)) (Ici 0) u := by
      unfold Q Matrix.mulVec dotProduct
      apply HasDerivWithinAt.fun_sum
      intro i _
      apply HasDerivWithinAt.const_mul
      apply HasDerivWithinAt.fun_sum
      intro j _
      exact (hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp (sol u hu).2.2 i) j).mul_const (v j)
    apply hh.congr_deriv
    norm_num [rhsM, J, feedbackDrive, Q, Matrix.smul_mulVec, dotProduct_smul, Matrix.sub_mulVec, dotProduct_sub]
  have hd (u : ℝ) (hu : 0 ≤ u) : HasDerivWithinAt (fun s => Real.exp (2*s) * (Q s-f s))
      (2*Real.exp (2*u)*(J u-g u)) (Ici 0) u := by
    have he := ((hasDerivWithinAt_id u (Ici 0)).const_mul (2:ℝ)).exp
    apply (he.mul ((hQ u hu).sub (hf u hu))).congr_deriv
    simp only [id_eq, Pi.sub_apply]
    ring
  have hm : MonotoneOn (fun u => Real.exp (2*u) * (Q u-f u)) (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun u hu => (hd u hu).continuousWithinAt)
      (fun u hu => (hd u (interior_subset hu)).mono interior_subset)
    intro u hu
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (hg u (interior_subset hu)))
  have hh := hm (a := 0) (b := t) (by simp) ht ht
  simp only [mul_zero, Real.exp_zero, one_mul] at hh
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ((sub_nonneg.mpr h0).trans hh) (Real.exp_pos _))

private theorem decaying_forcing (sol : IsSolution (1/2) A W M) (v : Fin k → ℝ)
    {a b d : ℝ} (h0 : b * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Matrix.of (M 0) *ᵥ v))
    (hg : ∀ t, 0 ≤ t → (a - d * Real.exp (-2*t)^2) * (v ⬝ᵥ v) ≤
      v ⬝ᵥ (feedbackDrive A (Matrix.of (W t)) (Matrix.of (M t)) *ᵥ v))
    {t : ℝ} (ht : 0 ≤ t) :
    (a + (b-a-d)*Real.exp (-2*t) + d*Real.exp (-2*t)^2) * (v ⬝ᵥ v) ≤
      v ⬝ᵥ (Matrix.of (M t) *ᵥ v) := by
  let z (u : ℝ) := Real.exp (-2*u)
  let f (u : ℝ) := (a + (b-a-d)*z u + d*(z u)^2) * (v ⬝ᵥ v)
  apply compare sol v (f := f) (g := fun u => (a-d*(z u)^2)*(v ⬝ᵥ v)) _ _ hg ht
  · simpa [f, z, show a+(b-a-d)+d=b by ring] using h0
  · intro u hu
    have hz : HasDerivWithinAt z (-2 * z u) (Ici 0) u := by
      apply (((hasDerivWithinAt_id u (Ici 0)).const_mul (-2:ℝ)).exp).congr_deriv
      dsimp [z]
      ring
    have h := ((((hz.const_mul (b-a-d)).const_add a).add ((hz.pow 2).const_mul d)).mul_const (v ⬝ᵥ v))
    apply h.congr_deriv
    simp only [f]
    ring

private theorem relative_gram (sol : IsSolution (1/2) A W M) (hA : A.PosDef)
    {q θ c t : ℝ} (hC : ∀ y, -q*(y ⬝ᵥ y) ≤ y ⬝ᵥ
      (HebbianGlobalBounds.defect (1/2) (Matrix.of (W 0)) (Matrix.of (M 0)) *ᵥ y))
    (ht : 0 ≤ t) (hc : 0 ≤ c) (hθ : 0 ≤ θ)
    (hm : ∀ y, c*(y ⬝ᵥ y) ≤ y ⬝ᵥ (Matrix.of (M t) *ᵥ y))
    (hscale : θ*c^2 = q*Real.exp (-2*t)^2) (y : Fin k → ℝ) :
    (1-θ)*(y ⬝ᵥ ((Matrix.of (M t)*Matrix.of (M t)) *ᵥ y)) ≤
      y ⬝ᵥ ((Matrix.of (W t)*(Matrix.of (W t))ᵀ) *ᵥ y) := by
  have hs := (Matrix.isHermitian_iff_isSymm.mp (sol t ht).1.isHermitian).eq
  have hsq := mul_le_mul_of_nonneg_left (square_floor hs hc hm y) hθ
  rw [← mul_assoc, hscale] at hsq
  linarith [gram_loss sol hA hC ht y]

theorem endpoint_after_return (sol : IsSolution (1/2) A W M) (hA : A.PosDef)
    {ℓ b q : ℝ} (hℓ : 0 < ℓ) (hb : 0 < b) (hq : 0 ≤ q) (hqb : q < b^2)
    (hfloor : ∀ x, ℓ*(x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x))
    (hM0 : ∀ v, b*(v ⬝ᵥ v) ≤ v ⬝ᵥ (Matrix.of (M 0) *ᵥ v))
    (hC0 : ∀ v, -q*(v ⬝ᵥ v) ≤ v ⬝ᵥ
      (HebbianGlobalBounds.defect (1/2) (Matrix.of (W 0)) (Matrix.of (M 0)) *ᵥ v)) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ t ≥ T, ∀ v : Fin k → ℝ,
      ℓ*(1-Real.exp (-2*(t-T)))*(v ⬝ᵥ v) ≤ v ⬝ᵥ (Matrix.of (M t) *ᵥ v) := by
  let z (t : ℝ) := Real.exp (-2*t)
  let p := q/b^2
  have hp : 0 ≤ p := div_nonneg hq (sq_nonneg b)
  have hpb : p*b^2 = q := div_mul_cancel₀ _ (sq_pos_of_pos hb).ne'
  have hp1 : p < 1 := (div_lt_iff₀ (sq_pos_of_pos hb)).mpr (by simpa using hqb)
  let a := ℓ*(1-p)
  let h := min b a
  have hh : 0 < h := lt_min hb (mul_pos hℓ (sub_pos.mpr hp1))
  have hm (t : ℝ) (ht : 0 ≤ t) (v : Fin k → ℝ) :
      (z t*b)*(v ⬝ᵥ v) ≤ v ⬝ᵥ (Matrix.of (M t) *ᵥ v) := by
    have hx := HebbianGlobalBounds.M_exp_lower_bound (by norm_num : (0:ℝ) < 1/2) hA sol v ht
    simp only [star_trivial] at hx
    have he : -t / (1/2:ℝ) = -2*t := by ring
    rw [he] at hx
    exact (mul_assoc _ _ _).le.trans ((mul_le_mul_of_nonneg_left (hM0 v) (Real.exp_pos _).le).trans hx)
  have first (t : ℝ) (ht : 0 ≤ t) (v : Fin k → ℝ) :
      a*(v ⬝ᵥ v) ≤ v ⬝ᵥ (feedbackDrive A (Matrix.of (W t)) (Matrix.of (M t)) *ᵥ v) := by
    apply input_gain_floor (sol t ht).1 hℓ.le hfloor _ v
    apply relative_gram sol hA hC0 ht (mul_nonneg (Real.exp_pos _).le hb.le) hp (hm t ht)
    calc p*(z t*b)^2 = p*b^2*(z t)^2 := by ring
         _ = _ := by rw [hpb]
  have tail (t : ℝ) (ht : 0 ≤ t) (v : Fin k → ℝ) :
      h*(v ⬝ᵥ v) ≤ v ⬝ᵥ (Matrix.of (M t) *ᵥ v) := by
    have hx := decaying_forcing sol v (a := a) (d := 0) (hM0 v)
      (fun u hu => by simpa using first u hu v) ht
    have hz1 : z t ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hb1 := mul_nonneg (sub_nonneg.mpr (show h ≤ b from min_le_left _ _)) (Real.exp_pos (-2*t)).le
    have hℓ1 := mul_nonneg (sub_nonneg.mpr (show h ≤ a from min_le_right _ _)) (sub_nonneg.mpr hz1)
    have lower : h ≤ a + (b-a)*Real.exp (-2*t) := by dsimp [z] at hℓ1; nlinarith
    exact (mul_le_mul_of_nonneg_right lower (sq_norm_nonneg v)).trans (by simpa using hx)
  let r := q/h^2
  have hr : 0 ≤ r := div_nonneg hq (sq_nonneg _)
  have hrh : r*h^2 = q := div_mul_cancel₀ _ (sq_pos_of_pos hh).ne'
  have second (t : ℝ) (ht : 0 ≤ t) (v : Fin k → ℝ) :
      (ℓ - (ℓ*r)*Real.exp (-2*t)^2)*(v ⬝ᵥ v) ≤
        v ⬝ᵥ (feedbackDrive A (Matrix.of (W t)) (Matrix.of (M t)) *ᵥ v) := by
    rw [show ℓ - (ℓ*r)*Real.exp (-2*t)^2 = ℓ*(1-r*z t^2) by dsimp [z]; ring]
    apply input_gain_floor (sol t ht).1 hℓ.le hfloor _ v
    apply relative_gram sol hA hC0 ht hh.le (mul_nonneg hr (sq_nonneg (z t))) (tail t ht)
    calc (r*z t^2)*h^2 = r*h^2*z t^2 := by ring
         _ = _ := by rw [hrh]
  let T := Real.log (1+r)/2
  have hT : 0 ≤ T := div_nonneg (Real.log_nonneg (by linarith)) (by norm_num)
  refine ⟨T,hT,?_⟩
  intro t ht v
  have hx := decaying_forcing sol v (a := ℓ) (d := ℓ*r) (hM0 v) (fun u hu => second u hu v) (hT.trans ht)
  have he : Real.exp (-2*(t-T)) = Real.exp (-2*t)*(1+r) := by
    rw [show -2*(t-T) = -2*t + Real.log (1+r) by dsimp [T]; ring,
      Real.exp_add, Real.exp_log (by linarith)]
  rw [he]
  apply le_trans _ hx
  apply mul_le_mul_of_nonneg_right _ (sq_norm_nonneg v)
  nlinarith [mul_nonneg hb.le (Real.exp_pos (-2*t)).le, mul_nonneg (mul_nonneg hℓ.le hr) (sq_nonneg (Real.exp (-2*t)))]

end HebbianEndpointComparison
end

section
namespace HebbianClosedPersistence

open Matrix Set OMA.S_aist_hebbian_antihebbian_global_stability
open HebbianGlobalBounds HebbianEigenvolume HebbianEigenvolumePersistence

variable {k n : ℕ} {τ μ ℓ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
  {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}

def TailFloor (τ ℓ : ℝ) (M : ℝ → Fin k → Fin k → ℝ) : Prop :=
  ∃ T : ℝ, 0 ≤ T ∧ ∀ t ≥ T, ∀ v : Fin k → ℝ,
    2*τ*ℓ*(1-Real.exp (-(t-T)/τ))*(v ⬝ᵥ v) ≤ v ⬝ᵥ (Matrix.of (M t) *ᵥ v)

theorem tail_from_initial_margin (hτ : 0 < τ) (hhalf : τ ≤ 1/2) (hA : A.PosDef)
    (sol : IsSolution τ A W M) (hℓ : 0 < ℓ)
    (hAlo : ∀ x, ℓ*(x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x)) {b q : ℝ}
    (hb : 0 < b) (hq : 0 ≤ q) (hmargin : q < 2*τ*b^2)
    (hM0 : ∀ v, b*(v ⬝ᵥ v) ≤ v ⬝ᵥ (Matrix.of (M 0) *ᵥ v))
    (hC0 : ∀ v, -q*(v ⬝ᵥ v) ≤ v ⬝ᵥ (defect τ (Matrix.of (W 0)) (Matrix.of (M 0)) *ᵥ v)) :
    TailFloor τ ℓ M := by
  rcases hhalf.lt_or_eq with hlt | heq
  · let δ := 2*τ*b^2-q
    let T := max 0 (Real.log (2*τ*b^2/δ)/(2/τ-4))
    have hT : 0 ≤ T := le_max_left _ _
    have hd : 0 < δ := sub_pos.mpr hmargin
    have hc (v : Fin k → ℝ) : δ*(v ⬝ᵥ v) ≤ v ⬝ᵥ
        (defect τ (Matrix.of (W 0)) (Matrix.of (M 0)) *ᵥ v) + 2*τ*b^2*(v ⬝ᵥ v) := by
      dsimp only [δ]
      linarith [hC0 v]
    have hcone (u : ℝ) (hu : T ≤ u) :=
      cone_finite_time_entry hτ hlt hA sol hb hd hM0 hc (hT.trans hu) ((le_max_right _ _).trans hu)
    refine ⟨T,hT,?_⟩
    intro t ht v
    have h := M_cone_lower_floor hτ hℓ.le hAlo sol hT hcone v ht
    have hp := (sol T hT).1.posSemidef.dotProduct_mulVec_nonneg v
    simp only [star_trivial] at hp
    linarith [mul_nonneg (Real.exp_pos (-(t-T)/τ)).le hp]
  · subst τ
    obtain ⟨T,hT,hh⟩ := HebbianEndpointComparison.endpoint_after_return sol hA hℓ hb hq
      (by norm_num at hmargin; exact hmargin) hAlo hM0 hC0
    refine ⟨T,hT,?_⟩
    intro t ht v
    norm_num
    rw [show (T-t)/(1/2:ℝ) = -2*(t-T) by ring]
    exact hh t ht v

theorem defect_decay_floor (hτ : 0 < τ) (hhalf : τ ≤ 1/2) (hA : A.PosDef)
    (sol : IsSolution τ A W M) {K : ℝ} (hinit : ∀ v, -K*(v ⬝ᵥ v) ≤ v ⬝ᵥ
      (defect τ (Matrix.of (W 0)) (Matrix.of (M 0)) *ᵥ v))
    {t : ℝ} (ht : 0 ≤ t) (v : Fin k → ℝ) :
    -(Real.exp (-4*t)*K)*(v ⬝ᵥ v) ≤ v ⬝ᵥ (defect τ (Matrix.of (W t)) (Matrix.of (M t)) *ᵥ v) := by
  have hx := HebbianCone.weighted_defect_monotone hτ hhalf hA sol v (a := 0) (b := t) (by simp) ht ht
  simp only [mul_zero, Real.exp_zero, one_smul, star_trivial, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul] at hx
  change _ ≤ Real.exp (4*t)*(v ⬝ᵥ (defect τ (Matrix.of (W t)) (Matrix.of (M t)) *ᵥ v)) at hx
  rw [show -4*t= -(4*t) by ring, Real.exp_neg,
    show -((Real.exp (4*t))⁻¹*K) * (v ⬝ᵥ v) = (Real.exp (4*t))⁻¹*(-K*(v ⬝ᵥ v)) by ring,
    inv_mul_le_iff₀ (Real.exp_pos _)]
  exact (hinit v).trans hx

theorem persistence_or_decay (hτ : 0 < τ) (hhalf : τ ≤ 1/2) (hA : A.PosDef)
    (sol : IsSolution τ A W M) (hℓ : 0 < ℓ)
    (hAlo : ∀ x, ℓ*(x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x)) {K : ℝ} (hK : 0 ≤ K)
    (hinit : ∀ v, -K*(v ⬝ᵥ v) ≤ v ⬝ᵥ (defect τ (Matrix.of (W 0)) (Matrix.of (M 0)) *ᵥ v)) :
    TailFloor τ ℓ M ∨ ∀ t ≥ 0, ∀ b : ℝ, 0 < b →
      (∀ v, b*(v ⬝ᵥ v) ≤ v ⬝ᵥ (Matrix.of (M t) *ᵥ v)) → 2*τ*b^2 ≤ Real.exp (-4*t)*K := by
  by_cases h : TailFloor τ ℓ M
  · exact Or.inl h
  right
  intro t ht b hb hM
  by_contra! hlt
  have hq := mul_nonneg (Real.exp_pos (-4*t)).le hK
  have hh := tail_from_initial_margin hτ hhalf hA (shifted_solution sol ht) hℓ hAlo
    hb hq hlt (by simpa using hM) (by simpa using defect_decay_floor hτ hhalf hA sol hinit ht)
  obtain ⟨T,hT,hfloor⟩ := hh
  apply h
  refine ⟨t+T,add_nonneg ht hT,?_⟩
  intro u hu v
  simpa only [show t+(u-t)=u by ring, show u-t-T=u-(t+T) by ring] using hfloor (u-t) (by linarith) v

open MeasureTheory

end HebbianClosedPersistence
end

section
namespace HebbianSpectralPersistence

open Matrix Set MeasureTheory OMA.S_aist_hebbian_antihebbian_global_stability
open HebbianGlobalBounds HebbianClosedPersistence

variable {k n : ℕ} {τ ℓ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
  {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}

private theorem rayleigh_floor {X : Matrix (Fin k) (Fin k) ℝ} (h : X.IsHermitian)
    {b : ℝ} (hb : ∀ i, b ≤ h.eigenvalues i) (v : Fin k → ℝ) :
    b*(v ⬝ᵥ v) ≤ v ⬝ᵥ (X *ᵥ v) := by
  let D : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal (RCLike.ofReal ∘ h.eigenvalues)
  let U := Unitary.conjStarAlgAut ℝ _ h.eigenvectorUnitary
  have heq : X = U D := h.spectral_theorem
  have hd : (D - b • (1 : Matrix (Fin k) (Fin k) ℝ)).PosSemidef := by
    have he : b • (1 : Matrix (Fin k) (Fin k) ℝ) = Matrix.diagonal (fun _ => b) := by
      ext i j
      by_cases hij : i=j <;> simp [hij, Matrix.diagonal]
    rw [he, show D = Matrix.diagonal (RCLike.ofReal ∘ h.eigenvalues) from rfl,
      Matrix.diagonal_sub, Matrix.posSemidef_diagonal_iff]
    intro i
    simpa using sub_nonneg.mpr (hb i)
  have hu : U (D-b • 1) = X-b • 1 := by rw [map_sub, map_smul, map_one, ← heq]
  have hp : (X-b • 1).PosSemidef := by rw [← hu]; exact hd.mul_mul_conjTranspose_same _
  have hh := hp.dotProduct_mulVec_nonneg v
  simpa only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] using hh

theorem spectral_dichotomy (hk : 0 < k) (hτ : 0 < τ) (hhalf : τ ≤ 1/2) (hA : A.PosDef)
    (sol : IsSolution τ A W M) (hℓ : 0 < ℓ)
    (hAlo : ∀ x, ℓ*(x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x)) :
    TailFloor τ ℓ M ∨ ∃ D : ℝ, 0 ≤ D ∧ ∀ t : ℝ, ∀ ht : 0 ≤ t, ∃ i : Fin k,
      (∀ j, (sol t ht).1.isHermitian.eigenvalues i ≤ (sol t ht).1.isHermitian.eigenvalues j) ∧
      (sol t ht).1.isHermitian.eigenvalues i ≤ D*Real.exp (-2*t) := by
  classical
  obtain ⟨K,hK,hinit⟩ := HebbianEigenvolumePersistence.defect_initial_lower sol hτ
  rcases persistence_or_decay hτ hhalf hA sol hℓ hAlo hK hinit with h | h
  · exact Or.inl h
  right
  refine ⟨Real.sqrt (K/(2*τ)), Real.sqrt_nonneg _, ?_⟩
  intro t ht
  let Y := (sol t ht).1
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ Y.isHermitian.eigenvalues
    ⟨⟨0,hk⟩,Finset.mem_univ _⟩
  have hmin (j) := hi j (Finset.mem_univ j)
  refine ⟨i,hmin,?_⟩
  have hx := h t ht _ (Y.eigenvalues_pos i) (rayleigh_floor Y.isHermitian hmin)
  let b := Y.isHermitian.eigenvalues i
  change 2*τ*b^2 ≤ Real.exp (-4*t)*K at hx
  change b ≤ Real.sqrt (K/(2*τ))*Real.exp (-2*t)
  have hden : 0 < 2*τ := by positivity
  have hz : Real.exp (-2*t)^2 = Real.exp (-4*t) := by
    rw [pow_two, ← Real.exp_add]; congr 1; ring
  have hs : b^2 ≤ (Real.sqrt (K/(2*τ))*Real.exp (-2*t))^2 := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hK hden.le), hz, div_mul_eq_mul_div,
      le_div_iff₀ hden]
    linarith
  exact le_of_pow_le_pow_left₀ (by norm_num : (2:ℕ) ≠ 0) (by positivity) hs

end HebbianSpectralPersistence
end

section
namespace ClaudeHebbianEndgame

open Matrix Set Filter Topology MeasureTheory
open OMA.S_aist_hebbian_antihebbian_global_stability

variable {k n : ℕ}

theorem velocity_limit_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {a v : E}
    (hd : ∀ t ≥ 0, HasDerivWithinAt f (g t) (Ici 0) t)
    (hf : Tendsto f atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 v)) : v = 0 := by
  by_contra hv
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  obtain ⟨T₁, hT₁⟩ := (Metric.tendsto_atTop.mp hg) (‖v‖ / 2) (by positivity)
  obtain ⟨T₂, hT₂⟩ := (Metric.tendsto_atTop.mp hf) 1 one_pos
  set T := max (max T₁ T₂) 0 with hTdef
  have hT0 : 0 ≤ T := le_max_right _ _
  have hTT₁ : T₁ ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  have hTT₂ : T₂ ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have hderiv : ∀ s ∈ Ici T, HasDerivWithinAt (fun s => f s - s • v) (g s - v) (Ici T) s := by
    intro s hs
    have h1 := (hd s (hT0.trans hs)).mono (Ici_subset_Ici.mpr hT0)
    have h2 : HasDerivWithinAt (fun s : ℝ => s • v) v (Ici T) s := by
      simpa using (hasDerivWithinAt_id s (Ici T)).smul_const v
    exact h1.sub h2
  have hbound : ∀ s ∈ Ici T, ‖g s - v‖ ≤ ‖v‖ / 2 := by
    intro s hs
    have h := hT₁ s (hTT₁.trans hs)
    rw [dist_eq_norm] at h
    exact h.le
  set K := ‖f T - a‖ with hK
  have hK0 : 0 ≤ K := norm_nonneg _
  set t := T + 2 * (K + 2) / ‖v‖ with ht
  have hgap : t - T = 2 * (K + 2) / ‖v‖ := by rw [ht]; ring
  have hgap0 : 0 ≤ t - T := by rw [hgap]; positivity
  have htT : T ≤ t := sub_nonneg.mp hgap0
  have hk : ‖(f t - t • v) - (f T - T • v)‖ ≤ ‖v‖ / 2 * ‖t - T‖ :=
    (convex_Ici T).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
      (mem_Ici.mpr le_rfl) (mem_Ici.mpr htT)
  have hft : ‖f t - a‖ < 1 := by
    have h := hT₂ t (hTT₂.trans htT)
    rwa [dist_eq_norm] at h
  have e : (f t - t • v) - (f T - T • v) = (f t - f T) - (t - T) • v := by
    rw [sub_smul]; abel
  rw [e, Real.norm_eq_abs, abs_of_nonneg hgap0] at hk
  have h3 : ‖(t - T) • v‖ ≤ ‖f t - f T‖ + ‖(f t - f T) - (t - T) • v‖ := by
    have h := norm_sub_le (f t - f T) ((f t - f T) - (t - T) • v)
    rwa [sub_sub_cancel] at h
  have h4 : ‖(t - T) • v‖ = (t - T) * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hgap0]
  have h5 : ‖f t - f T‖ ≤ ‖f t - a‖ + ‖f T - a‖ := by
    have h := norm_sub_le (f t - a) (f T - a)
    rwa [sub_sub_sub_cancel_right] at h
  have h6 : (t - T) * ‖v‖ = 2 * (K + 2) := by
    rw [hgap]; field_simp
  have h7 : ‖v‖ / 2 * (t - T) = K + 2 := by linarith
  rw [h4] at h3
  linarith

noncomputable def field (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (z : (Fin k → Fin n → ℝ) × (Fin k → Fin k → ℝ)) :
    (Fin k → Fin n → ℝ) × (Fin k → Fin k → ℝ) :=
  (Matrix.of.symm (rhsW A (Matrix.of z.1) (Matrix.of z.2)),
   Matrix.of.symm (rhsM τ A (Matrix.of z.1) (Matrix.of z.2)))

theorem continuousAt_field (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    {z : (Fin k → Fin n → ℝ) × (Fin k → Fin k → ℝ)}
    (hM : (Matrix.of z.2).PosDef) : ContinuousAt (field τ A) z := by
  let N := Matrix (Fin k) (Fin k) ℝ
  let B := Matrix (Fin k) (Fin n) ℝ
  let S := (Fin k → Fin n → ℝ) × (Fin k → Fin k → ℝ)
  have hinv : ContinuousAt (Inv.inv : N → N) (Matrix.of z.2) :=
    continuousAt_matrix_inv _ (by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hM.det_pos.ne')
  have hI : ContinuousAt (fun p : S => (Matrix.of p.2)⁻¹) z :=
    hinv.comp (f := fun p : S => Matrix.of p.2)
      (show ContinuousAt (fun p : S => Matrix.of p.2) z from continuous_snd.continuousAt)
  let poly (p : (B × N) × N) : B × N :=
    ((2 : ℝ) • (p.2 * p.1.1 * A - p.1.1),
      τ⁻¹ • (p.2 * p.1.1 * A * p.1.1ᵀ * p.2 - p.1.2))
  have hw : Continuous (fun p : (B × N) × N => p.1.1) := continuous_fst.fst
  have hm : Continuous (fun p : (B × N) × N => p.1.2) := continuous_fst.snd
  have hj : Continuous (fun p : (B × N) × N => p.2) := continuous_snd
  have ha : Continuous (fun _ : (B × N) × N => A) := continuous_const
  have hc : Continuous poly := by
    have hfirst := (((hj.matrix_mul hw).matrix_mul ha).sub hw).const_smul (2 : ℝ)
    have hsecond := (((((hj.matrix_mul hw).matrix_mul ha).matrix_mul
      hw.matrix_transpose).matrix_mul hj).sub hm).const_smul (τ⁻¹)
    exact hfirst.prodMk hsecond
  let paired (p : S) : (B × N) × N :=
    ((Matrix.of p.1, Matrix.of p.2), (Matrix.of p.2)⁻¹)
  have hpair : ContinuousAt paired z := continuousAt_id.prodMk hI
  exact hc.continuousAt.comp (f := paired) hpair

theorem limit_is_equilibrium {τ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ} (sol : IsSolution τ A W M)
    {Wst : Fin k → Fin n → ℝ} {Mst : Fin k → Fin k → ℝ}
    (hlim : Tendsto (fun t => (W t, M t)) atTop (𝓝 (Wst, Mst)))
    (hpd : (Matrix.of Mst).PosDef) :
    rhsW A (Matrix.of Wst) (Matrix.of Mst) = 0 ∧
      rhsM τ A (Matrix.of Wst) (Matrix.of Mst) = 0 := by
  have hd : ∀ t ≥ 0, HasDerivWithinAt (fun t => (W t, M t)) (field τ A (W t, M t)) (Ici 0) t :=
    fun t ht => (sol t ht).2.1.prodMk (sol t ht).2.2
  have hg : Tendsto (fun t => field τ A (W t, M t)) atTop (𝓝 (field τ A (Wst, Mst))) :=
    (continuousAt_field τ A (z := (Wst, Mst)) hpd).tendsto.comp hlim
  have h0 := velocity_limit_eq_zero hd hlim hg
  exact ⟨congrArg Matrix.of (congrArg Prod.fst h0), congrArg Matrix.of (congrArg Prod.snd h0)⟩

theorem equilibrium_filter {τ : ℝ} (hτ : τ ≠ 0) {A : Matrix (Fin n) (Fin n) ℝ}
    {W : Matrix (Fin k) (Fin n) ℝ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosDef)
    (hW : rhsW A W M = 0) (hM0 : rhsM τ A W M = 0) :
    (M⁻¹ * W) * A = M * (M⁻¹ * W) ∧ (M⁻¹ * W) * (M⁻¹ * W)ᵀ = 1 := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hMT : Mᵀ = M := (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian).eq
  have hMinvT : (M⁻¹)ᵀ = M⁻¹ := by rw [Matrix.transpose_nonsing_inv, hMT]
  have hMinvM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hdet
  have hWA : M⁻¹ * W * A = W := by
    have h1 : M⁻¹ * W * A - W = 0 := by
      have h2 := congrArg ((2 : ℝ)⁻¹ • ·) hW
      simpa [rhsW, smul_smul] using h2
    exact sub_eq_zero.mp h1
  have hMA : M⁻¹ * W * A * Wᵀ * M⁻¹ = M := by
    have h1 : M⁻¹ * W * A * Wᵀ * M⁻¹ - M = 0 := by
      have h2 := congrArg (τ • ·) hM0
      simpa [rhsM, smul_smul, mul_inv_cancel₀ hτ] using h2
    exact sub_eq_zero.mp h1
  have hWW : W * Wᵀ * M⁻¹ = M := by rwa [hWA] at hMA
  refine ⟨?_, ?_⟩
  · rw [hWA, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv M hdet, Matrix.one_mul]
  · calc
      (M⁻¹ * W) * (M⁻¹ * W)ᵀ = M⁻¹ * (W * Wᵀ * M⁻¹) := by
        simp only [Matrix.transpose_mul, hMinvT, Matrix.mul_assoc]
      _ = M⁻¹ * M := by rw [hWW]
      _ = 1 := hMinvM

theorem filter_rows_mem_topSpace {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.IsHermitian) {F : Matrix (Fin k) (Fin n) ℝ}
    (hFA : F * A = M * F) {c : ℝ}
    (hgap : (M - c • (1 : Matrix (Fin k) (Fin k) ℝ)).PosDef) (i : Fin k) :
    F i ∈ topSpace A c := by
  classical
  have hAT : Aᵀ = A := (Matrix.isHermitian_iff_isSymm.mp hA).eq
  have hMT : Mᵀ = M := (Matrix.isHermitian_iff_isSymm.mp hM).eq
  set U : Matrix (Fin k) (Fin k) ℝ := (hM.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ) with hU
  have hUU : U * Uᵀ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hM.eigenvectorUnitary.2
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hrow : ∀ j, (Uᵀ * F) j ∈ topSpace A c := by
    intro j
    set v : Fin k → ℝ := ⇑(hM.eigenvectorBasis j) with hv
    have hGj : (Uᵀ * F) j = v ᵥ* F := by
      rw [Matrix.mul_apply_eq_vecMul]
      rfl
    have hMv : M *ᵥ v = hM.eigenvalues j • v := hM.mulVec_eigenvectorBasis j
    rw [hGj]
    by_cases hz : v ᵥ* F = 0
    · rw [hz]; exact Submodule.zero_mem _
    have hv0 : v ≠ 0 := by
      intro h
      exact hz (by rw [h, Matrix.zero_vecMul])
    have hlt : c < hM.eigenvalues j := by
      have hp := hgap.dotProduct_mulVec_pos hv0
      have hs : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg (fun l _ => mul_self_nonneg (v l))
      have he : star v ⬝ᵥ ((M - c • (1 : Matrix (Fin k) (Fin k) ℝ)) *ᵥ v) =
          (hM.eigenvalues j - c) * (v ⬝ᵥ v) := by
        rw [star_trivial, Matrix.sub_mulVec, hMv, Matrix.smul_mulVec, Matrix.one_mulVec,
          ← sub_smul, dotProduct_smul, smul_eq_mul]
      rw [he] at hp
      by_contra hle
      have h := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (not_lt.mp hle)) hs
      linarith
    have heig : v ᵥ* F ∈ Module.End.eigenspace (Matrix.toLin' A) (hM.eigenvalues j) := by
      rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
      calc A *ᵥ (v ᵥ* F) = Aᵀ *ᵥ (v ᵥ* F) := by rw [hAT]
        _ = (v ᵥ* F) ᵥ* A := Matrix.mulVec_transpose A _
        _ = v ᵥ* (F * A) := Matrix.vecMul_vecMul _ _ _
        _ = v ᵥ* (M * F) := by rw [hFA]
        _ = (v ᵥ* M) ᵥ* F := (Matrix.vecMul_vecMul _ _ _).symm
        _ = (v ᵥ* Mᵀ) ᵥ* F := by rw [hMT]
        _ = (M *ᵥ v) ᵥ* F := by rw [Matrix.vecMul_transpose]
        _ = hM.eigenvalues j • (v ᵥ* F) := by rw [hMv, Matrix.smul_vecMul]
    exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem hlt heig)
  have hF : F = U * (Uᵀ * F) := by rw [← Matrix.mul_assoc, hUU, Matrix.one_mul]
  have hsum : F i = ∑ j, U i j • (Uᵀ * F) j := by
    funext l
    refine (congrFun (congrFun hF i) l).trans ?_
    rw [Matrix.mul_apply, Finset.sum_apply]
    rfl
  rw [hsum]
  exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (hrow j))

theorem span_rows_eq_topSpace {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.IsHermitian) {F : Matrix (Fin k) (Fin n) ℝ}
    (hFA : F * A = M * F) (hFF : F * Fᵀ = 1) {c : ℝ}
    (hgap : (M - c • (1 : Matrix (Fin k) (Fin k) ℝ)).PosDef)
    (hc : Module.finrank ℝ (topSpace A c) = k) :
    Submodule.span ℝ (Set.range fun i => F i) = topSpace A c := by
  have hle : Submodule.span ℝ (Set.range fun i => F i) ≤ topSpace A c :=
    Submodule.span_le.mpr (by
      rintro _ ⟨i, rfl⟩
      exact filter_rows_mem_topSpace hA hM hFA hgap i)
  have hli : LinearIndependent ℝ (fun i => F i) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h1 : g ᵥ* F = 0 := by
      rw [← hg]
      funext l
      simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
    have h2 : g = 0 := by
      calc g = g ᵥ* (1 : Matrix (Fin k) (Fin k) ℝ) := (Matrix.vecMul_one g).symm
        _ = (g ᵥ* F) ᵥ* Fᵀ := by rw [Matrix.vecMul_vecMul, hFF]
        _ = 0 := by rw [h1, Matrix.zero_vecMul]
    exact congrFun h2 i
  have hfr : Module.finrank ℝ (Submodule.span ℝ (Set.range fun i => F i)) = k := by
    simpa using finrank_span_eq_card hli
  exact Submodule.eq_of_le_of_finrank_eq hle (hfr.trans hc.symm)

theorem endgame {τ : ℝ} (hτ : 0 < τ) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {c : ℝ} (hc : Module.finrank ℝ (topSpace A c) = k)
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ} (sol : IsSolution τ A W M)
    {Wst : Fin k → Fin n → ℝ} {Mst : Fin k → Fin k → ℝ}
    (hlim : Tendsto (fun t => (W t, M t)) atTop (𝓝 (Wst, Mst)))
    (hpd : (Matrix.of Mst).PosDef)
    (hgap : (Matrix.of Mst - c • (1 : Matrix (Fin k) (Fin k) ℝ)).PosDef) :
    rhsW A (Matrix.of Wst) (Matrix.of Mst) = 0 ∧
    rhsM τ A (Matrix.of Wst) (Matrix.of Mst) = 0 ∧
    ((Matrix.of Mst)⁻¹ * Matrix.of Wst) * ((Matrix.of Mst)⁻¹ * Matrix.of Wst)ᵀ = 1 ∧
    Submodule.span ℝ (Set.range fun i => ((Matrix.of Mst)⁻¹ * Matrix.of Wst) i) =
      topSpace A c := by
  obtain ⟨e1, e2⟩ := limit_is_equilibrium sol hlim hpd
  obtain ⟨hFA, hFF⟩ := equilibrium_filter hτ.ne' hpd e1 e2
  exact ⟨e1, e2, hFF, span_rows_eq_topSpace hA hpd.isHermitian hFA hFF hgap hc⟩

abbrev Init (k n : ℕ) : Type := (Fin k → Fin n → ℝ) × (UT k → ℝ)

def HasFloor (M : ℝ → Fin k → Fin k → ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ T : ℝ, 0 ≤ T ∧
    ∀ t : ℝ, T ≤ t → (Matrix.of (M t) - ε • (1 : Matrix (Fin k) (Fin k) ℝ)).PosSemidef

def Persistence : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k < n →
  ∀ A : Matrix (Fin n) (Fin n) ℝ, A.PosDef →
  ∀ c : ℝ, Module.finrank ℝ (topSpace A c) = k →
  ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 →
  ∃ Z : Set (Init k n), volume Z = 0 ∧
    ∀ W₀ : Fin k → Fin n → ℝ, ∀ u : UT k → ℝ, (W₀, u) ∉ Z → (symOf u).PosDef →
    ∀ W : ℝ → Fin k → Fin n → ℝ, ∀ M : ℝ → Fin k → Fin k → ℝ,
      IsSolution τ A W M → W 0 = W₀ → Matrix.of (M 0) = symOf u → HasFloor M

def InteriorConvergence : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k < n →
  ∀ A : Matrix (Fin n) (Fin n) ℝ, A.PosDef →
  ∀ c : ℝ, Module.finrank ℝ (topSpace A c) = k →
  ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 →
  ∀ W : ℝ → Fin k → Fin n → ℝ, ∀ M : ℝ → Fin k → Fin k → ℝ,
    IsSolution τ A W M → HasFloor M →
    ∃ Wst : Fin k → Fin n → ℝ, ∃ Mst : Fin k → Fin k → ℝ,
      Tendsto (fun t => (W t, M t)) atTop (𝓝 (Wst, Mst)) ∧ (Matrix.of Mst).PosDef

def SaddleAvoidance : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k < n →
  ∀ A : Matrix (Fin n) (Fin n) ℝ, A.PosDef →
  ∀ c : ℝ, Module.finrank ℝ (topSpace A c) = k →
  ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 →
  ∃ Z : Set (Init k n), volume Z = 0 ∧
    ∀ W₀ : Fin k → Fin n → ℝ, ∀ u : UT k → ℝ, (W₀, u) ∉ Z → (symOf u).PosDef →
    ∀ W : ℝ → Fin k → Fin n → ℝ, ∀ M : ℝ → Fin k → Fin k → ℝ,
      IsSolution τ A W M → W 0 = W₀ → Matrix.of (M 0) = symOf u →
      ∀ Wst : Fin k → Fin n → ℝ, ∀ Mst : Fin k → Fin k → ℝ,
        Tendsto (fun t => (W t, M t)) atTop (𝓝 (Wst, Mst)) → (Matrix.of Mst).PosDef →
        (Matrix.of Mst - c • (1 : Matrix (Fin k) (Fin k) ℝ)).PosDef

theorem main_of_parts (h1 : Persistence) (h2 : InteriorConvergence) (h3 : SaddleAvoidance) :
    type_of% @OMA.S_aist_hebbian_antihebbian_global_stability.main := by
  intro n k hk hkn A hA c hc τ hτ hτ2
  obtain ⟨Z₁, hZ₁, p⟩ := h1 n k hk hkn A hA c hc τ hτ hτ2
  obtain ⟨Z₂, hZ₂, s⟩ := h3 n k hk hkn A hA c hc τ hτ hτ2
  refine ⟨Z₁ ∪ Z₂, measure_union_null hZ₁ hZ₂, ?_⟩
  intro W₀ u hu hpd W M sol hW hM
  have hu₁ : (W₀, u) ∉ Z₁ := fun h => hu (Or.inl h)
  have hu₂ : (W₀, u) ∉ Z₂ := fun h => hu (Or.inr h)
  obtain ⟨Wst, Mst, hlim, hMst⟩ :=
    h2 n k hk hkn A hA c hc τ hτ hτ2 W M sol (p W₀ u hu₁ hpd W M sol hW hM)
  have hgap := s W₀ u hu₂ hpd W M sol hW hM Wst Mst hlim hMst
  obtain ⟨e1, e2, e3, e4⟩ := endgame hτ hA.isHermitian hc sol hlim hMst hgap
  exact ⟨Wst, Mst, hlim, hMst, e1, e2, e3, e4⟩

end ClaudeHebbianEndgame
end

section
namespace HebbianConditionalEscape

open Matrix Set Filter MeasureTheory ClaudeHebbianEndgame
open OMA.S_aist_hebbian_antihebbian_global_stability
open scoped Topology

variable {k n : ℕ} {τ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
  {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}

private theorem hasFloor_of_tail {ℓ : ℝ} (hτ : 0 < τ) (hℓ : 0 < ℓ)
    (sol : IsSolution τ A W M) (hf : HebbianClosedPersistence.TailFloor τ ℓ M) : HasFloor M := by
  obtain ⟨T,hT,hr⟩ := hf
  let b := 2*τ*ℓ*(1-Real.exp (-1))
  have hb : 0 < b := mul_pos (by positivity) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))
  refine ⟨b,hb,T+τ,by linarith,?_⟩
  intro t ht
  have ht' : T ≤ t := by linarith
  apply PosSemidef.of_dotProduct_mulVec_nonneg
    ((sol t (hT.trans ht')).1.isHermitian.sub (isHermitian_one.smul (by exact star_trivial _)))
  intro v
  have he : Real.exp (-(t-T)/τ) ≤ Real.exp (-1) :=
    Real.exp_le_exp.mpr ((div_le_iff₀ hτ).mpr (by linarith))
  have hb' : b ≤ 2*τ*ℓ*(1-Real.exp (-(t-T)/τ)) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left he 1) (by positivity)
  have hn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  simpa only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] using
    (mul_le_mul_of_nonneg_right hb' hn).trans (hr t ht' v)

private theorem inverse_eigenvalue_le_trace {N : Matrix (Fin k) (Fin k) ℝ} (hp : N.PosDef)
    (i : Fin k) : (hp.isHermitian.eigenvalues i)⁻¹ ≤ N⁻¹.trace := by
  let v : Fin k → ℝ := hp.isHermitian.eigenvectorBasis i
  let μ := hp.isHermitian.eigenvalues i
  have hv : v ≠ 0 := by simpa [v] using hp.isHermitian.eigenvectorBasis.orthonormal.ne_zero i
  have he : N *ᵥ v = μ • v := hp.isHermitian.mulVec_eigenvectorBasis i
  have hμ : 0 < μ := hp.eigenvalues_pos i
  have hinv : N⁻¹ *ᵥ v = μ⁻¹ • v := by
    calc
      N⁻¹ *ᵥ v = μ⁻¹ • (N⁻¹ *ᵥ (μ • v)) := by rw [Matrix.mulVec_smul,inv_smul_smul₀ hμ.ne']
      _ = μ⁻¹ • v := by rw [← he, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit), Matrix.one_mulVec]
  have hev : Module.End.HasEigenvector (Matrix.toLin' N⁻¹) μ⁻¹ v :=
    ⟨Module.End.mem_eigenspace_iff.mpr hinv,hv⟩
  have hmem := (Module.End.hasEigenvalue_of_hasEigenvector hev).mem_spectrum
  change _ ∈ spectrum ℝ (Matrix.toLinAlgEquiv' N⁻¹) at hmem
  rw [AlgEquiv.spectrum_eq,hp.inv.isHermitian.spectrum_real_eq_range_eigenvalues] at hmem
  obtain ⟨j,hj⟩ := hmem
  rw [hp.inv.isHermitian.trace_eq_sum_eigenvalues]
  change μ⁻¹ ≤ _
  rw [← hj]
  exact Finset.single_le_sum (fun l _ => (hp.inv.eigenvalues_pos l).le) (Finset.mem_univ j)

theorem inverse_trace_exponential (hk : 0 < k) (hτ : 0 < τ) (hhalf : τ ≤ 1/2)
    (hA : A.PosDef) (sol : IsSolution τ A W M) (hbad : ¬HasFloor M) :
    ∃ c > 0, ∀ t ≥ 0, c*Real.exp (2*t) ≤ (Matrix.of (M t))⁻¹.trace := by
  obtain ⟨ℓ,hℓ,hAlo⟩ := HebbianEigenvolumePersistence.exists_positive_floor hA
  rcases HebbianSpectralPersistence.spectral_dichotomy hk hτ hhalf hA sol hℓ hAlo with hf | ⟨D,hD,hd⟩
  · exact (hbad (hasFloor_of_tail hτ hℓ sol hf)).elim
  have hD' : 0 < D+1 := by linarith
  refine ⟨(D+1)⁻¹,inv_pos.mpr hD',fun t ht => ?_⟩
  obtain ⟨i,_,hi⟩ := hd t ht
  have hp := (sol t ht).1
  have hl : hp.isHermitian.eigenvalues i ≤ (D+1)*Real.exp (-2*t) := by
    exact hi.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  have hbase := inv_anti₀ (hp.eigenvalues_pos i) hl
  apply le_trans _ ((inverse_eigenvalue_le_trace hp i))
  rw [_root_.mul_inv_rev, ← Real.exp_neg, show -(-2*t)=2*t by ring, mul_comm] at hbase
  exact hbase

theorem continuousOn_inverse_trace (sol : IsSolution τ A W M) :
    ContinuousOn (fun t => (Matrix.of (M t))⁻¹.trace) (Ici 0) := by
  intro t ht
  have hm : ContinuousWithinAt (fun s => Matrix.of (M s)) (Ici 0) t := (sol t ht).2.2.continuousWithinAt
  have hi : ContinuousAt (fun X : Matrix (Fin k) (Fin k) ℝ => X⁻¹) (Matrix.of (M t)) :=
    continuousAt_matrix_inv _ (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (sol t ht).1.det_pos.ne')
  have hh : ContinuousWithinAt (fun u => (Matrix.of (M u))⁻¹) (Ici 0) t :=
    hi.comp_continuousWithinAt (f := fun u => Matrix.of (M u)) hm
  exact (show Continuous (fun D : Matrix (Fin k) (Fin k) ℝ => D.trace) from
    continuous_id.matrix_trace).continuousAt.comp_continuousWithinAt (f := fun u => (Matrix.of (M u))⁻¹) hh

theorem inverse_trace_average (hk : 0 < k) (hτ : 0 < τ) (hhalf : τ ≤ 1/2)
    (hA : A.PosDef) (sol : IsSolution τ A W M) (hbad : ¬HasFloor M) :
    Tendsto (fun t : ℝ => (∫ u in 0..t, (Matrix.of (M u))⁻¹.trace)/t) atTop atTop := by
  obtain ⟨c,hc,hlo⟩ := inverse_trace_exponential hk hτ hhalf hA sol hbad
  apply tendsto_atTop_mono' atTop _ (tendsto_id.const_mul_atTop hc)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  apply (le_div_iff₀ ht).mpr
  have hl (u : ℝ) (hu : u ∈ Icc 0 t) : (2*c)*u ≤ (Matrix.of (M u))⁻¹.trace := by
    apply le_trans _ (hlo u hu.1)
    nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*u)) hc.le]
  have hi := intervalIntegral.integral_mono_on ht.le
    ((continuous_const.mul continuous_id).intervalIntegrable (μ:=volume) 0 t)
    ((continuousOn_inverse_trace sol).mono Icc_subset_Ici_self |>.intervalIntegrable_of_Icc ht.le) hl
  change (∫ u in 0..t, (2*c)*u) ≤ _ at hi
  change c*t*t ≤ _
  rw [intervalIntegral.integral_const_mul,integral_id] at hi
  norm_num at hi
  linarith

theorem exp_integral_escape (hk : 0 < k) (hτ : 0 < τ) (hhalf : τ ≤ 1/2)
    (hA : A.PosDef) (sol : IsSolution τ A W M) (hbad : ¬HasFloor M)
    {g : ℝ} (hg : 0 < g) (d : ℝ) :
    Tendsto (fun t : ℝ => Real.exp (-d*t+g*(∫ u in 0..t, (Matrix.of (M u))⁻¹.trace))) atTop atTop := by
  have h := (inverse_trace_average hk hτ hhalf hA sol hbad).const_mul_atTop hg
  apply Real.tendsto_exp_atTop.comp
  apply tendsto_atTop_mono' atTop _ tendsto_id
  filter_upwards [h.eventually_ge_atTop (d+1),eventually_gt_atTop (0:ℝ)] with t ht ht0
  change d+1 ≤ g*((∫ u in 0..t, (Matrix.of (M u))⁻¹.trace)/t) at ht
  rw [← mul_div_assoc,le_div_iff₀ ht0] at ht
  change t ≤ _
  linarith

end HebbianConditionalEscape
end

section
namespace HebbianConditionalIntegratedGain

open Set Filter Matrix MeasureTheory
open HebbianPhysicalPullback (State)
open HebbianConditionalCoordinates (Index EndState weightMatrix)
open OMA.S_aist_hebbian_antihebbian_global_stability
open scoped Topology Matrix.Norms.Elementwise
variable {k n : ℕ}
abbrev Sq (k n : ℕ) := Matrix (Index k n) (Index k n) ℝ

theorem finite_gain {T ℓ : ℝ} (hT : 0 ≤ T) (hℓ : 0 ≤ ℓ) {H : ℝ → ℝ}
    (hH : ContinuousOn H (Icc 0 T)) {J : ℝ → EndState k n} {G V B : ℝ → Sq k n}
    (hinit : (G 0).det=1)
    (hw : ∀ t ∈ Icc 0 T, (G t).PosDef ∧
      ((weightMatrix (J t))ᵀ*weightMatrix (J t)-G t).PosSemidef ∧
      (∀ i j, HasDerivWithinAt (fun s => G s i j) (V t i j) (Icc 0 T) t) ∧
      (V t+(4:ℝ) • G t-(4*ℓ) • ((B t*weightMatrix (J t))ᵀ*(B t*weightMatrix (J t)))).PosSemidef ∧
      ((n:ℝ)-k)*H t ≤ ((B t)ᵀ*B t).trace) :
    Real.exp (-(2*(k:ℝ)*n)*T+(2*ℓ*((n:ℝ)-k))*(∫ t in 0..T, H t)) ≤
      |(weightMatrix (J T)).det| := by
  let g := 2*ℓ*((n:ℝ)-k)
  let d := 2*(k:ℝ)*n
  let q (t : ℝ) := g * H t-d
  have hi : ContinuousOn q (Icc 0 T) := (continuousOn_const.mul hH).sub continuousOn_const
  have hg := HebbianConditionalGramDerivative.finite_time_det_lower hT hℓ hinit
    (fun t ht => (hw t ht).1) (fun t ht => (hw t ht).2.1)
    (fun t ht => (hw t ht).2.2.1) (fun t ht => (hw t ht).2.2.2.1)
    (q:=q) hi.integrableOn_Icc (fun t ht => by
      have h := mul_le_mul_of_nonneg_left (hw t (Ioo_subset_Icc_self ht)).2.2.2.2
        (show 0 ≤ 4*ℓ by positivity)
      simp only [Index,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
      dsimp only [q,g,d]
      linarith only [h])
  have hint : IntervalIntegrable H volume 0 T :=
    (hH.mono (by rw [uIcc_of_le hT])).intervalIntegrable
  have he : (∫ t in 0..T, q t) = -d*T+g*(∫ t in 0..T,H t) := by
    dsimp only [q]
    rw [intervalIntegral.integral_sub (hint.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    ring
  rw [he] at hg
  exact hg

theorem growth_of_windows {τ ℓ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hk : 0 < k) (hkn : k < n) (hℓ : 0 < ℓ) (hτ : 0 < τ) (hhalf : τ ≤ 1/2) (hA : A.PosDef)
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ} (sol : IsSolution τ A W M)
    (hbad : ¬ClaudeHebbianEndgame.HasFloor M) (J : ℕ → ℝ → EndState k n)
    (hb : ∀ m : ℕ, Real.exp (-(2*(k:ℝ)*n)*(m:ℝ)+(2*ℓ*((n:ℝ)-k))*
      (∫ t in (0:ℝ)..(m:ℝ), (Matrix.of (M t))⁻¹.trace)) ≤ |(weightMatrix (J m m)).det|) :
    Tendsto (fun m : ℕ => |(weightMatrix (J m m)).det|) atTop atTop := by
  have hnk : 0 < (n:ℝ)-k := sub_pos.mpr (by exact_mod_cast hkn)
  have hh := HebbianConditionalEscape.exp_integral_escape hk hτ hhalf hA sol hbad
    (g:=2*ℓ*((n:ℝ)-k)) (by positivity) (2*(k:ℝ)*n)
  exact tendsto_atTop_mono' atTop (Eventually.of_forall hb) (hh.comp tendsto_natCast_atTop_atTop)

end HebbianConditionalIntegratedGain
end

section
namespace HebbianPhysicalWindow

open Matrix Set Metric Filter
open scoped Topology NNReal Matrix.Norms.Elementwise
open HebbianPhysicalPullback (State upper state field)
open HebbianEndpointSecant (Mat)
open HebbianEndpointTube (tube)
open OMA.S_aist_hebbian_antihebbian_global_stability (symOf IsSolution)

section Trapped
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def staying (φ : E → ℝ → E) (r : ℝ≥0) (D : Set E) (T : ℝ) : Set E :=
  {x | x ∈ closedBall 0 r ∧ ∀ t ∈ Icc 0 T, φ x t ∈ D}

private theorem compact_staying {r : ℝ≥0} {D : Set E} (hD : IsClosed D) {T : ℝ}
    {φ : E → ℝ → E} (hφ : ContinuousOn φ.uncurry (closedBall 0 r ×ˢ Icc 0 T)) :
    IsCompact (staying φ r D T) := by
  let B : Set E := closedBall 0 r
  have ht (t : Icc 0 T) : IsClosed (B ∩ (fun x => φ x t) ⁻¹' D) := by
    apply ContinuousOn.preimage_isClosed_of_isClosed _ isClosed_closedBall hD
    exact hφ.comp (continuous_id.prodMk continuous_const).continuousOn (fun x hx => ⟨hx,t.2⟩)
  have he : staying φ r D T = B ∩ ⋂ t : Icc 0 T, (B ∩ (fun x => φ x t) ⁻¹' D) := by
    ext x
    constructor
    · rintro ⟨hx,hstay⟩
      exact ⟨hx,mem_iInter.mpr fun t => ⟨hx,hstay t t.2⟩⟩
    · rintro ⟨hx,hstay⟩
      exact ⟨hx,fun t h => (mem_iInter.mp hstay ⟨t,h⟩).2⟩
  rw [he]
  exact (isCompact_closedBall _ _).inter_right (isClosed_iInter ht)

omit [FiniteDimensional ℝ E] in
private theorem unique_cutoff {F : E → E} {L : ℝ≥0} (hL : LipschitzWith L F)
    {f g : ℝ → E} {T : ℝ}
    (hf : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (F (f t)) (Icc 0 T) t)
    (hg : ∀ t ∈ Icc 0 T, HasDerivWithinAt g (F (g t)) (Icc 0 T) t)
    (h0 : f 0 = g 0) : EqOn f g (Icc 0 T) := by
  have hright {u : ℝ → E} (h : ∀ t ∈ Icc 0 T, HasDerivWithinAt u (F (u t)) (Icc 0 T) t)
      (t) (ht : t ∈ Ico 0 T) : HasDerivWithinAt u (F (u t)) (Ici t) t := by
    apply (h t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)] with s hs hs'
    exact ⟨ht.1.trans hs,hs'.le⟩
  exact ODE_solution_unique_of_mem_Icc_right (s:=fun _ => univ) (v:=fun _ => F)
    (fun _ _ => hL.lipschitzOnWith) (fun t ht => (hf t ht).continuousWithinAt)
    (hright hf) (fun _ _ => mem_univ _) (fun t ht => (hg t ht).continuousWithinAt)
    (hright hg) (fun _ _ => mem_univ _) h0

theorem retained_family {T : ℝ} (hT : 0 ≤ T) (r : ℝ≥0) {D U : Set E}
    (hD : IsCompact D) (hU : IsOpen U) (hsub : D ⊆ U) {F : E → E} (hF : ContDiffOn ℝ 1 F U) :
    ∃ φ : E → ℝ → E, IsCompact (staying φ r D T) ∧
      ContinuousOn φ.uncurry (staying φ r D T ×ˢ Icc 0 T) ∧
      (∀ x ∈ staying φ r D T, φ x 0 = x ∧ ∀ t ∈ Icc 0 T,
        HasDerivWithinAt (φ x) (F (φ x t)) (Icc 0 T) t) ∧
      ∀ g : ℝ → E, g 0 ∈ closedBall 0 r → (∀ t ∈ Icc 0 T, g t ∈ D) →
        (∀ t ∈ Icc 0 T, HasDerivWithinAt g (F (g t)) (Icc 0 T) t) →
        g 0 ∈ staying φ r D T ∧ EqOn g (φ (g 0)) (Icc 0 T) := by
  have hex : ∃ G : E → E, ContDiff ℝ 1 G ∧ HasCompactSupport G ∧ EqOn G F D := by
    by_cases hn : D.Nonempty
    · obtain ⟨χ,hχ,hc,hχU,_,h1⟩ := HebbianCutoffPatch.scalar_cutoff hD hn hU hsub
      obtain ⟨hd,hs⟩ := HebbianCutoffPatch.smooth_cutoff_field hU hF hχ hc hχU
      exact ⟨_,hd,hs,fun x hx => by simp only [h1 x hx,one_smul]⟩
    · exact ⟨0,contDiff_const,HasCompactSupport.zero,fun _ hx => (hn ⟨_,hx⟩).elim⟩
  obtain ⟨G,hG,hc,hGF⟩ := hex
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hG (by decide)
  obtain ⟨f,hpath,hcont⟩ := HebbianCutoffFlow.smooth_family hT (0:E) r hG hc
  let φ (x : E) (t : ℝ) := f (x,t)
  have hj : ContinuousOn φ.uncurry (closedBall 0 r ×ˢ Icc 0 T) := hcont
  have hs : staying φ r D T ⊆ closedBall 0 r := fun _ hx => hx.1
  refine ⟨φ,compact_staying hD.isClosed hj,hj.mono (Set.prod_mono hs Subset.rfl),?_,?_⟩
  · intro x hx
    obtain ⟨h0,hd⟩ := hpath x hx.1
    exact ⟨h0,fun t ht => (hd t ht).congr_deriv (hGF (hx.2 t ht))⟩
  · intro g hg0 hstay hg
    obtain ⟨h0,hd⟩ := hpath (g 0) hg0
    have he := unique_cutoff hL (f:=g) (g:=φ (g 0))
      (fun t ht => (hg t ht).congr_deriv (hGF (hstay t ht)).symm) hd h0.symm
    exact ⟨⟨hg0,fun t ht => he ht ▸ hstay t ht⟩,he⟩

end Trapped

variable {k n : ℕ} {τ T ε : ℝ} {A : Mat n n}
  {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}

private theorem unpack {Y : Mat k k} (h : Y.IsHermitian) : symOf (upper Y) = Y := by
  ext i j
  by_cases hij : i ≤ j
  · simp [symOf,upper,hij]
  · simpa [symOf,upper,hij] using congrFun (congrFun (Matrix.isHermitian_iff_isSymm.mp h).eq i) j

theorem packed_deriv (sol : IsSolution τ A W M) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (state W M) (field τ A (state W M t)) (Icc 0 T) t := by
  obtain ⟨hpos,hw,hm⟩ := sol t ht.1
  unfold field state
  simp only [unpack hpos.isHermitian]
  apply (hw.mono Icc_subset_Ici_self).prodMk
  apply hasDerivWithinAt_pi.mpr
  intro ij
  exact (hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp hm ij.1.1) ij.1.2).mono Icc_subset_Ici_self

theorem official_in_tube (hτ : 0 < τ) (hA : A.PosDef) (hε : 0 < ε)
    (sol : IsSolution τ A W M) {R : ℝ≥0}
    (hsize : ∀ t ∈ Icc 0 T, ‖state W M t‖ ≤ R)
    (hfloor : ∀ v, ε*(v ⬝ᵥ v) ≤ v ⬝ᵥ (Matrix.of (M 0) *ᵥ v))
    {t : ℝ} (ht : t ∈ Icc 0 T) : state W M t ∈ tube R (Real.exp (-T/τ)*ε) := by
  refine ⟨by simpa only [mem_closedBall,dist_zero_right] using hsize t ht,mem_iInter.mpr fun v => ?_⟩
  change _ ≤ v ⬝ᵥ (symOf (upper (Matrix.of (M t))) *ᵥ v)
  rw [unpack (sol t ht.1).1.isHermitian]
  have h := HebbianGlobalBounds.M_exp_lower_bound hτ hA sol v ht.1
  simp only [star_trivial] at h
  have he : Real.exp (-T/τ) ≤ Real.exp (-t/τ) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg ht.2) hτ.le)
  have hv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  calc Real.exp (-T/τ)*ε*(v ⬝ᵥ v) = Real.exp (-T/τ)*(ε*(v ⬝ᵥ v)) := mul_assoc _ _ _
    _ ≤ Real.exp (-t/τ)*(ε*(v ⬝ᵥ v)) := mul_le_mul_of_nonneg_right he (mul_nonneg hε.le hv)
    _ ≤ _ := (mul_le_mul_of_nonneg_left (hfloor v) (Real.exp_pos _).le).trans h

theorem window (hτ : 0 < τ) (hA : A.PosDef) (hT : 0 ≤ T) (hε : 0 < ε) (R : ℝ≥0) :
    let D := tube (k:=k) (n:=n) R (Real.exp (-T/τ)*ε)
    ∃ φ : State k n → ℝ → State k n, IsCompact (staying φ R D T) ∧
      ContinuousOn φ.uncurry (staying φ R D T ×ˢ Icc 0 T) ∧
      (∀ x ∈ staying φ R D T, φ x 0 = x ∧ ∀ t ∈ Icc 0 T, (symOf (φ x t).2).PosDef ∧
        ‖φ x t‖ ≤ R ∧ HasDerivWithinAt (φ x) (field τ A (φ x t)) (Icc 0 T) t) ∧
      ∀ (W : ℝ → Fin k → Fin n → ℝ) (M : ℝ → Fin k → Fin k → ℝ),
        IsSolution τ A W M → (∀ t ∈ Icc 0 T, ‖state W M t‖ ≤ R) →
          (∀ v, ε*(v ⬝ᵥ v) ≤ v ⬝ᵥ (Matrix.of (M 0) *ᵥ v)) →
          state W M 0 ∈ staying φ R D T ∧ EqOn (state W M) (φ (state W M 0)) (Icc 0 T) := by
  intro D
  have he : 0 < Real.exp (-T/τ)*ε := mul_pos (Real.exp_pos _) hε
  have hcont : Continuous (fun x : State k n => symOf x.2) := by
    apply continuous_matrix
    intro i j
    by_cases hij : i ≤ j <;> simp only [symOf,Matrix.of_apply,hij,reduceDIte] <;> fun_prop
  have ho : IsOpen {x : State k n | IsUnit (symOf x.2)} := by
    have hset : {x : State k n | IsUnit (symOf x.2)} = {x | (symOf x.2).det ≠ 0} :=
      Set.ext fun x => (Matrix.isUnit_iff_isUnit_det _).trans isUnit_iff_ne_zero
    rw [hset]
    exact isOpen_ne_fun hcont.matrix_det continuous_const
  obtain ⟨φ,hK,hj,hd,hm⟩ := retained_family hT R (HebbianEndpointTube.compact_tube _ _) ho
    (fun _ hx => (HebbianEndpointTube.positive_on_tube he hx).isUnit)
    (HebbianPhysicalTimeDerivative.smooth_field τ A)
  refine ⟨φ,hK,hj,?_,?_⟩
  · intro x hx
    exact ⟨(hd x hx).1,fun t ht => ⟨HebbianEndpointTube.positive_on_tube he (hx.2 t ht),
      by simpa only [mem_closedBall,dist_zero_right] using (hx.2 t ht).1,(hd x hx).2 t ht⟩⟩
  · intro W M sol hsize hfloor
    exact hm _ (by simpa only [mem_closedBall,dist_zero_right] using hsize 0 ⟨le_rfl,hT⟩)
      (fun _ ht => official_in_tube hτ hA hε sol hsize hfloor ht) (fun _ => packed_deriv sol)

end HebbianPhysicalWindow
end

section
namespace HebbianConditionalArea

open Set Filter MeasureTheory MeasureTheory.Measure
open scoped ENNReal Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [IsAddHaarMeasure μ]

theorem bounded_image_null {S : ℕ → Set E} {D B : Set E}
    {F : ℕ → E → E} {J : ℕ → E → E →L[ℝ] E}
    (hS : ∀ n, MeasurableSet (S n)) (hD : μ D ≠ ∞)
    (hf : ∀ n, ∀ x ∈ S n, HasFDerivWithinAt (F n) (J n x) (S n) x)
    (hi : ∀ n, InjOn (F n) (S n)) (himg : ∀ n, F n '' S n ⊆ D)
    (hbad : ∀ x ∈ B, (∀ᶠ n in atTop, x ∈ S n) ∧
      Tendsto (fun n : ℕ => |(J n x).det|) atTop atTop) : μ B = 0 := by
  let g (n : ℕ) := (S n).indicator (fun x => ENNReal.ofReal |(J n x).det|)
  have hg (n : ℕ) : AEMeasurable (g n) μ := (aemeasurable_indicator_iff (hS n)).mpr
    (aemeasurable_ofReal_abs_det_fderivWithin μ (hS n) (hf n))
  let G (n : ℕ) := (hg n).mk (g n)
  have hG (n : ℕ) : Measurable (G n) := (hg n).measurable_mk
  have hbound (n : ℕ) : ∫⁻ x, G n x ∂μ ≤ μ D := by
    rw [lintegral_congr_ae (hg n).ae_eq_mk.symm]
    change ∫⁻ x, (S n).indicator _ x ∂μ ≤ _
    rw [lintegral_indicator (hS n), lintegral_abs_det_fderiv_eq_addHaar_image μ (hS n) (hf n) (hi n)]
    exact measure_mono (himg n)
  have hlim : ∀ᵐ x ∂μ, liminf (fun n => G n x) atTop < ∞ :=
    ae_lt_top (Measurable.liminf hG) (ne_top_of_le_ne_top hD
      ((lintegral_liminf_le hG).trans (liminf_le_of_frequently_le' (.of_forall hbound))))
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [hlim, ae_all_iff.mpr (fun n => (hg n).ae_eq_mk)] with x hfin heq
  intro hx
  obtain ⟨hstay,hinf⟩ := hbad x hx
  have hev : ∀ᶠ n in atTop, ENNReal.ofReal |(J n x).det| = G n x := by
    filter_upwards [hstay] with n hn
    simpa only [g,Set.indicator_of_mem hn] using heq n
  have htop := ((ENNReal.tendsto_ofReal_atTop.comp hinf).congr' hev).liminf_eq
  exact hfin.ne htop

end HebbianConditionalArea
end

section
namespace HebbianConditionalSlice
open Matrix Set Filter HebbianConditionalEnergy
open OMA.S_aist_hebbian_antihebbian_global_stability
open HebbianEndpointSecant (Mat midpoint)
variable {k n : ℕ} {τ : ℝ} {A : Mat n n}
variable {W₁ W₂ : ℝ → Fin k → Fin n → ℝ} {M₁ M₂ : ℝ → Fin k → Fin k → ℝ}

private theorem product_difference (M N : Mat k k) (F H : Mat k n) :
    N*H-M*F = midpoint M N*(H-F)+(N-M)*midpoint F H := by
  simp only [HebbianEndpointSecant.midpoint,Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.sub_mul,
    Matrix.mul_sub,Matrix.mul_add]
  ext i j
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring

def withinAt (τ : ℝ) (A : Mat n n) (W : ℝ → Fin k → Fin n → ℝ)
    (M : ℝ → Fin k → Fin k → ℝ) (I : Set ℝ) (t : ℝ) : Prop :=
  (Matrix.of (M t)).PosDef ∧
    HasDerivWithinAt W (Matrix.of.symm (rhsW A (Matrix.of (W t)) (Matrix.of (M t)))) I t ∧
    HasDerivWithinAt M (Matrix.of.symm (rhsM τ A (Matrix.of (W t)) (Matrix.of (M t)))) I t

theorem weighted_energy_rate_at (hτ : 0 < τ) (hhalf : τ ≤ 1/2) (hA : A.PosDef)
    {I : Set ℝ} {t : ℝ} (h₁ : withinAt τ A W₁ M₁ I t) (h₂ : withinAt τ A W₂ M₂ I t) :
    ∃ b : ℝ, 0 ≤ b ∧ HasDerivWithinAt
      (fun u => Real.exp (4*u)*energy τ (Matrix.of (W₂ u)-Matrix.of (W₁ u))
        (Matrix.of (M₂ u)-Matrix.of (M₁ u))) b I t := by
  let X (u : ℝ) := Matrix.of (W₂ u)-Matrix.of (W₁ u)
  let Y (u : ℝ) := Matrix.of (M₂ u)-Matrix.of (M₁ u)
  let B₁ := Matrix.of (W₁ t)
  let B₂ := Matrix.of (W₂ t)
  let N₁ := Matrix.of (M₁ t)
  let N₂ := Matrix.of (M₂ t)
  let F₁ := N₁⁻¹*B₁
  let F₂ := N₂⁻¹*B₂
  let D := F₂-F₁
  let F := midpoint F₁ F₂
  let B := midpoint N₁ N₂
  let V := (2:ℝ) • (D*A-X t)
  let U := τ⁻¹ • (D*A*Fᵀ+F*A*Dᵀ-Y t)
  have hp₁ : N₁.PosDef := h₁.1
  have hp₂ : N₂.PosDef := h₂.1
  have hB : B.PosSemidef := (hp₁.posSemidef.add hp₂.posSemidef).smul (by norm_num : 0 ≤ (2:ℝ)⁻¹)
  have hY : (Y t).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp (hp₂.isHermitian.sub hp₁.isHermitian)
  have hX : X t = B*D+Y t*F := by
    have h := product_difference N₁ N₂ F₁ F₂
    rw [show N₁*F₁=B₁ by dsimp only [F₁]; rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hp₁.isUnit),Matrix.one_mul],
      show N₂*F₂=B₂ by dsimp only [F₂]; rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hp₂.isUnit),Matrix.one_mul]] at h
    exact h
  have hV : rhsW A B₂ N₂ - rhsW A B₁ N₁ = V := by
    simp only [rhsW,V,D,F₁,F₂,X,← smul_sub,Matrix.sub_mul]
    congr 1
    abel
  have hi₁ := (Matrix.isHermitian_iff_isSymm.mp hp₁.inv.isHermitian).eq
  have hi₂ := (Matrix.isHermitian_iff_isSymm.mp hp₂.inv.isHermitian).eq
  have hU : rhsM τ A B₂ N₂ - rhsM τ A B₁ N₁ = U := by
    have hh := HebbianEndpointSecant.gram_difference A F₁ F₂
    change τ⁻¹ • (_ - N₂) - τ⁻¹ • (_ - N₁) = τ⁻¹ • (_ - (N₂-N₁))
    rw [← smul_sub]
    congr 1
    change F₂*A*F₂ᵀ-F₁*A*F₁ᵀ = D*A*Fᵀ+F*A*Dᵀ at hh
    rw [← hh]
    simp only [F₁,F₂,Matrix.transpose_mul,hi₁,hi₂,Matrix.mul_assoc]
    abel
  have hdX := self_deriv (X:=X) (t:=t) V (K:=I) (fun i j => by
    rw [← hV]
    exact (hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp h₂.2.1 i) j).sub
      (hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp h₁.2.1 i) j))
  have hdY := self_deriv (X:=Y) (t:=t) U (K:=I) (fun i j => by
    rw [← hU]
    exact (hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp h₂.2.2 i) j).sub
      (hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp h₁.2.2 i) j))
  have hbal := energy_rate hτ (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian) hY hX
  have hd := (((hasDerivWithinAt_id t (I)).const_mul 4).exp).mul (hdX.sub (hdY.const_mul τ))
  let rhs := 4*(B*(D*A*Dᵀ)).trace+2*(1-2*τ)*pair (Y t) (Y t)
  have hn : 0 ≤ rhs := by
    dsimp [rhs]
    have := drive_nonneg hA.posSemidef hB D
    have := pair_self_nonneg (Y t)
    have hc : 0 ≤ 1-2*τ := by linarith
    positivity
  refine ⟨Real.exp (4*t)*rhs,mul_nonneg (Real.exp_pos _).le hn,hd.congr_deriv ?_⟩
  change 2*pair (X t) V-τ*(2*pair (Y t) U)+4*energy τ (X t) (Y t)=rhs at hbal
  change Real.exp (4*t)*(4*1)*(pair (X t) (X t)-τ*pair (Y t) (Y t))+
    Real.exp (4*t)*(2*pair (X t) V-τ*(2*pair (Y t) U)) = _
  rw [← hbal]
  unfold energy
  ring

end HebbianConditionalSlice
end

section
namespace HebbianConditionalTangent
open Matrix Set
open OMA.S_aist_hebbian_antihebbian_global_stability
open HebbianPhysicalPullback (State upper)
open HebbianEndpointSecant (Mat filterAt secant)
open HebbianPhysicalTimeDerivative (coeff)
open HebbianConditionalEnergy
variable {k n : ℕ}
open scoped Matrix.Norms.Elementwise

abbrev weights (v : State k n) : Mat k n := Matrix.of v.1
abbrev feedback (v : State k n) : Mat k k := symOf v.2
theorem entries {h : ℝ → State k n} {I : Set ℝ} {t : ℝ} {b : State k n}
    (hd : HasDerivWithinAt h b I t) :
    (∀ i j, HasDerivWithinAt (fun u => weights (h u) i j) (weights b i j) I t) ∧
    (∀ i j, HasDerivWithinAt (fun u => feedback (h u) i j) (feedback b i j) I t) := by
  refine ⟨fun i j => hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp hd.fst i) j,?_⟩
  intro i j
  by_cases hij : i ≤ j
  · simpa only [feedback,symOf,Matrix.of_apply,hij,reduceDIte] using
      hasDerivWithinAt_pi.mp hd.snd ⟨(i,j),hij⟩
  · simpa only [feedback,symOf,Matrix.of_apply,hij,reduceDIte] using
      hasDerivWithinAt_pi.mp hd.snd ⟨(j,i),(le_total _ _).resolve_left hij⟩

end HebbianConditionalTangent
end

section
namespace HebbianConditionalInjectivity
open Matrix Set
open OMA.S_aist_hebbian_antihebbian_global_stability
open HebbianPhysicalPullback (State field upper)
open HebbianEndpointSecant (Mat)
open HebbianConditionalEnergy HebbianConditionalTangent
variable {k n : ℕ}

private theorem rhsM_sym (τ : ℝ) {A : Mat n n} (hA : A.IsSymm)
    (W : Mat k n) {M : Mat k k} (hM : M.PosDef) : (rhsM τ A W M).IsSymm := by
  change _ᵀ = _
  simp only [rhsM,Matrix.transpose_smul,Matrix.transpose_sub,Matrix.transpose_mul,
    Matrix.transpose_transpose,(Matrix.isHermitian_iff_isSymm.mp hM.isHermitian).eq,
    (Matrix.isHermitian_iff_isSymm.mp hM.inv.isHermitian).eq,hA.eq,Matrix.mul_assoc]

theorem within_packed {τ : ℝ} {A : Mat n n} (hA : A.IsSymm)
    {φ : ℝ → State k n} {t : ℝ} {I : Set ℝ} (hp : (feedback (φ t)).PosDef)
    (hd : HasDerivWithinAt φ (field τ A (φ t)) I t) :
    HebbianConditionalSlice.withinAt τ A (fun u => (φ u).1)
      (fun u => Matrix.of.symm (feedback (φ u))) I t := by
  refine ⟨hp,hd.fst,?_⟩
  apply hasDerivWithinAt_pi.mpr
  intro i
  apply hasDerivWithinAt_pi.mpr
  intro j
  have h := (entries hd).2 i j
  let R := rhsM τ A (weights (φ t)) (feedback (φ t))
  have hs := rhsM_sym τ hA (weights (φ t)) hp
  change HasDerivWithinAt _ (symOf (upper R) i j) I t at h
  have hu : symOf (upper R)=R := by
    ext a b
    by_cases hab : a ≤ b
    · simp [symOf,upper,hab]
    · simp only [symOf,Matrix.of_apply,upper,hab,reduceDIte]
      exact hs.apply a b
  rw [hu] at h
  exact h

private theorem pair_eq_zero {X : Mat k n} (h : pair X X ≤ 0) : X=0 := by
  have hz := le_antisymm h (pair_self_nonneg X)
  rw [pair_eq_sum] at hz
  ext i j
  have hr := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg
    fun j _ => mul_self_nonneg (X i j))).mp hz i (Finset.mem_univ _)
  have he := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (X i j))).mp hr j
    (Finset.mem_univ _)
  exact mul_self_eq_zero.mp he

theorem retained_injective {τ T : ℝ} {A : Mat n n} (hτ : 0 < τ)
    (hh : τ ≤ 1/2) (hA : A.PosDef) (ht : 0 ≤ T) {K : Set (State k n)}
    (φ : State k n → ℝ → State k n) (hinit : ∀ x ∈ K, φ x 0=x)
    (hφ : ∀ x ∈ K, ∀ t ∈ Icc 0 T, (feedback (φ x t)).PosDef ∧
      HasDerivWithinAt (φ x) (field τ A (φ x t)) (Icc 0 T) t) :
    InjOn (fun x => ((φ x T).1,x.2)) K := by
  intro x hx y hy he
  have hw := Prod.mk.inj he |>.1
  have hm := Prod.mk.inj he |>.2
  let f (u : ℝ) := Real.exp (4*u)*energy τ
    (weights (φ x u)-weights (φ y u)) (feedback (φ x u)-feedback (φ y u))
  have hd (u : ℝ) (hu : u ∈ Icc 0 T) : ∃ b : ℝ, 0 ≤ b ∧ HasDerivWithinAt f b (Icc 0 T) u := by
    have hs := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
    exact HebbianConditionalSlice.weighted_energy_rate_at hτ hh hA
      (within_packed hs (hφ y hy u hu).1 (hφ y hy u hu).2)
      (within_packed hs (hφ x hx u hu).1 (hφ x hx u hu).2)
  have hmon : MonotoneOn f (Icc 0 T) := by
    let g (t : ℝ) := if hu : t ∈ Icc 0 T then (hd t hu).choose else 0
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Icc _ _)
      (fun t h => (hd t h).choose_spec.2.continuousWithinAt)
    · intro t h
      simpa only [g,dif_pos (interior_subset h)] using
        (hd t (interior_subset h)).choose_spec.2.mono interior_subset
    · intro t h
      simpa only [g,dif_pos (interior_subset h)] using (hd t (interior_subset h)).choose_spec.1
  have h0 : f 0 = pair (weights x-weights y) (weights x-weights y) := by
    simp [f,energy,hinit x hx,hinit y hy,feedback,hm,pair]
  have hT : f T ≤ 0 := by
    have hW : weights (φ x T)=weights (φ y T) := congrArg Matrix.of hw
    have hn := pair_self_nonneg (feedback (φ x T)-feedback (φ y T))
    simp only [f,energy,hW,sub_self,show pair (0 : Mat k n) 0 = 0 by simp [pair],zero_sub]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (neg_nonpos.mpr (mul_nonneg hτ.le hn))
  have hxy := (hmon (a:=0) (b:=T) (by simp [ht]) (by simp [ht]) ht).trans hT
  rw [h0] at hxy
  exact Prod.ext (sub_eq_zero.mp (pair_eq_zero hxy)) hm

end HebbianConditionalInjectivity
end

section
namespace HebbianConditionalHeld

open Matrix Set OMA.S_aist_hebbian_antihebbian_global_stability
open HebbianPhysicalPullback (State field)
open HebbianEndpointSecant (Mat)

variable {k n : ℕ} {τ : ℝ} {A : Mat n n}

theorem held_injective (hτ : 0 < τ) (hhalf : τ ≤ 1/2) (hA : A.PosDef)
    {T : ℝ} (hT : 0 ≤ T) {K : Set (State k n)} {φ : State k n → ℝ → State k n}
    (hinit : ∀ x ∈ K, φ x 0=x)
    (hpos : ∀ x ∈ K, ∀ t ∈ Icc 0 T, (symOf (φ x t).2).PosDef)
    (hderiv : ∀ x ∈ K, ∀ t ∈ Icc 0 T, HasDerivWithinAt (φ x) (field τ A (φ x t)) (Icc 0 T) t) :
    InjOn (fun x => ((φ x T).1,x.2)) K :=
  HebbianConditionalInjectivity.retained_injective hτ hhalf hA hT φ hinit
    (fun x hx t ht => ⟨hpos x hx t ht, hderiv x hx t ht⟩)

end HebbianConditionalHeld
end

section
namespace HebbianConditionalPersistence

open Matrix Set Metric Filter MeasureTheory
open scoped Topology NNReal ENNReal Matrix.Norms.Elementwise
open HebbianPhysicalPullback (State state field upper)
open HebbianEndpointSecant (Mat)
open HebbianPhysicalTimeDerivative (coeff)
open HebbianConditionalCoordinates (EndState weightMatrix holdFeedback)
open ClaudeHebbianEndgame (HasFloor)
open OMA.S_aist_hebbian_antihebbian_global_stability (IsSolution symOf)

variable {k n : ℕ} {τ : ℝ} {A : Mat n n}

def Gain (τ : ℝ) (A : Mat n n) : Prop :=
  ∀ (W : ℝ → Fin k → Fin n → ℝ) (M : ℝ → Fin k → Fin k → ℝ), IsSolution τ A W M →
    ¬ HasFloor M → ∀ J : ℕ → ℝ → EndState k n,
      (∀ m, J m 0 = ContinuousLinearMap.id ℝ _ ∧ ∀ t ∈ Icc 0 (m:ℝ),
        HasDerivWithinAt (J m) ((coeff τ A (state W M t) (state W M t)).comp (J m t)) (Icc 0 (m:ℝ)) t) →
      Tendsto (fun m : ℕ => |(weightMatrix (J m (m:ℝ))).det|) atTop atTop

private def BadPatch (τ : ℝ) (A : Mat n n) (R : ℝ≥0) (ε : ℝ) : Set (State k n) :=
  {x | ∃ (W : ℝ → Fin k → Fin n → ℝ) (M : ℝ → Fin k → Fin k → ℝ),
    IsSolution τ A W M ∧ state W M 0 = x ∧ ¬ HasFloor M ∧
    (∀ t, 0 ≤ t → ‖state W M t‖ ≤ R) ∧
    ∀ v, ε*(v ⬝ᵥ v) ≤ v ⬝ᵥ (Matrix.of (M 0) *ᵥ v)}

private def SliceInjective (τ : ℝ) (A : Mat n n) : Prop :=
  ∀ (T : ℝ), 0 ≤ T → ∀ (K : Set (State k n)) (φ : State k n → ℝ → State k n),
    (∀ x ∈ K, φ x 0 = x) → (∀ x ∈ K, ∀ t ∈ Icc 0 T, (symOf (φ x t).2).PosDef) →
    (∀ x ∈ K, ∀ t ∈ Icc 0 T, HasDerivWithinAt (φ x) (field τ A (φ x t)) (Icc 0 T) t) →
    InjOn (fun x => ((φ x T).1,x.2)) K

private theorem bad_patch_null (hτ : 0 < τ) (hA : A.PosDef) {ε : ℝ} (hε : 0 < ε)
    (R : ℝ≥0) (gain : Gain (k:=k) τ A) (hinj : SliceInjective (k:=k) τ A) :
    volume (BadPatch (k:=k) τ A R ε) = 0 := by
  classical
  let _ := HebbianPhysicalPullback.official_volume_haar (k:=k) (n:=n)
  have hw (m : ℕ) := HebbianPhysicalWindow.window (k:=k) hτ hA (Nat.cast_nonneg (α:=ℝ) m) hε R
  choose φ hcomp hjoint hpath hmatch using hw
  let K (m : ℕ) := HebbianPhysicalWindow.staying (φ m) R
    (HebbianEndpointTube.tube (k:=k) (n:=n) R (Real.exp (-(m:ℝ)/τ)*ε)) (m:ℝ)
  have hJex (m : ℕ) (x : State k n) : ∃ J : ℝ → EndState k n,
      x ∈ K m → J 0 = ContinuousLinearMap.id ℝ _ ∧
      (∀ t ∈ Icc 0 (m:ℝ), HasDerivWithinAt J ((coeff τ A (φ m x t) (φ m x t)).comp (J t)) (Icc 0 (m:ℝ)) t) ∧
      HasFDerivWithinAt (fun y => φ m y (m:ℝ)) (J (m:ℝ)) (K m) x := by
    by_cases hx : x ∈ K m
    · obtain ⟨J,h⟩ := HebbianPhysicalTimeDerivative.actual_derivative τ A (Nat.cast_nonneg m)
        (hjoint m) (fun x hx => (hpath m x hx).1)
        (fun x hx t ht => ((hpath m x hx).2 t ht).2.2)
        (fun x hx t ht => ((hpath m x hx).2 t ht).1.isUnit) hx
      exact ⟨J,fun _ => h⟩
    · exact ⟨0,fun h => (hx h).elim⟩
  choose J hJ using hJex
  let F (m : ℕ) (x : State k n) : State k n := ((φ m x (m:ℝ)).1,x.2)
  apply HebbianConditionalArea.bounded_image_null volume (S:=K) (D:=closedBall 0 (R:ℝ))
    (F:=F) (J:=fun m x => holdFeedback (J m x (m:ℝ)))
    (fun m => (hcomp m).measurableSet) (isCompact_closedBall _ _).measure_lt_top.ne
  · exact fun m x hx => HebbianConditionalCoordinates.held_derivative (hJ m x hx).2.2
  · exact fun m => hinj m (Nat.cast_nonneg m) (K m) (φ m) (fun x hx => (hpath m x hx).1)
      (fun x hx t ht => ((hpath m x hx).2 t ht).1) (fun x hx t ht => ((hpath m x hx).2 t ht).2.2)
  · rintro m y ⟨x,hx,rfl⟩
    have hterm := ((hpath m x hx).2 (m:ℝ) ⟨Nat.cast_nonneg m,le_rfl⟩).2.1
    have hinit : ‖x‖ ≤ R := by simpa only [mem_closedBall,dist_zero_right] using hx.1
    change dist (F m x) 0 ≤ R
    rw [dist_zero_right,Prod.norm_def]
    exact max_le ((le_max_left _ _).trans hterm) ((le_max_right _ _).trans hinit)
  · rintro x ⟨W,M,sol,hx,hfail,hsize,hfloor⟩
    subst x
    have hm (m : ℕ) := hmatch m W M sol (fun t ht => hsize t ht.1) hfloor
    refine ⟨Eventually.of_forall fun m => (hm m).1,?_⟩
    simp only [HebbianConditionalCoordinates.held_det]
    apply gain W M sol hfail (fun m => J m (state W M 0))
    intro m
    have h := hJ m (state W M 0) (hm m).1
    refine ⟨h.1,fun t ht => ?_⟩
    rw [(hm m).2 ht]
    exact h.2.1 t ht

private theorem entry_bound {p q : ℕ} (X : Mat p q) {C : ℝ} (h : (X*Xᵀ).trace ≤ C) (i j) :
    |X i j| ≤ 1+C := by
  have hrow : ∑ l, X i l * X i l ≤ ∑ r, ∑ l, X r l * X r l :=
    Finset.single_le_sum (fun r _ => Finset.sum_nonneg fun l _ => mul_self_nonneg (X r l)) (Finset.mem_univ i)
  have he : X i j * X i j ≤ ∑ l, X i l * X i l :=
    Finset.single_le_sum (fun l _ => mul_self_nonneg (X i l)) (Finset.mem_univ j)
  have hh : X i j * X i j ≤ C := by
    exact (he.trans hrow).trans (by simpa only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.transpose_apply] using h)
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (X i j-1),sq_nonneg (X i j+1)]

private def radius (r : ℕ) : ℝ≥0 := (r:ℝ≥0)+1

private theorem cover {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (hτ : 0 < τ) (hhalf : τ ≤ 1/2) (hA : A.PosDef) (sol : IsSolution τ A W M)
    (hf : ¬ HasFloor M) : ∃ r : ℕ, state W M 0 ∈ BadPatch τ A (radius r) ((radius r : ℝ)⁻¹) := by
  obtain ⟨C,hC,hs⟩ := CodexHebbianUniformBounds.uniform_trace_bounds hτ hhalf hA sol
  obtain ⟨ε,hε,hfloor⟩ := HebbianEigenvolumePersistence.exists_positive_floor (sol 0 le_rfl).1
  obtain ⟨r,hr⟩ := exists_nat_gt (max (1+C) ε⁻¹)
  have hR : 0 < (radius r : ℝ) := by simp [radius]; positivity
  have hr' : (r:ℝ) ≤ radius r := by simp [radius]
  have hcR : 1+C ≤ (radius r : ℝ) := (le_max_left _ _).trans (hr.le.trans hr')
  have heR : (radius r : ℝ)⁻¹ ≤ ε := (inv_le_comm₀ hR hε).mpr
    ((le_max_right _ _).trans (hr.le.trans hr'))
  refine ⟨r,W,M,sol,rfl,hf,?_,?_⟩
  · intro t ht
    have hm := (hs t ht).2
    have hTr := (Matrix.isHermitian_iff_isSymm.mp (sol t ht).1.isHermitian).eq
    have hm' : (Matrix.of (M t)*(Matrix.of (M t))ᵀ).trace ≤ C := by rwa [hTr]
    rw [Prod.norm_def]
    refine max_le ((pi_norm_le_iff_of_nonneg hR.le).mpr fun i => (pi_norm_le_iff_of_nonneg hR.le).mpr fun j => ?_)
      ((pi_norm_le_iff_of_nonneg hR.le).mpr fun ij => ?_)
    · exact (entry_bound _ (hs t ht).1 i j).trans hcR
    · exact (entry_bound _ hm' ij.1.1 ij.1.2).trans hcR
  · exact fun v => (mul_le_mul_of_nonneg_right heR (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i))).trans (hfloor v)

private theorem persistence_of_parts (hτ : 0 < τ) (hhalf : τ ≤ 1/2) (hA : A.PosDef)
    (gain : Gain (k:=k) τ A) (hinj : SliceInjective (k:=k) τ A) :
    ∃ Z : Set (State k n), volume Z = 0 ∧
      ∀ W₀ u, (W₀,u) ∉ Z → (symOf u).PosDef →
      ∀ W M, IsSolution τ A W M → W 0 = W₀ → Matrix.of (M 0) = symOf u → HasFloor M := by
  let Z := ⋃ r : ℕ, BadPatch (k:=k) τ A (radius r) ((radius r : ℝ)⁻¹)
  have hz : volume Z = 0 := measure_iUnion_null fun r => bad_patch_null hτ hA
    (by unfold radius; positivity) _ gain hinj
  refine ⟨Z,hz,?_⟩
  intro W₀ u hx _ W M sol hW hM
  by_contra hfail
  obtain ⟨r,hr⟩ := cover hτ hhalf hA sol hfail
  have hinit : state W M 0 = (W₀,u) := by
    apply Prod.ext hW
    change upper (Matrix.of (M 0)) = u
    rw [hM]
    funext ij
    simp only [upper,symOf,Matrix.of_apply,ij.2,reduceDIte]
  exact hx (mem_iUnion.mpr ⟨r,hinit ▸ hr⟩)

theorem persistence (gain : ∀ (n k : ℕ), 1 ≤ k → k < n → ∀ A : Mat n n, A.PosDef →
    ∀ τ : ℝ, 0 < τ → τ ≤ 1/2 → Gain (k:=k) τ A) : ClaudeHebbianEndgame.Persistence := by
  intro n k hk hkn A hA _ _ τ hτ hhalf
  exact persistence_of_parts hτ hhalf hA (gain n k hk hkn A hA τ hτ hhalf)
    (fun _ hT _ _ hinit hpos hderiv =>
      HebbianConditionalHeld.held_injective hτ hhalf hA hT hinit hpos hderiv)

end HebbianConditionalPersistence
end

section
namespace HebbianConditionalPhysicalGain

open Matrix Set Filter
open HebbianPhysicalPullback (State state upper)
open HebbianEndpointSecant (Mat)
open OMA.S_aist_hebbian_antihebbian_global_stability
open scoped Topology Matrix.Norms.Elementwise

private theorem unpack_state {k n : ℕ} {τ : ℝ} {A : Mat n n}
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M) {t : ℝ} (ht : 0 ≤ t) :
    symOf (state W M t).2=Matrix.of (M t) := by
  ext i j
  by_cases hij : i ≤ j
  · simp [state,upper,symOf,hij]
  · simpa [state,upper,symOf,hij] using
      congrFun (congrFun (Matrix.isHermitian_iff_isSymm.mp (sol t ht).1.isHermitian).eq i) j

theorem gain {k n : ℕ} (hk : 0 < k) (hkn : k < n) {τ : ℝ} (hτ : 0 < τ)
    (hhalf : τ ≤ 1/2) {A : Mat n n} (hA : A.PosDef) : HebbianConditionalPersistence.Gain (k:=k) τ A := by
  obtain ⟨ℓ,hℓ,hq⟩ := HebbianEigenvolumePersistence.exists_positive_floor hA
  have ha : (A-ℓ • 1).PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (hA.isHermitian.sub (isHermitian_one.smul (by exact star_trivial _)))
    intro v
    simpa only [star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
      dotProduct_sub,dotProduct_smul,smul_eq_mul,sub_nonneg] using hq v
  intro W M sol hbad J hJ
  apply HebbianConditionalIntegratedGain.growth_of_windows hk hkn hℓ hτ hhalf hA sol hbad J
  intro m
  have hM (t : ℝ) (ht : t ∈ Icc 0 (m:ℝ)) : (symOf (state W M t).2).PosDef := by
    rw [unpack_state sol ht.1]
    exact (sol t ht.1).1
  obtain ⟨G,V,B,hinit,hcert⟩ := HebbianConditionalVariations.path_gram hτ hhalf hℓ.le
    (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian) ha hM (hJ m).1 (hJ m).2
  apply HebbianConditionalIntegratedGain.finite_gain (Nat.cast_nonneg m) hℓ.le
    ((HebbianConditionalEscape.continuousOn_inverse_trace sol).mono Icc_subset_Ici_self) hinit
  intro t ht
  simpa only [unpack_state sol ht.1] using hcert t ht

end HebbianConditionalPhysicalGain
end

section
namespace HebbianQuarticLyapunov

open Matrix Set
open scoped MatrixOrder
open OMA.S_aist_hebbian_antihebbian_global_stability

def frobSq {a b : ℕ} (X : Matrix (Fin a) (Fin b) ℝ) : ℝ :=
  (X * Xᵀ).trace

theorem frobSq_eq_sum {a b : ℕ} (X : Matrix (Fin a) (Fin b) ℝ) :
    frobSq X = ∑ i : Fin a, ∑ j : Fin b, (X i j) ^ 2 := by
  simp only [frobSq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]

theorem frobSq_nonneg {a b : ℕ} (X : Matrix (Fin a) (Fin b) ℝ) : 0 ≤ frobSq X := by
  rw [frobSq_eq_sum]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _

theorem frobSq_eq_zero_iff {a b : ℕ} (X : Matrix (Fin a) (Fin b) ℝ) :
    frobSq X = 0 ↔ X = 0 := by
  rw [frobSq_eq_sum]
  constructor
  · intro h
    ext i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => sq_nonneg (X i j)).mp h i (Finset.mem_univ i)
    have hij := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      sq_nonneg (X i j)).mp hi j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hij
  · rintro rfl
    simp

theorem frobSq_symm {k : ℕ} {X : Matrix (Fin k) (Fin k) ℝ} (hX : Xᵀ = X) :
    frobSq X = (X * X).trace := by
  simp only [frobSq, hX]

theorem trace_symm_mul_posDef_sq_nonneg {k : ℕ}
    {M Q : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosDef) (hQ : Qᵀ = Q) :
    0 ≤ (Q * M * Q * M).trace := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.posSemidef.nonneg
  have hM_eq : M = Bᵀ * B := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hB
  have htr : (Q * M * Q * M).trace = frobSq (B * Q * Bᵀ) := by
    have hsym : (B * Q * Bᵀ)ᵀ = B * Q * Bᵀ := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hQ, Matrix.mul_assoc]
    rw [frobSq_symm hsym, hM_eq]
    calc (Q * (Bᵀ * B) * Q * (Bᵀ * B)).trace
        = ((Q * Bᵀ * B * Q * Bᵀ) * B).trace := by simp only [Matrix.mul_assoc]
      _ = (B * (Q * Bᵀ * B * Q * Bᵀ)).trace := Matrix.trace_mul_comm _ _
      _ = (B * Q * Bᵀ * (B * Q * Bᵀ)).trace := by simp only [Matrix.mul_assoc]
  rw [htr]
  exact frobSq_nonneg _

theorem trace_symm_mul_posDef_sq_eq_zero_iff {k : ℕ}
    {M Q : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosDef) (hQ : Qᵀ = Q) :
    (Q * M * Q * M).trace = 0 ↔ Q = 0 := by
  constructor
  · intro h0
    obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.posSemidef.nonneg
    have hM_eq : M = Bᵀ * B := by
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hB
    have hsym : (B * Q * Bᵀ)ᵀ = B * Q * Bᵀ := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hQ, Matrix.mul_assoc]
    have htr : (Q * M * Q * M).trace = frobSq (B * Q * Bᵀ) := by
      rw [frobSq_symm hsym, hM_eq]
      calc (Q * (Bᵀ * B) * Q * (Bᵀ * B)).trace
          = ((Q * Bᵀ * B * Q * Bᵀ) * B).trace := by simp only [Matrix.mul_assoc]
        _ = (B * (Q * Bᵀ * B * Q * Bᵀ)).trace := Matrix.trace_mul_comm _ _
        _ = (B * Q * Bᵀ * (B * Q * Bᵀ)).trace := by simp only [Matrix.mul_assoc]
    rw [htr, frobSq_eq_zero_iff] at h0
    have hdetM : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
    have hdetB : IsUnit B.det := by
      rw [hM_eq, Matrix.det_mul, Matrix.det_transpose] at hdetM
      exact isUnit_of_mul_isUnit_left hdetM
    have hdetBT : IsUnit (Bᵀ).det := by rwa [Matrix.det_transpose]
    have hinvB : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hdetB
    have hinvBT : Bᵀ * (Bᵀ)⁻¹ = 1 := Matrix.mul_nonsing_inv Bᵀ hdetBT
    calc Q = 1 * Q * 1 := by simp
      _ = (B⁻¹ * B) * Q * (Bᵀ * (Bᵀ)⁻¹) := by rw [hinvB, hinvBT]
      _ = B⁻¹ * (B * Q * Bᵀ) * (Bᵀ)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = B⁻¹ * 0 * (Bᵀ)⁻¹ := by rw [h0]
      _ = 0 := by simp
  · rintro rfl
    simp

noncomputable def W2 {k n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (W : Matrix (Fin k) (Fin n) ℝ) (M : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  (1 / 2 : ℝ) * (M * W * A * Wᵀ).trace -
  (1 / 2 : ℝ) * (M * M * W * Wᵀ).trace +
  (1 / 8 : ℝ) * (M * M * M * M).trace

noncomputable def V_tau {k n : ℕ} (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (W : Matrix (Fin k) (Fin n) ℝ) (M : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  W2 A W M - (1 / (4 * (1 - 2 * τ))) * frobSq (W * Wᵀ - M * M)

private theorem mul_entry_deriv {a b c : ℕ}
    {U : ℝ → Matrix (Fin a) (Fin b) ℝ} {V : ℝ → Matrix (Fin b) (Fin c) ℝ}
    {U' : Matrix (Fin a) (Fin b) ℝ} {V' : Matrix (Fin b) (Fin c) ℝ}
    {s : Set ℝ} {t : ℝ}
    (hU : ∀ i j, HasDerivWithinAt (fun u => U u i j) (U' i j) s t)
    (hV : ∀ i j, HasDerivWithinAt (fun u => V u i j) (V' i j) s t)
    (i : Fin a) (j : Fin c) :
    HasDerivWithinAt (fun u => (U u * V u) i j) ((U' * V t + U t * V') i j) s t := by
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  apply HasDerivWithinAt.fun_sum
  intro l _
  exact (hU i l).mul (hV l j)

private theorem trace_deriv {k : ℕ} {D : ℝ → Matrix (Fin k) (Fin k) ℝ}
    {D' : Matrix (Fin k) (Fin k) ℝ} {s : Set ℝ} {t : ℝ}
    (h : ∀ i j, HasDerivWithinAt (fun u => D u i j) (D' i j) s t) :
    HasDerivWithinAt (fun u => (D u).trace) D'.trace s t := by
  unfold Matrix.trace Matrix.diag
  apply HasDerivWithinAt.fun_sum
  intro i _
  exact h i i

theorem W2_deriv_algebraic {k n : ℕ} (τ : ℝ) (hτ : τ ≠ 0)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = A)
    (W : Matrix (Fin k) (Fin n) ℝ) (M : Matrix (Fin k) (Fin k) ℝ) (hM : M.PosDef) :
    let P := rhsW A W M
    let Q := rhsM τ A W M
    let D := W * Wᵀ - M * M
    (1 / 2 : ℝ) * (Q * W * A * Wᵀ + M * P * A * Wᵀ + M * W * A * Pᵀ).trace -
    (1 / 2 : ℝ) * ((Q * M + M * Q) * W * Wᵀ + M * M * (P * Wᵀ + W * Pᵀ)).trace +
    (1 / 8 : ℝ) * (((Q * M + M * Q) * M + M * M * Q) * M + M * M * M * Q).trace =
      (1 / 2 : ℝ) * frobSq (M * P) +
      (τ / 2 : ℝ) * (Q * M * Q * M).trace -
      (1 / 2 : ℝ) * ((Q * M + M * Q) * D).trace := by
  intro P Q D
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hMT : Mᵀ = M := (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian).eq
  have hMinvT : (M⁻¹)ᵀ = M⁻¹ := by rw [Matrix.transpose_nonsing_inv, hMT]
  have hMinvM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hdet
  have hMMinv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
  have hQT : Qᵀ = Q := by
    simp only [Q, rhsM, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul,
      hA, hMT, hMinvT, Matrix.transpose_transpose, Matrix.mul_assoc]

  have hMP : M * P = (2 : ℝ) • (W * A - M * W) := by
    simp only [P, rhsW, Matrix.mul_smul, Matrix.mul_sub]
    have hL : M * (M⁻¹ * W * A) = W * A := by
      simp only [← Matrix.mul_assoc, hMMinv, Matrix.one_mul]
    rw [hL]

  have hWAWT : W * A * Wᵀ = M * M * M + τ • (M * Q * M) := by
    have h1 : τ • (M * Q * M) = W * A * Wᵀ - M * M * M := by
      simp only [Q, rhsM, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hτ,
        one_smul, Matrix.mul_sub, Matrix.sub_mul]
      have hL : M * (M⁻¹ * W * A * Wᵀ * M⁻¹) * M = W * A * Wᵀ := by
        calc M * (M⁻¹ * W * A * Wᵀ * M⁻¹) * M
            = (M * M⁻¹) * W * A * Wᵀ * (M⁻¹ * M) := by simp only [Matrix.mul_assoc]
          _ = W * A * Wᵀ := by rw [hMMinv, hMinvM, Matrix.one_mul, Matrix.mul_one]
      rw [hL]
    ext i j
    have hij := congrArg (fun X : Matrix (Fin k) (Fin k) ℝ => X i j) h1
    simp only [Matrix.sub_apply, Matrix.add_apply] at hij ⊢
    linarith

  have hP1 : (M * W * A * Pᵀ).trace = (M * P * A * Wᵀ).trace := by
    rw [← Matrix.trace_transpose]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hA, hMT]
    calc (P * (A * (Wᵀ * M))).trace
        = ((P * A * Wᵀ) * M).trace := by simp only [Matrix.mul_assoc]
      _ = (M * (P * A * Wᵀ)).trace := Matrix.trace_mul_comm _ _
      _ = (M * P * A * Wᵀ).trace := by simp only [Matrix.mul_assoc]
  have hP2 : (M * M * (W * Pᵀ)).trace = (M * M * (P * Wᵀ)).trace := by
    rw [← Matrix.trace_transpose]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hMT]
    rw [Matrix.trace_mul_comm]
  have hP_sum : (1 / 2 : ℝ) * (M * P * A * Wᵀ + M * W * A * Pᵀ).trace -
      (1 / 2 : ℝ) * (M * M * (P * Wᵀ + W * Pᵀ)).trace = (1 / 2 : ℝ) * frobSq (M * P) := by
    have hMP_frob : frobSq (M * P) = 2 * ((M * P * A * Wᵀ).trace - (M * M * (P * Wᵀ)).trace) := by
      unfold frobSq
      have hMPT : (M * P)ᵀ = (2 : ℝ) • (A * Wᵀ - Wᵀ * M) := by
        rw [hMP]
        simp only [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul, hA, hMT]
      rw [hMPT, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sub, Matrix.trace_sub]
      congr 1
      have hM2 : (M * P * (Wᵀ * M)).trace = (M * M * (P * Wᵀ)).trace := by
        calc (M * P * (Wᵀ * M)).trace
            = ((M * P * Wᵀ) * M).trace := by simp only [Matrix.mul_assoc]
          _ = (M * (M * P * Wᵀ)).trace := Matrix.trace_mul_comm _ _
          _ = (M * M * (P * Wᵀ)).trace := by simp only [Matrix.mul_assoc]
      rw [hM2]
      simp only [Matrix.mul_assoc]
    rw [Matrix.mul_add, Matrix.trace_add, Matrix.trace_add, hP1, hP2, hMP_frob]
    ring

  have hQM3_cyc : ∀ X Y Z : Matrix (Fin k) (Fin k) ℝ,
      (X * Y * Z).trace = (Z * X * Y).trace := fun X Y Z => by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
  have hM4_deriv : (((Q * M + M * Q) * M + M * M * Q) * M + M * M * M * Q).trace =
      4 * (Q * M * M * M).trace := by
    simp only [Matrix.add_mul, Matrix.trace_add]
    have c1 : (Q * M * M * M).trace = (Q * M * M * M).trace := rfl
    have c2 : (M * Q * M * M).trace = (Q * M * M * M).trace := by
      calc (M * Q * M * M).trace = (M * (Q * M * M)).trace := by simp only [Matrix.mul_assoc]
        _ = (Q * M * M * M).trace := Matrix.trace_mul_comm _ _
    have c3 : (M * M * Q * M).trace = (Q * M * M * M).trace := by
      calc (M * M * Q * M).trace = ((M * M) * (Q * M)).trace := by simp only [Matrix.mul_assoc]
        _ = ((Q * M) * (M * M)).trace := Matrix.trace_mul_comm _ _
        _ = (Q * M * M * M).trace := by simp only [Matrix.mul_assoc]
    have c4 : (M * M * M * Q).trace = (Q * M * M * M).trace := by
      rw [Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [c2, c3, c4]
    ring
  have hQ_WAWT : (Q * W * A * Wᵀ).trace =
      (Q * M * M * M).trace + τ * (Q * M * Q * M).trace := by
    have h1 : Q * W * A * Wᵀ = Q * (W * A * Wᵀ) := by simp only [Matrix.mul_assoc]
    rw [h1, hWAWT, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul]
    simp only [Matrix.mul_assoc]
  have hQ_WWT : ((Q * M + M * Q) * W * Wᵀ).trace =
      2 * (Q * M * M * M).trace + ((Q * M + M * Q) * D).trace := by
    have hWWT : W * Wᵀ = M * M + D := by
      dsimp only [D]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply]; ring
    have h1 : (Q * M + M * Q) * W * Wᵀ = (Q * M + M * Q) * (W * Wᵀ) := by
      simp only [Matrix.mul_assoc]
    rw [h1, hWWT, Matrix.mul_add, Matrix.trace_add]
    congr 1
    rw [Matrix.add_mul, Matrix.trace_add]
    have c2 : (M * Q * (M * M)).trace = (Q * M * M * M).trace := by
      calc (M * Q * (M * M)).trace = (M * (Q * M * M)).trace := by simp only [Matrix.mul_assoc]
        _ = (Q * M * M * M).trace := Matrix.trace_mul_comm _ _
    simp only [Matrix.mul_assoc] at c2 ⊢
    rw [c2]
    ring

  have hL_split : (1 / 2 : ℝ) * (Q * W * A * Wᵀ + M * P * A * Wᵀ + M * W * A * Pᵀ).trace -
      (1 / 2 : ℝ) * ((Q * M + M * Q) * W * Wᵀ + M * M * (P * Wᵀ + W * Pᵀ)).trace +
      (1 / 8 : ℝ) * (((Q * M + M * Q) * M + M * M * Q) * M + M * M * M * Q).trace =
      ((1 / 2 : ℝ) * (M * P * A * Wᵀ + M * W * A * Pᵀ).trace -
       (1 / 2 : ℝ) * (M * M * (P * Wᵀ + W * Pᵀ)).trace) +
      ((1 / 2 : ℝ) * (Q * W * A * Wᵀ).trace -
       (1 / 2 : ℝ) * ((Q * M + M * Q) * W * Wᵀ).trace +
       (1 / 8 : ℝ) * (((Q * M + M * Q) * M + M * M * Q) * M + M * M * M * Q).trace) := by
    simp only [Matrix.trace_add]
    ring
  rw [hL_split, hP_sum, hQ_WAWT, hQ_WWT, hM4_deriv]
  ring

theorem W2_hasDerivWithinAt {k n : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M) {t : ℝ} (ht : 0 ≤ t) :
    let Wt := Matrix.of (W t)
    let Mt := Matrix.of (M t)
    let P := rhsW A Wt Mt
    let Q := rhsM τ A Wt Mt
    let D := Wt * Wtᵀ - Mt * Mt
    HasDerivWithinAt (fun u => W2 A (Matrix.of (W u)) (Matrix.of (M u)))
      ((1 / 2 : ℝ) * frobSq (Mt * P) +
       (τ / 2 : ℝ) * (Q * Mt * Q * Mt).trace -
       (1 / 2 : ℝ) * ((Q * Mt + Mt * Q) * D).trace) (Ici 0) t := by
  intro Wt Mt P Q D
  obtain ⟨hM, dW, dM⟩ := sol t ht
  let X (u : ℝ) := Matrix.of (W u)
  let Y (u : ℝ) := Matrix.of (M u)
  have hx (a b) : HasDerivWithinAt (fun u => X u a b) (P a b) (Ici 0) t :=
    hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp dW a) b
  have hy (a b) : HasDerivWithinAt (fun u => Y u a b) (Q a b) (Ici 0) t :=
    hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp dM a) b
  have hXA (a b) : HasDerivWithinAt (fun u => (X u * A) a b) ((P * A) a b) (Ici 0) t := by
    simpa using mul_entry_deriv (U := X) (V := fun _ => A) (V' := 0) hx
      (fun i j => hasDerivWithinAt_const t (Ici 0) (A i j)) a b
  have hYXA (a b) := mul_entry_deriv (U := Y) (V := fun u => X u * A) hy hXA a b
  have h1_mat (a b) := mul_entry_deriv (U := fun u => Y u * (X u * A))
    (V := fun u => (X u)ᵀ) (V' := Pᵀ) hYXA (fun i j => hx j i) a b
  have h1 : HasDerivWithinAt (fun u => (Y u * X u * A * (X u)ᵀ).trace)
      (Q * Wt * A * Wtᵀ + Mt * P * A * Wtᵀ + Mt * Wt * A * Pᵀ).trace (Ici 0) t := by
    have ht1 := trace_deriv h1_mat
    convert ht1 using 1
    · funext u; simp only [Matrix.mul_assoc]
    · simp only [Matrix.add_mul, Matrix.mul_assoc]; rfl
  have hY2 (a b) := mul_entry_deriv (U := Y) (V := Y) hy hy a b
  have hXXT (a b) := mul_entry_deriv (U := X) (V := fun u => (X u)ᵀ) (V' := Pᵀ)
    hx (fun i j => hx j i) a b
  have h2_mat (a b) := mul_entry_deriv (U := fun u => Y u * Y u)
    (V := fun u => X u * (X u)ᵀ) hY2 hXXT a b
  have h2 : HasDerivWithinAt (fun u => (Y u * Y u * X u * (X u)ᵀ).trace)
      ((Q * Mt + Mt * Q) * Wt * Wtᵀ + Mt * Mt * (P * Wtᵀ + Wt * Pᵀ)).trace (Ici 0) t := by
    have ht2 := trace_deriv h2_mat
    convert ht2 using 1
    · funext u; simp only [Matrix.mul_assoc]
    · simp only [Matrix.mul_assoc]; rfl
  have hY3 (a b) := mul_entry_deriv (U := fun u => Y u * Y u) (V := Y) hY2 hy a b
  have hY4 (a b) := mul_entry_deriv (U := fun u => Y u * Y u * Y u) (V := Y) hY3 hy a b
  have h3 := trace_deriv hY4
  have hW2 := ((h1.const_mul (1 / 2 : ℝ)).sub (h2.const_mul (1 / 2 : ℝ))).add
    (h3.const_mul (1 / 8 : ℝ))
  have halg := W2_deriv_algebraic τ hτ.ne' A
    (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian).eq Wt Mt hM
  apply hW2.congr_deriv
  exact halg

private theorem defect_D_deriv_algebraic {k n : ℕ} (τ : ℝ) (hτ : τ ≠ 0)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = A)
    (W : Matrix (Fin k) (Fin n) ℝ) (M : Matrix (Fin k) (Fin k) ℝ) (hM : M.PosDef) :
    let P := rhsW A W M
    let Q := rhsM τ A W M
    let D := W * Wᵀ - M * M
    (P * Wᵀ + W * Pᵀ) - (Q * M + M * Q) =
      (-4 : ℝ) • D - (1 - 2 * τ) • (Q * M + M * Q) := by
  intro P Q D
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hMT : Mᵀ = M := (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian).eq
  have hMinvT : (M⁻¹)ᵀ = M⁻¹ := by rw [Matrix.transpose_nonsing_inv, hMT]
  have hMinvM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hdet
  have hMMinv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
  have h1 : P * Wᵀ = (2 : ℝ) • (M⁻¹ * W * A * Wᵀ - W * Wᵀ) := by
    simp only [P, rhsW, Matrix.smul_mul, Matrix.sub_mul]
  have h2 : W * Pᵀ = (2 : ℝ) • (W * A * Wᵀ * M⁻¹ - W * Wᵀ) := by
    simp only [P, rhsW, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul,
      hA, hMinvT, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_assoc]
  have h3 : (2 * τ) • (Q * M) = (2 : ℝ) • (M⁻¹ * W * A * Wᵀ - M * M) := by
    simp only [Q, rhsM, Matrix.smul_mul, smul_smul, mul_assoc, mul_inv_cancel₀ hτ, mul_one,
      Matrix.sub_mul, hMinvM]
  have h4 : (2 * τ) • (M * Q) = (2 : ℝ) • (W * A * Wᵀ * M⁻¹ - M * M) := by
    simp only [Q, rhsM, Matrix.mul_smul, smul_smul, mul_assoc, mul_inv_cancel₀ hτ, mul_one,
      Matrix.mul_sub]
    have hL : M * (M⁻¹ * W * A * Wᵀ * M⁻¹) = W * A * Wᵀ * M⁻¹ := by
      simp only [← Matrix.mul_assoc, hMMinv, Matrix.one_mul]
    rw [hL]
  ext i j
  have e1 := congrArg (fun X : Matrix (Fin k) (Fin k) ℝ => X i j) h1
  have e2 := congrArg (fun X : Matrix (Fin k) (Fin k) ℝ => X i j) h2
  have e3 := congrArg (fun X : Matrix (Fin k) (Fin k) ℝ => X i j) h3
  have e4 := congrArg (fun X : Matrix (Fin k) (Fin k) ℝ => X i j) h4
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at e1 e2 e3 e4 ⊢
  dsimp only [D]
  simp only [Matrix.sub_apply]
  linarith

theorem V_tau_hasDerivWithinAt {k n : ℕ} {τ : ℝ} (hτ : 0 < τ) (hτ_lt : τ < 1 / 2)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M) {t : ℝ} (ht : 0 ≤ t) :
    let Wt := Matrix.of (W t)
    let Mt := Matrix.of (M t)
    let P := rhsW A Wt Mt
    let Q := rhsM τ A Wt Mt
    let D := Wt * Wtᵀ - Mt * Mt
    HasDerivWithinAt (fun u => V_tau τ A (Matrix.of (W u)) (Matrix.of (M u)))
      ((1 / 2 : ℝ) * frobSq (Mt * P) +
       (τ / 2 : ℝ) * (Q * Mt * Q * Mt).trace +
       (2 / (1 - 2 * τ)) * frobSq D) (Ici 0) t := by
  intro Wt Mt P Q D
  have h12 : 1 - 2 * τ ≠ 0 := by linarith
  have hW2 := W2_hasDerivWithinAt hτ hA sol ht
  obtain ⟨hM, dW, dM⟩ := sol t ht
  have hMT : Mtᵀ = Mt := (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian).eq
  let X (u : ℝ) := Matrix.of (W u)
  let Y (u : ℝ) := Matrix.of (M u)
  let Df (u : ℝ) := X u * (X u)ᵀ - Y u * Y u
  have hx (a b) : HasDerivWithinAt (fun u => X u a b) (P a b) (Ici 0) t :=
    hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp dW a) b
  have hy (a b) : HasDerivWithinAt (fun u => Y u a b) (Q a b) (Ici 0) t :=
    hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp dM a) b
  have hDf (a b) : HasDerivWithinAt (fun u => Df u a b)
      (((P * Wtᵀ + Wt * Pᵀ) - (Q * Mt + Mt * Q)) a b) (Ici 0) t := by
    have h1 := mul_entry_deriv (U := X) (V := fun u => (X u)ᵀ) (V' := Pᵀ)
      hx (fun i j => hx j i) a b
    have h2 := mul_entry_deriv (U := Y) (V := Y) hy hy a b
    exact h1.sub h2
  have hDf2_mat (a b) := mul_entry_deriv (U := Df) (V := fun u => (Df u)ᵀ)
    (V' := ((P * Wtᵀ + Wt * Pᵀ) - (Q * Mt + Mt * Q))ᵀ)
    hDf (fun i j => hDf j i) a b
  have hDf2 : HasDerivWithinAt (fun u => frobSq (Df u))
      ((((P * Wtᵀ + Wt * Pᵀ) - (Q * Mt + Mt * Q)) * Dᵀ +
        D * ((P * Wtᵀ + Wt * Pᵀ) - (Q * Mt + Mt * Q))ᵀ)).trace (Ici 0) t :=
    trace_deriv hDf2_mat
  have hV := hW2.sub (hDf2.const_mul (1 / (4 * (1 - 2 * τ))))
  apply hV.congr_deriv
  have hD_sym : Dᵀ = D := by
    simp only [D, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose, hMT]
  have hA_sym : Aᵀ = A := (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian).eq
  have hD' := defect_D_deriv_algebraic τ hτ.ne' A hA_sym Wt Mt hM
  have hMinvT : (Mt⁻¹)ᵀ = Mt⁻¹ := by rw [Matrix.transpose_nonsing_inv, hMT]
  have hQT : Qᵀ = Q := by
    simp only [Q, rhsM, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_mul,
      hA_sym, hMT, hMinvT, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hD'_sym : ((P * Wtᵀ + Wt * Pᵀ) - (Q * Mt + Mt * Q))ᵀ =
      (P * Wtᵀ + Wt * Pᵀ) - (Q * Mt + Mt * Q) := by
    simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_mul,
      Matrix.transpose_transpose, hMT, hQT, add_comm]
  have hD2_tr : (((P * Wtᵀ + Wt * Pᵀ) - (Q * Mt + Mt * Q)) * Dᵀ +
      D * ((P * Wtᵀ + Wt * Pᵀ) - (Q * Mt + Mt * Q))ᵀ).trace =
      -8 * frobSq D - 2 * (1 - 2 * τ) * ((Q * Mt + Mt * Q) * D).trace := by
    have hD'eq : P * Wtᵀ + Wt * Pᵀ - (Q * Mt + Mt * Q) =
        (-4 : ℝ) • D - (1 - 2 * τ) • (Q * Mt + Mt * Q) := hD'
    rw [hD_sym, hD'_sym, Matrix.trace_add, Matrix.trace_mul_comm D, hD'eq]
    simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
      frobSq_symm hD_sym]
    ring
  rw [hD2_tr]
  field_simp [h12]
  ring

end HebbianQuarticLyapunov
end

section
namespace OMA.HebbianLemmas

open Matrix
open OMA.S_aist_hebbian_antihebbian_global_stability

theorem eq_filter_orthonormal {k n : ℕ} (τ : ℝ) (hτ : τ ≠ 0)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (W : Matrix (Fin k) (Fin n) ℝ)
    (M : Matrix (Fin k) (Fin k) ℝ) (hM : M.PosDef)
    (hW : rhsW A W M = 0) (hM0 : rhsM τ A W M = 0) :
    (M⁻¹ * W) * (M⁻¹ * W)ᵀ = 1 := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hMT : Mᵀ = M := (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian).eq
  have hMinvT : (M⁻¹)ᵀ = M⁻¹ := by rw [Matrix.transpose_nonsing_inv, hMT]
  have hMinvM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hdet
  have hWA : M⁻¹ * W * A = W := by
    have h1 : M⁻¹ * W * A - W = 0 := by
      have h2 := congrArg ((2 : ℝ)⁻¹ • ·) hW
      simpa [rhsW, smul_smul] using h2
    exact sub_eq_zero.mp h1
  have hMA : M⁻¹ * W * A * Wᵀ * M⁻¹ = M := by
    have h1 : M⁻¹ * W * A * Wᵀ * M⁻¹ - M = 0 := by
      have h2 := congrArg (τ • ·) hM0
      simpa [rhsM, smul_smul, mul_inv_cancel₀ hτ] using h2
    exact sub_eq_zero.mp h1
  have hWW : W * Wᵀ * M⁻¹ = M := by
    rwa [hWA] at hMA
  calc
    (M⁻¹ * W) * (M⁻¹ * W)ᵀ = M⁻¹ * (W * Wᵀ * M⁻¹) := by
      simp only [Matrix.transpose_mul, hMinvT, Matrix.mul_assoc]
    _ = M⁻¹ * M := by rw [hWW]
    _ = 1 := hMinvM

theorem hebbian_coupling_identity {k n : ℕ} (τ : ℝ) (hτ : τ ≠ 0)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (W : Matrix (Fin k) (Fin n) ℝ)
    (M : Matrix (Fin k) (Fin k) ℝ) (hM : M.PosDef) :
    τ • (rhsM τ A W M * M) =
      (W * Wᵀ - M * M) + (1 / 2 : ℝ) • (rhsW A W M * Wᵀ) := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hMinvM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hdet
  have hL : τ • (rhsM τ A W M * M) = M⁻¹ * W * A * Wᵀ - M * M := by
    simp only [rhsM, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hτ, one_smul,
      Matrix.sub_mul, Matrix.mul_assoc, hMinvM, Matrix.mul_one]
  have hR : (1 / 2 : ℝ) • (rhsW A W M * Wᵀ) = M⁻¹ * W * A * Wᵀ - W * Wᵀ := by
    simp only [rhsW, Matrix.smul_mul, smul_smul, Matrix.sub_mul, Matrix.mul_assoc]
    norm_num
  rw [hL, hR]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply]
  ring

end OMA.HebbianLemmas
end

section
namespace HebbianEnergyTaylor

open Matrix Set
open scoped Matrix.Norms.Frobenius

theorem compact_stationary_remainder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (hf : ContDiff ℝ 2 f) (s : Set E) (hs : IsCompact s) (hc : Convex ℝ s) :
    ∃ C > 0, ∀ x ∈ s, ∀ y ∈ s, fderiv ℝ f y=0 → |f x-f y| ≤ C*‖x-y‖^2 := by
  have hdf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  obtain ⟨L,hL⟩ := hdf.contDiffOn.exists_lipschitzOnWith (by norm_num) hc hs
  refine ⟨(L:ℝ)+1,by positivity,?_⟩
  intro x hx y hy hzero
  have hseg : segment ℝ y x ⊆ s := hc.segment_subset hy hx
  have hbound (z : E) (hz : z ∈ segment ℝ y x) :
      ‖fderiv ℝ f z‖ ≤ L*‖x-y‖ := by
    have h := hL.dist_le_mul z (hseg hz) y hy
    have hz' := segment_subset_closedBall_left y x hz
    change dist z y ≤ dist y x at hz'
    rw [dist_comm y x] at hz'
    rw [hzero,dist_zero_right] at h
    exact h.trans (mul_le_mul_of_nonneg_left (dist_eq_norm x y ▸ hz') L.coe_nonneg)
  have h := (convex_segment y x).norm_image_sub_le_of_norm_fderiv_le
    (fun u _ => (hf.differentiable (by norm_num)).differentiableAt (x := u)) hbound
    (left_mem_segment ℝ y x) (right_mem_segment ℝ y x)
  change |f x-f y| ≤ (L:ℝ)*‖x-y‖*‖x-y‖ at h
  nlinarith only [h,sq_nonneg ‖x-y‖]

abbrev State (k n : ℕ) := Matrix (Fin k) (Fin n) ℝ × Matrix (Fin k) (Fin k) ℝ

noncomputable def energy {k n : ℕ} (a : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (x : State k n) : ℝ :=
  HebbianQuarticLyapunov.W2 A x.1 x.2 -
    a * HebbianQuarticLyapunov.frobSq (x.1*x.1ᵀ-x.2*x.2)

private noncomputable def entry {k n : ℕ} (i : Fin k) (j : Fin n) :
    Matrix (Fin k) (Fin n) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun X => X i j
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

private theorem smooth_product {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c : ℕ} {F : E → Matrix (Fin a) (Fin b) ℝ} {G : E → Matrix (Fin b) (Fin c) ℝ}
    (hf : ∀ i j, ContDiff ℝ 2 (fun x => F x i j)) (hg : ∀ i j, ContDiff ℝ 2 (fun x => G x i j))
    (i : Fin a) (j : Fin c) : ContDiff ℝ 2 (fun x => (F x*G x) i j) := by
  simp only [Matrix.mul_apply]
  exact ContDiff.sum fun z _ => (hf _ z).mul (hg z _)

private theorem smooth_trace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {F : E → Matrix (Fin k) (Fin k) ℝ}
    (hf : ∀ i j, ContDiff ℝ 2 (fun x => F x i j)) : ContDiff ℝ 2 (fun x => (F x).trace) :=
  ContDiff.sum fun i _ => hf i i

theorem smooth_energy {k n : ℕ} (a : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) : ContDiff ℝ 2 (energy (k:=k) a A) := by
  have hw (i : Fin k) (j : Fin n) : ContDiff ℝ 2 (fun x : State k n => x.1 i j) :=
    (entry i j).contDiff.comp contDiff_fst
  have hm (i j : Fin k) : ContDiff ℝ 2 (fun x : State k n => x.2 i j) :=
    (entry i j).contDiff.comp contDiff_snd
  have ht (i : Fin n) (j : Fin k) : ContDiff ℝ 2 (fun x : State k n => x.1ᵀ i j) := hw j i
  have ha (i j : Fin n) : ContDiff ℝ 2 (fun _ : State k n => A i j) := contDiff_const
  have h₂ := smooth_product hm hm
  have h₄ := smooth_product (smooth_product h₂ hm) hm
  have h₁ := smooth_product (smooth_product (smooth_product hm hw) ha) ht
  have hW := smooth_product (smooth_product h₂ hw) ht
  have hD (i j : Fin k) : ContDiff ℝ 2 (fun x : State k n => (x.1*x.1ᵀ-x.2*x.2) i j) :=
    (smooth_product hw ht i j).sub (h₂ i j)
  exact (((contDiff_const.mul (smooth_trace h₁)).sub
    (contDiff_const.mul (smooth_trace hW))).add (contDiff_const.mul (smooth_trace h₄))).sub
      (contDiff_const.mul (smooth_trace (smooth_product hD (fun i j => hD j i))))

private structure Jet {k n : ℕ} (f : ℝ → Matrix (Fin k) (Fin n) ℝ)
    (X D : Matrix (Fin k) (Fin n) ℝ) : Prop where
  value : f 0=X
  diff : ∀ i j, HasDerivAt (fun t => f t i j) (D i j) 0

private theorem Jet.mul {k n m : ℕ} {f : ℝ → Matrix (Fin k) (Fin n) ℝ}
    {g : ℝ → Matrix (Fin n) (Fin m) ℝ} {X P : Matrix (Fin k) (Fin n) ℝ}
    {Y Q : Matrix (Fin n) (Fin m) ℝ} (hf : Jet f X P) (hg : Jet g Y Q) :
    Jet (fun t => f t*g t) (X*Y) (P*Y+X*Q) := by
  refine ⟨by rw [hf.value,hg.value],?_⟩
  intro i j
  simp only [Matrix.mul_apply,Matrix.add_apply,← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro l _
  rw [← hf.value,← hg.value]
  exact (hf.diff i l).mul (hg.diff l j)

private theorem Jet.sub {k n : ℕ} {f g : ℝ → Matrix (Fin k) (Fin n) ℝ}
    {X P Y Q : Matrix (Fin k) (Fin n) ℝ} (hf : Jet f X P) (hg : Jet g Y Q) :
    Jet (fun t => f t-g t) (X-Y) (P-Q) :=
  ⟨by rw [hf.value,hg.value],fun i j => (hf.diff i j).sub (hg.diff i j)⟩

private theorem Jet.transpose {k n : ℕ} {f : ℝ → Matrix (Fin k) (Fin n) ℝ}
    {X P : Matrix (Fin k) (Fin n) ℝ} (hf : Jet f X P) : Jet (fun t => (f t)ᵀ) Xᵀ Pᵀ :=
  ⟨by rw [hf.value],fun i j => hf.diff j i⟩

private theorem Jet.trace {k : ℕ} {f : ℝ → Matrix (Fin k) (Fin k) ℝ}
    {X P : Matrix (Fin k) (Fin k) ℝ} (hf : Jet f X P) :
    HasDerivAt (fun t => (f t).trace) P.trace 0 := HasDerivAt.fun_sum fun i _ => hf.diff i i

private theorem jet_line {k n : ℕ} (X P : Matrix (Fin k) (Fin n) ℝ) :
    Jet (fun t => X+t • P) X P := by
  refine ⟨by simp,?_⟩
  intro i j
  change HasDerivAt (fun t : ℝ => X i j+t*P i j) (P i j) 0
  simpa only [id_eq,one_mul] using (((hasDerivAt_id (0:ℝ)).mul_const (P i j)).const_add (X i j))

theorem stationary_energy {k n : ℕ} (a : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (W : Matrix (Fin k) (Fin n) ℝ) (M : Matrix (Fin k) (Fin k) ℝ)
    (hA : Aᵀ=A) (hM : Mᵀ=M) (hw : W*A=M*W) (hg : W*Wᵀ=M*M) :
    fderiv ℝ (energy a A) (W,M)=0 := by
  apply ContinuousLinearMap.ext
  rintro ⟨P,Q⟩
  let w := fun t : ℝ => W+t • P
  let m := fun t : ℝ => M+t • Q
  have jw : Jet w W P := jet_line W P
  have jm : Jet m M Q := jet_line M Q
  have ja : Jet (fun _ => A) A 0 := ⟨rfl,fun i j => hasDerivAt_const 0 (A i j)⟩
  have h₁ := (((jm.mul jw).mul ja).mul jw.transpose).trace
  have h₂ := (((jm.mul jm).mul jw).mul jw.transpose).trace
  have h₄ := (((jm.mul jm).mul jm).mul jm).trace
  have jd := (jw.mul jw.transpose).sub (jm.mul jm)
  have hpen := (jd.mul jd.transpose).trace
  simp only [hg,sub_self,transpose_zero,Matrix.mul_zero,Matrix.zero_mul,zero_add,Matrix.trace_zero] at hpen
  have hder := ((((h₁.const_mul (1/2:ℝ)).sub (h₂.const_mul (1/2:ℝ))).add
    (h₄.const_mul (1/8:ℝ))).sub (hpen.const_mul a))
  have hwt : A*Wᵀ=Wᵀ*M := by simpa only [transpose_mul,hA,hM] using congrArg Matrix.transpose hw
  have ct (B : Matrix (Fin k) (Fin k) ℝ) : (M*B).trace = (B*M).trace := Matrix.trace_mul_comm _ _
  have cycle₁ : (M*Q*M*M).trace=(Q*M*M*M).trace := by
    calc (M*Q*M*M).trace = (M*(Q*M*M)).trace := by simp only [Matrix.mul_assoc]
         _ = _ := ct _
  have cycle₂ : (M*M*Q*M).trace=(Q*M*M*M).trace := by
    calc (M*M*Q*M).trace = (M*(M*Q*M)).trace := by simp only [Matrix.mul_assoc]
         _ = (M*Q*M*M).trace := ct _
         _ = _ := cycle₁
  have cycle₃ : (M*M*M*Q).trace=(Q*M*M*M).trace := by
    rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  have q₁ : Q*W*A*Wᵀ=Q*M*M*M := by
    rw [Matrix.mul_assoc Q W A,hw,← Matrix.mul_assoc,Matrix.mul_assoc (Q*M) W Wᵀ,hg,← Matrix.mul_assoc]
  have q₂ : Q*M*W*Wᵀ=Q*M*M*M := by rw [Matrix.mul_assoc (Q*M) W Wᵀ,hg,← Matrix.mul_assoc]
  have q₃ : M*Q*W*Wᵀ=M*Q*M*M := by rw [Matrix.mul_assoc (M*Q) W Wᵀ,hg,← Matrix.mul_assoc]
  have p₁ : (M*P*A*Wᵀ).trace=(M*M*P*Wᵀ).trace := by
    rw [Matrix.mul_assoc (M*P) A Wᵀ,hwt,← Matrix.mul_assoc,Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have p₂ : M*W*A*Pᵀ=M*M*W*Pᵀ := by rw [Matrix.mul_assoc M W A,hw,← Matrix.mul_assoc]
  simp only [Matrix.mul_zero,add_zero,Matrix.add_mul,Matrix.trace_add,q₁,q₂,q₃,
    p₁,p₂,cycle₁,cycle₂,cycle₃,mul_zero,sub_zero] at hder
  have hnormal (x y z : ℝ) :
      (1/2:ℝ)*(x+y+z)-(1/2:ℝ)*(x+x+y+z)+(1/8:ℝ)*(x+x+x+x)=0 := by ring
  rw [hnormal] at hder
  have hd := (smooth_energy (k:=k) a A).differentiable (by norm_num) |>.differentiableAt (x:=(W,M))
  change fderiv ℝ (energy a A) (W,M) (P,Q) = (0:ℝ)
  exact (hd.lineDeriv_eq_fderiv (v:=(P,Q))).symm.trans hder.deriv

theorem energy_at_equilibrium {k n : ℕ} (a : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (W : Matrix (Fin k) (Fin n) ℝ) (M : Matrix (Fin k) (Fin k) ℝ)
    (hw : W*A=M*W) (hg : W*Wᵀ=M*M) : energy a A (W,M) = (1/8:ℝ)*(M^4).trace := by
  have h1 : M*W*A*Wᵀ=M*M*M*M := by
    rw [Matrix.mul_assoc M W A,hw,← Matrix.mul_assoc,Matrix.mul_assoc (M*M) W Wᵀ,hg,← Matrix.mul_assoc]
  have h2 : M*M*W*Wᵀ=M*M*M*M := by rw [Matrix.mul_assoc (M*M) W Wᵀ,hg,← Matrix.mul_assoc]
  change (1/2:ℝ)*(M*W*A*Wᵀ).trace-(1/2:ℝ)*(M*M*W*Wᵀ).trace+
    (1/8:ℝ)*(M*M*M*M).trace-a*HebbianQuarticLyapunov.frobSq (W*Wᵀ-M*M)=_
  simp only [h1,h2,hg,sub_self,HebbianQuarticLyapunov.frobSq,transpose_zero,
    Matrix.trace_zero,pow_succ,pow_zero,one_mul,zero_add,mul_zero,sub_zero]

theorem physical_energy_remainder {k n : ℕ} (a R : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ=A) :
    ∃ C>0, ∀ x ∈ Metric.closedBall (0 : State k n) R, ∀ (W : Matrix (Fin k) (Fin n) ℝ)
      (M : Matrix (Fin k) (Fin k) ℝ), (W,M) ∈ Metric.closedBall (0 : State k n) R →
      Mᵀ=M → W*A=M*W → W*Wᵀ=M*M →
      |energy a A x - (1/8:ℝ)*(M^4).trace| ≤ C*‖x-(W,M)‖^2 := by
  obtain ⟨C,hC,h⟩ := compact_stationary_remainder _ (smooth_energy (k:=k) a A) _
    (isCompact_closedBall (0 : State k n) R) (convex_closedBall _ _)
  refine ⟨C,hC,?_⟩
  intro x hx W M hp hm hw hg
  simpa only [energy_at_equilibrium a A W M hw hg] using
    h x hx (W,M) hp (stationary_energy a A W M hA hm hw hg)

theorem physical_equilibrium_remainder {k n : ℕ} (a R τ : ℝ) (hτ : τ ≠ 0)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ=A) :
    ∃ C>0, ∀ x ∈ Metric.closedBall (0 : State k n) R, ∀ (W : Matrix (Fin k) (Fin n) ℝ)
      (M : Matrix (Fin k) (Fin k) ℝ), (W,M) ∈ Metric.closedBall (0 : State k n) R →
      M.PosDef → OMA.S_aist_hebbian_antihebbian_global_stability.rhsW A W M=0 →
      OMA.S_aist_hebbian_antihebbian_global_stability.rhsM τ A W M=0 →
      |energy a A x - (1/8:ℝ)*(M^4).trace| ≤ C*‖x-(W,M)‖^2 := by
  obtain ⟨C,hC,h⟩ := physical_energy_remainder (k:=k) a R A hA
  refine ⟨C,hC,?_⟩
  intro x hx W M hyp hp eW eM
  have hc := OMA.HebbianLemmas.hebbian_coupling_identity τ hτ A W M hp
  simp only [eM,eW,Matrix.zero_mul,smul_zero,add_zero] at hc
  have hbase : M⁻¹*W*A = W := sub_eq_zero.mp <|
    (smul_eq_zero.mp eW).resolve_left (by norm_num)
  have hu := (Matrix.isUnit_iff_isUnit_det M).mp hp.isUnit
  have hw : W*A=M*W := by
    have hl := congrArg (fun B => M*B) hbase
    simpa only [← Matrix.mul_assoc,Matrix.mul_nonsing_inv M hu,Matrix.one_mul] using hl
  exact h x hx W M hyp (Matrix.isHermitian_iff_isSymm.mp hp.isHermitian).eq hw (sub_eq_zero.mp hc.symm)

end HebbianEnergyTaylor
end

section
namespace HebbianOrbitEnd

open Matrix Set OMA.S_aist_hebbian_antihebbian_global_stability

variable {k n : ℕ} {τ μ γ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
  {W : ℝ → Matrix (Fin k) (Fin n) ℝ} {M : ℝ → Matrix (Fin k) (Fin k) ℝ}

end HebbianOrbitEnd
end

section
namespace HebbianEquilibriumCluster

open Matrix Set Filter OMA.S_aist_hebbian_antihebbian_global_stability

variable {k n : ℕ} {τ c : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
  {W : Matrix (Fin k) (Fin n) ℝ} {M : Matrix (Fin k) (Fin k) ℝ}

theorem equilibrium_intertwines (hM : M.PosDef) (hw : rhsW A W M = 0) :
    (M⁻¹ * W) * A = M * (M⁻¹ * W) := by
  have hw' : M⁻¹ * W * A = W := sub_eq_zero.mp <|
    (smul_eq_zero.mp hw).resolve_left (by norm_num)
  rw [hw', ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit),
    Matrix.one_mul]

theorem rowSpan_finrank {F : Matrix (Fin k) (Fin n) ℝ} (hf : F * Fᵀ = 1) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range fun i => F i)) = k := by
  have hi : Function.LeftInverse (Matrix.toLin' F) (Matrix.toLin' Fᵀ) := by
    intro x
    rw [← Matrix.toLin'_mul_apply, hf]
    simp
  change Module.finrank ℝ (Submodule.span ℝ (Set.range Fᵀ.col)) = k
  rw [← Matrix.range_toLin', LinearMap.finrank_range_of_inj hi.injective]
  simp

theorem principal_of_high_eigenspaces {F : Matrix (Fin k) (Fin n) ℝ}
    (hf : F * Fᵀ = 1) (hk : Module.finrank ℝ (topSpace A c) = k)
    (hhigh : ∀ μ > c, Module.End.eigenspace (Matrix.toLin' A) μ ≤
      Submodule.span ℝ (Set.range fun i => F i)) :
    Submodule.span ℝ (Set.range fun i => F i) = topSpace A c := by
  apply Eq.symm
  apply Submodule.eq_of_le_of_finrank_eq
  · exact iSup_le fun μ => iSup_le (hhigh μ)
  · rw [hk, rowSpan_finrank hf]

theorem missing_high_eigenvector {F : Matrix (Fin k) (Fin n) ℝ}
    (hA : Aᵀ = A) (hM : Mᵀ = M) (hF : F * Fᵀ = 1) (hFA : F * A = M * F)
    (hk : Module.finrank ℝ (topSpace A c) = k)
    (hwrong : Submodule.span ℝ (Set.range fun i => F i) ≠ topSpace A c) :
    ∃ μ > c, ∃ v : Fin n → ℝ, v ≠ 0 ∧ A *ᵥ v = μ • v ∧ F *ᵥ v = 0 := by
  have h := mt (principal_of_high_eigenspaces hF hk) hwrong
  push Not at h
  obtain ⟨μ,hμ,hn⟩ := h
  obtain ⟨v,hev,hv⟩ := Set.not_subset.mp hn
  let P := Fᵀ * F
  have htr : A * Fᵀ = Fᵀ * M := by
    simpa only [transpose_mul,hA,hM] using congrArg Matrix.transpose hFA
  have hAP : A * P = P * A := by
    change A * (Fᵀ * F) = (Fᵀ * F) * A
    rw [← Matrix.mul_assoc, htr, Matrix.mul_assoc, ← hFA, ← Matrix.mul_assoc]
  have hFP : F * P = F := by
    change F * (Fᵀ * F) = F
    rw [← Matrix.mul_assoc, hF, Matrix.one_mul]
  have hev' : A *ᵥ v = μ • v := Module.End.mem_eigenspace_iff.mp hev
  refine ⟨μ,hμ,v - P *ᵥ v,?_,?_,?_⟩
  · intro hz
    apply hv
    rw [sub_eq_zero.mp hz]
    change P *ᵥ v ∈ Submodule.span ℝ (Set.range Fᵀ.col)
    rw [← Matrix.range_toLin']
    exact ⟨F *ᵥ v, Matrix.mulVec_mulVec v Fᵀ F⟩
  · rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hAP, ← Matrix.mulVec_mulVec, hev',
      Matrix.mulVec_smul, smul_sub]
  · rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hFP, sub_self]

theorem selected_low_eigenvalue {F : Matrix (Fin k) (Fin n) ℝ}
    (hA : Aᵀ = A) (hp : M.PosDef) (hF : F * Fᵀ = 1) (hFA : F * A = M * F)
    (hk : Module.finrank ℝ (topSpace A c) = k)
    (hwrong : Submodule.span ℝ (Set.range fun i => F i) ≠ topSpace A c) :
    ∃ i, hp.isHermitian.eigenvalues i ≤ c := by
  classical
  by_contra! hall
  apply hwrong
  apply Submodule.eq_of_le_of_finrank_eq
  swap
  · rw [rowSpan_finrank hF, hk]
  let U : Matrix (Fin k) (Fin k) ℝ := hp.isHermitian.eigenvectorUnitary
  have hM := (Matrix.isHermitian_iff_isSymm.mp hp.isHermitian).eq
  have htr : A * Fᵀ = Fᵀ * M := by
    simpa only [transpose_mul,hA,hM] using congrArg Matrix.transpose hFA
  have hcols : LinearMap.range (Matrix.toLin' (Fᵀ * U)) ≤ topSpace A c := by
    rw [Matrix.range_toLin', Submodule.span_le]
    rintro _ ⟨j,rfl⟩
    apply (le_iSup_of_le (hp.isHermitian.eigenvalues j)
      (le_iSup_of_le (hall j) le_rfl) :
      Module.End.eigenspace (Matrix.toLin' A) (hp.isHermitian.eigenvalues j) ≤ topSpace A c)
    apply Module.End.mem_eigenspace_iff.mpr
    change A *ᵥ (Fᵀ *ᵥ U.col j) = _ • (Fᵀ *ᵥ U.col j)
    rw [Matrix.mulVec_mulVec,htr,← Matrix.mulVec_mulVec]
    have hej : M *ᵥ U.col j = hp.isHermitian.eigenvalues j • U.col j :=
      hp.isHermitian.mulVec_eigenvectorBasis j
    rw [hej, Matrix.mulVec_smul]
  change Submodule.span ℝ (Set.range Fᵀ.col) ≤ topSpace A c
  rw [← Matrix.range_toLin']
  rintro _ ⟨x,rfl⟩
  apply hcols
  refine ⟨star U *ᵥ x, ?_⟩
  change (Fᵀ * U) *ᵥ (star U *ᵥ x) = Fᵀ *ᵥ x
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc,
    (show U * star U = 1 from Unitary.coe_mul_star_self hp.isHermitian.eigenvectorUnitary),
    Matrix.mul_one]

end HebbianEquilibriumCluster
end

section
namespace HebbianClusterTrace

open Matrix Set Filter
open scoped Topology

theorem equilibrium_eigenvalues {k n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {N : Matrix (Fin k) (Fin k) ℝ} {F : Matrix (Fin k) (Fin n) ℝ}
    (hA : A.PosDef) (hN : N.PosDef) (hF : F * Fᵀ = 1) (hFA : F * A = N * F) :
    ∃ s : Fin k → Fin n, ∀ i, hA.isHermitian.eigenvalues (s i) = hN.isHermitian.eigenvalues i := by
  classical
  have htr : A * Fᵀ = Fᵀ * N := by
    simpa only [transpose_mul,(Matrix.isHermitian_iff_isSymm.mp hA.isHermitian).eq,
      (Matrix.isHermitian_iff_isSymm.mp hN.isHermitian).eq] using congrArg Matrix.transpose hFA
  have hvals (i : Fin k) : ∃ j, hA.isHermitian.eigenvalues j = hN.isHermitian.eigenvalues i := by
    let v : Fin k → ℝ := hN.isHermitian.eigenvectorBasis i
    have hv : v ≠ 0 := by
      simpa [v] using hN.isHermitian.eigenvectorBasis.orthonormal.ne_zero i
    have he : N *ᵥ v = hN.isHermitian.eigenvalues i • v :=
      hN.isHermitian.mulVec_eigenvectorBasis i
    have hev : Module.End.HasEigenvector (Matrix.toLin' A) (hN.isHermitian.eigenvalues i) (Fᵀ *ᵥ v) := by
      constructor
      · apply Module.End.mem_eigenspace_iff.mpr
        change A *ᵥ (Fᵀ *ᵥ v) = _
        rw [Matrix.mulVec_mulVec,htr,← Matrix.mulVec_mulVec,he,Matrix.mulVec_smul]
      · intro hz
        apply hv
        calc
          v = F *ᵥ (Fᵀ *ᵥ v) := by rw [Matrix.mulVec_mulVec,hF,Matrix.one_mulVec]
          _ = 0 := by rw [hz,Matrix.mulVec_zero]
    have hmem := (Module.End.hasEigenvalue_of_hasEigenvector hev).mem_spectrum
    change _ ∈ spectrum ℝ (Matrix.toLinAlgEquiv' A) at hmem
    rwa [AlgEquiv.spectrum_eq,hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hmem
  choose s hs using hvals
  exact ⟨s,hs⟩

theorem equilibrium_trace_values {k n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {N : Matrix (Fin k) (Fin k) ℝ} {F : Matrix (Fin k) (Fin n) ℝ}
    (hA : A.PosDef) (hN : N.PosDef) (hF : F * Fᵀ = 1) (hFA : F * A = N * F) :
    ∃ s : Fin k → Fin n, N.trace = ∑ i, hA.isHermitian.eigenvalues (s i) := by
  obtain ⟨s,hs⟩ := equilibrium_eigenvalues hA hN hF hFA
  refine ⟨s,?_⟩
  rw [hN.isHermitian.trace_eq_sum_eigenvalues]
  exact Finset.sum_congr rfl fun i _ => by simpa using (hs i).symm

end HebbianClusterTrace
end

section
namespace HebbianQuarticLevels

open Matrix

private theorem power_posDef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (p : ℕ) : (A^p).PosDef :=
  (hA.posSemidef.pow p).posDef_iff_isUnit.mpr (hA.isUnit.pow p)

noncomputable def levels (k : ℕ) {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) : Finset ℝ :=
  (Finset.univ : Finset (Fin k → Fin n)).image (fun s =>
    (∑ i, (power_posDef hA 4).isHermitian.eigenvalues (s i)) / 8)

theorem intertwines_powers {k n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {N : Matrix (Fin k) (Fin k) ℝ} {F : Matrix (Fin k) (Fin n) ℝ}
    (h : F * A = N * F) (p : ℕ) : F * A^p = N^p * F := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ, pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, h, ← Matrix.mul_assoc]

theorem equilibrium_mem {k n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {N : Matrix (Fin k) (Fin k) ℝ} {F : Matrix (Fin k) (Fin n) ℝ}
    (hA : A.PosDef) (hN : N.PosDef) (hF : F * Fᵀ = 1) (hFA : F * A = N * F) :
    (N^4).trace / 8 ∈ levels k hA := by
  obtain ⟨s,hs⟩ := HebbianClusterTrace.equilibrium_trace_values (power_posDef hA 4)
    (power_posDef hN 4) hF (intertwines_powers hFA 4)
  exact Finset.mem_image.mpr ⟨s,Finset.mem_univ _,congrArg (fun x : ℝ => x/8) hs.symm⟩

end HebbianQuarticLevels
end

section
namespace HebbianFrameCorrection

open Matrix

variable {k n : ℕ}

private theorem scalar_polar (x : ℝ) (hx : 0 < x) :
    ((Real.sqrt x)⁻¹ - 1) * x * ((Real.sqrt x)⁻¹ - 1) ≤ (x-1)*(x-1) := by
  let y := Real.sqrt x
  have hy : 0 < y := Real.sqrt_pos.mpr hx
  have hsq : y^2 = x := Real.sq_sqrt hx.le
  change (y⁻¹-1)*x*(y⁻¹-1) ≤ _
  have h1 : (y⁻¹-1)*x*(y⁻¹-1) = (1-y)^2 := by
    rw [← hsq]
    field_simp [hy.ne']
  have h2 : (x-1)*(x-1) = (1-y)^2*(1+y)^2 := by rw [← hsq]; ring
  rw [h1,h2]
  exact le_mul_of_one_le_right (sq_nonneg _) (by nlinarith [sq_nonneg y])

theorem exists_row_normalization (E : Matrix (Fin k) (Fin n) ℝ) (hp : (E*Eᵀ).PosDef) :
    ∃ B : Matrix (Fin k) (Fin k) ℝ, Bᵀ=B ∧
      (B*E)*(B*E)ᵀ=1 ∧
      ((B*E-E)*(B*E-E)ᵀ).trace ≤ ((E*Eᵀ-1)*(E*Eᵀ-1)).trace := by
  let d := hp.isHermitian.eigenvalues
  let b := fun i => (Real.sqrt (d i))⁻¹
  let U := hp.isHermitian.eigenvectorUnitary
  let L := Unitary.conjStarAlgAut ℝ _ U
  let D := diagonal d
  let B := diagonal b
  have hG : E*Eᵀ = L D := by
    simpa only [L,U,D,d,Function.comp_def,RCLike.ofReal_real_eq_id,id_eq] using
      hp.isHermitian.spectral_theorem
  have htr (Z : Matrix (Fin k) (Fin k) ℝ) : (L Z).trace = Z.trace := by
    simp only [L,Unitary.conjStarAlgAut_apply,Matrix.trace_mul_cycle,Unitary.coe_star_mul_self,
      Matrix.one_mul]
  have hbi (i : Fin k) : b i*d i*b i=1 := by
    have hdi : 0 < d i := hp.eigenvalues_pos i
    have hs := Real.sqrt_pos.mpr hdi
    have he := Real.sq_sqrt hdi.le
    change (Real.sqrt (d i))⁻¹ * d i * (Real.sqrt (d i))⁻¹ = 1
    nth_rw 2 [← he]
    field_simp
  have hBD : B*D*B=1 := by
    simp only [B,D,Matrix.diagonal_mul_diagonal,hbi,Matrix.diagonal_one]
  have hbpos : B.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr (fun i =>
    inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hbT : (L B)ᵀ = L B :=
    (Matrix.isHermitian_iff_isSymm.mp (hbpos.mul_mul_conjTranspose_same
      (U : Matrix (Fin k) (Fin k) ℝ)).isHermitian).eq
  refine ⟨L B,hbT,?_,?_⟩
  · rw [transpose_mul,hbT,← Matrix.mul_assoc,Matrix.mul_assoc (L B) E,hG,
      ← map_mul,← map_mul,hBD,map_one]
  · have he : L B*E - E = (L B-1)*E := by rw [Matrix.sub_mul,Matrix.one_mul]
    rw [he,transpose_mul,transpose_sub,hbT,transpose_one,← Matrix.mul_assoc,
      Matrix.mul_assoc (L B-1) E,hG]
    have hs : L B - 1 = L (B-1) := by rw [map_sub,map_one]
    have hs' : L D - 1 = L (D-1) := by rw [map_sub,map_one]
    rw [hs,hs',← map_mul,← map_mul,← map_mul,htr,htr]
    have hdia : (1 : Matrix (Fin k) (Fin k) ℝ) = diagonal (fun _ => 1) :=
      Matrix.diagonal_one.symm
    simp only [B,D,hdia,Matrix.diagonal_sub,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal]
    exact Finset.sum_le_sum fun i _ => scalar_polar (d i) (hp.eigenvalues_pos i)

theorem posDef_of_gram_error {H : Matrix (Fin k) (Fin k) ℝ} (hs : H.IsHermitian)
    (hsmall : ((H-1)*(H-1)).trace < 1) : H.PosDef := by
  let d := hs.eigenvalues
  let U := hs.eigenvectorUnitary
  let L := Unitary.conjStarAlgAut ℝ _ U
  have hH : H = L (diagonal d) := by
    simpa only [L,U,d,Function.comp_def,RCLike.ofReal_real_eq_id,id_eq] using hs.spectral_theorem
  have htr (Z : Matrix (Fin k) (Fin k) ℝ) : (L Z).trace = Z.trace := by
    simp only [L,Unitary.conjStarAlgAut_apply,Matrix.trace_mul_cycle,Unitary.coe_star_mul_self,
      Matrix.one_mul]
  have hdiff : H-1 = L (diagonal d - diagonal (fun _ => 1)) := by
    rw [hH,map_sub,Matrix.diagonal_one,map_one]
  rw [hdiff,← map_mul,htr] at hsmall
  simp only [Matrix.diagonal_sub,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal] at hsmall
  apply hs.posDef_iff_eigenvalues_pos.mpr
  intro i
  have h := Finset.single_le_sum
    (f:=fun j : Fin k => (d j-1)*(d j-1)) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  change 0 < d i
  nlinarith only [h.trans_lt hsmall,sq_nonneg (d i)]

theorem same_supported_projection {J P : Matrix (Fin n) (Fin n) ℝ}
    (hJ : Jᵀ=J) (hP : Pᵀ=P) (hJJ : J*J=J) (hPP : P*P=P)
    (hPJ : P*J=P) (hsmall : ((J-P)*(J-P)).trace < 1) : J=P := by
  have hJP : J*P=P := by
    simpa only [transpose_mul,hJ,hP] using congrArg Matrix.transpose hPJ
  let D := J-P
  have hD : Dᵀ=D := by simp only [D,transpose_sub,hJ,hP]
  have hDD : D*D=D := by
    simp only [D, Matrix.mul_sub, Matrix.sub_mul,hJJ,hPJ,hJP,hPP]
    abel
  let H := 1-D
  have hs : H.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr
    (show H.IsSymm from by change Hᵀ=H; simp only [H,transpose_sub,transpose_one,hD])
  have he : H-1 = -D := by dsimp only [H]; abel
  have hp : H.PosDef := posDef_of_gram_error hs (by
    rw [he,neg_mul_neg]; exact hsmall)
  have hz : D*H=0 := by rw [show H=1-D from rfl, Matrix.mul_sub, Matrix.mul_one,hDD,sub_self]
  have hd : D=0 := by
    have h := congrArg (fun B => B*H⁻¹) hz
    have hu := (Matrix.isUnit_iff_isUnit_det H).mp hp.isUnit
    simpa only [Matrix.mul_assoc,Matrix.mul_nonsing_inv H hu,Matrix.mul_one,Matrix.zero_mul] using h
  exact sub_eq_zero.mp hd

theorem equilibrium_of_reducing_frame (τ : ℝ) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (U : Matrix (Fin k) (Fin n) ℝ) (ho : U*Uᵀ = 1)
    (hc : A*(Uᵀ*U) = (Uᵀ*U)*A) :
    let M := U*A*Uᵀ
    let W := M*U
    M.PosDef ∧ OMA.S_aist_hebbian_antihebbian_global_stability.rhsW A W M=0 ∧
      OMA.S_aist_hebbian_antihebbian_global_stability.rhsM τ A W M=0 := by
  let M := U*A*Uᵀ
  have hi : Function.LeftInverse Uᵀ.vecMul U.vecMul := by
    intro x
    change (x ᵥ* U) ᵥ* Uᵀ = x
    rw [Matrix.vecMul_vecMul,ho,Matrix.vecMul_one]
  have hp : M.PosDef := by
    simpa only [M,Matrix.conjTranspose_eq_transpose_of_trivial] using
      hA.mul_mul_conjTranspose_same hi.injective
  have hm : Mᵀ = M := (Matrix.isHermitian_iff_isSymm.mp hp.isHermitian).eq
  have hdet := (Matrix.isUnit_iff_isUnit_det M).mp hp.isUnit
  have hF : M⁻¹*(M*U) = U := by rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul M hdet,Matrix.one_mul]
  have hproj : U*(Uᵀ*U)=U := by rw [← Matrix.mul_assoc,ho,Matrix.one_mul]
  have hA' : U*A = M*U := by
    change U*A=(U*A*Uᵀ)*U
    calc U*A = (U*(Uᵀ*U))*A := by rw [hproj]
         _ = (U*A*Uᵀ)*U := by rw [Matrix.mul_assoc U (Uᵀ*U) A,← hc]; simp only [Matrix.mul_assoc]
  refine ⟨hp,?_,?_⟩
  · change (2:ℝ) • (M⁻¹*(M*U)*A - M*U)=0
    rw [hF,hA',sub_self,smul_zero]
  · change τ⁻¹ • (M⁻¹*(M*U)*A*(M*U)ᵀ*M⁻¹-M)=0
    rw [hF,transpose_mul,hm,← Matrix.mul_assoc (U*A) Uᵀ M]
    change τ⁻¹ • ((M*M)*M⁻¹-M)=0
    rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv M hdet,Matrix.mul_one,sub_self,smul_zero]

open scoped Matrix.Norms.Frobenius

theorem norm_sq_eq_trace (V : Matrix (Fin k) (Fin n) ℝ) : ‖V‖^2=(V*Vᵀ).trace := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.transpose_apply,← pow_two]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem normalize_near_identity (E : Matrix (Fin k) (Fin n) ℝ)
    (h : ‖E*Eᵀ-1‖ < 1) : ∃ B : Matrix (Fin k) (Fin k) ℝ, Bᵀ=B ∧
    (B*E)*(B*E)ᵀ=1 ∧ ‖B*E-E‖ ≤ ‖E*Eᵀ-1‖ := by
  have hsym : (E*Eᵀ-1)ᵀ=E*Eᵀ-1 := by simp only [transpose_sub,transpose_mul,
    transpose_transpose,transpose_one]
  have hs : (E*Eᵀ).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr
    (show (E*Eᵀ).IsSymm from by change (E*Eᵀ)ᵀ=_; rw [transpose_mul,transpose_transpose])
  have hgram : ‖E*Eᵀ-1‖^2 = ((E*Eᵀ-1)*(E*Eᵀ-1)).trace := by
    rw [norm_sq_eq_trace,hsym]
  have hsq : ‖E*Eᵀ-1‖^2 < 1 := by
    nlinarith only [mul_pos (sub_pos.mpr h) (show 0 < 1+‖E*Eᵀ-1‖ by positivity)]
  have hp := posDef_of_gram_error hs (by rw [← hgram]; exact hsq)
  obtain ⟨B,hB,hu,he⟩ := exists_row_normalization E hp
  refine ⟨B,hB,hu,?_⟩
  exact le_of_pow_le_pow_left₀ (by norm_num : (2:ℕ)≠0) (norm_nonneg _)
    (by rw [norm_sq_eq_trace,hgram]; exact he)

theorem lift_nearby_projection (U : Matrix (Fin k) (Fin n) ℝ) (ho : U*Uᵀ=1)
    (J : Matrix (Fin n) (Fin n) ℝ) (hs : Jᵀ=J) (hj : J*J=J) :
    let δ := ‖J-Uᵀ*U‖
    let b := ‖U‖
    b^2*δ < 1 → (1+2*b*(b^2+b))*δ < 1 →
    ∃ V : Matrix (Fin k) (Fin n) ℝ, V*Vᵀ=1 ∧ Vᵀ*V=J ∧ ‖V-U‖ ≤ (b^2+b)*δ := by
  intro δ b hg hp
  let T := Uᵀ*U
  let Y := U*J
  have hUT : U*T = U := by change U*(Uᵀ*U)=U; rw [← Matrix.mul_assoc,ho,Matrix.one_mul]
  have hY : Y-U = U*(J-T) := by rw [Matrix.mul_sub,hUT]
  have hYG : Y*Yᵀ-1 = (U*(J-T))*Uᵀ := by
    simp only [Y,transpose_mul,hs,Matrix.mul_sub,hUT,Matrix.sub_mul,ho]
    rw [← Matrix.mul_assoc,Matrix.mul_assoc U J J,hj]
  have hYnorm : ‖Y-U‖ ≤ b*δ := by rw [hY]; exact Matrix.frobenius_norm_mul U (J-T)
  have hGnorm : ‖Y*Yᵀ-1‖ ≤ b^2*δ := by
    rw [hYG,pow_two]
    calc ‖U*(J-T)*Uᵀ‖ ≤ ‖U*(J-T)‖*‖Uᵀ‖ := Matrix.frobenius_norm_mul _ _
         _ ≤ (b*δ)*b := by rw [Matrix.frobenius_norm_transpose]; gcongr; exact Matrix.frobenius_norm_mul _ _
         _ = (b*b)*δ := by ring
  obtain ⟨B,_,hV,hn⟩ := normalize_near_identity Y (hGnorm.trans_lt hg)
  let V := B*Y
  change V*Vᵀ=1 at hV
  have hdist : ‖V-U‖ ≤ (b^2+b)*δ := by
    calc ‖V-U‖ ≤ ‖V-Y‖+‖Y-U‖ := by simpa only [dist_eq_norm] using dist_triangle V Y U
         _ ≤ b^2*δ+b*δ := add_le_add (hn.trans hGnorm) hYnorm
         _ = (b^2+b)*δ := by ring
  have hvnorm : ‖V‖ = b := by
    have he : ‖V‖^2 = ‖U‖^2 := by rw [norm_sq_eq_trace,norm_sq_eq_trace,hV,ho]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he
  let P := Vᵀ*V
  have hP : Pᵀ=P := by simp only [P,transpose_mul,transpose_transpose]
  have hPP : P*P=P := by
    change (Vᵀ*V)*(Vᵀ*V)=Vᵀ*V
    rw [Matrix.mul_assoc,← Matrix.mul_assoc V Vᵀ V,hV,Matrix.one_mul]
  have hVJ : V*J=V := by simp only [V,Y,Matrix.mul_assoc,hj]
  have hPJ : P*J=P := by rw [show P=Vᵀ*V from rfl,Matrix.mul_assoc,hVJ]
  have hdiff : T-P = Uᵀ*(U-V)+(U-V)ᵀ*V := by
    simp only [T,P,transpose_sub,Matrix.mul_sub,Matrix.sub_mul]; abel
  have hTP : ‖T-P‖ ≤ 2*b*‖V-U‖ := by
    rw [hdiff]
    calc ‖Uᵀ*(U-V)+(U-V)ᵀ*V‖ ≤ ‖Uᵀ*(U-V)‖+‖(U-V)ᵀ*V‖ := norm_add_le _ _
         _ ≤ ‖Uᵀ‖*‖U-V‖+‖(U-V)ᵀ‖*‖V‖ :=
           add_le_add (Matrix.frobenius_norm_mul _ _) (Matrix.frobenius_norm_mul _ _)
         _ = 2*b*‖V-U‖ := by simp only [Matrix.frobenius_norm_transpose,norm_sub_rev U V,hvnorm,b]; ring
  have hnear : ‖J-P‖ < 1 := by
    have tri : ‖J-P‖ ≤ ‖J-T‖+‖T-P‖ := by simpa only [dist_eq_norm] using dist_triangle J T P
    have h := tri.trans (add_le_add (le_refl ‖J-T‖) hTP)
    have hm := mul_le_mul_of_nonneg_left hdist (show 0 ≤ 2*b by dsimp [b]; positivity)
    change ‖J-P‖ ≤ δ+2*b*‖V-U‖ at h
    nlinarith only [h,hm,hp]
  have he : ((J-P)*(J-P)).trace < 1 := by
    have hJP : (J-P)ᵀ=J-P := by rw [transpose_sub,hs,hP]
    have hh := norm_sq_eq_trace (J-P)
    rw [hJP] at hh
    rw [← hh]
    nlinarith only [mul_pos (sub_pos.mpr hnear) (show 0 < 1+‖J-P‖ by positivity)]
  exact ⟨V,hV,(same_supported_projection hs hP hj hPP hPJ he).symm,hdist⟩

theorem physical_distance_bounds (E V : Matrix (Fin k) (Fin n) ℝ)
    (M : Matrix (Fin k) (Fin k) ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    let M₀ := V*A*Vᵀ
    ‖M-M₀‖ ≤ ‖M‖*‖E*Eᵀ-1‖ + ‖E*A-M*E‖*‖E‖ + (‖E‖+‖V‖)*‖A‖*‖E-V‖ ∧
    ‖M*E-M₀*V‖ ≤ ‖M‖*‖E-V‖ + ‖M-M₀‖*‖V‖ := by
  intro M₀
  have h1 : M-E*A*Eᵀ = M*(1-E*Eᵀ) - (E*A-M*E)*Eᵀ := by
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.mul_assoc]; abel
  have h2 : E*A*Eᵀ-M₀ = (E-V)*A*Eᵀ + (V*A)*(E-V)ᵀ := by
    simp only [M₀,Matrix.sub_mul,transpose_sub,Matrix.mul_sub]; abel
  have hat : ‖(E-V)*A*Eᵀ‖ ≤ ‖E-V‖*‖A‖*‖E‖ := by
    calc ‖(E-V)*A*Eᵀ‖ ≤ ‖(E-V)*A‖*‖Eᵀ‖ := Matrix.frobenius_norm_mul _ _
         _ ≤ ‖E-V‖*‖A‖*‖E‖ := by rw [Matrix.frobenius_norm_transpose]; gcongr; exact Matrix.frobenius_norm_mul _ _
  have hbt : ‖V*A*(E-V)ᵀ‖ ≤ ‖V‖*‖A‖*‖E-V‖ := by
    calc ‖V*A*(E-V)ᵀ‖ ≤ ‖V*A‖*‖(E-V)ᵀ‖ := Matrix.frobenius_norm_mul _ _
         _ ≤ ‖V‖*‖A‖*‖E-V‖ := by rw [Matrix.frobenius_norm_transpose]; gcongr; exact Matrix.frobenius_norm_mul _ _
  constructor
  · have ha : ‖M-E*A*Eᵀ‖ ≤ ‖M‖*‖E*Eᵀ-1‖ + ‖E*A-M*E‖*‖E‖ := by
      rw [h1]
      have hh := add_le_add (Matrix.frobenius_norm_mul M (1-E*Eᵀ))
        (Matrix.frobenius_norm_mul (E*A-M*E) Eᵀ)
      rw [norm_sub_rev 1 (E*Eᵀ),Matrix.frobenius_norm_transpose] at hh
      exact (norm_sub_le _ _).trans hh
    have hb : ‖E*A*Eᵀ-M₀‖ ≤ (‖E‖+‖V‖)*‖A‖*‖E-V‖ := by
      rw [h2]
      exact (norm_add_le _ _).trans ((add_le_add hat hbt).trans_eq (by ring))
    exact (show ‖M-M₀‖ ≤ ‖M-E*A*Eᵀ‖+‖E*A*Eᵀ-M₀‖ by
      simpa only [dist_eq_norm] using dist_triangle M (E*A*Eᵀ) M₀).trans (add_le_add ha hb)
  · have he : M*E-M₀*V = M*(E-V)+(M-M₀)*V := by
      simp only [Matrix.mul_sub,Matrix.sub_mul]; abel
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add (Matrix.frobenius_norm_mul _ _) (Matrix.frobenius_norm_mul _ _))

end HebbianFrameCorrection
end

section
namespace HebbianFrameResidual

open Matrix OMA.S_aist_hebbian_antihebbian_global_stability
open scoped Matrix.Norms.Frobenius

variable {k n : ℕ} {τ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
  {W : Matrix (Fin k) (Fin n) ℝ} {M : Matrix (Fin k) (Fin k) ℝ}

theorem defect_le_velocity (hτ : τ ≠ 0) (hM : M.PosDef) :
    ‖W*Wᵀ-M*M‖ ≤ |τ| *‖M‖*‖rhsM τ A W M‖ + (1/2:ℝ)*‖W‖*‖rhsW A W M‖ := by
  let P := rhsW A W M
  let Q := rhsM τ A W M
  have hD : W*Wᵀ-M*M = τ • (Q*M) - (1/2:ℝ) • (P*Wᵀ) :=
    eq_sub_of_add_eq (OMA.HebbianLemmas.hebbian_coupling_identity τ hτ A W M hM).symm
  rw [hD]
  calc
    ‖τ • (Q*M) - (1/2:ℝ) • (P*Wᵀ)‖ ≤ ‖τ • (Q*M)‖ + ‖(1/2:ℝ) • (P*Wᵀ)‖ := norm_sub_le _ _
    _ = |τ| *‖Q*M‖ + (1/2:ℝ)*‖P*Wᵀ‖ := by rw [norm_smul,norm_smul,Real.norm_eq_abs]; norm_num
    _ ≤ |τ| *(‖Q‖*‖M‖) + (1/2:ℝ)*(‖P‖*‖Wᵀ‖) := by
      exact add_le_add (mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul _ _) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul _ _) (by norm_num))
    _ = _ := by rw [Matrix.frobenius_norm_transpose]; dsimp [P,Q]; ring

theorem filter_gram_error (hM : M.PosDef) :
    let E := M⁻¹*W
    ‖E*Eᵀ-1‖ ≤ ‖M⁻¹‖^2 * ‖W*Wᵀ-M*M‖ := by
  let D := W*Wᵀ-M*M
  have hu := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hs := (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian).eq
  have hI : (M⁻¹)ᵀ = M⁻¹ := by rw [transpose_nonsing_inv,hs]
  have hD : (M⁻¹*W)*(M⁻¹*W)ᵀ-1 = (M⁻¹ * D) * M⁻¹ := by
    simp only [D,transpose_mul,hI,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc,
      Matrix.mul_nonsing_inv M hu,Matrix.mul_one,Matrix.nonsing_inv_mul M hu]
  change ‖(M⁻¹*W)*(M⁻¹*W)ᵀ-1‖ ≤ ‖M⁻¹‖^2 * ‖D‖
  rw [hD]
  calc
    ‖M⁻¹*D*M⁻¹‖ ≤ ‖M⁻¹*D‖*‖M⁻¹‖ := Matrix.frobenius_norm_mul _ _
    _ ≤ (‖M⁻¹‖*‖D‖)*‖M⁻¹‖ :=
      mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
    _ = _ := by ring

theorem filter_intertwining (hM : M.PosDef) :
    (M⁻¹*W)*A-M*(M⁻¹*W) = (1/2:ℝ) • rhsW A W M := by
  rw [← Matrix.mul_assoc M,Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit),
    Matrix.one_mul,rhsW,smul_smul]
  norm_num

theorem intertwining_perturb (E U : Matrix (Fin k) (Fin n) ℝ) :
    ‖U*A-M*U‖ ≤ ‖E*A-M*E‖ + (‖A‖+‖M‖)*‖U-E‖ := by
  have he : U*A-M*U=(E*A-M*E)+((U-E)*A-M*(U-E)) := by
    simp only [Matrix.sub_mul,Matrix.mul_sub]
    abel
  calc
    ‖U*A-M*U‖ ≤ ‖E*A-M*E‖ + ‖(U-E)*A-M*(U-E)‖ := he ▸ norm_add_le _ _
    _ ≤ ‖E*A-M*E‖ + (‖(U-E)*A‖+‖M*(U-E)‖) :=
      add_le_add le_rfl (norm_sub_le _ _)
    _ ≤ ‖E*A-M*E‖ + (‖U-E‖*‖A‖+‖M‖*‖U-E‖) :=
      add_le_add le_rfl (add_le_add (Matrix.frobenius_norm_mul _ _) (Matrix.frobenius_norm_mul _ _))
    _ = _ := by ring

theorem commutator_le (hA : Aᵀ=A) (hM : Mᵀ=M) (U : Matrix (Fin k) (Fin n) ℝ) :
    ‖A*(Uᵀ*U)-(Uᵀ*U)*A‖ ≤ 2*‖U‖*‖U*A-M*U‖ := by
  let B := U*A-M*U
  have he : A*(Uᵀ*U)-(Uᵀ*U)*A=Bᵀ*U-Uᵀ*B := by
    simp only [B,transpose_sub,transpose_mul,hA,hM,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]
    abel
  rw [he]
  calc
    ‖Bᵀ*U-Uᵀ*B‖ ≤ ‖Bᵀ*U‖+‖Uᵀ*B‖ := norm_sub_le _ _
    _ ≤ ‖Bᵀ‖*‖U‖+‖Uᵀ‖*‖B‖ := add_le_add (Matrix.frobenius_norm_mul _ _) (Matrix.frobenius_norm_mul _ _)
    _ = _ := by simp only [Matrix.frobenius_norm_transpose,B]; ring

theorem normalized_physical_frame (hτ : τ ≠ 0) (hM : M.PosDef) (hA : Aᵀ=A) :
    let P := rhsW A W M
    let Q := rhsM τ A W M
    let G := ‖M⁻¹‖^2 * (|τ| *‖M‖*‖Q‖+(1/2:ℝ)*‖W‖*‖P‖)
    G < 1 → ∃ U : Matrix (Fin k) (Fin n) ℝ, U*Uᵀ=1 ∧ ‖U-M⁻¹*W‖ ≤ G ∧
      ‖A*(Uᵀ*U)-(Uᵀ*U)*A‖ ≤ 2*‖U‖*((1/2:ℝ)*‖P‖+(‖A‖+‖M‖)*G) := by
  intro P Q G hg
  let E := M⁻¹*W
  have hG : ‖E*Eᵀ-1‖ ≤ G := (filter_gram_error (W:=W) hM).trans
    (mul_le_mul_of_nonneg_left (defect_le_velocity (A:=A) hτ hM) (sq_nonneg _))
  obtain ⟨B,_,hO,hB⟩ := HebbianFrameCorrection.normalize_near_identity E (hG.trans_lt hg)
  let U := B*E
  have hu : ‖U-E‖ ≤ G := hB.trans hG
  refine ⟨U,hO,hu,?_⟩
  have he : ‖E*A-M*E‖ = (1/2:ℝ)*‖P‖ := by
    change ‖(M⁻¹*W)*A-M*(M⁻¹*W)‖ = _
    rw [filter_intertwining hM,norm_smul,Real.norm_eq_abs]
    norm_num [P]
  have hh := intertwining_perturb (A:=A) (M:=M) E U
  rw [he] at hh
  exact (commutator_le hA (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian).eq U).trans
    (mul_le_mul_of_nonneg_left (hh.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hu (add_nonneg (norm_nonneg _) (norm_nonneg _)))) ) (by positivity))

end HebbianFrameResidual
end

section
namespace HebbianOmegaChains

open Set Filter Relation
open scoped Topology

variable {X : Type*} [MetricSpace X]

theorem omega_subset_absorber (φ : Flow ℝ X) (x₀ : X) {C : Set X}
    (hc : IsCompact C) (htail : ∀ᶠ t in atTop, φ t x₀ ∈ C) :
    omegaLimit atTop φ ({x₀} : Set X) ⊆ C := by
  have hmaps : ∀ᶠ t in atTop, MapsTo (φ t) {x₀} C := by
    filter_upwards [htail] with t ht
    simpa [MapsTo] using ht
  refine (omegaLimit_subset_closure_image2 atTop φ ({x₀} : Set X) hmaps).trans ?_
  exact closure_minimal (image2_subset_iff.mpr fun _t ht => ht) hc.isClosed

theorem compact_limit (φ : Flow ℝ X) (x₀ : X) {C : Set X}
    (hc : IsCompact C) (htail : ∀ᶠ t in atTop, φ t x₀ ∈ C) :
    IsCompact (omegaLimit atTop φ ({x₀} : Set X)) :=
  hc.of_isClosed_subset (isClosed_omegaLimit _ _ _) (omega_subset_absorber φ x₀ hc htail)

theorem omega_internal_chains (φ : Flow ℝ X) (x₀ : X) {C : Set X}
    (hc : IsCompact C) (htail : ∀ᶠ t in atTop, φ t x₀ ∈ C)
    {ε : ℝ} (hε : 0 < ε)
    (x y : omegaLimit atTop φ ({x₀} : Set X)) :
    ReflTransGen (fun p q : omegaLimit atTop φ ({x₀} : Set X) =>
      ∃ t ∈ Icc (1 : ℝ) 2, dist (φ t p.val) q.val < ε) x y := by
  let K := omegaLimit atTop φ ({x₀} : Set X)
  have hmaps : ∀ᶠ t in atTop, MapsTo (φ t) {x₀} C := by
    filter_upwards [htail] with t ht
    simpa [MapsTo] using ht
  have hKC : K ⊆ C := omega_subset_absorber φ x₀ hc htail
  obtain ⟨δ, hδ, hun⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod hc).uniformContinuousOn_of_continuous
      (φ.cont'.continuousOn : ContinuousOn (Function.uncurry φ.toFun) (Icc (1:ℝ) 2 ×ˢ C)))
    (ε/2) (half_pos hε)
  let d := min δ (ε/2)
  have hd : 0 < d := lt_min hδ (half_pos hε)
  have hUniform {v : ℝ} (hv : v ∈ Icc (1:ℝ) 2) {p q : X} (hp : p ∈ C) (hq : q ∈ C)
      (h : dist p q < d) : dist (φ v p) (φ v q) < ε/2 := by
    apply hun _ (show (v,p) ∈ Icc (1:ℝ) 2 ×ˢ C from ⟨hv,hp⟩)
      _ (show (v,q) ∈ Icc (1:ℝ) 2 ×ˢ C from ⟨hv,hq⟩)
    simpa [Prod.dist_eq] using h.trans_le (min_le_left δ (ε/2))
  let U := ⋃ p : K, Metric.ball p.val d
  have ho : IsOpen U := isOpen_iUnion fun _ => Metric.isOpen_ball
  have hKu : K ⊆ U := fun p hp => mem_iUnion.mpr ⟨⟨p,hp⟩, Metric.mem_ball_self hd⟩
  have hn := eventually_mapsTo_of_isCompact_absorbing_of_isOpen_of_omegaLimit_subset
    atTop φ ({x₀} : Set X) hc hmaps ho hKu
  obtain ⟨T, hT⟩ := eventually_atTop.1 (htail.and hn)
  have hvis (p : K) (b : ℝ) : ∃ t ≥ b, dist (φ t x₀) p.val < d := by
    have hcl := (mem_omegaLimit_singleton_iff_mapClusterPt atTop φ x₀ p.val).1 p.property
    exact frequently_atTop.1 (mapClusterPt_iff_frequently.mp hcl (Metric.ball p.val d)
      (Metric.ball_mem_nhds _ hd)) b
  obtain ⟨s, hs, hxs⟩ := hvis x T
  obtain ⟨t, ht, hyt⟩ := hvis y (s+1)
  let R (p q : K) := ∃ v ∈ Icc (1:ℝ) 2, dist (φ v p.val) q.val < ε
  have hreach (j : ℕ) : ∃ p : K, ReflTransGen R x p ∧ dist p.val (φ (s+j) x₀) < d := by
    induction j with
    | zero => exact ⟨x,.refl, by simpa [dist_comm] using hxs⟩
    | succ j ih =>
      obtain ⟨p, hp, hclose⟩ := ih
      have hj : T ≤ s+(j:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
      have hj' : T ≤ s+((j+1:ℕ):ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (j+1)]
      have hn' : φ (s+((j+1:ℕ):ℝ)) x₀ ∈ U := (hT _ hj').2 (mem_singleton _)
      obtain ⟨q,hq⟩ := mem_iUnion.mp hn'
      change dist (φ _ x₀) q.val < d at hq
      have he := hUniform (v := 1) (by constructor <;> norm_num) (hKC p.property)
        (hT _ hj).1 hclose
      rw [← φ.map_add] at he
      have heq : 1+(s+(j:ℝ))=s+((j+1:ℕ):ℝ) := by push_cast; ring
      rw [heq] at he
      exact ⟨q,hp.tail ⟨1, by constructor <;> norm_num,
        (dist_triangle _ _ _).trans_lt (by linarith [hq.trans_le (min_le_right δ (ε/2))])⟩,
        by rwa [dist_comm]⟩
  let N := ⌊t-s-1⌋₊
  have hN : (N:ℝ) ≤ t-s-1 := Nat.floor_le (by linarith)
  have hN' : t-s-1 < (N:ℝ)+1 := Nat.lt_floor_add_one _
  let v := t-(s+N)
  have hv : v ∈ Icc (1:ℝ) 2 := by dsimp [v]; constructor <;> linarith
  obtain ⟨p,hp,hpclose⟩ := hreach N
  have hTN : T ≤ s+(N:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have he := hUniform hv (hKC p.property) (hT _ hTN).1 hpclose
  rw [← φ.map_add, show v+(s+(N:ℝ))=t by dsimp [v]; ring] at he
  exact hp.tail ⟨v,hv,(dist_triangle _ _ _).trans_lt
    (by linarith [hyt.trans_le (min_le_right δ (ε/2))])⟩

def limitFlow (φ : Flow ℝ X) (x₀ : X) :
    Flow ℝ (omegaLimit atTop φ ({x₀} : Set X)) :=
  φ.restrict (Flow.isInvariant_omegaLimit atTop φ {x₀} (fun t =>
    tendsto_atTop.2 (fun b => eventually_atTop.2 ⟨b-t, fun a ha => by
      change b ≤ t+a
      linarith⟩)))

theorem omega_hasUnitChains (φ : Flow ℝ X) (x₀ : X) {C : Set X}
    (hc : IsCompact C) (htail : ∀ᶠ t in atTop, φ t x₀ ∈ C) :
    ∀ ε : ℝ, 0 < ε → ∀ x y : omegaLimit atTop φ ({x₀} : Set X),
      ReflTransGen (fun p q => ∃ t : ℝ, 1 ≤ t ∧ dist (limitFlow φ x₀ t p) q < ε) x y := by
  intro ε hε x y
  apply ReflTransGen.mono _ x y (omega_internal_chains φ x₀ hc htail hε x y)
  rintro p q ⟨t,ht,hd⟩
  exact ⟨t, ht.1, hd⟩

end HebbianOmegaChains
end

section
namespace HebbianChainLyapunov

open Set Relation

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X]

def HasUnitChains (φ : ℝ → X → X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ x y : X,
    ReflTransGen (fun p q : X => ∃ t : ℝ, 1 ≤ t ∧ dist (φ t p) q < ε) x y

private theorem cannot_rise {φ : ℝ → X → X} {V : X → ℝ} {levels : Set ℝ}
    (hφ : Continuous (φ 1)) (hV : Continuous V) (hfin : levels.Finite)
    (hdec : ∀ x, V (φ 1 x) ≤ V x)
    (hlater : ∀ x t, 1 ≤ t → V (φ t x) ≤ V (φ 1 x))
    (hcrit : ∀ x, V (φ 1 x) = V x → V x ∈ levels)
    (hchain : HasUnitChains φ) (x y : X) : ¬ V x < V y := by
  intro hxy
  obtain ⟨a, ⟨hxa, hay⟩, ha⟩ := (Ioo_infinite hxy).exists_notMem_finite hfin
  let K : Set X := {p | V p ≤ a}
  have hK : IsCompact K := (isClosed_le hV continuous_const).isCompact
  obtain ⟨z, hz, hmax⟩ := hK.exists_isMaxOn (show K.Nonempty from ⟨x, hxa.le⟩)
    ((hV.comp hφ).continuousOn)
  have hzle : V z ≤ a := hz
  have hstrict : V (φ 1 z) < a := by
    refine lt_of_le_of_ne ((hdec z).trans hzle) ?_
    intro he
    have hza : V z = a := le_antisymm hzle (he ▸ hdec z)
    exact ha (hza ▸ hcrit z (he.trans hza.symm))
  obtain ⟨ε, hε, hunif⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hV) (a - V (φ 1 z)) (sub_pos.mpr hstrict)
  have hstep {p q : X} (hp : p ∈ K)
      (hpq : ∃ t : ℝ, 1 ≤ t ∧ dist (φ t p) q < ε) : q ∈ K := by
    obtain ⟨t, ht, hdist⟩ := hpq
    have jump := hunif hdist
    rw [Real.dist_eq] at jump
    have hbelow : V (φ 1 p) ≤ V (φ 1 z) := isMaxOn_iff.mp hmax p hp
    have hbound := hlater p t ht
    change V q ≤ a
    linarith [(abs_lt.mp jump).1]
  have hpres {p q : X}
      (hreach : ReflTransGen (fun u v : X => ∃ t : ℝ, 1 ≤ t ∧ dist (φ t u) v < ε) p q)
      (hp : p ∈ K) : q ∈ K := by
    induction hreach with
    | refl => exact hp
    | tail _ hlast ih => exact hstep ih hlast
  have hyK : y ∈ K := hpres (hchain ε hε x y) hxa.le
  exact (not_le_of_gt hay) hyK

theorem constant_of_finite_stationary_values
    {φ : ℝ → X → X} {V : X → ℝ} {levels : Set ℝ}
    (hφ : Continuous (φ 1)) (hV : Continuous V) (hfin : levels.Finite)
    (hdec : ∀ x, V (φ 1 x) ≤ V x)
    (hlater : ∀ x t, 1 ≤ t → V (φ t x) ≤ V (φ 1 x))
    (hcrit : ∀ x, V (φ 1 x) = V x → V x ∈ levels)
    (hchain : HasUnitChains φ) (x y : X) : V x = V y := by
  exact le_antisymm
    (le_of_not_gt (cannot_rise hφ hV hfin hdec hlater hcrit hchain y x))
    (le_of_not_gt (cannot_rise hφ hV hfin hdec hlater hcrit hchain x y))

end HebbianChainLyapunov

namespace HebbianChainLyapunov

open Set
variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X]

theorem stationary_of_equal_endpoints {v : ℝ → ℝ} {g : ℝ}
    (hm : AntitoneOn v (Ici 0)) (he : v 1 = v 0)
    (hd : HasDerivWithinAt v g (Ici 0) 0) : g = 0 := by
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hc : HasDerivWithinAt v 0 (Icc 0 1) 0 := by
    apply (hasDerivWithinAt_const (0 : ℝ) (Icc (0 : ℝ) 1) (v 0)).congr_of_mem _ h0
    intro t ht
    refine le_antisymm (hm (mem_Ici.mpr (le_refl (0:ℝ))) (mem_Ici.mpr ht.1) ht.1) ?_
    rw [← he]
    exact hm (mem_Ici.mpr ht.1) (mem_Ici.mpr (zero_le_one : (0:ℝ) ≤ 1)) ht.2
  have hu := uniqueDiffOn_Icc_zero_one 0 h0
  exact ((hd.mono Icc_subset_Ici_self).derivWithin hu).symm.trans (hc.derivWithin hu)

theorem constant_of_finite_zero_derivative_values
    {φ : ℝ → X → X} {V g : X → ℝ} {levels : Set ℝ}
    (hzero : ∀ x, φ 0 x = x) (hφ : Continuous (φ 1))
    (hV : Continuous V) (hfin : levels.Finite)
    (hm : ∀ x, AntitoneOn (fun t => V (φ t x)) (Ici 0))
    (hd : ∀ x, HasDerivWithinAt (fun t => V (φ t x)) (g x) (Ici 0) 0)
    (hcrit : ∀ x, g x = 0 → V x ∈ levels)
    (hchain : HasUnitChains φ) (x y : X) : V x = V y := by
  apply constant_of_finite_stationary_values hφ hV hfin _ _ _ hchain
  · intro z
    simpa only [hzero] using hm z (mem_Ici.mpr (le_refl (0:ℝ)))
      (mem_Ici.mpr (zero_le_one : (0:ℝ) ≤ 1)) zero_le_one
  · intro z t ht
    exact hm z (mem_Ici.mpr (zero_le_one : (0:ℝ) ≤ 1)) (mem_Ici.mpr (zero_le_one.trans ht)) ht
  · intro z heq
    apply hcrit z
    apply stationary_of_equal_endpoints (hm z) _ (hd z)
    simpa only [hzero] using heq

end HebbianChainLyapunov
end

section
namespace HebbianStationaryRank

open Matrix

theorem trace_eq_scaled_rank {k n : ℕ} (B : Matrix (Fin k) (Fin n) ℝ) {μ : ℝ}
    (hμ : 0 < μ) (hcubic : (B * Bᵀ) * B = (μ ^ 2) • B) :
    ∃ r : ℕ, r ≤ k ∧ (B * Bᵀ).trace = μ ^ 2 * (r : ℝ) := by
  let G := B * Bᵀ
  let a := μ ^ 2
  have ha : a ≠ 0 := pow_ne_zero 2 hμ.ne'
  have hG : G * G = a • G := by
    change (B * Bᵀ) * (B * Bᵀ) = (μ^2) • (B * Bᵀ)
    rw [← Matrix.mul_assoc (B * Bᵀ), hcubic, Matrix.smul_mul]
  let P := a⁻¹ • G
  have hP : P * P = P := by
    change (a⁻¹ • G) * (a⁻¹ • G) = a⁻¹ • G
    rw [Matrix.smul_mul, Matrix.mul_smul, hG, smul_smul a⁻¹ a G, inv_mul_cancel₀ ha, one_smul]
  have hid : IsIdempotentElem P.toLin' := by
    change P.toLin'.comp P.toLin' = P.toLin'
    rw [← Matrix.toLin'_mul, hP]
  let r := Module.finrank ℝ (LinearMap.range P.toLin')
  have htr : P.trace = (r : ℝ) := by
    rw [← Matrix.trace_toLin'_eq]
    exact ((LinearMap.isProj_range_iff_isIdempotentElem P.toLin').mpr hid).trace
  have hr : r ≤ k := by
    simpa [r] using Submodule.finrank_le (LinearMap.range P.toLin')
  refine ⟨r, hr, ?_⟩
  change G.trace = a * (r : ℝ)
  rw [← htr]
  change G.trace = a * (a⁻¹ • G).trace
  rw [Matrix.trace_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]

theorem cubic_of_image_pinning {k n : ℕ} (B : Matrix (Fin k) (Fin n) ℝ) (μ : ℝ)
    (hp : ∀ x, (B * Bᵀ) *ᵥ (B *ᵥ x) = μ ^ 2 • (B *ᵥ x)) :
    (B * Bᵀ) * B = (μ ^ 2) • B := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  simpa only [Matrix.mulVec_mulVec, Matrix.smul_mulVec] using hp x

theorem finite_pinned_values (k n : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    ∃ T : Finset ℝ, ∀ B : Matrix (Fin k) (Fin n) ℝ,
      (∀ x, (B * Bᵀ) *ᵥ (B *ᵥ x) = μ ^ 2 • (B *ᵥ x)) →
      (B * Bᵀ).trace ∈ T := by
  classical
  refine ⟨(Finset.range (k + 1)).image (fun r : ℕ => μ ^ 2 * (r : ℝ)), ?_⟩
  intro B hp
  obtain ⟨r, hr, he⟩ := trace_eq_scaled_rank B hμ (cubic_of_image_pinning B μ hp)
  exact Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr (Nat.lt_succ_of_le hr), he.symm⟩

theorem pinning_restrict_input {k n : ℕ} (W : Matrix (Fin k) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) (hs : Pᵀ = P) (hi : P * P = P)
    (hp : ∀ x, P *ᵥ (Wᵀ *ᵥ ((W * P) *ᵥ x)) = Wᵀ *ᵥ ((W * P) *ᵥ x))
    (hg : ∀ x, (W * Wᵀ) *ᵥ ((W * P) *ᵥ x) = μ ^ 2 • ((W * P) *ᵥ x)) :
    ∀ x, ((W * P) * (W * P)ᵀ) *ᵥ ((W * P) *ᵥ x) = μ ^ 2 • ((W * P) *ᵥ x) := by
  intro x
  rw [Matrix.transpose_mul, hs, ← Matrix.mul_assoc (W * P), Matrix.mul_assoc W P P, hi,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hp x, Matrix.mulVec_mulVec]
  exact hg x

end HebbianStationaryRank
end

section
namespace HebbianOmegaPeeling

open Set Filter Matrix HebbianOmegaChains HebbianChainLyapunov
open scoped Topology

variable {X : Type*} [MetricSpace X]

theorem sector_on_omega {k n : ℕ} (φ : Flow ℝ X) (x₀ : X) {C : Set X}
    (hc : IsCompact C) (htail : ∀ᶠ t in atTop, φ t x₀ ∈ C)
    (B : X → Matrix (Fin k) (Fin n) ℝ) (g : X → ℝ) {μ : ℝ} (hμ : 0 < μ)
    (hV : ContinuousOn (fun x => (B x * (B x)ᵀ).trace) (omegaLimit atTop φ {x₀}))
    (hm : ∀ x ∈ omegaLimit atTop φ {x₀},
      AntitoneOn (fun t => (B (φ t x) * (B (φ t x))ᵀ).trace) (Ici 0))
    (hd : ∀ x ∈ omegaLimit atTop φ {x₀},
      HasDerivWithinAt (fun t => (B (φ t x) * (B (φ t x))ᵀ).trace) (g x) (Ici 0) 0)
    (hpin : ∀ x ∈ omegaLimit atTop φ {x₀}, g x = 0 →
      ∀ v, (B x * (B x)ᵀ) *ᵥ (B x *ᵥ v) = μ ^ 2 • (B x *ᵥ v)) :
    (∀ x ∈ omegaLimit atTop φ {x₀}, ∀ y ∈ omegaLimit atTop φ {x₀},
      (B x * (B x)ᵀ).trace = (B y * (B y)ᵀ).trace) ∧
    (∀ x ∈ omegaLimit atTop φ {x₀}, g x = 0 ∧
      ∀ v, (B x * (B x)ᵀ) *ᵥ (B x *ᵥ v) = μ ^ 2 • (B x *ᵥ v)) := by
  let K := omegaLimit atTop φ ({x₀} : Set X)
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp (compact_limit φ x₀ hc htail)
  let ψ := limitFlow φ x₀
  let V (p : K) := (B p.val * (B p.val)ᵀ).trace
  obtain ⟨T,hT⟩ := HebbianStationaryRank.finite_pinned_values k n hμ
  have hconst : ∀ p q : K, V p = V q :=
    constant_of_finite_zero_derivative_values (φ := ψ.toFun) (g := fun p => g p.val)
      (fun p => ψ.map_zero_apply p) (ψ.continuous_toFun 1)
      (continuousOn_iff_continuous_domRestrict.mp hV) T.finite_toSet (fun p => hm p p.property)
      (fun p => hd p p.property)
      (fun p hg => hT (B p.val) (hpin p.val p.property hg))
      (omega_hasUnitChains φ x₀ hc htail)
  refine ⟨fun x hx y hy => hconst ⟨x,hx⟩ ⟨y,hy⟩, ?_⟩
  intro x hx
  let p : K := ⟨x,hx⟩
  have hstat : g x = 0 :=
    stationary_of_equal_endpoints (hm x hx)
      (hconst (ψ 1 p) (ψ 0 p)) (hd x hx)
  exact ⟨hstat, hpin x hx hstat⟩

end HebbianOmegaPeeling
end

section
namespace HebbianSpectralPeeling

open Matrix OMA.S_aist_hebbian_antihebbian_global_stability
open scoped MatrixOrder

variable {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {x : Fin n → ℝ} {μ : ℝ}

theorem rhsW_eigenvector (hx : A *ᵥ x = μ • x) (W : Matrix (Fin k) (Fin n) ℝ)
    (M : Matrix (Fin k) (Fin k) ℝ) :
    rhsW A W M *ᵥ x = (-2 : ℝ) • ((1 - μ • M⁻¹) *ᵥ (W *ᵥ x)) := by
  simp only [rhsW, Matrix.smul_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hx,
    Matrix.mulVec_smul, Matrix.one_mulVec, neg_smul, ← smul_neg, neg_sub]

theorem inverse_gap_posSemidef {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.PosDef) (hgap : (M - μ • 1).PosSemidef) : (1 - μ • M⁻¹).PosSemidef := by
  have hdet := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hcomm : Commute M⁻¹ (M - μ • 1) := by
    show M⁻¹ * (M - μ • 1) = (M - μ • 1) * M⁻¹
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_one, Matrix.nonsing_inv_mul M hdet, Matrix.mul_nonsing_inv M hdet]
  have hprod := Commute.mul_nonneg hM.inv.posSemidef.nonneg hgap.nonneg hcomm
  simpa only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.nonsing_inv_mul M hdet]
    using hprod.posSemidef

variable {τ : ℝ} {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}

theorem response_deriv (sol : IsSolution τ A W M) (hx : A *ᵥ x = μ • x)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin k) :
    HasDerivWithinAt (fun u => (Matrix.of (W u) *ᵥ x) i)
      (((-2 : ℝ) • ((1 - μ • (Matrix.of (M t))⁻¹) *ᵥ (Matrix.of (W t) *ᵥ x))) i)
      (Set.Ici 0) t := by
  rw [← rhsW_eigenvector hx]
  unfold Matrix.mulVec dotProduct
  apply HasDerivWithinAt.fun_sum
  intro j _
  exact (hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp (sol t ht).2.1 i) j).mul_const (x j)

theorem response_energy_deriv (sol : IsSolution τ A W M) (hx : A *ᵥ x = μ • x)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun u => ∑ i, (Matrix.of (W u) *ᵥ x) i ^ 2)
      (-4 * ((Matrix.of (W t) *ᵥ x) ⬝ᵥ
        ((1 - μ • (Matrix.of (M t))⁻¹) *ᵥ (Matrix.of (W t) *ᵥ x))))
      (Set.Ici 0) t := by
  have h := HasDerivWithinAt.fun_sum (u := Finset.univ)
    (fun i _ => (response_deriv sol hx ht i).pow 2)
  apply h.congr_deriv
  simp only [dotProduct, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem response_energy_antitone (sol : IsSolution τ A W M) (hx : A *ᵥ x = μ • x)
    (hfloor : ∀ t, 0 ≤ t → (Matrix.of (M t) - μ • 1).PosSemidef) :
    AntitoneOn (fun u => ∑ i, (Matrix.of (W u) *ᵥ x) i ^ 2) (Set.Ici 0) := by
  let g (t : ℝ) := -4 * ((Matrix.of (W t) *ᵥ x) ⬝ᵥ
    ((1 - μ • (Matrix.of (M t))⁻¹) *ᵥ (Matrix.of (W t) *ᵥ x)))
  have hd (t : ℝ) (ht : 0 ≤ t) := response_energy_deriv sol hx ht
  apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := g) (convex_Ici 0)
    (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).mono interior_subset)
  intro t ht
  have h0 : 0 ≤ t := interior_subset ht
  have hpsd := inverse_gap_posSemidef (sol t h0).1 (hfloor t h0)
  have hq := hpsd.dotProduct_mulVec_nonneg (Matrix.of (W t) *ᵥ x)
  simpa [g, star_trivial] using (mul_nonpos_of_nonpos_of_nonneg (show (-4 : ℝ) ≤ 0 by norm_num) hq)

theorem zero_dissipation_iff {M : Matrix (Fin k) (Fin k) ℝ} (y : Fin k → ℝ)
    (hM : M.PosDef) (hgap : (M - μ • 1).PosSemidef) :
    -4 * (y ⬝ᵥ ((1 - μ • M⁻¹) *ᵥ y)) = 0 ↔ M *ᵥ y = μ • y := by
  have hdet := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hpsd := inverse_gap_posSemidef hM hgap
  rw [mul_eq_zero, or_iff_right (by norm_num : (-4 : ℝ) ≠ 0)]
  have hz : y ⬝ᵥ ((1 - μ • M⁻¹) *ᵥ y) = 0 ↔ (1 - μ • M⁻¹) *ᵥ y = 0 := by
    simpa only [star_trivial] using hpsd.dotProduct_mulVec_zero_iff y
  rw [hz]
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]
  constructor
  · intro hy
    calc M *ᵥ y = M *ᵥ (μ • (M⁻¹ *ᵥ y)) := congrArg (M *ᵥ ·) hy
      _ = μ • y := by rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]
  · intro hy
    calc y = M⁻¹ *ᵥ (M *ᵥ y) := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet,
        Matrix.one_mulVec]
      _ = μ • (M⁻¹ *ᵥ y) := by rw [hy, Matrix.mulVec_smul]

theorem pinning_at_floor (B : Matrix (Fin k) (Fin n) ℝ) (v : Fin k → ℝ)
    (hμ : 0 < μ) (hA : (A - μ • 1).PosSemidef)
    (hG : (B * Bᵀ - (μ^2) • 1).PosSemidef)
    (hb : (Bᵀ *ᵥ v) ⬝ᵥ (A *ᵥ (Bᵀ *ᵥ v)) = μ^3 * (v ⬝ᵥ v)) :
    A *ᵥ (Bᵀ *ᵥ v) = μ • (Bᵀ *ᵥ v) ∧
    (B * Bᵀ) *ᵥ v = (μ^2) • v := by
  let u := Bᵀ *ᵥ v
  have hgram : v ⬝ᵥ ((B * Bᵀ) *ᵥ v) = u ⬝ᵥ u := by
    rw [← Matrix.mulVec_mulVec]
    exact (Matrix.dotProduct_transpose_mulVec B u v).symm
  have ha := hA.dotProduct_mulVec_nonneg u
  have hg := hG.dotProduct_mulVec_nonneg v
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, hgram] at ha hg
  change u ⬝ᵥ (A *ᵥ u) = μ^3 * (v ⬝ᵥ v) at hb
  have hsplit : (u ⬝ᵥ (A *ᵥ u) - μ * (u ⬝ᵥ u)) +
      μ * ((u ⬝ᵥ u) - μ^2 * (v ⬝ᵥ v)) = 0 := by rw [hb]; ring
  have hparts := (add_eq_zero_iff_of_nonneg ha (mul_nonneg hμ.le hg)).mp hsplit
  have hzA : star u ⬝ᵥ ((A - μ • 1) *ᵥ u) = 0 := by
    simpa only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul] using hparts.1
  have hzG : star v ⬝ᵥ ((B * Bᵀ - (μ^2) • 1) *ᵥ v) = 0 := by
    simpa only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, hgram] using (mul_eq_zero.mp hparts.2).resolve_left hμ.ne'
  simpa only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero, u]
    using And.intro ((hA.dotProduct_mulVec_zero_iff u).mp hzA) ((hG.dotProduct_mulVec_zero_iff v).mp hzG)

end HebbianSpectralPeeling
end

section
namespace HebbianFloorContact

open Matrix Set OMA.S_aist_hebbian_antihebbian_global_stability

variable {n k : ℕ} {τ μ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}

theorem rayleigh_contact (sol : IsSolution τ A W M)
    (hfloor : ∀ s, 0 ≤ s → (Matrix.of (M s) - μ • 1).PosSemidef)
    {t : ℝ} (ht : 0 < t) {v : Fin k → ℝ} (hv : Matrix.of (M t) *ᵥ v = μ • v) :
    v ⬝ᵥ (rhsM τ A (Matrix.of (W t)) (Matrix.of (M t)) *ᵥ v) = 0 := by
  let f (s : ℝ) := v ⬝ᵥ (Matrix.of (M s) *ᵥ v)
  have hn : Ici (0 : ℝ) ∈ nhds t := Ici_mem_nhds ht
  have hmin : IsLocalMin f t := by
    filter_upwards [hn] with s hs
    have hq := (hfloor s hs).dotProduct_mulVec_nonneg v
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul] at hq
    dsimp only [f]
    rw [hv, dotProduct_smul, smul_eq_mul]
    linarith
  apply hmin.hasDerivAt_eq_zero
  apply HasDerivWithinAt.hasDerivAt (s := Ici 0) _ hn
  unfold f Matrix.mulVec dotProduct
  apply HasDerivWithinAt.fun_sum
  intro i _
  apply HasDerivWithinAt.const_mul
  apply HasDerivWithinAt.fun_sum
  intro j _
  exact (hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp (sol t ht.le).2.2 i) j).mul_const (v j)

private theorem quadratic_congruence (B : Matrix (Fin k) (Fin n) ℝ) (v : Fin k → ℝ) :
    v ⬝ᵥ ((B * A * Bᵀ) *ᵥ v) = (Bᵀ *ᵥ v) ⬝ᵥ (A *ᵥ (Bᵀ *ᵥ v)) := by
  simp only [← Matrix.mulVec_mulVec]
  rw [← Matrix.dotProduct_transpose_mulVec B]
  exact dotProduct_comm _ _

theorem pinning_of_solution_contact (sol : IsSolution τ A W M)
    (hτ : τ ≠ 0) (hμ : 0 < μ)
    (hA : (A - μ • 1).PosSemidef)
    (hfloor : ∀ s, 0 ≤ s → (Matrix.of (M s) - μ • 1).PosSemidef)
    {t : ℝ} (ht : 0 < t) (v : Fin k → ℝ) (hv : Matrix.of (M t) *ᵥ v = μ • v)
    (hG : (Matrix.of (W t) * (Matrix.of (W t))ᵀ - (μ^2) • 1).PosSemidef) :
    A *ᵥ ((Matrix.of (W t))ᵀ *ᵥ v) = μ • ((Matrix.of (W t))ᵀ *ᵥ v) ∧
    (Matrix.of (W t) * (Matrix.of (W t))ᵀ) *ᵥ v = (μ^2) • v := by
  apply HebbianSpectralPeeling.pinning_at_floor _ v hμ hA hG
  let B := Matrix.of (W t)
  let Y := Matrix.of (M t)
  have hpd : Y.PosDef := (sol t ht.le).1
  have hi := (Matrix.isUnit_iff_isUnit_det Y).mp hpd.isUnit
  have hyt : (Y⁻¹)ᵀ = Y⁻¹ := (Matrix.isHermitian_iff_isSymm.mp hpd.inv.isHermitian).eq
  have hinv : Y⁻¹ *ᵥ v = μ⁻¹ • v := by
    calc Y⁻¹ *ᵥ v = μ⁻¹ • (Y⁻¹ *ᵥ (μ • v)) := by
           rw [Matrix.mulVec_smul, inv_smul_smul₀ hμ.ne']
         _ = μ⁻¹ • v := by
           rw [← hv, Matrix.mulVec_mulVec]
           change μ⁻¹ • ((Y⁻¹ * Y) *ᵥ v) = _
           rw [Matrix.nonsing_inv_mul Y hi, Matrix.one_mulVec]
  have hF : Y⁻¹ * B * A * Bᵀ * Y⁻¹ = (Y⁻¹ * B) * A * (Y⁻¹ * B)ᵀ := by
    simp only [Matrix.transpose_mul, hyt, Matrix.mul_assoc]
  have hz := rayleigh_contact sol hfloor ht hv
  change v ⬝ᵥ (rhsM τ A B Y *ᵥ v) = 0 at hz
  simp only [rhsM, Matrix.smul_mulVec, Matrix.sub_mulVec, dotProduct_smul, dotProduct_sub,
    smul_eq_mul] at hz
  have hsub := (mul_eq_zero.mp hz).resolve_left (inv_ne_zero hτ)
  rw [hF, quadratic_congruence, Matrix.transpose_mul, ← Matrix.mulVec_mulVec, hyt, hinv,
    Matrix.mulVec_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul] at hsub
  change Y *ᵥ v = μ • v at hv
  rw [hv, dotProduct_smul] at hsub
  simp only [smul_eq_mul] at hsub
  change (Bᵀ *ᵥ v) ⬝ᵥ (A *ᵥ (Bᵀ *ᵥ v)) = μ ^ 3 * (v ⬝ᵥ v)
  field_simp [hμ.ne'] at hsub
  linarith

end HebbianFloorContact
end

section
namespace HebbianSectorResponse

open Matrix OMA.S_aist_hebbian_antihebbian_global_stability
open HebbianSpectralPeeling

variable {k n : ℕ}

private theorem col_mul (W : Matrix (Fin k) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (j : Fin n) : (W * P).col j = W *ᵥ P.col j := by
  rw [← Matrix.mulVec_single_one, ← Matrix.mulVec_mulVec, Matrix.mulVec_single_one]

private theorem energy_eq (W : Matrix (Fin k) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    ((W * P) * (W * P)ᵀ).trace = ∑ j, ∑ i, (W *ᵥ P.col j) i ^ 2 := by
  simp only [← col_mul]
  unfold Matrix.trace
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.col, pow_two]
  exact Finset.sum_comm

theorem sector_energy_deriv {τ μ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : ∀ j, A *ᵥ P.col j = μ • P.col j) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun u => ((Matrix.of (W u) * P) * (Matrix.of (W u) * P)ᵀ).trace)
      (∑ j, -4 * (((Matrix.of (W t) * P).col j) ⬝ᵥ
        ((1 - μ • (Matrix.of (M t))⁻¹) *ᵥ ((Matrix.of (W t) * P).col j))))
      (Set.Ici 0) t := by
  simp only [energy_eq, col_mul]
  exact HasDerivWithinAt.fun_sum fun j _ => response_energy_deriv sol (hP j) ht

theorem sector_energy_antitone {τ μ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M) (P : Matrix (Fin n) (Fin n) ℝ)
    (he : ∀ j, A *ᵥ P.col j = μ • P.col j)
    (hf : ∀ s, 0 ≤ s → (Matrix.of (M s) - μ • 1).PosSemidef) :
    AntitoneOn (fun u => ((Matrix.of (W u) * P) * (Matrix.of (W u) * P)ᵀ).trace)
      (Set.Ici 0) := by
  intro a ha b hb hab
  simp only [energy_eq]
  exact Finset.sum_le_sum fun j _ => response_energy_antitone sol (he j) hf ha hb hab

theorem sector_equality {μ : ℝ} {M : Matrix (Fin k) (Fin k) ℝ}
    (B : Matrix (Fin k) (Fin n) ℝ) (hM : M.PosDef) (hgap : (M - μ • 1).PosSemidef)
    (heq : (∑ j, -4 * (B.col j ⬝ᵥ ((1 - μ • M⁻¹) *ᵥ B.col j))) = 0) :
    M * B = μ • B := by
  have hpsd := inverse_gap_posSemidef hM hgap
  have hsign (j : Fin n) : -4 * (B.col j ⬝ᵥ ((1 - μ • M⁻¹) *ᵥ B.col j)) ≤ 0 := by
    apply mul_nonpos_of_nonpos_of_nonneg (by norm_num)
    simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg (B.col j)
  have hz := (Finset.sum_eq_zero_iff_of_nonpos (fun j _ => hsign j)).mp heq
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.mulVec_single_one]
  exact (zero_dissipation_iff (B.col j) hM hgap).mp (hz j (Finset.mem_univ j))

theorem solution_stationary_sector_rank {τ μ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M) (hτ : τ ≠ 0) (hμ : 0 < μ)
    (hA : (A - μ • 1).PosSemidef) (P : Matrix (Fin n) (Fin n) ℝ)
    (hs : Pᵀ = P) (hi : P * P = P) (he : ∀ j, A *ᵥ P.col j = μ • P.col j)
    (hfix : ∀ u, A *ᵥ u = μ • u → P *ᵥ u = u)
    (hf : ∀ s, 0 ≤ s → (Matrix.of (M s) - μ • 1).PosSemidef)
    {t : ℝ} (ht : 0 < t)
    (hG : (Matrix.of (W t) * (Matrix.of (W t))ᵀ - (μ^2) • 1).PosSemidef)
    (hstat : deriv (fun s => ((Matrix.of (W s) * P) * (Matrix.of (W s) * P)ᵀ).trace) t = 0) :
    let B := Matrix.of (W t) * P
    (∀ x, (B * Bᵀ) *ᵥ (B *ᵥ x) = μ^2 • (B *ᵥ x)) ∧
      ∃ r : ℕ, r ≤ k ∧ (B * Bᵀ).trace = μ^2 * (r : ℝ) := by
  let B := Matrix.of (W t) * P
  have hd := (sector_energy_deriv sol P he ht.le).hasDerivAt (Ici_mem_nhds ht)
  have heq := sector_equality B (sol t ht.le).1 (hf t ht.le) (hd.deriv.symm.trans hstat)
  have hp (x : Fin n → ℝ) := HebbianFloorContact.pinning_of_solution_contact
    sol hτ hμ hA hf ht (B *ᵥ x)
    (by rw [Matrix.mulVec_mulVec, heq, Matrix.smul_mulVec]) hG
  have hpin := HebbianStationaryRank.pinning_restrict_input (Matrix.of (W t)) P μ hs hi
    (fun x => hfix _ (hp x).1) (fun x => (hp x).2)
  exact ⟨hpin, HebbianStationaryRank.trace_eq_scaled_rank B hμ
    (HebbianStationaryRank.cubic_of_image_pinning B μ hpin)⟩

end HebbianSectorResponse
end

section
namespace HebbianFirstSector

open Set Filter Matrix OMA.S_aist_hebbian_antihebbian_global_stability
open HebbianOmegaChains HebbianSectorResponse
open scoped Topology

variable {X : Type*} [MetricSpace X] {k n : ℕ}

noncomputable def diss (μ : ℝ) (M : Matrix (Fin k) (Fin k) ℝ)
    (B : Matrix (Fin k) (Fin n) ℝ) : ℝ :=
  ∑ j, -4 * (B.col j ⬝ᵥ ((1 - μ • M⁻¹) *ᵥ B.col j))

theorem frozen_block {τ μ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M) (P : Matrix (Fin n) (Fin n) ℝ)
    (he : ∀ j, A *ᵥ P.col j = μ • P.col j)
    (hpin : ∀ s, 0 ≤ s → Matrix.of (M s) * (Matrix.of (W s) * P) =
      μ • (Matrix.of (W s) * P)) {t : ℝ} (ht : 0 ≤ t) :
    Matrix.of (W t) * P = Matrix.of (W 0) * P := by
  ext i j
  let a := fun s => (Matrix.of (W s) *ᵥ P.col j) i
  have ha (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt a 0 (Ici 0) s := by
    let B := Matrix.of (W s) * P
    let N := Matrix.of (M s)
    have hid := (Matrix.isUnit_iff_isUnit_det N).mp (sol s hs).1.isUnit
    have herr : (1 - μ • N⁻¹) * B = 0 := by
      have hNB : N * B = μ • B := hpin s hs
      have h := congrArg (fun H : Matrix (Fin k) (Fin n) ℝ => N⁻¹ * H) hNB
      change N⁻¹ * (N * B) = N⁻¹ * (μ • B) at h
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul N hid, Matrix.one_mul, Matrix.mul_smul] at h
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, ← h, sub_self]
    have hv : (1 - μ • N⁻¹) *ᵥ (Matrix.of (W s) *ᵥ P.col j) = 0 := by
      rw [← Matrix.mulVec_single_one P j, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_assoc, show (1-μ • N⁻¹) * (Matrix.of (W s) * P) = 0 from herr, Matrix.zero_mulVec]
    have hd := HebbianSpectralPeeling.response_deriv sol (he j) hs i
    change HasDerivWithinAt a (((-2:ℝ) • ((1-μ • N⁻¹) *ᵥ (Matrix.of (W s) *ᵥ P.col j))) i)
      (Ici 0) s at hd
    simpa only [hv, smul_zero, Pi.zero_apply] using hd
  have hh := (convex_Ici (0:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => (0:ℝ)) (C := 0) ha (by simp) (by exact le_refl (0:ℝ)) ht
  have heq' : a t = a 0 := by simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using hh
  exact heq'

theorem first_sector (φ : Flow ℝ X) (x₀ : X) {C : Set X}
    (hc : IsCompact C) (htail : ∀ᶠ t in atTop, φ t x₀ ∈ C)
    {τ μ : ℝ} (hτ : τ ≠ 0) (hμ : 0 < μ)
    (A P : Matrix (Fin n) (Fin n) ℝ) (hA : (A - μ • 1).PosSemidef)
    (hs : Pᵀ = P) (hi : P * P = P) (he : ∀ j, A *ᵥ P.col j = μ • P.col j)
    (hfix : ∀ u, A *ᵥ u = μ • u → P *ᵥ u = u)
    (W : X → Matrix (Fin k) (Fin n) ℝ) (M : X → Matrix (Fin k) (Fin k) ℝ)
    (hW : Continuous W)
    (hsol : ∀ x ∈ omegaLimit atTop φ {x₀}, IsSolution τ A
      (fun t => Matrix.of.symm (W (φ t x))) (fun t => Matrix.of.symm (M (φ t x))))
    (hf : ∀ x ∈ omegaLimit atTop φ {x₀}, (M x - μ • 1).PosSemidef)
    (hG : ∀ x ∈ omegaLimit atTop φ {x₀}, (W x * (W x)ᵀ - μ^2 • 1).PosSemidef) :
    let B := fun x => W x * P
    (∀ x ∈ omegaLimit atTop φ {x₀}, ∀ y ∈ omegaLimit atTop φ {x₀},
       (B x * (B x)ᵀ).trace = (B y * (B y)ᵀ).trace) ∧
    (∀ x ∈ omegaLimit atTop φ {x₀},
       diss μ (M x) (B x) = 0 ∧ M x * B x = μ • B x ∧
       (∀ v, (B x * (B x)ᵀ) *ᵥ (B x *ᵥ v) = μ^2 • (B x *ᵥ v)) ∧
       ∀ t : ℝ, 0 ≤ t → B (φ t x) = B x) := by
  let K := omegaLimit atTop φ ({x₀} : Set X)
  let B := fun x => W x * P
  let V := fun x => (B x * (B x)ᵀ).trace
  let g := fun x => diss μ (M x) (B x)
  have hinv (t : ℝ) {x : X} (hx : x ∈ K) : φ t x ∈ K :=
    ((limitFlow φ x₀) t ⟨x,hx⟩).property
  have hV : Continuous V := by dsimp [V,B]; fun_prop
  have hpin (x : X) (hx : x ∈ K) (hg : g x = 0) :
      ∀ v, (B x * (B x)ᵀ) *ᵥ (B x *ᵥ v) = μ^2 • (B x *ᵥ v) := by
    let y := φ (-1) x
    have hy : y ∈ K := hinv _ hx
    have horb : φ 1 y = x := by dsimp [y]; rw [← φ.map_add]; norm_num
    have hder := sector_energy_deriv (hsol y hy) P he (t := 1) zero_le_one
    have hh : deriv (fun s => V (φ s y)) 1 = 0 := by
      have heq : deriv (fun s => V (φ s y)) 1 = g (φ 1 y) :=
        (hder.hasDerivAt (Ici_mem_nhds zero_lt_one)).deriv
      rw [heq,horb,hg]
    have hGr : (W (φ 1 y) * (W (φ 1 y))ᵀ - μ^2 • 1).PosSemidef :=
      hG _ (hinv _ hy)
    have hh' := (solution_stationary_sector_rank (hsol y hy) hτ hμ hA P hs hi he hfix
      (fun s _ => hf _ (hinv s hy)) zero_lt_one hGr hh).1
    change ∀ v, (B (φ 1 y) * (B (φ 1 y))ᵀ) *ᵥ (B (φ 1 y) *ᵥ v) =
      μ^2 • (B (φ 1 y) *ᵥ v) at hh'
    rwa [horb] at hh'
  have result := HebbianOmegaPeeling.sector_on_omega φ x₀ hc htail B g hμ hV.continuousOn
    (fun x hx => sector_energy_antitone (hsol x hx) P he (fun s _ => hf _ (hinv s hx))) (fun x hx => by
      have hd := sector_energy_deriv (hsol x hx) P he (t := 0) le_rfl
      change HasDerivWithinAt (fun u => V (φ u x)) (g (φ 0 x)) (Ici 0) 0 at hd
      rwa [φ.map_zero_apply] at hd) hpin
  have hMB (x : X) (hx : x ∈ K) : M x * B x = μ • B x := by
    have hpd := (hsol x hx 0 le_rfl).1
    change (M (φ 0 x)).PosDef at hpd
    rw [φ.map_zero_apply] at hpd
    exact sector_equality (B x) hpd (hf x hx) (result.2 x hx).1
  refine ⟨result.1, fun x hx => ⟨(result.2 x hx).1, hMB x hx, (result.2 x hx).2, ?_⟩⟩
  intro t ht
  have h := frozen_block (hsol x hx) P he (fun s _ => hMB _ (hinv s hx)) ht
  change B (φ t x) = B (φ 0 x) at h
  rwa [φ.map_zero_apply] at h

end HebbianFirstSector
end

section
namespace HebbianRaiseSector

open Matrix OMA.S_aist_hebbian_antihebbian_global_stability

variable {n k : ℕ} {W B : Matrix (Fin k) (Fin n) ℝ}
    {M : Matrix (Fin k) (Fin k) ℝ} {P : Matrix (Fin n) (Fin n) ℝ} {μ : ℝ}

noncomputable def outputProjection (μ : ℝ) (B : Matrix (Fin k) (Fin n) ℝ) :
    Matrix (Fin k) (Fin k) ℝ := (μ ^ 2)⁻¹ • (B * Bᵀ)

theorem inverse_frozen (hM : M.PosDef) (hμ : 0 < μ) (hMB : M * B = μ • B) :
    M⁻¹ * B = μ⁻¹ • B := by
  have hi := M.nonsing_inv_mul ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit)
  calc M⁻¹ * B = μ⁻¹ • (M⁻¹ * (μ • B)) := by rw [Matrix.mul_smul, inv_smul_smul₀ hμ.ne']
       _ = μ⁻¹ • B := by rw [← hMB, ← Matrix.mul_assoc, hi, Matrix.one_mul]

theorem frozen_filter (hM : M.PosDef) (hμ : 0 < μ) (hB : W * P = B)
    (hMB : M * B = μ • B) : (M⁻¹ * W) * P = μ⁻¹ • B := by
  rw [Matrix.mul_assoc, hB, inverse_frozen hM hμ hMB]

theorem intertwines (hM : M.PosDef) (hμ : 0 < μ) (hB : W * P = B)
    (hP : Pᵀ = P) (hMB : M * B = μ • B)
    (hp : P * (Wᵀ * B) = Wᵀ * B) (hc : (B * Bᵀ) * B = (μ^2) • B) :
    outputProjection μ B * (M⁻¹ * W) = (M⁻¹ * W) * P := by
  have hBT : Bᵀ * M⁻¹ = μ⁻¹ • Bᵀ := by
    have ht := congrArg Matrix.transpose (inverse_frozen hM hμ hMB)
    simpa only [Matrix.transpose_mul, (Matrix.isHermitian_iff_isSymm.mp hM.inv.isHermitian).eq,
      Matrix.transpose_smul] using ht
  have hBW : Bᵀ * B = Bᵀ * W := by
    have ht := congrArg Matrix.transpose hp
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, hP, Matrix.mul_assoc, hB] using ht
  rw [frozen_filter hM hμ hB hMB, outputProjection, Matrix.smul_mul,
    Matrix.mul_assoc B Bᵀ, ← Matrix.mul_assoc Bᵀ M⁻¹, hBT, Matrix.smul_mul, ← hBW,
    Matrix.mul_smul, ← Matrix.mul_assoc, hc, smul_smul μ⁻¹ (μ^2), smul_smul]
  congr 1
  field_simp [hμ.ne']

theorem filtered_projection (hM : M.PosDef) (hμ : 0 < μ) (hB : W * P = B)
    (hs : Pᵀ = P) (hi : P * P = P) (hMB : M * B = μ • B) :
    (M⁻¹ * W) * P * (M⁻¹ * W)ᵀ = outputProjection μ B := by
  let F := M⁻¹ * W
  have hp : (F * P) * (F * P)ᵀ = F * P * Fᵀ := by
    rw [Matrix.transpose_mul, hs, ← Matrix.mul_assoc, Matrix.mul_assoc F P P, hi]
  change F * P * Fᵀ = _
  rw [← hp, show F * P = μ⁻¹ • B from frozen_filter hM hμ hB hMB, Matrix.transpose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, outputProjection, ← pow_two, inv_pow]

theorem raised_posDef (hM : M.PosDef) (δ : ℝ) (hδ : 0 ≤ δ) :
    (M + δ • outputProjection μ B).PosDef := by
  apply hM.add_posSemidef
  apply Matrix.PosSemidef.smul _ hδ
  apply Matrix.PosSemidef.smul _ (by positivity)
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_self_mul_conjTranspose B

theorem raised_filter (hM : M.PosDef) (hμ : 0 < μ) (hB : W * P = B)
    (hs : Pᵀ = P) (hMB : M * B = μ • B) (hp : P * (Wᵀ * B) = Wᵀ * B)
    (hc : (B * Bᵀ) * B = (μ^2) • B) (δ : ℝ) (hδ : 0 ≤ δ) :
    (M + δ • outputProjection μ B)⁻¹ * (W + (δ/μ) • B) = M⁻¹ * W := by
  let N := M + δ • outputProjection μ B
  have hn : N.PosDef := raised_posDef hM δ hδ
  have hnormal : N * (M⁻¹ * W) = W + (δ/μ) • B := by
    change (M + δ • outputProjection μ B) * (M⁻¹ * W) = _
    rw [Matrix.add_mul, ← Matrix.mul_assoc M, M.mul_nonsing_inv ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit),
      Matrix.one_mul, Matrix.smul_mul, intertwines hM hμ hB hs hMB hp hc, frozen_filter hM hμ hB hMB,
      smul_smul, div_eq_mul_inv]
  change N⁻¹ * (W + (δ/μ) • B) = M⁻¹ * W
  rw [← hnormal, ← Matrix.mul_assoc, N.nonsing_inv_mul ((Matrix.isUnit_iff_isUnit_det N).mp hn.isUnit),
    Matrix.one_mul]

private theorem rhsM_filter (A : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (hM : M.PosDef) :
    rhsM τ A W M = τ⁻¹ • ((M⁻¹ * W) * A * (M⁻¹ * W)ᵀ - M) := by
  simp only [rhsM, Matrix.transpose_mul, (Matrix.isHermitian_iff_isSymm.mp hM.inv.isHermitian).eq,
    Matrix.mul_assoc]

theorem raised_fields (A : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (hM : M.PosDef)
    (hμ : 0 < μ) (hB : W * P = B) (hs : Pᵀ = P) (hi : P * P = P)
    (hMB : M * B = μ • B) (hp : P * (Wᵀ * B) = Wᵀ * B)
    (hc : (B * Bᵀ) * B = (μ^2) • B) (δ : ℝ) (hδ : 0 ≤ δ) :
    rhsW (A + δ • P) (W + (δ/μ) • B) (M + δ • outputProjection μ B) = rhsW A W M ∧
    rhsM τ (A + δ • P) (W + (δ/μ) • B) (M + δ • outputProjection μ B) = rhsM τ A W M := by
  have hf := raised_filter hM hμ hB hs hMB hp hc δ hδ
  constructor
  · unfold rhsW
    rw [hf, Matrix.mul_add, Matrix.mul_smul, frozen_filter hM hμ hB hMB, smul_smul,
      div_eq_mul_inv, add_sub_add_right_eq_sub]
  · rw [rhsM_filter _ _ (raised_posDef hM δ hδ), hf, rhsM_filter A τ hM, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, filtered_projection hM hμ hB hs hi hMB,
      add_sub_add_right_eq_sub]

end HebbianRaiseSector
end

section
namespace HebbianShiftedSolution

open Matrix Set OMA.S_aist_hebbian_antihebbian_global_stability

variable {k n : ℕ} {τ : ℝ} {A A' P Q : Matrix (Fin n) (Fin n) ℝ}
    {W : ℝ → Matrix (Fin k) (Fin n) ℝ} {M : ℝ → Matrix (Fin k) (Fin k) ℝ}

theorem shifted_solution
    (sol : IsSolution τ A (fun s => Matrix.of.symm (W s)) (fun s => Matrix.of.symm (M s)))
    (C : Matrix (Fin k) (Fin n) ℝ) (D : Matrix (Fin k) (Fin k) ℝ)
    (hpos : ∀ t ≥ 0, (M t + D).PosDef)
    (hw : ∀ t ≥ 0, rhsW A' (W t+C) (M t+D) = rhsW A (W t) (M t))
    (hm : ∀ t ≥ 0, rhsM τ A' (W t+C) (M t+D) = rhsM τ A (W t) (M t)) :
    IsSolution τ A' (fun t => Matrix.of.symm (W t+C)) (fun t => Matrix.of.symm (M t+D)) := by
  intro t ht
  obtain ⟨_, dw, dm⟩ := sol t ht
  refine ⟨hpos t ht, ?_, ?_⟩
  · change HasDerivWithinAt _ (Matrix.of.symm (rhsW A' (W t+C) (M t+D))) _ _
    rw [hw t ht]
    exact dw.add_const (Matrix.of.symm C)
  · change HasDerivWithinAt _ (Matrix.of.symm (rhsM τ A' (W t+C) (M t+D))) _ _
    rw [hm t ht]
    exact dm.add_const (Matrix.of.symm D)

theorem input_support_of_floor
    (sol : IsSolution τ A (fun s => Matrix.of.symm (W s)) (fun s => Matrix.of.symm (M s)))
    (B : Matrix (Fin k) (Fin n) ℝ) {μ : ℝ} (hτ : τ ≠ 0) (hμ : 0 < μ)
    (hA : (A - μ • 1).PosSemidef) (hfix : ∀ u, A *ᵥ u = μ • u → P *ᵥ u = u)
    (hfloor : ∀ t ≥ 0, (M t - μ • 1).PosSemidef)
    (hGram : ∀ t ≥ 0, (W t * (W t)ᵀ - μ^2 • 1).PosSemidef)
    (hMB : ∀ t ≥ 0, M t * B = μ • B) :
    ∀ t ≥ 0, P * ((W t)ᵀ * B) = (W t)ᵀ * B := by
  have h : EqOn (fun t => P * ((W t)ᵀ * B)) (fun t => (W t)ᵀ * B) (Ioi 0) := by
    intro t ht
    apply Matrix.ext_iff_mulVec.mpr
    intro x
    simp only [← Matrix.mulVec_mulVec]
    apply hfix
    have hcontact := HebbianFloorContact.pinning_of_solution_contact sol hτ hμ hA hfloor
      ht (B *ᵥ x) (by rw [Matrix.mulVec_mulVec]; change (M t * B) *ᵥ x = _;
                      rw [hMB t (le_of_lt ht), Matrix.smul_mulVec]) (hGram t (le_of_lt ht))
    exact hcontact.1
  have hW : ContinuousOn W (Ici 0) := fun t ht => (sol t ht).2.1.continuousWithinAt
  have hclosed := h.of_subset_closure (t := Ici 0) (by fun_prop) (by fun_prop)
    Ioi_subset_Ici_self (by rw [closure_Ioi])
  exact fun t ht => hclosed ht

theorem raised_solution
    (sol : IsSolution τ A (fun s => Matrix.of.symm (W s)) (fun s => Matrix.of.symm (M s)))
    (B : Matrix (Fin k) (Fin n) ℝ) {μ δ : ℝ} (hμ : 0 < μ) (hδ : 0 ≤ δ)
    (hs : Pᵀ = P) (hi : P * P = P) (hB : ∀ t ≥ 0, W t * P = B)
    (hMB : ∀ t ≥ 0, M t * B = μ • B) (hp : ∀ t ≥ 0, P * ((W t)ᵀ * B) = (W t)ᵀ * B)
    (hc : (B * Bᵀ) * B = (μ^2) • B) :
    IsSolution τ (A + δ • P) (fun t => Matrix.of.symm (W t + (δ/μ) • B))
      (fun t => Matrix.of.symm (M t + δ • HebbianRaiseSector.outputProjection μ B)) := by
  have field (t : ℝ) (ht : 0 ≤ t) := HebbianRaiseSector.raised_fields A τ (sol t ht).1
    hμ (hB t ht) hs hi (hMB t ht) (hp t ht) hc δ hδ
  exact shifted_solution sol _ _ (fun t ht => HebbianRaiseSector.raised_posDef (sol t ht).1 δ hδ)
    (fun t ht => (field t ht).1) (fun t ht => (field t ht).2)

end HebbianShiftedSolution
end

section
namespace HebbianIteratedFreezing

open Set Matrix Filter OMA.S_aist_hebbian_antihebbian_global_stability
open HebbianFirstSector HebbianShiftedSolution HebbianRaiseSector
open scoped Topology

variable {X : Type*} [MetricSpace X] {k n : ℕ}

abbrev Input (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Feed (k n : ℕ) := Matrix (Fin k) (Fin n) ℝ

structure Sector (A : Input n) where
  μ : ℝ
  positive : 0 < μ
  lower : (A - μ • 1).PosSemidef
  P : Input n
  symm : Pᵀ = P
  idem : P * P = P
  eigen : ∀ j, A *ᵥ P.col j = μ • P.col j
  fixes : ∀ u, A *ᵥ u = μ • u → P *ᵥ u = u

inductive Ladder (n : ℕ) : Input n → Type where
  | terminal {A} (S : Sector A) (hP : S.P = 1) : Ladder n A
  | raise {A} (S : Sector A) (δ : ℝ) (hδ : 0 < δ)
      (rest : Ladder n (A + δ • S.P)) : Ladder n A

def SolOn (φ : Flow ℝ X) (K : Set X) (τ : ℝ) (A : Input n)
    (W : X → Feed k n) (M : X → Input k) : Prop :=
  ∀ x ∈ K, IsSolution τ A (fun t => Matrix.of.symm (W (φ t x)))
    (fun t => Matrix.of.symm (M (φ t x)))

def HasFloors (φ : Flow ℝ X) (K : Set X) (τ : ℝ) (k n : ℕ) : Prop :=
  ∀ (A : Input n) (S : Sector A) (W : X → Feed k n) (M : X → Input k),
    Continuous W → Continuous M → SolOn φ K τ A W M →
      ∀ x ∈ K, (M x - S.μ • 1).PosSemidef ∧
        (W x * (W x)ᵀ - S.μ^2 • 1).PosSemidef

private theorem feedback_at_terminal (W : Feed k n) (M : Input k) {μ : ℝ}
    (hμ : 0 < μ) (hp : M * W = μ • W)
    (hG : (W * Wᵀ - μ^2 • 1).PosSemidef) : M = μ • 1 := by
  let G := W * Wᵀ
  have hpos : (μ^2 • (1 : Input k)).PosDef := Matrix.PosDef.one.smul (by positivity)
  have hg : G.PosDef := by
    have hh := hpos.add_posSemidef hG
    convert hh using 1
    dsimp [G]
    abel
  have hinv := G.mul_nonsing_inv ((Matrix.isUnit_iff_isUnit_det G).mp hg.isUnit)
  have hg' : M * G = (μ • (1 : Input k)) * G := by
    change M * (W * Wᵀ) = (μ • (1 : Input k)) * (W * Wᵀ)
    rw [← Matrix.mul_assoc M, hp, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]
  have he := congrArg (fun N : Input k => N * G⁻¹) hg'
  change M * G * G⁻¹ = (μ • (1 : Input k)) * G * G⁻¹ at he
  simpa only [Matrix.mul_assoc, hinv, Matrix.mul_one] using he

theorem constant_along_limit (φ : Flow ℝ X) (x₀ : X) {C : Set X}
    (hc : IsCompact C) (htail : ∀ᶠ t in atTop, φ t x₀ ∈ C)
    {τ : ℝ} (hτ : τ ≠ 0) {A : Input n} (ladder : Ladder n A)
    (box : HasFloors φ (omegaLimit atTop φ {x₀}) τ k n)
    (W : X → Feed k n) (M : X → Input k) (hW : Continuous W) (hM : Continuous M)
    (sol : SolOn φ (omegaLimit atTop φ {x₀}) τ A W M) :
    ∀ x ∈ omegaLimit atTop φ {x₀}, ∀ t : ℝ, W (φ t x) = W x ∧ M (φ t x) = M x := by
  let K := omegaLimit atTop φ ({x₀} : Set X)
  have hinv (t : ℝ) {x : X} (hx : x ∈ K) : φ t x ∈ K :=
    (HebbianOmegaChains.limitFlow φ x₀ t ⟨x,hx⟩).property
  have freeze {A : Input n} (S : Sector A) (W : X → Feed k n) (M : X → Input k)
      (hw : Continuous W) (hm : Continuous M) (hsol : SolOn φ K τ A W M)
      (x : X) (hx : x ∈ K) :
      let B := W x * S.P
      M x * B = S.μ • B ∧ (B * Bᵀ) * B = S.μ^2 • B ∧
        ∀ t : ℝ, W (φ t x) * S.P = B := by
    have floors := box A S W M hw hm hsol
    have h := (first_sector φ x₀ hc htail hτ S.positive A S.P S.lower S.symm S.idem S.eigen
      S.fixes W M hw hsol (fun z hz => (floors z hz).1) (fun z hz => (floors z hz).2)).2
    refine ⟨(h x hx).2.1,
      HebbianStationaryRank.cubic_of_image_pinning _ _ (h x hx).2.2.1, fun t => ?_⟩
    rcases le_total 0 t with ht|ht
    · exact (h x hx).2.2.2 t ht
    · have hr := (h (φ t x) (hinv t hx)).2.2.2 (-t) (by linarith)
      simpa only [← φ.map_add, neg_add_cancel, φ.map_zero_apply] using hr.symm
  induction ladder generalizing W M with
  | terminal S hP =>
    have floor := box _ S W M hW hM sol
    have fb (z : X) (hz : z ∈ K) : M z = S.μ • 1 := by
      have hpin := (freeze S W M hW hM sol z hz).1
      rw [hP, Matrix.mul_one] at hpin
      exact feedback_at_terminal _ _ S.positive hpin (floor z hz).2
    intro x hx t
    have hf := (freeze S W M hW hM sol x hx).2.2 t
    exact ⟨by simpa only [hP, Matrix.mul_one] using hf, (fb _ (hinv t hx)).trans (fb x hx).symm⟩
  | @raise A S δ hδ rest ih =>
    let B (x : X) := W x * S.P
    let V (x : X) := W x + (δ/S.μ) • B x
    let N (x : X) := M x + δ • outputProjection S.μ (B x)
    have hv : Continuous V := by dsimp [V,B]; fun_prop
    have hn : Continuous N := by dsimp [N,B,outputProjection]; fun_prop
    have f := freeze S W M hW hM sol
    have sols : SolOn φ K τ (A + δ • S.P) V N := by
      intro x hx
      have hB (t : ℝ) : W (φ t x) * S.P = B x := (f x hx).2.2 t
      have hMB (t : ℝ) (_ : 0 ≤ t) : M (φ t x) * B x = S.μ • B x := by
        have hp := (f _ (hinv t hx)).1
        simpa only [hB] using hp
      have floors := box A S W M hW hM sol
      have hp := input_support_of_floor (sol x hx) (B x) hτ S.positive S.lower S.fixes
        (fun t _ => (floors _ (hinv t hx)).1) (fun t _ => (floors _ (hinv t hx)).2) hMB
      have raised := raised_solution (sol x hx) (B x) S.positive hδ.le S.symm S.idem
        (fun t _ => hB t) hMB hp (f x hx).2.1
      simpa only [V,N,B,hB] using raised
    have stop := ih V N hv hn sols
    intro x hx t
    have eq := stop x hx t
    have same : B (φ t x) = B x := (f x hx).2.2 t
    exact ⟨by simpa only [V,same,add_left_inj] using eq.1,
      by simpa only [N,same,add_left_inj] using eq.2⟩

theorem stationary_of_frozen (φ : Flow ℝ X) (K : Set X)
    {τ : ℝ} (A : Input n) (W : X → Feed k n) (M : X → Input k)
    (hsol : SolOn φ K τ A W M) {x : X} (hx : x ∈ K)
    (hf : ∀ t : ℝ, W (φ t x) = W x ∧ M (φ t x) = M x) :
    (M x).PosDef ∧ rhsW A (W x) (M x) = 0 ∧ rhsM τ A (W x) (M x) = 0 := by
  have sw : (fun t : ℝ => Matrix.of.symm (W (φ t x))) = fun _ => Matrix.of.symm (W x) :=
    funext fun t => congrArg Matrix.of.symm (hf t).1
  have sm : (fun t : ℝ => Matrix.of.symm (M (φ t x))) = fun _ => Matrix.of.symm (M x) :=
    funext fun t => congrArg Matrix.of.symm (hf t).2
  have sol := hsol x hx
  rw [sw,sm] at sol
  obtain ⟨hp,hw,hm⟩ := sol 1 zero_le_one
  have dw := (hw.hasDerivAt (Ici_mem_nhds zero_lt_one)).unique
    (hasDerivAt_const (1:ℝ) (Matrix.of.symm (W x)))
  have dm := (hm.hasDerivAt (Ici_mem_nhds zero_lt_one)).unique
    (hasDerivAt_const (1:ℝ) (Matrix.of.symm (M x)))
  exact ⟨hp,dw,dm⟩

end HebbianIteratedFreezing
end

section
namespace HebbianSpectralLadder

open Matrix HebbianIteratedFreezing

variable {n : ℕ}

private noncomputable def liftD (U : unitary (Input n)) (d : Fin n → ℝ) : Input n :=
  Unitary.conjStarAlgAut ℝ _ U (diagonal d)

private theorem lift_one (U : unitary (Input n)) : liftD U 1 = 1 := by
  simp [liftD]

private theorem lift_sub (U : unitary (Input n)) (d e : Fin n → ℝ) :
    liftD U (d-e) = liftD U d - liftD U e := by
  have hd : diagonal (d-e) = diagonal d - diagonal e := (diagonalAddMonoidHom (Fin n) ℝ).map_sub d e
  simp only [liftD, hd, map_sub]
private theorem lift_add (U : unitary (Input n)) (d e : Fin n → ℝ) :
    liftD U (d+e) = liftD U d + liftD U e := by
  have hd : diagonal (d+e) = diagonal d + diagonal e := (diagonalAddMonoidHom (Fin n) ℝ).map_add d e
  simp only [liftD, hd, map_add]
private theorem lift_smul (U : unitary (Input n)) (a : ℝ) (d : Fin n → ℝ) :
    liftD U (a • d) = a • liftD U d := by simp [liftD, Matrix.diagonal_smul]
private theorem lift_mul (U : unitary (Input n)) (d e : Fin n → ℝ) :
    liftD U (d*e) = liftD U d * liftD U e := by
  simp only [liftD, ← map_mul, Matrix.diagonal_mul_diagonal']
  rfl
private theorem lift_psd (U : unitary (Input n)) (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i) :
    (liftD U d).PosSemidef := (Matrix.posSemidef_diagonal_iff.mpr hd).mul_mul_conjTranspose_same _

noncomputable def indicator (d : Fin n → ℝ) (μ : ℝ) : Fin n → ℝ :=
  fun i => if d i = μ then 1 else 0

private noncomputable def sector (U : unitary (Input n)) (d : Fin n → ℝ) (μ : ℝ)
    (hμ : 0 < μ) (hle : ∀ i, μ ≤ d i) : Sector (liftD U d) where
  μ := μ
  positive := hμ
  lower := by
    rw [← lift_one U, ← lift_smul, ← lift_sub]
    exact lift_psd _ _ (fun i => by simpa using sub_nonneg.mpr (hle i))
  P := liftD U (indicator d μ)
  symm := (Matrix.isHermitian_iff_isSymm.mp (lift_psd U (indicator d μ)
    (fun i => by simp [indicator]; split <;> norm_num)).isHermitian).eq
  idem := by
    rw [← lift_mul]
    congr 1
    funext i
    simp only [Pi.mul_apply, indicator]
    split <;> norm_num
  eigen := by
    have he : liftD U d * liftD U (indicator d μ) = μ • liftD U (indicator d μ) := by
      rw [← lift_mul, ← lift_smul]
      congr 1
      funext i
      by_cases h : d i = μ <;> simp [indicator,h]
    intro j
    exact congrArg (fun N : Input n => N.col j) he
  fixes := by
    intro v hv
    let g : Fin n → ℝ := fun i => (d i - μ)⁻¹
    have hm : g * (d - μ • 1) = 1 - indicator d μ := by
      funext i
      by_cases h : d i = μ <;> simp [g, indicator, h, sub_ne_zero.mpr]
    have he := congrArg (liftD U) hm
    rw [lift_mul, lift_sub, lift_smul, lift_one, lift_sub, lift_one] at he
    have hv' := congrArg (fun N : Input n => N *ᵥ v) he
    simp only [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      hv, sub_self, Matrix.mulVec_zero] at hv'
    exact (sub_eq_zero.mp hv'.symm).symm

noncomputable def levels (d : Fin n → ℝ) := Finset.univ.image d

theorem levels_raise (d : Fin n → ℝ) {μ ν : ℝ} (hne : ν ≠ μ)
    (hν : ν ∈ levels d) :
    levels (d + (ν-μ) • indicator d μ) = (levels d).erase μ := by
  classical
  ext x
  simp only [levels, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases h : d i = μ
    · simpa [indicator,h,hne] using (show ν ≠ μ ∧ ∃ j, d j = ν from
        ⟨hne, by simpa [levels] using hν⟩)
    · simp [indicator,h]
  · rintro ⟨hx,i,rfl⟩
    exact ⟨i,by simp [indicator,hx]⟩

private theorem ladder_diagonal (U : unitary (Input n)) (hn : 0 < n)
    (d : Fin n → ℝ) (hd : ∀ i, 0 < d i) : Nonempty (Ladder n (liftD U d)) := by
  classical
  have hne : (levels d).Nonempty := ⟨d ⟨0,hn⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let μ := (levels d).min' hne
  have hm : μ ∈ levels d := Finset.min'_mem _ _
  obtain ⟨iμ,_,him⟩ := Finset.mem_image.mp hm
  have hlo (i : Fin n) : μ ≤ d i := Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hμ : 0 < μ := him ▸ hd iμ
  let S := sector U d μ hμ hlo
  by_cases hall : ∀ i, d i = μ
  · refine ⟨Ladder.terminal S ?_⟩
    change liftD U (indicator d μ) = 1
    have hi : indicator d μ = 1 := by funext i; simp [indicator, hall]
    rw [hi,lift_one]
  · push Not at hall
    obtain ⟨j,hj⟩ := hall
    have hn' : ((levels d).erase μ).Nonempty :=
      ⟨d j, Finset.mem_erase.mpr ⟨hj, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩⟩
    let ν := ((levels d).erase μ).min' hn'
    have hv : ν ∈ (levels d).erase μ := Finset.min'_mem _ _
    obtain ⟨hdiff,hmem⟩ := Finset.mem_erase.mp hv
    obtain ⟨iν,_,hiν⟩ := Finset.mem_image.mp hmem
    have hlt : μ < ν := lt_of_le_of_ne (hiν ▸ hlo iν) hdiff.symm
    let e := d + (ν-μ) • indicator d μ
    have he (i : Fin n) : 0 < e i := by
      by_cases hh : d i = μ <;> simp [e,indicator,hh] <;> linarith [hd i]
    have hcard : (levels e).card < (levels d).card := by
      rw [show levels e = (levels d).erase μ from levels_raise d hdiff hmem]
      exact Finset.card_erase_lt_of_mem hm
    obtain ⟨rest⟩ := ladder_diagonal U hn e he
    refine ⟨Ladder.raise S (ν-μ) (sub_pos.mpr hlt) ?_⟩
    change Ladder n (liftD U d + (ν-μ) • liftD U (indicator d μ))
    simpa only [e, lift_add, lift_smul] using rest
termination_by (levels d).card

theorem exists_ladder {A : Input n} (hn : 0 < n) (hA : A.PosDef) : Nonempty (Ladder n A) := by
  let U := hA.isHermitian.eigenvectorUnitary
  let d := hA.isHermitian.eigenvalues
  have he : A = liftD U d := by
    simpa only [liftD, U, d, Function.comp_def, RCLike.ofReal_real_eq_id, id_eq] using hA.isHermitian.spectral_theorem
  rw [he]
  exact ladder_diagonal U hn d hA.eigenvalues_pos

end HebbianSpectralLadder
end

section
namespace HebbianSpectralRounding

open Matrix HebbianSpectralLadder
open scoped BigOperators

variable {n : ℕ}
abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

noncomputable def pinch (d : Fin n → ℝ) (T : Sq n) : Sq n :=
  of fun i j => if d i = d j then T i j else 0

theorem commutator_entry (d : Fin n → ℝ) (T : Sq n) (i j : Fin n) :
    (diagonal d * T - T * diagonal d) i j = (d i - d j) * T i j := by
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

theorem pinch_commutes (d : Fin n → ℝ) (T : Sq n) :
    diagonal d * pinch d T = pinch d T * diagonal d := by
  ext i j
  by_cases h : d i = d j <;> simp [pinch, Matrix.diagonal_mul, Matrix.mul_diagonal,h,mul_comm]

theorem entry_gap_bound (d : Fin n → ℝ) (T : Sq n) {γ : ℝ}
    (hg : ∀ i j, d i ≠ d j → γ ≤ |d i - d j|) (i j : Fin n) :
    γ * |(T - pinch d T) i j| ≤ |(diagonal d * T - T * diagonal d) i j| := by
  rw [commutator_entry, abs_mul]
  by_cases h : d i = d j
  · simp [pinch,h]
  · simpa only [Matrix.sub_apply,pinch,Matrix.of_apply,if_neg h,sub_zero] using
      mul_le_mul_of_nonneg_right (hg i j h) (abs_nonneg (T i j))

theorem exists_gap (d : Fin n → ℝ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ i j, d i ≠ d j → γ ≤ |d i - d j| := by
  classical
  let D := ((Finset.univ : Finset (Fin n × Fin n)).image (fun p => |d p.1 - d p.2|)).erase 0
  let E := insert (1 : ℝ) D
  have hn : E.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  refine ⟨E.min' hn, ?_, ?_⟩
  · obtain he := Finset.min'_mem E hn
    rcases Finset.mem_insert.mp he with he | he
    · rw [he]; norm_num
    · obtain ⟨h0,hm⟩ := Finset.mem_erase.mp he
      obtain ⟨p,_,eq⟩ := Finset.mem_image.mp hm
      rw [← eq] at h0 ⊢
      exact lt_of_le_of_ne (abs_nonneg _) h0.symm
  · intro i j hij
    apply Finset.min'_le
    apply Finset.mem_insert_of_mem
    exact Finset.mem_erase.mpr ⟨abs_ne_zero.mpr (sub_ne_zero.mpr hij),
      Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩⟩

theorem frobenius_sq_gap (d : Fin n → ℝ) (T : Sq n) {γ : ℝ} (hγ : 0 < γ)
    (hg : ∀ i j, d i ≠ d j → γ ≤ |d i - d j|) :
    γ^2 * (∑ i, ∑ j, ((T-pinch d T) i j)^2) ≤
      ∑ i, ∑ j, ((diagonal d*T-T*diagonal d) i j)^2 := by
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  have h := entry_gap_bound d T hg i j
  have hs := pow_le_pow_left₀ (mul_nonneg hγ.le (abs_nonneg _)) h 2
  simpa only [mul_pow, sq_abs] using hs

open scoped Matrix.Norms.Frobenius in
private theorem norm_square (T : Sq n) : ‖T‖^2 = ∑ i, ∑ j, (T i j)^2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  exact Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)))

open scoped Matrix.Norms.Frobenius in

theorem frobenius_bound (d : Fin n → ℝ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ T : Sq n, γ * ‖T - pinch d T‖ ≤ ‖diagonal d*T-T*diagonal d‖ := by
  obtain ⟨γ,hγ,hg⟩ := exists_gap d
  refine ⟨γ,hγ,fun T => ?_⟩
  apply le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (norm_nonneg _)
  rw [mul_pow, norm_square, norm_square]
  exact frobenius_sq_gap d T hγ hg

theorem scalar_round_bound (x : ℝ) :
    |(if 1/2 < x then 1 else 0) - x| ≤ 2 * |x-x^2| := by
  have he : x-x^2 = x*(1-x) := by ring
  rw [he,abs_mul]
  by_cases hx : 1/2 < x
  · rw [if_pos hx]
    nlinarith only [mul_le_mul_of_nonneg_right
      (show 1 ≤ 2*|x| by linarith [le_abs_self x]) (abs_nonneg (1-x))]
  · rw [if_neg hx,zero_sub,abs_neg]
    nlinarith only [mul_le_mul_of_nonneg_left
      (show 1 ≤ 2*|1-x| by linarith [le_abs_self (1-x), le_of_not_gt hx]) (abs_nonneg x)]

theorem exists_round_projection_commutant (H : Sq n) (hs : H.IsHermitian) :
    ∃ J : Sq n, Jᵀ = J ∧ J*J = J ∧ (∀ A : Sq n, A*H=H*A → A*J=J*A) ∧
      ((J-H)*(J-H)).trace ≤ 4 * ((H-H*H)*(H-H*H)).trace := by
  let d := hs.eigenvalues
  let q : Fin n → ℝ := fun i => if 1/2 < d i then 1 else 0
  let U := hs.eigenvectorUnitary
  let L := Unitary.conjStarAlgAut ℝ _ U
  let D : Sq n := diagonal d
  let E : Sq n := diagonal q
  have hH : H = L D := by
    simpa only [L,U,D,d,Function.comp_def,RCLike.ofReal_real_eq_id,id_eq] using hs.spectral_theorem
  have htr (Z : Sq n) : (L Z).trace = Z.trace := by
    simp only [L,Unitary.conjStarAlgAut_apply,Matrix.trace_mul_cycle,Unitary.coe_star_mul_self,
      Matrix.one_mul]
  have hq (i : Fin n) : q i * q i = q i := by simp only [q]; split <;> norm_num
  have hE : E*E=E := by
    simp only [E,Matrix.diagonal_mul_diagonal,hq]
  have hpos : E.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr
    (fun i => by dsimp [q]; split <;> norm_num)
  refine ⟨L E,(Matrix.isHermitian_iff_isSymm.mp (hpos.mul_mul_conjTranspose_same (U : Sq n)).isHermitian).eq,
    ?_, ?_, ?_⟩
  · rw [← map_mul,hE]
  · intro A ha
    let B := L.symm A
    have hAB : L B = A := L.apply_symm_apply A
    have hBD : B*D = D*B := by
      apply L.injective
      change L (B*D) = L (D*B)
      rw [map_mul,map_mul,hAB,← hH]
      exact ha
    have hBE : B*E = E*B := by
      ext i j
      have hc := congrArg (fun Z : Sq n => Z i j) hBD
      change (B * diagonal d) i j = (diagonal d * B) i j at hc
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at hc
      change (B * diagonal q) i j = (diagonal q * B) i j
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases hd : d i = d j
      · have hqij : q i = q j := by simp only [q,hd]
        rw [hqij,mul_comm]
      · have he : (d i - d j) * B i j = 0 := by linarith only [hc]
        rw [(mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hd),zero_mul,mul_zero]
    calc
      A*(L E) = L (B*E) := by rw [map_mul,hAB]
      _ = L (E*B) := congrArg L hBE
      _ = (L E)*A := by rw [map_mul,hAB]
  · rw [hH,← map_mul L D D,← map_sub,← map_sub,← map_mul,← map_mul,htr,htr]
    simp only [D,E,Matrix.diagonal_sub,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have he := scalar_round_bound (d i)
    change |q i - d i| ≤ 2 * |d i - (d i)^2| at he
    have hh := pow_le_pow_left₀ (abs_nonneg _) he 2
    simp only [mul_pow, sq_abs] at hh
    nlinarith only [hh]

theorem pinch_symmetric (d : Fin n → ℝ) (T : Sq n) (hT : Tᵀ = T) :
    (pinch d T)ᵀ = pinch d T := by
  ext i j
  have ht := congrArg (fun Z : Sq n => Z i j) hT
  change T j i = T i j at ht
  by_cases h : d i = d j <;> simp [pinch,Matrix.transpose_apply,h,ht,eq_comm]

theorem exists_pinch_round_projection (d : Fin n → ℝ) (T : Sq n) (hT : Tᵀ = T) :
    let H := pinch d T
    ∃ J : Sq n, Jᵀ = J ∧ J*J = J ∧ (diagonal d)*J = J*(diagonal d) ∧
      ((J-H)*(J-H)).trace ≤ 4 * ((H-H*H)*(H-H*H)).trace := by
  have hs : (pinch d T).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (pinch_symmetric d T hT)
  obtain ⟨J,hsJ,hiJ,hc,he⟩ := exists_round_projection_commutant (pinch d T) hs
  exact ⟨J,hsJ,hiJ,hc (diagonal d) (pinch_commutes d T),he⟩

end HebbianSpectralRounding
end

section
namespace HebbianRoundingBound

open Matrix HebbianSpectralRounding
open scoped Matrix.Norms.Frobenius

variable {n : ℕ}

private theorem sq_entries (X : Sq n) : ‖X‖^2 = ∑ i, ∑ j, (X i j)^2 := by
  rw [HebbianFrameCorrection.norm_sq_eq_trace]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, pow_two]

theorem pinch_contraction (d : Fin n → ℝ) (T : Sq n) : ‖pinch d T‖ ≤ ‖T‖ := by
  apply le_of_pow_le_pow_left₀ (by norm_num : (2:ℕ)≠0) (norm_nonneg _)
  rw [sq_entries,sq_entries]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  by_cases h : d i = d j <;> simp [pinch,h,sq_nonneg]

theorem diagonal_repair (d : Fin n → ℝ) :
    ∃ γ > 0, ∀ (T : Sq n), Tᵀ=T → T*T=T →
      ∃ J : Sq n, Jᵀ=J ∧ J*J=J ∧ diagonal d*J=J*diagonal d ∧
        γ*‖J-T‖ ≤ (3+4*‖T‖)*‖diagonal d*T-T*diagonal d‖ := by
  obtain ⟨γ,hγ,hg⟩ := frobenius_bound d
  refine ⟨γ,hγ,?_⟩
  intro T ht hi
  let H := pinch d T
  have hhs : Hᵀ=H := pinch_symmetric d T ht
  have hc : ‖H‖≤‖T‖ := pinch_contraction d T
  obtain ⟨J,hj,hjj,hA,he⟩ := exists_pinch_round_projection d T ht
  change ((J-H)*(J-H)).trace ≤ 4 * ((H-H*H)*(H-H*H)).trace at he
  have hjnorm : ‖J-H‖ ≤ 2*‖H-H*H‖ := by
    apply le_of_pow_le_pow_left₀ (by norm_num : (2:ℕ)≠0) (by positivity)
    rw [mul_pow,HebbianFrameCorrection.norm_sq_eq_trace,HebbianFrameCorrection.norm_sq_eq_trace]
    simpa only [transpose_sub,transpose_mul,hhs,hj,show (2:ℝ)^2=4 by norm_num] using he
  have heq : H-H*H = (H-T)-(H-T)*H-T*(H-T) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub,hi]; abel
  have hdef : ‖H-H*H‖ ≤ (1+2*‖T‖)*‖H-T‖ := by
    have hl := (norm_sub_le (H-T) ((H-T)*H)).trans (add_le_add le_rfl
      (Matrix.frobenius_norm_mul (H-T) H))
    have hh := (norm_sub_le ((H-T)-(H-T)*H) (T*(H-T))).trans
      (add_le_add hl (Matrix.frobenius_norm_mul T (H-T)))
    rw [heq]
    nlinarith only [hh,mul_le_mul_of_nonneg_left hc (norm_nonneg (H-T))]
  have tri : ‖J-T‖ ≤ ‖J-H‖+‖H-T‖ := by
    simpa only [dist_eq_norm] using dist_triangle J H T
  have hdist : ‖J-T‖ ≤ (3+4*‖T‖)*‖H-T‖ := by linarith only [tri,hjnorm,hdef]
  have hg' := hg T
  change γ*‖T-H‖ ≤ _ at hg'
  rw [norm_sub_rev T H] at hg'
  have hmono := mul_le_mul_of_nonneg_left hg' (show 0≤3+4*‖T‖ by positivity)
  refine ⟨J,hj,hjj,hA,?_⟩
  nlinarith only [mul_le_mul_of_nonneg_left hdist hγ.le,hmono]

theorem hermitian_repair (A : Sq n) (hA : A.IsHermitian) :
    ∃ γ > 0, ∀ (T : Sq n), Tᵀ=T → T*T=T →
      ∃ J : Sq n, Jᵀ=J ∧ J*J=J ∧ A*J=J*A ∧
        γ*‖J-T‖ ≤ (3+4*‖T‖)*‖A*T-T*A‖ := by
  let d := hA.eigenvalues
  let U := hA.eigenvectorUnitary
  let L := Unitary.conjStarAlgAut ℝ _ U
  have ha : A=L (diagonal d) := by
    simpa only [L,U,d,Function.comp_def,RCLike.ofReal_real_eq_id,id_eq] using hA.spectral_theorem
  have htr (Z : Sq n) : (L Z).trace = Z.trace := by
    simp only [L,Unitary.conjStarAlgAut_apply,Matrix.trace_mul_cycle,Unitary.coe_star_mul_self,Matrix.one_mul]
  have hlt (Z : Sq n) : (L Z)ᵀ = L Zᵀ := by
    simpa only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using
      (map_star L Z).symm
  have hinorm (Z : Sq n) : ‖L Z‖=‖Z‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [HebbianFrameCorrection.norm_sq_eq_trace,HebbianFrameCorrection.norm_sq_eq_trace,hlt,← map_mul,htr]
  obtain ⟨γ,hγ,hg⟩ := diagonal_repair d
  refine ⟨γ,hγ,?_⟩
  intro T hs hi
  let T₀ := L.symm T
  have ht : T = L T₀ := (L.apply_symm_apply T).symm
  have hst : T₀ᵀ=T₀ := L.injective (by change L (T₀ᵀ)=L T₀; rw [← hlt,← ht,hs])
  have hit : T₀*T₀=T₀ := L.injective (by change L (T₀*T₀)=L T₀; rw [map_mul,← ht,hi])
  obtain ⟨J,hj,hjj,hc,he⟩ := hg T₀ hst hit
  refine ⟨L J,by rw [hlt,hj],by rw [← map_mul,hjj],?_,?_⟩
  · rw [ha,← map_mul,← map_mul,hc]
  · rw [ha,ht,← map_sub,← map_mul,← map_mul,← map_sub,hinorm,hinorm,hinorm]
    exact he

theorem repair_normalized_frame {k : ℕ} (A : Sq n) (hA : A.PosDef) (τ : ℝ) :
    ∃ γ > 0, ∀ (U : Matrix (Fin k) (Fin n) ℝ), U*Uᵀ=1 →
      let T := Uᵀ*U
      let b := ‖U‖
      let d := ((3+4*‖T‖)*‖A*T-T*A‖)/γ
      b^2*d < 1 → (1+2*b*(b^2+b))*d < 1 →
      ∃ V : Matrix (Fin k) (Fin n) ℝ, V*Vᵀ=1 ∧ ‖V-U‖ ≤ (b^2+b)*d ∧
        let M := V*A*Vᵀ
        M.PosDef ∧ OMA.S_aist_hebbian_antihebbian_global_stability.rhsW A (M*V) M=0 ∧
        OMA.S_aist_hebbian_antihebbian_global_stability.rhsM τ A (M*V) M=0 := by
  obtain ⟨γ,hγ,hg⟩ := hermitian_repair A hA.isHermitian
  refine ⟨γ,hγ,?_⟩
  intro U hu T b d h1 h2
  have hT : Tᵀ=T := by simp only [T,transpose_mul,transpose_transpose]
  have hi : T*T=T := by
    change (Uᵀ*U)*(Uᵀ*U)=Uᵀ*U
    rw [Matrix.mul_assoc,← Matrix.mul_assoc U Uᵀ U,hu,Matrix.one_mul]
  obtain ⟨J,hs,hj,hc,he⟩ := hg T hT hi
  have hd : ‖J-T‖ ≤ d := (le_div_iff₀ hγ).mpr (by simpa only [mul_comm ‖J-T‖ γ] using he)
  have hb : 0 ≤ b := norm_nonneg U
  obtain ⟨V,hv,hjv,hm⟩ := HebbianFrameCorrection.lift_nearby_projection U hu J hs hj
    ((mul_le_mul_of_nonneg_left hd (sq_nonneg b)).trans_lt h1)
    ((mul_le_mul_of_nonneg_left hd (show 0 ≤ 1+2*b*(b^2+b) by positivity)).trans_lt h2)
  refine ⟨V,hv,hm.trans (mul_le_mul_of_nonneg_left hd (add_nonneg (sq_nonneg _) hb)),?_⟩
  exact HebbianFrameCorrection.equilibrium_of_reducing_frame τ hA V hv (by simpa only [hjv] using hc)

end HebbianRoundingBound
end

section
namespace HebbianCompactRepair

open Matrix OMA.S_aist_hebbian_antihebbian_global_stability
open scoped Matrix.Norms.Frobenius

variable {k n : ℕ}

private theorem orthonormal_norm {U : Matrix (Fin k) (Fin n) ℝ} (hu : U*Uᵀ=1) :
    ‖U‖ = Real.sqrt (k : ℝ) := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [HebbianFrameCorrection.norm_sq_eq_trace,hu,Real.sq_sqrt (Nat.cast_nonneg _)]
  simp

theorem nearby_equilibrium (k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef)
    (τ : ℝ) (hτ : τ ≠ 0) (B : ℝ) (hB : 0 < B) :
    ∃ ε > 0, ∃ C > 0,
      ∀ (W : Matrix (Fin k) (Fin n) ℝ) (M : Matrix (Fin k) (Fin k) ℝ),
      M.PosDef → ‖M‖ ≤ B → ‖M⁻¹‖ ≤ B → ‖W‖ ≤ B →
      let s := ‖rhsM τ A W M‖+‖rhsW A W M‖
      s < ε → ∃ (W₀ : Matrix (Fin k) (Fin n) ℝ) (M₀ : Matrix (Fin k) (Fin k) ℝ),
        M₀.PosDef ∧ rhsW A W₀ M₀=0 ∧ rhsM τ A W₀ M₀=0 ∧
          ‖M-M₀‖+‖W-W₀‖ ≤ C*s := by
  obtain ⟨γ,hγ,hrep⟩ := HebbianRoundingBound.repair_normalized_frame (k:=k) A hA τ
  let u := Real.sqrt (k:ℝ)
  let g := B^2*(|τ| * B + (1/2:ℝ)*B)
  let m := 2*u*((1/2:ℝ)+(‖A‖+B)*g)
  let d := (3+4*u^2)*m/γ
  let v := g+(u^2+u)*d
  let e := B^2
  let j := B*g + (1/2:ℝ)*e + (e+u)*‖A‖*v
  let L := 1+g+u^2*d+(1+2*u*(u^2+u))*d
  have hu₀ : 0 ≤ u := Real.sqrt_nonneg _
  have hg₀ : 0 ≤ g := by dsimp [g]; positivity
  have hm₀ : 0 ≤ m := by dsimp [m]; positivity
  have hd₀ : 0 ≤ d := by dsimp [d]; positivity
  have hv₀ : 0 ≤ v := by dsimp [v]; positivity
  have he₀ : 0 ≤ e := sq_nonneg _
  have hj₀ : 0 ≤ j := by dsimp [j]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨1/L,by positivity,1+j+B*v+j*u,by positivity,?_⟩
  intro W M hp hMb hIb hWb s hs
  let P := rhsW A W M
  let Q := rhsM τ A W M
  let E := M⁻¹*W
  change ‖Q‖+‖P‖ < 1/L at hs
  have hs₀ : 0 ≤ s := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hsP : ‖P‖ ≤ s := by change _ ≤ ‖Q‖ + ‖P‖; linarith [norm_nonneg Q]
  have hsQ : ‖Q‖ ≤ s := by change _ ≤ ‖Q‖ + ‖P‖; linarith [norm_nonneg P]
  have hsL : L*s < 1 := by simpa only [mul_comm L] using (lt_div_iff₀ hL).mp hs
  have hsmall {a : ℝ} (ha : a ≤ L) : a*s < 1 :=
    (mul_le_mul_of_nonneg_right ha hs₀).trans_lt hsL
  let G := ‖M⁻¹‖^2*(|τ| * ‖M‖*‖Q‖+(1/2:ℝ)*‖W‖*‖P‖)
  have hG : G ≤ g*s := by
    calc G ≤ B^2*(|τ| * B*s+(1/2:ℝ)*B*s) := by dsimp only [G]; gcongr
         _ = g*s := by dsimp [g]; ring
  have hterm₁ : 0 ≤ u^2*d := by positivity
  have hterm₂ : 0 ≤ (1+2*u*(u^2+u))*d := by positivity
  have h1 : g*s < 1 := hsmall (by dsimp [L]; linarith only [hterm₁,hterm₂])
  obtain ⟨U,ho,hUE,hcomm⟩ := HebbianFrameResidual.normalized_physical_frame
    (W:=W) hτ hp (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian).eq (hG.trans_lt h1)
  change ‖U-E‖ ≤ G at hUE
  let T := Uᵀ*U
  have hUn : ‖U‖=u := orthonormal_norm ho
  have hT : ‖T‖ ≤ u^2 := by
    simpa only [T,Matrix.frobenius_norm_transpose,hUn,pow_two] using Matrix.frobenius_norm_mul Uᵀ U
  have hc : ‖A*T-T*A‖ ≤ m*s := by
    change ‖A*T-T*A‖ ≤ 2*‖U‖*((1/2:ℝ)*‖P‖+(‖A‖+‖M‖)*G) at hcomm
    rw [hUn] at hcomm
    apply hcomm.trans
    calc 2*u*((1/2:ℝ)*‖P‖+(‖A‖+‖M‖)*G) ≤ 2*u*((1/2:ℝ)*s+(‖A‖+B)*(g*s)) := by
            dsimp only [G] at hG ⊢
            gcongr
         _ = m*s := by dsimp [m]; ring
  let D := ((3+4*‖T‖)*‖A*T-T*A‖)/γ
  have hD : D ≤ d*s := by
    calc D ≤ (3+4*u^2)*(m*s)/γ := by dsimp only [D]; gcongr
         _ = d*s := by dsimp [d]; ring
  have hd1 : u^2*D < 1 := by
    calc u^2*D ≤ (u^2*d)*s := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hD (sq_nonneg _)
         _ < 1 := hsmall (by dsimp [L]; linarith only [hg₀,hterm₂])
  have hd2 : (1+2*u*(u^2+u))*D < 1 := by
    calc (1+2*u*(u^2+u))*D ≤ (1+2*u*(u^2+u))*(d*s) :=
            mul_le_mul_of_nonneg_left hD (by positivity)
         _ = ((1+2*u*(u^2+u))*d)*s := (mul_assoc _ _ _).symm
         _ < 1 := hsmall (by dsimp [L]; linarith only [hg₀,hterm₁])
  have hh := hrep U ho
  change ‖U‖^2*D < 1 → (1+2*‖U‖*(‖U‖^2+‖U‖))*D < 1 → _ at hh
  obtain ⟨V,hV,hVU,hm0,hw0,hq0⟩ := hh (hUn ▸ hd1) (hUn ▸ hd2)
  let M₀ := V*A*Vᵀ
  have hVn : ‖V‖=u := orthonormal_norm hV
  have hEV : ‖E-V‖ ≤ v*s := by
    have htriangle : ‖E-V‖ ≤ ‖U-E‖ + ‖V-U‖ := by
      simpa only [dist_eq_norm,norm_sub_rev E U,norm_sub_rev U V] using dist_triangle E U V
    change ‖V-U‖ ≤ (‖U‖^2+‖U‖)*D at hVU
    rw [hUn] at hVU
    have hh' := htriangle.trans (add_le_add (hUE.trans hG)
      (hVU.trans (mul_le_mul_of_nonneg_left hD (by positivity))))
    exact hh'.trans_eq (by change g*s+(u^2+u)*(d*s) = (g+(u^2+u)*d)*s; ring)
  have hE : ‖E‖ ≤ e := by
    simpa only [e,pow_two] using (Matrix.frobenius_norm_mul M⁻¹ W).trans
      (mul_le_mul hIb hWb (norm_nonneg _) hB.le)
  have hgram : ‖E*Eᵀ-1‖ ≤ g*s := (HebbianFrameResidual.filter_gram_error hp).trans
    ((mul_le_mul_of_nonneg_left (HebbianFrameResidual.defect_le_velocity hτ hp)
      (sq_nonneg _)).trans hG)
  have hF : ‖E*A-M*E‖ ≤ (1/2:ℝ)*s := by
    change ‖(M⁻¹*W)*A-M*(M⁻¹*W)‖ ≤ _
    rw [HebbianFrameResidual.filter_intertwining hp,norm_smul]
    simpa only [Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)] using
      (mul_le_mul_of_nonneg_left hsP (by norm_num : (0:ℝ) ≤ 1/2))
  have hdist := HebbianFrameCorrection.physical_distance_bounds E V M A
  have hM0 : ‖M-M₀‖ ≤ j*s := by
    apply hdist.1.trans
    rw [hVn]
    calc _ ≤ B*(g*s) + ((1/2:ℝ)*s)*e + (e+u)*‖A‖*(v*s) := by gcongr
         _ = j*s := by dsimp [j]; ring
  have hME : M*E=W := by dsimp only [E]; rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv M
    ((Matrix.isUnit_iff_isUnit_det M).mp hp.isUnit), Matrix.one_mul]
  have hW0 : ‖W-M₀*V‖ ≤ (B*v+j*u)*s := by
    have hx := hdist.2
    change ‖M*E-M₀*V‖ ≤ ‖M‖*‖E-V‖+‖M-M₀‖*‖V‖ at hx
    rw [hME,hVn] at hx
    apply hx.trans
    calc _ ≤ B*(v*s)+(j*s)*u := by gcongr
         _ = (B*v+j*u)*s := by ring
  refine ⟨M₀*V,M₀,hm0,hw0,hq0,(add_le_add hM0 hW0).trans ?_⟩
  linarith only [hs₀]

end HebbianCompactRepair
end

section
namespace HebbianPhysicalEnergyGap

open Matrix OMA.S_aist_hebbian_antihebbian_global_stability
open scoped Matrix.Norms.Frobenius

theorem approximation_by_levels {k n : ℕ} (a : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.PosDef) (τ : ℝ) (hτ : τ ≠ 0) (B : ℝ) (hB : 0 < B) :
    ∃ ε > 0, ∃ C > 0, ∀ (W : Matrix (Fin k) (Fin n) ℝ) (M : Matrix (Fin k) (Fin k) ℝ),
      M.PosDef → ‖M‖ ≤ B → ‖M⁻¹‖ ≤ B → ‖W‖ ≤ B →
      let v : HebbianEnergyTaylor.State k n := (rhsW A W M, rhsM τ A W M)
      ‖v‖ < ε → ∃ q ∈ HebbianQuarticLevels.levels k hA,
        |HebbianEnergyTaylor.energy a A (W,M)-q| ≤ (C*‖v‖)^2 := by
  obtain ⟨ε,hε,K,hK,hrepair⟩ := HebbianCompactRepair.nearby_equilibrium k A hA τ hτ B hB
  let R := B+K*ε
  obtain ⟨L,hL,hTaylor⟩ := HebbianEnergyTaylor.physical_equilibrium_remainder (k:=k) a R τ hτ A
    (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian).eq
  refine ⟨ε/2,half_pos hε,(Real.sqrt L)*(2*K),by positivity,?_⟩
  intro W M hp bm bi bw v hv
  let s := ‖rhsM τ A W M‖+‖rhsW A W M‖
  have hs : s ≤ 2*‖v‖ := by
    have hP := norm_fst_le v
    have hQ := norm_snd_le v
    change ‖rhsW A W M‖ ≤ ‖v‖ at hP
    change ‖rhsM τ A W M‖ ≤ ‖v‖ at hQ
    dsimp only [s]
    linarith
  have hsmall : s < ε := by linarith
  obtain ⟨W₀,M₀,p₀,eW,eM,he⟩ := hrepair W M hp bm bi bw hsmall
  change ‖M-M₀‖+‖W-W₀‖ ≤ K*s at he
  have hd : ‖((W,M):HebbianEnergyTaylor.State k n)-(W₀,M₀)‖ ≤ K*s := by
    rw [Prod.norm_def]
    apply max_le
    · change ‖W-W₀‖ ≤ K*s
      linarith [norm_nonneg (M-M₀)]
    · change ‖M-M₀‖ ≤ K*s
      linarith [norm_nonneg (W-W₀)]
  have hx : ‖((W,M):HebbianEnergyTaylor.State k n)‖ ≤ B := max_le bw bm
  have hX : (W,M) ∈ Metric.closedBall (0:HebbianEnergyTaylor.State k n) R := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hx.trans (le_add_of_nonneg_right (mul_nonneg hK.le hε.le))
  have hY : (W₀,M₀) ∈ Metric.closedBall (0:HebbianEnergyTaylor.State k n) R := by
    rw [Metric.mem_closedBall,dist_zero_right]
    have tri := dist_triangle (0:HebbianEnergyTaylor.State k n) (W,M) (W₀,M₀)
    rw [dist_zero_left,dist_zero_left,dist_eq_norm] at tri
    exact tri.trans (add_le_add hx (hd.trans (mul_le_mul_of_nonneg_left hsmall.le hK.le)))
  have hh := hTaylor (W,M) hX W₀ M₀ hY p₀ eW eM
  have horth := OMA.HebbianLemmas.eq_filter_orthonormal τ hτ A W₀ M₀ p₀ eW eM
  have hinter := HebbianEquilibriumCluster.equilibrium_intertwines p₀ eW
  refine ⟨(M₀^4).trace/8,HebbianQuarticLevels.equilibrium_mem hA p₀ horth hinter,?_⟩
  have hdist := hd.trans (mul_le_mul_of_nonneg_left hs hK.le)
  have hpow := pow_le_pow_left₀ (norm_nonneg _) hdist 2
  have hconst : (Real.sqrt L*(2*K)*‖v‖)^2 = L*(K*(2*‖v‖))^2 := by
    calc (Real.sqrt L*(2*K)*‖v‖)^2 = (Real.sqrt L)^2*(K*(2*‖v‖))^2 := by ring
         _ = _ := by rw [Real.sq_sqrt hL.le]
  rw [hconst]
  have hval : (M₀^4).trace/8=(1/8:ℝ)*(M₀^4).trace := by ring
  rw [hval]
  exact hh.trans (mul_le_mul_of_nonneg_left hpow hL.le)

end HebbianPhysicalEnergyGap
end

section
namespace HebbianCompactDissipation

open Matrix Set OMA.S_aist_hebbian_antihebbian_global_stability HebbianQuarticLyapunov
open scoped Matrix.Norms.Frobenius

abbrev Sq (k : ℕ) := Matrix (Fin k) (Fin k) ℝ
abbrev Rect (k n : ℕ) := Matrix (Fin k) (Fin n) ℝ
abbrev Vel (k n : ℕ) := Rect k n × Sq k

variable {k n : ℕ}

private noncomputable def core (τ : ℝ) (M : Sq k) (z : Vel k n) : ℝ :=
  (1/2:ℝ)*‖M*z.1‖^2+(τ/2)*(z.2*M*z.2*M).trace

private theorem core_pos {τ : ℝ} (hτ : 0 < τ) {M : Sq k} (hM : M.PosDef)
    {z : Vel k n} (hs : z.2ᵀ=z.2) (hz : z ≠ 0) : 0 < core τ M z := by
  have hq := trace_symm_mul_posDef_sq_nonneg hM hs
  have hp := sq_nonneg ‖M*z.1‖
  by_contra! h
  dsimp [core] at h
  have hp0 : ‖M*z.1‖^2=0 := by nlinarith only [h,hp,mul_nonneg hτ.le hq]
  have hq0 : (z.2*M*z.2*M).trace=0 := by
    by_contra! hh
    nlinarith only [h,hp,mul_pos hτ (lt_of_le_of_ne hq hh.symm)]
  have hP : M*z.1=0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hp0)
  have hh := congrArg (fun Y : Rect k n => M⁻¹*Y) hP
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit),
    Matrix.one_mul, Matrix.mul_zero] at hh
  exact hz (Prod.ext hh ((trace_symm_mul_posDef_sq_eq_zero_iff hM hs).mp hq0))

private theorem core_smul (τ : ℝ) (M : Sq k) (a : ℝ) (z : Vel k n) :
    core τ M (a • z) = a^2*core τ M z := by
  simp only [core,Prod.smul_fst,Prod.smul_snd,Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_smul,
    smul_eq_mul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

theorem compact_core (n : ℕ) {τ : ℝ} (hτ : 0 < τ) {K : Set (Sq k)}
    (hK : IsCompact K) (hpd : ∀ M ∈ K, M.PosDef) :
    ∃ c > 0, ∀ M ∈ K, ∀ P : Rect k n, ∀ Q : Sq k, Qᵀ=Q →
      c*(‖P‖+‖Q‖)^2 ≤ (1/2:ℝ)*‖M*P‖^2+(τ/2)*(Q*M*Q*M).trace := by
  let S := Metric.sphere (0 : Vel k n) 1 ∩ {z : Vel k n | z.2ᵀ=z.2}
  let f := fun p : Sq k × Vel k n => core τ p.1 p.2
  have hS : IsCompact S := (isCompact_sphere _ _).inter_right
    (isClosed_eq continuous_snd.matrix_transpose continuous_snd)
  have hcont : Continuous f := by
    have hm : Continuous (fun p : Sq k × Vel k n => p.1) := continuous_fst
    have hw : Continuous (fun p : Sq k × Vel k n => p.2.1) := continuous_snd.fst
    have hq : Continuous (fun p : Sq k × Vel k n => p.2.2) := continuous_snd.snd
    exact (continuous_const.mul ((hm.matrix_mul hw).norm.pow 2)).add
      (continuous_const.mul ((((hq.matrix_mul hm).matrix_mul hq).matrix_mul hm).matrix_trace))
  have hex : ∃ c > 0, ∀ p ∈ K ×ˢ S, c ≤ f p := by
    rcases (K ×ˢ S).eq_empty_or_nonempty with h|h
    · exact ⟨1,one_pos,by simp [h]⟩
    obtain ⟨p,hp,hmin⟩ := (hK.prod hS).exists_isMinOn h hcont.continuousOn
    refine ⟨f p,core_pos hτ (hpd p.1 hp.1) hp.2.2 (fun hz => ?_),hmin⟩
    have hh : dist p.2 0=1 := hp.2.1
    simp [hz] at hh
  obtain ⟨c,hc,hc'⟩ := hex
  refine ⟨c/4,by positivity,?_⟩
  intro M hM P Q hs
  let z : Vel k n := (P,Q)
  by_cases hz : z = 0
  · have hP : P=0 := congrArg Prod.fst hz
    have hQ : Q=0 := congrArg Prod.snd hz
    simp [hP,hQ]
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let v := ‖z‖⁻¹ • z
  have hv : v ∈ S := by
    refine ⟨?_,?_⟩
    · change dist (‖z‖⁻¹ • z) 0 = 1
      rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpos),
        inv_mul_cancel₀ hpos.ne']
    · change (‖z‖⁻¹ • Q)ᵀ = ‖z‖⁻¹ • Q
      rw [transpose_smul,hs]
  have hl := hc' (M,v) ⟨hM,hv⟩
  change c ≤ core τ M v at hl
  have hvz : ‖z‖ • v = z := smul_inv_smul₀ hpos.ne' z
  have hh := mul_le_mul_of_nonneg_left hl (sq_nonneg ‖z‖)
  rw [← core_smul,hvz] at hh
  have hnorm : ‖P‖+‖Q‖ ≤ 2*‖z‖ := by
    have h1 := norm_fst_le z
    have h2 := norm_snd_le z
    change ‖P‖ ≤ ‖z‖ at h1
    change ‖Q‖ ≤ ‖z‖ at h2
    linarith
  change c/4*(‖P‖+‖Q‖)^2 ≤ core τ M z
  have hsq := pow_le_pow_left₀ (add_nonneg (norm_nonneg P) (norm_nonneg Q)) hnorm 2
  nlinarith only [hh,mul_le_mul_of_nonneg_left hsq hc.le]

private theorem frob_eq_norm (X : Rect k n) : frobSq X = ‖X‖^2 :=
  (HebbianFrameCorrection.norm_sq_eq_trace X).symm

private theorem velocity_symmetric {τ : ℝ} {A : Sq n} (hA : A.PosDef)
    {M : Sq k} (hM : M.PosDef) (W : Rect k n) : (rhsM τ A W M)ᵀ=rhsM τ A W M := by
  have ha := (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian).eq
  have hm := (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian).eq
  simp only [rhsM,transpose_smul,transpose_sub,transpose_mul,transpose_nonsing_inv,
    hm,ha,transpose_transpose,Matrix.mul_assoc]

private theorem endpoint_defect_derivative {A : Sq n} (hA : A.PosDef)
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution (1/2) A W M) {t : ℝ} (ht : 0 ≤ t) :
    let D (u : ℝ) := Matrix.of (W u)*(Matrix.of (W u))ᵀ - Matrix.of (M u)*Matrix.of (M u)
    HasDerivWithinAt (fun u => frobSq (D u)) (-8*frobSq (D t)) (Ici 0) t := by
  intro D
  have hf (u : ℝ) (hu : 0 ≤ u) : Real.exp (4*u) • D u=D 0 := by
    simpa only [D,HebbianCone.defect,show (2:ℝ)*(1/2)=1 by norm_num,one_smul] using
      HebbianCone.half_defect_exact hA sol hu
  have he (u : ℝ) (hu : 0 ≤ u) : frobSq (D u)=Real.exp (-8*u)*frobSq (D 0) := by
    have hDu : D u=Real.exp (-(4*u)) • D 0 := by
      rw [← hf u hu,smul_smul,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_smul]
    have he' : Real.exp (-(4*u))^2=Real.exp (-8*u) := by
      rw [sq,← Real.exp_add]; congr 1; ring
    rw [hDu,frob_eq_norm,norm_smul,mul_pow,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
      he',frob_eq_norm]
  have hd := ((((hasDerivAt_id t).const_mul (-8:ℝ)).exp).mul_const (frobSq (D 0))).hasDerivWithinAt (s:=Ici 0)
  apply (hd.congr (fun u hu => he u hu) (he t ht)).congr_deriv
  rw [he t ht]
  simp only [id_eq]
  ring

private theorem cross_bound {K : Set (Sq k)} (hK : IsCompact K) :
    ∃ B ≥ 0, ∀ M ∈ K, ∀ Q D : Sq k,
      (1/2:ℝ)*((Q*M+M*Q)*D).trace ≤ B*‖Q‖*‖D‖ := by
  obtain ⟨L,hL⟩ := hK.isBounded.exists_norm_le
  let T : Sq k →L[ℝ] ℝ := (Matrix.traceLinearMap (Fin k) ℝ ℝ).toContinuousLinearMap
  obtain ⟨N,hN,hT⟩ := T.bound
  refine ⟨N*(max L 0),by positivity,?_⟩
  intro M hM Q D
  have hMb : ‖M‖ ≤ max L 0 := (hL M hM).trans (le_max_left _ _)
  have hqm : ‖Q*M+M*Q‖ ≤ 2*(max L 0)*‖Q‖ := by
    have hh := (norm_add_le (Q*M) (M*Q)).trans
      (add_le_add (Matrix.frobenius_norm_mul Q M) (Matrix.frobenius_norm_mul M Q))
    nlinarith only [hh,mul_le_mul_of_nonneg_right hMb (norm_nonneg Q)]
  have h1 := (Matrix.frobenius_norm_mul (Q*M+M*Q) D).trans
    (mul_le_mul_of_nonneg_right hqm (norm_nonneg D))
  have h2 := (hT ((Q*M+M*Q)*D)).trans (mul_le_mul_of_nonneg_left h1 hN.le)
  change |((Q*M+M*Q)*D).trace| ≤ _ at h2
  linarith only [h2,le_abs_self (((Q*M+M*Q)*D).trace)]

private theorem young (c B q d : ℝ) (hc : 0 < c) :
    B*q*d ≤ (c/2)*q^2+(B^2/(2*c))*d^2 := by
  field_simp
  nlinarith only [sq_nonneg (c*q-B*d)]

theorem strong_dissipation {A : Sq n} (hA : A.PosDef) {τ : ℝ}
    (hτ : 0 < τ) (hhalf : τ ≤ 1/2) {K : Set (Sq k)}
    (hK : IsCompact K) (hp : ∀ M ∈ K, M.PosDef) :
    ∃ a > 0, ∃ c > 0,
      ∀ {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ},
      IsSolution τ A W M → ∀ {t : ℝ}, 0 < t → Matrix.of (M t) ∈ K →
      ∃ d, HasDerivAt (fun u => HebbianEnergyTaylor.energy a A (Matrix.of (W u),Matrix.of (M u))) d t ∧
        c*(‖rhsW A (Matrix.of (W t)) (Matrix.of (M t))‖+
          ‖rhsM τ A (Matrix.of (W t)) (Matrix.of (M t))‖)^2 ≤ d := by
  obtain ⟨c,hc,hcore⟩ := compact_core n hτ hK hp
  rcases lt_or_eq_of_le hhalf with hlt | heq
  · have hb : 0 < 1-2*τ := by linarith
    refine ⟨1/(4*(1-2*τ)),by positivity,c,hc,?_⟩
    intro W M sol t ht hM
    let Wt := Matrix.of (W t)
    let Mt := Matrix.of (M t)
    let P := rhsW A Wt Mt
    let Q := rhsM τ A Wt Mt
    let D := Wt*Wtᵀ-Mt*Mt
    have hd := (V_tau_hasDerivWithinAt hτ hlt hA sol ht.le).hasDerivAt (Ici_mem_nhds ht)
    refine ⟨_,hd,?_⟩
    have hh := hcore Mt hM P Q (velocity_symmetric hA (hp Mt hM) Wt)
    change c*(‖P‖+‖Q‖)^2 ≤ (1/2:ℝ)*frobSq (Mt*P) + (τ/2)*(Q*Mt*Q*Mt).trace + (2/(1-2*τ))*frobSq D
    rw [frob_eq_norm (Mt*P)]
    linarith only [hh,mul_nonneg (show 0 ≤ 2/(1-2*τ) by positivity) (frobSq_nonneg D)]
  · subst τ
    obtain ⟨B,_,hB⟩ := cross_bound hK
    let a := (1+B^2/(2*c))/8
    refine ⟨a,by dsimp [a]; positivity,c/2,by positivity,?_⟩
    intro W M sol t ht hM
    let Wt := Matrix.of (W t)
    let Mt := Matrix.of (M t)
    let P := rhsW A Wt Mt
    let Q := rhsM (1/2) A Wt Mt
    let D := Wt*Wtᵀ-Mt*Mt
    have hd := (W2_hasDerivWithinAt hτ hA sol ht.le).sub
      ((endpoint_defect_derivative hA sol ht.le).const_mul a)
    refine ⟨_,hd.hasDerivAt (Ici_mem_nhds ht),?_⟩
    change c/2*(‖P‖+‖Q‖)^2 ≤ (1/2:ℝ)*frobSq (Mt*P) +
      ((1/2)/2)*(Q*Mt*Q*Mt).trace - (1/2:ℝ)*((Q*Mt+Mt*Q)*D).trace - a*(-8*frobSq D)
    rw [frob_eq_norm (Mt*P),frob_eq_norm D]
    have hh := hcore Mt hM P Q (velocity_symmetric hA (hp Mt hM) Wt)
    have hb := hB Mt hM Q D
    have hy := young c B ‖Q‖ ‖D‖ hc
    have hs := pow_le_pow_left₀ (norm_nonneg Q)
      (show ‖Q‖ ≤ ‖P‖+‖Q‖ by linarith [norm_nonneg P]) 2
    dsimp only [a]
    nlinarith only [hh,hb,hy,mul_le_mul_of_nonneg_left hs hc.le,sq_nonneg ‖D‖]

theorem strong_dissipation_state {A : Sq n} (hA : A.PosDef) {τ : ℝ}
    (hτ : 0 < τ) (hhalf : τ ≤ 1/2) {K : Set (Sq k)}
    (hK : IsCompact K) (hp : ∀ M ∈ K, M.PosDef) :
    ∃ a > 0, ∃ c > 0,
      ∀ {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ},
      IsSolution τ A W M → ∀ {t : ℝ}, 0 < t → Matrix.of (M t) ∈ K →
      ∃ d, HasDerivAt (fun u => HebbianEnergyTaylor.energy a A (Matrix.of (W u),Matrix.of (M u))) d t ∧
        c*‖(rhsW A (Matrix.of (W t)) (Matrix.of (M t)),
          rhsM τ A (Matrix.of (W t)) (Matrix.of (M t)))‖^2 ≤ d := by
  obtain ⟨a,ha,c,hc,H⟩ := strong_dissipation hA hτ hhalf hK hp
  refine ⟨a,ha,c,hc,?_⟩
  intro W M sol t ht hM
  obtain ⟨d,hd,hs⟩ := H sol ht hM
  refine ⟨d,hd,(mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) hc.le).trans hs⟩
  rw [Prod.norm_def]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

end HebbianCompactDissipation
end

section
namespace HebbianPhaseLimit

open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {b b' : ℝ → E} {D D' : ℝ → ℝ} {T K : ℝ}

theorem interval_displacement (hb : ∀ u ≥ T, HasDerivAt b (b' u) u)
    (hD : ∀ u ≥ T, HasDerivAt D (D' u) u)
    (hspd : ∀ u ≥ T, ‖b' u‖ ≤ -(K*D' u))
    {s t : ℝ} (hs : T ≤ s) (hst : s ≤ t) :
    ‖b t - b s‖ ≤ K * (D s-D t) := by
  obtain ⟨L,hn,hval⟩ := exists_dual_vector'' ℝ (b t-b s)
  let q (u : ℝ) := L (b u) + K * D u
  let q' (u : ℝ) := L (b' u) + K * D' u
  have dq (u : ℝ) (hu : T ≤ u) : HasDerivAt q (q' u) u :=
    (L.hasFDerivAt.comp_hasDerivAt u (hb u hu)).add ((hD u hu).const_mul K)
  have hq : AntitoneOn q (Ici T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici T)
      (fun u hu => (dq u hu).continuousAt.continuousWithinAt)
      (fun u hu => (dq u (interior_subset hu)).hasDerivWithinAt)
    intro u hu
    have hL := L.le_opNorm (b' u)
    have hle := mul_le_mul_of_nonneg_right hn (norm_nonneg (b' u))
    have hs' := hspd u (interior_subset hu)
    have hz : L (b' u) ≤ ‖L (b' u)‖ := le_abs_self _
    dsimp [q']
    linarith
  have hst' := hq hs (hs.trans hst) hst
  rw [map_sub, RCLike.ofReal_real_eq_id, id_eq] at hval
  dsimp [q] at hst'
  linarith

theorem phase_limit [CompleteSpace E] (hK : 0 < K)
    (hb : ∀ u ≥ T, HasDerivAt b (b' u) u)
    (hD : ∀ u ≥ T, HasDerivAt D (D' u) u)
    (hspd : ∀ u ≥ T, ‖b' u‖ ≤ -(K*D' u))
    {d : ℝ} (hlim : Tendsto D atTop (𝓝 d)) :
    ∃ p : E, Tendsto b atTop (𝓝 p) ∧ ∀ s ≥ T, ‖p-b s‖ ≤ K*(D s-d) := by
  have chord {s t : ℝ} (hs : T ≤ s) (hst : s ≤ t) :
      dist (b t) (b s) ≤ K * dist (D t) (D s) := by
    rw [dist_eq_norm, dist_comm (D t), Real.dist_eq]
    exact (interval_displacement hb hD hspd hs hst).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) hK.le)
  have hc : CauchySeq b := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq (ε/K) (div_pos hε hK)
    refine ⟨max N T, ?_⟩
    intro x hx y hy
    have he : K*dist (D x) (D y) < ε := by
      have hg := (lt_div_iff₀ hK).mp (hN x ((le_max_left ..).trans hx) y ((le_max_left ..).trans hy))
      linarith
    apply lt_of_le_of_lt _ he
    rcases le_total y x with h|h
    · exact chord ((le_max_right ..).trans hy) h
    · simpa only [dist_comm (b y), dist_comm (D y)] using chord ((le_max_right ..).trans hx) h
  obtain ⟨p,hp⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨p,hp,?_⟩
  intro s hs
  apply le_of_tendsto_of_tendsto (hp.sub_const (b s)).norm
    ((hlim.const_sub (D s)).const_mul K)
  filter_upwards [eventually_ge_atTop s] with t hst
  exact interval_displacement hb hD hspd hs hst

end HebbianPhaseLimit
end

section
namespace HebbianEnergyPointLimit

open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem point_of_energy_gap {z v : ℝ → E} {e de : ℝ → ℝ} {T a c : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hz : ∀ t ≥ T, HasDerivAt z (v t) t)
    (he : ∀ t ≥ T, HasDerivAt e (de t) t) (hn : ∀ t ≥ T, 0 ≤ e t)
    (hd : ∀ t ≥ T, c * ‖v t‖ ^ 2 ≤ -de t)
    (hg : ∀ t ≥ T, Real.sqrt (e t) ≤ a * ‖v t‖)
    (hl : Tendsto e atTop (𝓝 0)) : ∃ p : E, Tendsto z atTop (𝓝 p) := by
  by_cases hit : ∃ s ≥ T, e s = 0
  · obtain ⟨s,hs,hs0⟩ := hit
    have hanti : AntitoneOn e (Ici T) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici T)
        (fun t ht => (he t ht).continuousAt.continuousWithinAt)
        (fun t ht => (he t (interior_subset ht)).hasDerivWithinAt)
      intro t ht
      have h := hd t (interior_subset ht)
      linarith [mul_nonneg hc.le (sq_nonneg ‖v t‖)]
    have zero (t : ℝ) (ht : s ≤ t) : e t = 0 := le_antisymm
      ((hanti hs (hs.trans ht) ht).trans_eq hs0) (hn t (hs.trans ht))
    have stop (t : ℝ) (ht : s+1 ≤ t) : ‖v t‖ ≤ -(1 * de t) := by
      have st : s < t := by linarith
      have eq : e =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [Ici_mem_nhds st] with u hu using zero u hu
      have deriv0 := (he t (hs.trans st.le)).unique
        ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq eq)
      have h := hd t (hs.trans st.le)
      rw [deriv0, neg_zero] at h
      have hv : ‖v t‖ = 0 := by
        by_contra nh
        exact (not_lt_of_ge h) (mul_pos hc (sq_pos_of_ne_zero nh))
      simp [deriv0, hv]
    obtain ⟨p,hp,_⟩ := HebbianPhaseLimit.phase_limit (by norm_num : (0:ℝ)<1)
      (fun t ht => hz t (by linarith : T ≤ t))
      (fun t ht => he t (by linarith : T ≤ t)) stop hl
    exact ⟨p,hp⟩
  · have pos (t : ℝ) (ht : T ≤ t) : 0 < e t :=
      lt_of_le_of_ne (hn t ht) (fun eq => hit ⟨t,ht,eq.symm⟩)
    have derivS (t : ℝ) (ht : T ≤ t) := (he t ht).sqrt (pos t ht).ne'
    have control (t : ℝ) (ht : T ≤ t) :
        ‖v t‖ ≤ -((2*a/c) * (de t/(2*Real.sqrt (e t)))) := by
      have hroot := Real.sqrt_pos.2 (pos t ht)
      have h₁ := mul_le_mul_of_nonneg_left (hg t ht) (norm_nonneg (v t))
      have h₂ := mul_le_mul_of_nonneg_left (hd t ht) ha.le
      field_simp [hc.ne', hroot.ne']
      nlinarith [mul_le_mul_of_nonneg_left h₁ hc.le]
    have limS : Tendsto (fun t => Real.sqrt (e t)) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero, Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hl
    obtain ⟨p,hp,_⟩ := HebbianPhaseLimit.phase_limit (K:=2*a/c) (by positivity)
      hz derivS control limS
    exact ⟨p,hp⟩

end HebbianEnergyPointLimit
end

section
namespace HebbianFiniteEnergyLevels

open Filter Set
open scoped Topology

theorem eventual_limit_level {ι : Type*} {l : Filter ι} {V error : ι → ℝ}
    {h : ℝ} (levels : Finset ℝ) (hV : Tendsto V l (𝓝 h))
    (he : Tendsto error l (𝓝 0))
    (hnear : ∀ᶠ t in l, ∃ a ∈ levels, |V t-a| ≤ error t) :
    ∀ᶠ t in l, |V t-h| ≤ error t := by
  have away : ∀ᶠ t in l, ∀ a ∈ levels, a ≠ h → error t < |V t-a| := by
    rw [eventually_all_finset]
    intro a _
    by_cases ha : a = h
    · exact Eventually.of_forall (fun _ hn => (hn ha).elim)
    · have gap : 0 < |h-a| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm ha))
      have hh := (hV.sub_const a).abs
      exact (he.eventually_lt hh gap).mono (fun _ ht _ => ht)
  filter_upwards [away,hnear] with t ht happrox
  obtain ⟨a,ha,hd⟩ := happrox
  by_cases same : a = h
  · simpa only [same] using hd
  · exact ((not_lt_of_ge hd) (ht a ha same)).elim

theorem point_of_quadratic_rounding {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {z v : ℝ → E} {V dV : ℝ → ℝ} {T h a c : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hz : ∀ t ≥ T, HasDerivAt z (v t) t)
    (hdV : ∀ t ≥ T, HasDerivAt V (dV t) t)
    (hd : ∀ t ≥ T, c * ‖v t‖^2 ≤ dV t)
    (hv : Tendsto v atTop (𝓝 0)) (hV : Tendsto V atTop (𝓝 h))
    (hbelow : ∀ᶠ t in atTop, V t ≤ h) (levels : Finset ℝ)
    (hnear : ∀ᶠ t in atTop, ∃ q ∈ levels, |V t-q| ≤ (a*‖v t‖)^2) :
    ∃ p : E, Tendsto z atTop (𝓝 p) := by
  have he : Tendsto (fun t => (a*‖v t‖)^2) atTop (𝓝 0) := by
    simpa only [norm_zero,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] using
      ((hv.norm.const_mul a).pow 2)
  obtain ⟨R,hR⟩ := eventually_atTop.1 ((eventual_limit_level levels hV he hnear).and hbelow)
  let S := max R T
  have hT {s : ℝ} (hs : S ≤ s) := (le_max_right R T).trans hs
  have hbound {s : ℝ} (hs : S ≤ s) := hR s ((le_max_left R T).trans hs)
  apply HebbianEnergyPointLimit.point_of_energy_gap (T:=S) (e:=fun t => h-V t)
    (de:=fun t => -dV t) ha hc (fun t ht => hz t (hT ht))
  · intro t ht
    simpa using (hdV t (hT ht)).const_sub h
  · intro t ht
    exact sub_nonneg.mpr (hbound ht).2
  · intro t ht
    simpa only [neg_neg] using hd t (hT ht)
  · intro t ht
    rw [Real.sqrt_le_iff]
    refine ⟨mul_nonneg ha.le (norm_nonneg _),?_⟩
    have hh := (hbound ht).1
    rwa [abs_of_nonpos (sub_nonpos.mpr (hbound ht).2), neg_sub] at hh
  · simpa only [sub_self] using hV.const_sub h

end HebbianFiniteEnergyLevels
end

section
namespace HebbianCompactPaths

open Set
open scoped NNReal

variable {E : Type*} [MetricSpace E]

def paths (K : Set E) (L : ℝ≥0) : Set C(ℝ, E) :=
  {f | (∀ t, f t ∈ K) ∧ LipschitzWith L f}

theorem compact_paths {K : Set E} (hK : IsCompact K) (L : ℝ≥0) :
    IsCompact (paths K L) := by
  let S := paths K L
  have him : ContinuousMap.toFun '' S =
      (Set.univ.pi (fun _ : ℝ => K)) ∩ {f : ℝ → E | LipschitzWith L f} := by
    ext f
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨fun t _ => hg.1 t, hg.2⟩
    · rintro ⟨hr, hl⟩
      exact ⟨⟨f, hl.continuous⟩, ⟨fun t => hr t (mem_univ _), hl⟩, rfl⟩
  apply ArzelaAscoli.isCompact_of_equicontinuous
  · rw [him]
    exact (isCompact_univ_pi fun _ : ℝ => hK).inter_right
      (isClosed_setOfPred_lipschitzWith L)
  · exact (LipschitzWith.uniformEquicontinuous (fun f : S => (f.val : ℝ → E)) L
      (fun f => f.property.2)).equicontinuous

section Forward

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem forward_lipschitz {K : Set Y} (hK : IsCompact K) {v : Y → Y}
    (hv : ContinuousOn v K) {z : ℝ → Y} {T : ℝ}
    (hz : ∀ t ∈ Ici T, z t ∈ K)
    (hd : ∀ t ∈ Ici T, HasDerivWithinAt z (v (z t)) (Ici T) t) :
    ∃ L : ℝ≥0, LipschitzOnWith L z (Ici T) := by
  obtain ⟨C, hC⟩ := hK.bddAbove_image hv.norm
  refine ⟨C.toNNReal, (convex_Ici T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le hd ?_⟩
  intro t ht
  exact_mod_cast (hC ⟨z t, hz t ht, rfl⟩).trans (Real.le_coe_toNNReal C)

end Forward

end HebbianCompactPaths
end

section
namespace HebbianPhysicalPath

open Matrix Set OMA.S_aist_hebbian_antihebbian_global_stability
open scoped NNReal

abbrev State (k n : ℕ) := (Fin k → Fin n → ℝ) × (Fin k → Fin k → ℝ)

variable {k n : ℕ}

noncomputable def field (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (z : State k n) : State k n :=
  (Matrix.of.symm (rhsW A (Matrix.of z.1) (Matrix.of z.2)),
   Matrix.of.symm (rhsM τ A (Matrix.of z.1) (Matrix.of z.2)))

theorem continuousAt_field (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) {z : State k n}
    (hM : (Matrix.of z.2).PosDef) : ContinuousAt (field τ A) z := by
  let N := Matrix (Fin k) (Fin k) ℝ
  let B := Matrix (Fin k) (Fin n) ℝ
  have hinv : ContinuousAt (Inv.inv : N → N) (Matrix.of z.2) :=
    continuousAt_matrix_inv _ (by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hM.det_pos.ne')
  have hI : ContinuousAt (fun p : State k n => (Matrix.of p.2)⁻¹) z :=
    hinv.comp (f := fun p : State k n => Matrix.of p.2) (show ContinuousAt (fun p : State k n => Matrix.of p.2) z
      from continuous_snd.continuousAt)
  let poly (p : (B × N) × N) : B × N :=
    ((2 : ℝ) • (p.2 * p.1.1 * A - p.1.1),
      τ⁻¹ • (p.2 * p.1.1 * A * p.1.1ᵀ * p.2 - p.1.2))
  have hw : Continuous (fun p : (B × N) × N => p.1.1) := continuous_fst.fst
  have hm : Continuous (fun p : (B × N) × N => p.1.2) := continuous_fst.snd
  have hj : Continuous (fun p : (B × N) × N => p.2) := continuous_snd
  have ha : Continuous (fun _ : (B × N) × N => A) := continuous_const
  have hc : Continuous poly := by
    have hfirst := (((hj.matrix_mul hw).matrix_mul ha).sub hw).const_smul (2 : ℝ)
    have hsecond := (((((hj.matrix_mul hw).matrix_mul ha).matrix_mul
      hw.matrix_transpose).matrix_mul hj).sub hm).const_smul (τ⁻¹)
    exact hfirst.prodMk hsecond
  let paired (p : State k n) : (B × N) × N :=
    ((Matrix.of p.1, Matrix.of p.2), (Matrix.of p.2)⁻¹)
  have hpair : ContinuousAt paired z := continuousAt_id.prodMk hI
  exact hc.continuousAt.comp (f := paired) hpair

theorem derivative_on_tail {τ T : ℝ} (hT : 0 ≤ T) {A : Matrix (Fin n) (Fin n) ℝ}
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ} (h : IsSolution τ A W M)
    {t : ℝ} (ht : t ∈ Ici T) :
    HasDerivWithinAt (fun u => (W u, M u)) (field τ A (W t, M t)) (Ici T) t := by
  exact ((h t (hT.trans ht)).2.1.prodMk (h t (hT.trans ht)).2.2).mono (Ici_subset_Ici.mpr hT)

theorem lipschitz_tail {τ T : ℝ} (hT : 0 ≤ T) {A : Matrix (Fin n) (Fin n) ℝ}
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ} (h : IsSolution τ A W M)
    {K : Set (State k n)} (hc : IsCompact K)
    (hpd : ∀ z ∈ K, (Matrix.of z.2).PosDef)
    (hr : ∀ t ∈ Ici T, (W t, M t) ∈ K) :
    ∃ L : ℝ≥0, LipschitzOnWith L (fun u => (W u, M u)) (Ici T) :=
  HebbianCompactPaths.forward_lipschitz hc
    (fun z hz => (continuousAt_field τ A (hpd z hz)).continuousWithinAt)
    hr (fun _ ht => derivative_on_tail hT h ht)

end HebbianPhysicalPath
end

section
open Set Filter Function
open scoped Topology NNReal

namespace HebbianTranslationFlow

noncomputable def translation (E : Type*) [TopologicalSpace E] : Flow ℝ C(ℝ,E) where
  toFun s f := ⟨fun t => f (t+s), f.continuous.comp (continuous_id.add continuous_const)⟩
  cont' := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_eval.comp (continuous_fst.snd.prodMk
      (continuous_snd.add continuous_fst.fst))
  map_add' s u f := by ext t; exact congrArg f (add_assoc t s u).symm
  map_zero' f := by ext t; exact congrArg f (add_zero t)

@[simp] theorem translation_apply {E : Type*} [TopologicalSpace E]
    (s : ℝ) (f : C(ℝ,E)) (t : ℝ) : translation E s f t = f (t+s) := rfl

noncomputable def extendForward {E : Type*} [TopologicalSpace E] (f : ℝ → E)
    (hf : ContinuousOn f (Ici 0)) : C(ℝ,E) where
  toFun t := f (max t 0)
  continuous_toFun := hf.comp_continuous (continuous_id.max continuous_const)
    fun t => le_max_right t 0

@[simp] theorem extendForward_of_nonneg {E : Type*} [TopologicalSpace E]
    {f : ℝ → E} (hf : ContinuousOn f (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    extendForward f hf t = f t := congrArg f (max_eq_left ht)

@[simp] theorem extendForward_of_nonpos {E : Type*} [TopologicalSpace E]
    {f : ℝ → E} (hf : ContinuousOn f (Ici 0)) {t : ℝ} (ht : t ≤ 0) :
    extendForward f hf t = f 0 := congrArg f (max_eq_right ht)

theorem lipschitz_extendForward {E : Type*} [PseudoMetricSpace E] {f : ℝ → E}
    {K : ℝ≥0} (hf : LipschitzOnWith K f (Ici 0)) :
    LipschitzWith K (extendForward f hf.continuousOn) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  have h := hf.dist_le_mul (max x 0) (le_max_right x 0) (max y 0) (le_max_right y 0)
  refine h.trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
  have hmax := lipschitzWith_max.dist_le_mul (x,(0:ℝ)) (y,(0:ℝ))
  simpa only [NNReal.coe_one, one_mul, dist_prod_same_right] using hmax

theorem lipschitz_translation {E : Type*} [PseudoMetricSpace E]
    (s : ℝ) {f : C(ℝ,E)} {K : ℝ≥0} (hf : LipschitzWith K f) :
    LipschitzWith K (translation E s f) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simpa only [translation_apply, Real.dist_eq, add_sub_add_right_eq_sub] using
    hf.dist_le_mul (x+s) (y+s)

theorem eval_zero_image_omega {E : Type*} [TopologicalSpace E] [T2Space E]
    (f : C(ℝ,E)) {K : Set C(ℝ,E)} (hK : IsCompact K)
    (hmem : ∀ t ≥ 0, translation E t f ∈ K) :
    (fun g : C(ℝ,E) => g 0) '' omegaLimit atTop (translation E) {f} =
      {y | MapClusterPt y atTop (f : ℝ → E)} := by
  ext y
  constructor
  · rintro ⟨g, hg, rfl⟩
    rw [mem_omegaLimit_singleton_iff_mapClusterPt] at hg
    have he : Continuous (fun g : C(ℝ,E) => g 0) := continuous_eval_const _
    simpa [Function.comp_def] using hg.continuousAt_comp he.continuousAt
  · intro hy
    have : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let σ : ℝ → K := fun t => ⟨translation E (max t 0) f, hmem _ (le_max_right _ _)⟩
    let e : K → E := fun p => p.val 0
    have he : Continuous e := (continuous_eval_const _).comp continuous_subtype_val
    have hpath : (f : ℝ → E) =ᶠ[atTop] e ∘ σ := by
      filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
      simp [e, σ, max_eq_left ht]
    have hcluster : MapClusterPt y (map σ atTop) e := by
      rw [MapClusterPt, map_map]
      exact (show MapClusterPt y atTop (f : ℝ → E) from hy).congrFun hpath
    obtain ⟨g, hgy, hg⟩ := he.isProperMap.clusterPt_of_mapClusterPt hcluster
    refine ⟨g.val, ?_, hgy⟩
    rw [mem_omegaLimit_singleton_iff_mapClusterPt]
    have hg' : MapClusterPt g atTop σ := hg
    apply (hg'.continuousAt_comp continuous_subtype_val.continuousAt).congrFun
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    simp [σ, max_eq_left ht]

end HebbianTranslationFlow
end

section
namespace HebbianLimitPathODE

open Set Filter Topology
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {l : Filter ι} {paths : ι → C(ℝ, E)} {g : C(ℝ, E)} {v : E → E}

omit [NormedSpace ℝ E] in

theorem field_tendstoLocallyUniformlyOn {s : Set ℝ} (hs : IsOpen s)
    (hlim : Tendsto paths l (𝓝 g)) (hv : ∀ t ∈ s, ContinuousAt v (g t)) :
    TendstoLocallyUniformlyOn (fun i t => v (paths i t)) (fun t => v (g t)) l s := by
  apply hs.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
  intro t ht
  have hg : Tendsto (fun p : ι × ℝ => g p.2) (l ×ˢ 𝓝 t) (𝓝 (g t)) :=
    (g.continuous.tendsto t).comp tendsto_snd
  have hf : Tendsto (fun p : ι × ℝ => paths p.1 p.2) (l ×ˢ 𝓝 t) (𝓝 (g t)) :=
    (hlim.comp tendsto_fst).eval tendsto_snd
  exact (((hv t ht).tendsto.comp hg).prodMk_nhds
    ((hv t ht).tendsto.comp hf)).mono_right (nhds_le_uniformity _)

theorem limit_hasDerivAt [l.NeBot] {s : Set ℝ} (hs : IsOpen s)
    (hlim : Tendsto paths l (𝓝 g)) (hv : ∀ t ∈ s, ContinuousAt v (g t))
    (hode : ∀ᶠ i in l, ∀ t ∈ s, HasDerivAt (fun z => paths i z) (v (paths i t)) t)
    {t : ℝ} (ht : t ∈ s) : HasDerivAt (fun z => g z) (v (g t)) t :=
  hasDerivAt_of_tendstoLocallyUniformlyOn hs (field_tendstoLocallyUniformlyOn hs hlim hv)
    hode (fun _ _ => hlim.eval tendsto_const_nhds) ht

noncomputable abbrev translate (u : C(ℝ, E)) (a : ℝ) : C(ℝ, E) :=
  HebbianTranslationFlow.translation E a u

theorem late_translate_hasDerivAt [l.NeBot] {u : C(ℝ, E)} {a : ι → ℝ}
    (ha : Tendsto a l atTop) (hlim : Tendsto (fun i => translate u (a i)) l (𝓝 g))
    (hu : ∀ t, 0 < t → HasDerivAt (fun z => u z) (v (u t)) t)
    (hv : ∀ t, ContinuousAt v (g t)) (t : ℝ) :
    HasDerivAt (fun z => g z) (v (g t)) t := by
  apply limit_hasDerivAt (s := Ioi (t-1)) isOpen_Ioi hlim (fun z _ => hv z) _ (by
    change t-1 < t
    linarith)
  filter_upwards [ha.eventually_gt_atTop (1-t)] with i hi
  intro z hz
  change t-1 < z at hz
  exact (hu (z + a i) (by linarith)).comp_add_const z (a i)

noncomputable abbrev freezeBeforeZero (u : ℝ → E) (hu : ContinuousOn u (Ici 0)) : C(ℝ, E) :=
  HebbianTranslationFlow.extendForward u hu

theorem forward_limit_hasDerivAt [l.NeBot] {u : ℝ → E} {a : ι → ℝ}
    (hc : ContinuousOn u (Ici 0)) (ha : Tendsto a l atTop)
    (hlim : Tendsto (fun i => translate (freezeBeforeZero u hc) (a i)) l (𝓝 g))
    (hu : ∀ t ∈ Ici 0, HasDerivWithinAt u (v (u t)) (Ici 0) t)
    (hv : ∀ t, ContinuousAt v (g t)) (t : ℝ) :
    HasDerivAt (fun z => g z) (v (g t)) t := by
  apply late_translate_hasDerivAt ha hlim _ hv t
  intro x hx
  change HasDerivAt (fun z => u (max z 0)) (v (u (max x 0))) x
  rw [max_eq_left hx.le]
  apply ((hu x hx.le).hasDerivAt (Ici_mem_nhds hx)).congr_of_eventuallyEq
  filter_upwards [Ici_mem_nhds hx] with z hz using congrArg u (max_eq_left hz)

theorem omega_path_hasDerivAt {u : ℝ → E} (hc : ContinuousOn u (Ici 0))
    (hg : g ∈ omegaLimit atTop (HebbianTranslationFlow.translation E)
      {HebbianTranslationFlow.extendForward u hc})
    (hu : ∀ t ∈ Ici 0, HasDerivWithinAt u (v (u t)) (Ici 0) t)
    (hv : ∀ t, ContinuousAt v (g t)) (t : ℝ) :
    HasDerivAt (fun z => g z) (v (g t)) t := by
  rw [mem_omegaLimit_singleton_iff_mapClusterPt] at hg
  obtain ⟨U, hU, hconv⟩ := mapClusterPt_iff_ultrafilter.mp hg
  exact forward_limit_hasDerivAt (a := id) (l := (U : Filter ℝ))
    hc (tendsto_id.mono_left hU) hconv hu hv t

end HebbianLimitPathODE
end

section
namespace HebbianPhysicalHull

open Matrix Set Filter OMA.S_aist_hebbian_antihebbian_global_stability
open HebbianPhysicalPath HebbianTranslationFlow HebbianCompactPaths
open scoped Topology NNReal

variable {k n : ℕ} {τ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}

private theorem forward_cont (sol : IsSolution τ A W M) :
    ContinuousOn (fun t => (W t, M t)) (Ici (0:ℝ)) :=
  fun _ ht => (derivative_on_tail le_rfl sol ht).continuousWithinAt

noncomputable def forwardPath (sol : IsSolution τ A W M) : C(ℝ, State k n) :=
  extendForward (fun t => (W t, M t)) (forward_cont sol)

theorem enlarge_tail (sol : IsSolution τ A W M) {K : Set (State k n)} (hc : IsCompact K)
    (hp : ∀ z ∈ K, (Matrix.of z.2).PosDef)
    (hr : ∀ᶠ t in atTop, (W t, M t) ∈ K) :
    ∃ K' : Set (State k n), IsCompact K' ∧ (∀ z ∈ K', (Matrix.of z.2).PosDef) ∧
      ∀ t ≥ 0, (W t, M t) ∈ K' := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 hr
  let q := fun t => (W t, M t)
  let J := Icc (0:ℝ) (max 0 T)
  have co : ContinuousOn q J := (forward_cont sol).mono (fun _ h => h.1)
  refine ⟨K ∪ q '' J, hc.union (isCompact_Icc.image_of_continuousOn co), ?_, ?_⟩
  · intro z hz
    rcases hz with hz | ⟨t,ht,rfl⟩
    · exact hp z hz
    · exact (sol t ht.1).1
  · intro t ht
    by_cases h : t ≤ max 0 T
    · exact Or.inr ⟨t, ⟨ht,h⟩, rfl⟩
    · exact Or.inl (hT t ((le_max_right 0 T).trans (le_of_not_ge h)))

theorem compact_translates (sol : IsSolution τ A W M) {K : Set (State k n)} (hc : IsCompact K)
    (hp : ∀ z ∈ K, (Matrix.of z.2).PosDef) (hr : ∀ t ≥ 0, (W t, M t) ∈ K) :
    ∃ L : ℝ≥0, IsCompact (paths K L) ∧
      ∀ a : ℝ, translation _ a (forwardPath sol) ∈ paths K L := by
  obtain ⟨L,hL⟩ := lipschitz_tail (T:=0) le_rfl sol hc hp hr
  refine ⟨L, compact_paths hc L, fun a => ⟨?_, ?_⟩⟩
  · intro s
    exact hr (max (s+a) 0) (le_max_right _ _)
  · exact lipschitz_translation a (lipschitz_extendForward hL)

theorem solution_of_complete {g : C(ℝ,State k n)}
    (hp : ∀ t, (Matrix.of (g t).2).PosDef)
    (hd : ∀ t, HasDerivAt (fun s => g s) (field τ A (g t)) t) (a : ℝ) :
    IsSolution τ A (fun t => (g (t+a)).1) (fun t => (g (t+a)).2) := by
  intro t _
  have h := (hd (t+a)).comp_add_const t a
  have h₁ := (hasFDerivAt_fst (𝕜 := ℝ) (p := g (t+a))).comp_hasDerivAt t h
  have h₂ := (hasFDerivAt_snd (𝕜 := ℝ) (p := g (t+a))).comp_hasDerivAt t h
  exact ⟨hp _, h₁.hasDerivWithinAt, h₂.hasDerivWithinAt⟩

theorem complete_omega (sol : IsSolution τ A W M) {K : Set (State k n)} (hc : IsCompact K)
    (hp : ∀ z ∈ K, (Matrix.of z.2).PosDef) (hr : ∀ t ≥ 0, (W t, M t) ∈ K)
    {g : C(ℝ,State k n)} (hg : g ∈ omegaLimit atTop (translation _) {forwardPath sol}) :
    (∀ t, g t ∈ K ∧ HasDerivAt (fun s => g s) (field τ A (g t)) t) ∧
      ∀ a : ℝ, IsSolution τ A (fun t => (g (t+a)).1) (fun t => (g (t+a)).2) := by
  have hcluster := (mem_omegaLimit_singleton_iff_mapClusterPt _ _ _ _).mp hg
  obtain ⟨a,ha,_⟩ := hcluster.exists_seq_tendsto
  have hk (t : ℝ) : g t ∈ K := by
    apply hc.isClosed.mem_of_tendsto (ha.eval (tendsto_const_nhds (x:=t)))
    exact Eventually.of_forall fun i => hr (max (t + a i) 0) (le_max_right _ _)
  have hd := HebbianLimitPathODE.omega_path_hasDerivAt (forward_cont sol) hg
    (fun t ht => derivative_on_tail (T:=0) le_rfl sol ht)
    (fun t => continuousAt_field τ A (hp _ (hk t)))
  exact ⟨fun t => ⟨hk t, hd t⟩, solution_of_complete (fun t => hp _ (hk t)) hd⟩

theorem physical_clusters (sol : IsSolution τ A W M) {K : Set (State k n)} (hc : IsCompact K)
    (hp : ∀ z ∈ K, (Matrix.of z.2).PosDef) (hr : ∀ t ≥ 0, (W t, M t) ∈ K) :
    (fun g : C(ℝ,State k n) => g 0) '' omegaLimit atTop (translation _) {forwardPath sol} =
      {z | MapClusterPt z atTop (fun t => (W t, M t))} := by
  obtain ⟨_,hc',htrans⟩ := compact_translates sol hc hp hr
  rw [eval_zero_image_omega (forwardPath sol) hc' (fun a _ => htrans a)]
  have heq : (fun t => forwardPath sol t) =ᶠ[atTop] (fun t => (W t, M t)) := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact extendForward_of_nonneg _ ht
  ext z
  exact ⟨fun h => h.congrFun heq, fun h => h.congrFun heq.symm⟩

end HebbianPhysicalHull
end

section
namespace HebbianCompleteHistory

open Filter Set Matrix
open scoped Topology

theorem entire_relaxation_nonneg {f f' : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hd : ∀ s, HasDerivAt f (f' s) s)
    (hg : ∀ s, 0 ≤ f' s + r * f s)
    (hb : ∃ K : ℝ, ∀ s, K ≤ f s) (t : ℝ) : 0 ≤ f t := by
  obtain ⟨K, hK⟩ := hb
  have he (s : ℝ) : HasDerivAt (fun u : ℝ => Real.exp (r*u))
      (Real.exp (r*s) * r) s := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id s).const_mul r).exp
  have hm : Monotone (fun s => Real.exp (r*s) * f s) := by
    apply monotone_of_hasDerivAt_nonneg (fun s => (he s).mul (hd s))
    intro s
    dsimp
    nlinarith only [mul_nonneg (Real.exp_pos (r*s)).le (hg s)]
  have hlim : Tendsto (fun s : ℝ => Real.exp (r*s) * K) atBot (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_pos hr).mpr
      (tendsto_id : Tendsto (fun s : ℝ => s) atBot atBot))
    simpa only [Function.comp_apply, zero_mul, id_eq] using h.mul_const K
  have hp : 0 ≤ Real.exp (r*t) * f t := by
    apply le_of_tendsto hlim
    filter_upwards [eventually_le_atBot t] with s hs
    exact (mul_le_mul_of_nonneg_left (hK s) (Real.exp_pos _).le).trans (hm hs)
  exact nonneg_of_mul_nonneg_right hp (Real.exp_pos _)

theorem entire_scalar_box {f f' : ℝ → ℝ} {r L U : ℝ} (hr : 0 < r)
    (hd : ∀ s, HasDerivAt f (f' s) s)
    (hl : ∀ s, r*L ≤ f' s + r * f s)
    (hu : ∀ s, f' s + r * f s ≤ r*U)
    (hb : ∃ K : ℝ, ∀ s, |f s| ≤ K) (t : ℝ) : L ≤ f t ∧ f t ≤ U := by
  obtain ⟨K,hK⟩ := hb
  have lo := entire_relaxation_nonneg hr (f := fun s => f s - L)
    (fun s => (hd s).sub_const L)
    (fun s => by linarith [hl s])
    (⟨-K - L,fun s => by linarith [(abs_le.mp (hK s)).1]⟩) t
  have hi := entire_relaxation_nonneg hr (f := fun s => U - f s)
    (fun s => (hd s).const_sub U)
    (fun s => by linarith [hu s])
    (⟨U-K,fun s => by linarith [(abs_le.mp (hK s)).2]⟩) t
  exact ⟨sub_nonneg.mp lo, sub_nonneg.mp hi⟩

variable {k : ℕ}

private def quad (B : Matrix (Fin k) (Fin k) ℝ) (v : Fin k → ℝ) : ℝ :=
  star v ⬝ᵥ (B *ᵥ v)

private theorem quad_deriv {C : ℝ → Matrix (Fin k) (Fin k) ℝ}
    {E : Matrix (Fin k) (Fin k) ℝ} {s : ℝ} (v : Fin k → ℝ)
    (hd : ∀ i j, HasDerivAt (fun u => C u i j) (E i j) s) :
    HasDerivAt (fun u => quad (C u) v) (quad E v) s := by
  unfold quad Matrix.mulVec dotProduct
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_sum
  intro j _
  exact (hd i j).mul_const (v j)

theorem defect_complete_history_box
    (C M : ℝ → Matrix (Fin k) (Fin k) ℝ) {τ L U : ℝ} (hτ : τ ≤ 1/2)
    (hsym : ∀ s, (C s).IsHermitian)
    (hd : ∀ s i j, HasDerivAt (fun u => C u i j)
      (((4*(1-2*τ)) • (M s * M s) - (4:ℝ) • C s) i j) s)
    (hmL : ∀ s, (M s * M s - L • 1).PosSemidef)
    (hmU : ∀ s, (U • 1 - M s * M s).PosSemidef)
    (hbound : ∀ v : Fin k → ℝ, ∃ K : ℝ, ∀ s, |star v ⬝ᵥ (C s *ᵥ v)| ≤ K)
    (t : ℝ) :
    (C t - ((1-2*τ)*L) • 1).PosSemidef ∧
    (((1-2*τ)*U) • 1 - C t).PosSemidef := by
  have hα : 0 ≤ 1-2*τ := by linarith
  have box (v : Fin k → ℝ) :
      (1-2*τ)*L*(star v ⬝ᵥ v) ≤ quad (C t) v ∧
      quad (C t) v ≤ (1-2*τ)*U*(star v ⬝ᵥ v) := by
    apply entire_scalar_box (r := 4) (by norm_num) (fun s => quad_deriv v (hd s)) _ _ (hbound v)
    · intro s
      have hh := (hmL s).dotProduct_mulVec_nonneg v
      simp only [quad, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul] at hh ⊢
      nlinarith only [mul_nonneg hα hh]
    · intro s
      have hh := (hmU s).dotProduct_mulVec_nonneg v
      simp only [quad, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul] at hh ⊢
      nlinarith only [mul_nonneg hα hh]
  constructor
  · apply PosSemidef.of_dotProduct_mulVec_nonneg
    · exact (hsym t).sub (isHermitian_one.smul (by exact star_trivial _))
    · intro v
      simpa only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg, quad] using (box v).1
  · apply PosSemidef.of_dotProduct_mulVec_nonneg
    · exact (isHermitian_one.smul (by exact star_trivial _)).sub (hsym t)
    · intro v
      simpa only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg, quad] using (box v).2

theorem gram_box_of_defect_box {τ L U : ℝ} (hτ : 0 ≤ τ)
    (C M G : Matrix (Fin k) (Fin k) ℝ) (hg : G = C + (2*τ) • (M*M))
    (hcL : (C - ((1-2*τ)*L) • 1).PosSemidef)
    (hcU : (((1-2*τ)*U) • 1 - C).PosSemidef)
    (hmL : (M*M - L • 1).PosSemidef) (hmU : (U • 1 - M*M).PosSemidef) :
    (G - L • 1).PosSemidef ∧ (U • 1 - G).PosSemidef := by
  have ha : 0 ≤ 2*τ := by linarith
  have heqL : G - L • 1 = (C - ((1-2*τ)*L) • 1) + (2*τ) • (M*M - L • 1) := by
    rw [hg]; ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have heqU : U • 1 - G = (((1-2*τ)*U) • 1 - C) + (2*τ) • (U • 1 - M*M) := by
    rw [hg]; ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [heqL, heqU]
  exact ⟨hcL.add (hmL.smul ha), hcU.add (hmU.smul ha)⟩

end HebbianCompleteHistory
end

section
namespace HebbianCompleteHistory

open Filter Set Matrix
open scoped Topology

variable {k : ℕ}

open OMA.S_aist_hebbian_antihebbian_global_stability

theorem defect_deriv_of_translated_solutions {n : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (W : ℝ → Fin k → Fin n → ℝ) (M : ℝ → Fin k → Fin k → ℝ)
    (hsol : ∀ t : ℝ, IsSolution τ A (fun u => W (t+u)) (fun u => M (t+u)))
    (s : ℝ) (i j : Fin k) :
    HasDerivAt (fun u => HebbianCone.defect τ (Matrix.of (W u)) (Matrix.of (M u)) i j)
      (((4*(1-2*τ)) • (Matrix.of (M s) * Matrix.of (M s)) -
        (4:ℝ) • HebbianCone.defect τ (Matrix.of (W s)) (Matrix.of (M s))) i j) s := by
  let D (x : ℝ) := HebbianCone.defect τ (Matrix.of (W x)) (Matrix.of (M x)) i j
  let B := (Matrix.of (M s) * Matrix.of (M s)) i j
  have h := (HebbianCone.weighted_defect_deriv hτ hA (hsol (s-1))
    (t := (1:ℝ)) (by norm_num) i j).hasDerivAt (Ici_mem_nhds (by norm_num))
  have hwd : HasDerivAt (fun u => Real.exp (4*u) * D (s-1+u))
      (4*(1-2*τ)*Real.exp 4 * B) 1 := by
    simpa only [D, B, sub_add_cancel, mul_one] using h
  have he : HasDerivAt (fun u : ℝ => Real.exp (4*u)) (Real.exp 4 * 4) 1 := by
    simpa only [id_eq,mul_one] using ((hasDerivAt_id (1:ℝ)).const_mul (4:ℝ)).exp
  have hq := hwd.div he (Real.exp_ne_zero _)
  have hd : HasDerivAt (fun u => D (s-1+u)) (4*(1-2*τ)*B-4*D s) 1 := by
    have hf : ((fun u => Real.exp (4*u) * D (s-1+u)) / fun u => Real.exp (4*u))
        = fun u => D (s-1+u) := by
      funext u
      exact mul_div_cancel_left₀ _ (Real.exp_ne_zero _)
    rw [hf] at hq
    apply hq.congr_deriv
    simp only [mul_one,sub_add_cancel]
    field_simp
  have hs : HasDerivAt (fun u : ℝ => u-(s-1)) 1 s := (hasDerivAt_id s).sub_const _
  have hd' : HasDerivAt (fun u => D (s-1+u)) (4*(1-2*τ)*B-4*D s) (s-(s-1)) := by
    simpa only [sub_sub_cancel] using hd
  have hcomp := hd'.comp s hs
  simpa only [Function.comp_def, add_sub_cancel, mul_one, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, D, B] using hcomp

theorem gram_box_of_translated_solutions {n : ℕ} {τ L U : ℝ}
    (hτ : 0 < τ) (hhalf : τ ≤ 1/2)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (W : ℝ → Fin k → Fin n → ℝ) (M : ℝ → Fin k → Fin k → ℝ)
    (hsol : ∀ t : ℝ, IsSolution τ A (fun u => W (t+u)) (fun u => M (t+u)))
    (hL : ∀ s, (Matrix.of (M s) * Matrix.of (M s) - L • 1).PosSemidef)
    (hU : ∀ s, (U • 1 - Matrix.of (M s) * Matrix.of (M s)).PosSemidef)
    (hbound : ∀ v : Fin k → ℝ, ∃ K : ℝ, ∀ s,
      |star v ⬝ᵥ (HebbianCone.defect τ (Matrix.of (W s)) (Matrix.of (M s)) *ᵥ v)| ≤ K)
    (t : ℝ) :
    (Matrix.of (W t) * (Matrix.of (W t))ᵀ - L • 1).PosSemidef ∧
    (U • 1 - Matrix.of (W t) * (Matrix.of (W t))ᵀ).PosSemidef := by
  let C (s : ℝ) := HebbianCone.defect τ (Matrix.of (W s)) (Matrix.of (M s))
  have hsym (s : ℝ) : (C s).IsHermitian := by
    have hm : (Matrix.of (M s)).PosDef := by simpa using (hsol s 0 (by norm_num)).1
    apply isHermitian_iff_isSymm.mpr
    change _ᵀ = _
    simp only [C, HebbianCone.defect, transpose_sub, transpose_smul, transpose_mul,
      transpose_transpose, (isHermitian_iff_isSymm.mp hm.isHermitian).eq]
  have hc := defect_complete_history_box C (fun s => Matrix.of (M s)) hhalf hsym
    (defect_deriv_of_translated_solutions hτ hA W M hsol) hL hU hbound t
  apply gram_box_of_defect_box hτ.le (C t) (Matrix.of (M t)) _ _ hc.1 hc.2 (hL t) (hU t)
  dsimp [C, HebbianCone.defect]
  abel

end HebbianCompleteHistory
end

section
namespace HebbianBoxExtrema
open Matrix OMA.S_aist_hebbian_antihebbian_global_stability

variable {n k : ℕ} (W : Matrix (Fin k) (Fin n) ℝ) {M : Matrix (Fin k) (Fin k) ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {v : Fin k → ℝ} {τ m : ℝ}

private theorem gram_test :
    v ⬝ᵥ ((W * Wᵀ) *ᵥ v) = (Wᵀ *ᵥ v) ⬝ᵥ (Wᵀ *ᵥ v) := by
  rw [← Matrix.mulVec_mulVec]
  exact (Matrix.dotProduct_transpose_mulVec W (Wᵀ *ᵥ v) v).symm

theorem stationary_compression_energy (hτ : 0 < τ) (hM : M.PosDef) (hm : 0 < m)
    (he : M *ᵥ v = m • v) (hz : v ⬝ᵥ ((rhsM τ A W M) *ᵥ v) = 0) :
    (Wᵀ *ᵥ v) ⬝ᵥ (A *ᵥ (Wᵀ *ᵥ v)) = m ^ 3 * (v ⬝ᵥ v) := by
  have hd := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hi : M⁻¹ *ᵥ v = m⁻¹ • v := by
    calc M⁻¹ *ᵥ v = m⁻¹ • (M⁻¹ *ᵥ (m • v)) := by
            rw [Matrix.mulVec_smul, inv_smul_smul₀ hm.ne']
         _ = m⁻¹ • v := by rw [← he, Matrix.mulVec_mulVec, M.nonsing_inv_mul hd, Matrix.one_mulVec]
  have hsym : (M⁻¹)ᵀ = M⁻¹ := (Matrix.isHermitian_iff_isSymm.mp hM.inv.isHermitian).eq
  have hmove (z : Fin k → ℝ) : v ⬝ᵥ (M⁻¹ *ᵥ z) = (M⁻¹ *ᵥ v) ⬝ᵥ z := by
    rw [← Matrix.dotProduct_transpose_mulVec M⁻¹ z v, hsym, dotProduct_comm]
  simp only [rhsM, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sub_mulVec,
    dotProduct_sub, ← Matrix.mulVec_mulVec, hi, Matrix.mulVec_smul, he] at hz
  simp only [smul_eq_mul, hmove, hi, smul_dotProduct] at hz
  have hw := Matrix.dotProduct_transpose_mulVec W (A *ᵥ (Wᵀ *ᵥ v)) v
  rw [← hw, dotProduct_comm (A *ᵥ (Wᵀ *ᵥ v))] at hz
  field_simp [hτ.ne', hm.ne'] at hz
  nlinarith

theorem min_at_stationary_compression {ℓ : ℝ} (hτ : 0 < τ) (hM : M.PosDef)
    (he : M *ᵥ v = m • v) (hv : v ≠ 0) (hℓ : 0 ≤ ℓ)
    (hA : (A - ℓ • 1).PosSemidef) (hz : v ⬝ᵥ ((rhsM τ A W M) *ᵥ v) = 0)
    (hG : m ^ 2 * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((W * Wᵀ) *ᵥ v)) : ℓ ≤ m := by
  have hnorm : 0 < v ⬝ᵥ v := by
    simpa only [star_trivial, Matrix.one_mulVec] using
      (Matrix.PosDef.one : (1 : Matrix (Fin k) (Fin k) ℝ).PosDef).dotProduct_mulVec_pos hv
  have hm : 0 < m := by
    have hpos := hM.dotProduct_mulVec_pos hv
    simp only [star_trivial, he, dotProduct_smul, smul_eq_mul] at hpos
    exact pos_of_mul_pos_left hpos hnorm.le
  have hE := stationary_compression_energy W hτ hM hm he hz
  have hp := hA.dotProduct_mulVec_nonneg (Wᵀ *ᵥ v)
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, hE] at hp
  rw [gram_test] at hG
  have hprod := mul_le_mul_of_nonneg_left hG hℓ
  apply le_of_mul_le_mul_right (a := m ^ 2 * (v ⬝ᵥ v)) (by nlinarith) (by positivity)

theorem max_at_stationary_compression {h : ℝ} (hτ : 0 < τ) (hM : M.PosDef)
    (he : M *ᵥ v = m • v) (hv : v ≠ 0) (hh : 0 ≤ h)
    (hA : (h • 1 - A).PosSemidef) (hz : v ⬝ᵥ ((rhsM τ A W M) *ᵥ v) = 0)
    (hG : v ⬝ᵥ ((W * Wᵀ) *ᵥ v) ≤ m ^ 2 * (v ⬝ᵥ v)) : m ≤ h := by
  have hnorm : 0 < v ⬝ᵥ v := by
    simpa only [star_trivial, Matrix.one_mulVec] using
      (Matrix.PosDef.one : (1 : Matrix (Fin k) (Fin k) ℝ).PosDef).dotProduct_mulVec_pos hv
  have hm : 0 < m := by
    have hpos := hM.dotProduct_mulVec_pos hv
    simp only [star_trivial, he, dotProduct_smul, smul_eq_mul] at hpos
    exact pos_of_mul_pos_left hpos hnorm.le
  have hE := stationary_compression_energy W hτ hM hm he hz
  have hp := hA.dotProduct_mulVec_nonneg (Wᵀ *ᵥ v)
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, hE] at hp
  rw [gram_test] at hG
  have hprod := mul_le_mul_of_nonneg_left hG hh
  apply le_of_mul_le_mul_right (a := m ^ 2 * (v ⬝ᵥ v)) (by nlinarith) (by positivity)

end HebbianBoxExtrema
end

section
namespace HebbianCompactRayleigh

open Matrix Set

variable {k : ℕ}

private def unitVectors (k : ℕ) : Set (Fin k → ℝ) := {v | v ⬝ᵥ v = 1}

private theorem compact_unitVectors : IsCompact (unitVectors k) := by
  apply (isCompact_Icc (a := fun _ : Fin k => (-1 : ℝ)) (b := fun _ => (1 : ℝ))).of_isClosed_subset
  · exact isClosed_eq (continuous_id.dotProduct continuous_id) continuous_const
  · intro v hv
    have he : ∑ j, v j * v j = 1 := hv
    have hb (i : Fin k) : v i * v i ≤ 1 := he ▸ Finset.single_le_sum
      (f := fun j : Fin k => v j * v j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
    exact ⟨fun i => by nlinarith [hb i, sq_nonneg (v i + 1)],
      fun i => by nlinarith [hb i, sq_nonneg (v i - 1)]⟩

private theorem nonempty_unitVectors (hk : 0 < k) : (unitVectors k).Nonempty := by
  refine ⟨Pi.single (⟨0,hk⟩ : Fin k) 1, ?_⟩
  change (Pi.single _ (1 : ℝ)) ⬝ᵥ (Pi.single _ 1) = 1
  simp

private theorem extend_unit_bounds (N : Matrix (Fin k) (Fin k) ℝ) (hN : N.PosDef)
    {a b : ℝ} (hh : ∀ v ∈ unitVectors k, a ≤ v ⬝ᵥ (N *ᵥ v) ∧ v ⬝ᵥ (N *ᵥ v) ≤ b) :
    (N - a • 1).PosSemidef ∧ (b • 1 - N).PosSemidef := by
  have bound (v : Fin k → ℝ) :
      a * (v ⬝ᵥ v) ≤ v ⬝ᵥ (N *ᵥ v) ∧ v ⬝ᵥ (N *ᵥ v) ≤ b * (v ⬝ᵥ v) := by
    by_cases hz : v = 0
    · simp [hz]
    have hp : 0 < v ⬝ᵥ v := by
      simpa only [star_trivial, Matrix.one_mulVec] using
        (PosDef.one : (1 : Matrix (Fin k) (Fin k) ℝ).PosDef).dotProduct_mulVec_pos hz
    let s := Real.sqrt (v ⬝ᵥ v)
    have hs : 0 < s := Real.sqrt_pos.mpr hp
    have hsq : s * s = v ⬝ᵥ v := Real.mul_self_sqrt hp.le
    have hu : s⁻¹ • v ∈ unitVectors k := by
      change (s⁻¹ • v) ⬝ᵥ (s⁻¹ • v) = 1
      simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [← hsq]
      field_simp
    have hb := hh _ hu
    simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at hb
    rw [← hsq]
    constructor
    · have h := mul_le_mul_of_nonneg_left hb.1 (mul_pos hs hs).le
      field_simp [hs.ne'] at h
      nlinarith only [h]
    · have h := mul_le_mul_of_nonneg_left hb.2 (mul_pos hs hs).le
      field_simp [hs.ne'] at h
      nlinarith only [h]
  constructor
  · apply PosSemidef.of_dotProduct_mulVec_nonneg (hN.isHermitian.sub (isHermitian_one.smul (by exact star_trivial _)))
    intro v
    simpa only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] using (bound v).1
  · apply PosSemidef.of_dotProduct_mulVec_nonneg ((isHermitian_one.smul (by exact star_trivial _)).sub hN.isHermitian)
    intro v
    simpa only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] using (bound v).2

theorem compact_extrema {X : Type*} [TopologicalSpace X] {K : Set X}
    {M : X → Matrix (Fin k) (Fin k) ℝ} (hk : 0 < k) (hK : IsCompact K)
    (hne : K.Nonempty) (hM : ContinuousOn M K) (hpd : ∀ x ∈ K, (M x).PosDef) :
    ∃ m h : ℝ, 0 < m ∧ (∀ x ∈ K, (M x - m • 1).PosSemidef ∧ (h • 1 - M x).PosSemidef) ∧
      (∃ x ∈ K, ∃ v : Fin k → ℝ, v ⬝ᵥ v = 1 ∧ M x *ᵥ v = m • v) ∧
      (∃ x ∈ K, ∃ v : Fin k → ℝ, v ⬝ᵥ v = 1 ∧ M x *ᵥ v = h • v) := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let M' : K → Matrix (Fin k) (Fin k) ℝ := fun x => M x
  have hM' : Continuous M' := continuousOn_iff_continuous_domRestrict.mp hM
  let T := (univ : Set K) ×ˢ unitVectors k
  let q : K × (Fin k → ℝ) → ℝ := fun p => p.2 ⬝ᵥ (M' p.1 *ᵥ p.2)
  have hT : IsCompact T := isCompact_univ.prod compact_unitVectors
  obtain ⟨x₀,hx₀⟩ := hne
  obtain ⟨u,hu⟩ := nonempty_unitVectors hk
  have hneT : T.Nonempty := ⟨(⟨x₀,hx₀⟩,u), mem_univ _, hu⟩
  have hq : Continuous q := continuous_snd.dotProduct ((hM'.comp continuous_fst).matrix_mulVec continuous_snd)
  obtain ⟨l,hl,hmin⟩ := hT.exists_isMinOn hneT hq.continuousOn
  obtain ⟨r,hr,hmax⟩ := hT.exists_isMaxOn hneT hq.continuousOn
  have hunitl : l.2 ⬝ᵥ l.2 = 1 := hl.2
  have hunitr : r.2 ⬝ᵥ r.2 = 1 := hr.2
  have hl0 : l.2 ≠ 0 := by intro hz; simp [hz] at hunitl
  have hpos : 0 < q l := by
    simpa only [q, M', star_trivial] using (hpd l.1 l.1.property).dotProduct_mulVec_pos hl0
  have hb (x : X) (hx : x ∈ K) :
      (M x - q l • 1).PosSemidef ∧ (q r • 1 - M x).PosSemidef := by
    apply extend_unit_bounds _ (hpd x hx)
    intro v hv
    have ht : ((⟨x,hx⟩ : K),v) ∈ T := ⟨mem_univ _,hv⟩
    exact ⟨isMinOn_iff.mp hmin _ ht, isMaxOn_iff.mp hmax _ ht⟩
  refine ⟨q l,q r,hpos,hb,⟨l.1,l.1.property,l.2,hunitl,?_⟩,⟨r.1,r.1.property,r.2,hunitr,?_⟩⟩
  · have hz : star l.2 ⬝ᵥ ((M l.1 - q l • 1) *ᵥ l.2) = 0 := by
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, hunitl, mul_one, q, M', sub_self]
    simpa only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] using
      (((hb l.1 l.1.property).1.dotProduct_mulVec_zero_iff l.2).mp hz)
  · have hz : star r.2 ⬝ᵥ ((q r • 1 - M r.1) *ᵥ r.2) = 0 := by
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, hunitr, mul_one, q, M', sub_self]
    exact (sub_eq_zero.mp (by simpa only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      using (((hb r.1 r.1.property).2.dotProduct_mulVec_zero_iff r.2).mp hz))).symm

end HebbianCompactRayleigh
end

section
namespace HebbianOrbitFloors

open OMA.S_aist_hebbian_antihebbian_global_stability
open Matrix Set
open scoped MatrixOrder Topology

variable {k n : ℕ}

theorem feedback_square_box {B : Matrix (Fin k) (Fin k) ℝ} {a b : ℝ}
    (hp : B.PosSemidef) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hL : (B - a • 1).PosSemidef) (hU : (b • 1 - B).PosSemidef) :
    (B * B - a^2 • 1).PosSemidef ∧ (b^2 • 1 - B*B).PosSemidef := by
  have idL : (B - a • 1) * (B + a • 1) = B*B - a^2 • 1 := by
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul]
    ext i j; simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]; ring
  have commL : Commute (B-a • 1) (B+a • 1) := by
    show _ * _ = _ * _
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
    ext i j; simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]; ring
  have idU : (b • 1 - B) * (b • 1 + B) = b^2 • 1 - B*B := by
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul]
    ext i j; simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]; ring
  have commU : Commute (b • 1-B) (b • 1+B) := by
    show _ * _ = _ * _
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
    ext i j; simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]; ring
  rw [← idL, ← idU]
  exact ⟨(Commute.mul_nonneg hL.nonneg (hp.add (PosSemidef.one.smul ha)).nonneg commL).posSemidef,
    (Commute.mul_nonneg hU.nonneg ((PosSemidef.one.smul hb).add hp).nonneg commU).posSemidef⟩

private theorem weaken_box (B : Matrix (Fin k) (Fin k) ℝ) {a b l u : ℝ}
    (hl : l ≤ a) (hu : b ≤ u) (hlo : (B - a • 1).PosSemidef) (hhi : (b • 1 - B).PosSemidef) :
    (B - l • 1).PosSemidef ∧ (u • 1 - B).PosSemidef := by
  have el : B - l • 1 = (B - a • 1) + (a-l) • 1 := by
    ext i j; simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]; ring
  have eu : u • 1 - B = (b • 1 - B) + (u-b) • 1 := by
    ext i j; simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]; ring
  rw [el, eu]
  exact ⟨hlo.add (PosSemidef.one.smul (sub_nonneg.mpr hl)), hhi.add (PosSemidef.one.smul (sub_nonneg.mpr hu))⟩

variable {X : Type*} [TopologicalSpace X]

private theorem rayleigh_rhs (φ : Flow ℝ X) (W : X → Matrix (Fin k) (Fin n) ℝ)
    (M : X → Matrix (Fin k) (Fin k) ℝ) {K : Set X} {τ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hsol : ∀ x ∈ K, IsSolution τ A
      (fun s => Matrix.of.symm (W (φ s x))) (fun s => Matrix.of.symm (M (φ s x))))
    (hInv : ∀ x ∈ K, ∀ s : ℝ, φ s x ∈ K)
    {x : X} (hx : x ∈ K) (v : Fin k → ℝ) :
    HasDerivAt (fun s => v ⬝ᵥ (M (φ s (φ (-1) x)) *ᵥ v))
      (v ⬝ᵥ (rhsM τ A (W x) (M x) *ᵥ v)) 1 := by
  have h := (hsol _ (hInv _ hx (-1)) 1 (by norm_num)).2.2
  have he : φ 1 (φ (-1) x) = x := by rw [← φ.map_add]; simp
  beta_reduce at h
  rw [he] at h
  have h' : HasDerivWithinAt (fun s => (M (φ s (φ (-1) x)) : Fin k → Fin k → ℝ))
      (rhsM τ A (W x) (M x) : Fin k → Fin k → ℝ) (Ici 0) 1 := h
  have hentry : ∀ i j, HasDerivWithinAt (fun s => M (φ s (φ (-1) x)) i j)
      (rhsM τ A (W x) (M x) i j) (Ici 0) 1 :=
    fun i j => hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp h' i) j
  have hsum : HasDerivWithinAt (fun s => ∑ i, v i * ∑ j, M (φ s (φ (-1) x)) i j * v j)
      (∑ i, v i * ∑ j, rhsM τ A (W x) (M x) i j * v j) (Ici 0) 1 :=
    HasDerivWithinAt.fun_sum fun i _ =>
      (HasDerivWithinAt.fun_sum fun j _ => (hentry i j).mul_const (v j)).const_mul (v i)
  exact HasDerivWithinAt.hasDerivAt (s := Ici 0) hsum (Ici_mem_nhds (by norm_num))

theorem orbit_boxes_of_attained_extrema (φ : Flow ℝ X) {K : Set X} (hK : IsCompact K)
    (hInv : ∀ x ∈ K, ∀ s : ℝ, φ s x ∈ K)
    (W : X → Matrix (Fin k) (Fin n) ℝ) (M : X → Matrix (Fin k) (Fin k) ℝ)
    (hW : ContinuousOn W K) (hM : ContinuousOn M K)
    {τ μ H a b : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1/2) (hμ : 0 ≤ μ) (hH : 0 ≤ H)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (hAlo : (A - μ • 1).PosSemidef) (hAhi : (H • 1 - A).PosSemidef)
    (hsol : ∀ x ∈ K, IsSolution τ A
      (fun s => Matrix.of.symm (W (φ s x))) (fun s => Matrix.of.symm (M (φ s x))))
    (ha : 0 < a) (hbox : ∀ x ∈ K, (M x - a • 1).PosSemidef ∧ (b • 1 - M x).PosSemidef)
    (hmin : ∃ x ∈ K, ∃ v : Fin k → ℝ, v ⬝ᵥ v = 1 ∧ M x *ᵥ v = a • v)
    (hmax : ∃ x ∈ K, ∃ v : Fin k → ℝ, v ⬝ᵥ v = 1 ∧ M x *ᵥ v = b • v) :
    ∀ x ∈ K, (M x - μ • 1).PosSemidef ∧ (H • 1 - M x).PosSemidef ∧
      (W x * (W x)ᵀ - μ^2 • 1).PosSemidef ∧ (H^2 • 1 - W x * (W x)ᵀ).PosSemidef := by
  obtain ⟨xL,hxL,vL,hnL,heL⟩ := hmin
  obtain ⟨xU,hxU,vU,hnU,heU⟩ := hmax
  have pd (x) (hx : x ∈ K) : (M x).PosDef := by
    simpa only [φ.map_zero_apply, Matrix.of.apply_symm_apply] using (hsol x hx 0 le_rfl).1
  have ab : a ≤ b := by
    have q := (hbox xL hxL).2.dotProduct_mulVec_nonneg vL
    simpa only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, heL, hnL, mul_one, sub_nonneg] using q
  have initG (x) (hx : x ∈ K) :
      (W x * (W x)ᵀ - a^2 • 1).PosSemidef ∧ (b^2 • 1 - W x * (W x)ᵀ).PosSemidef := by
    let V (s : ℝ) := Matrix.of.symm (W (φ s x))
    let N (s : ℝ) := Matrix.of.symm (M (φ s x))
    have rest (s : ℝ) : IsSolution τ A (fun u => V (s+u)) (fun u => N (s+u)) := by
      have eqflow (u : ℝ) : φ (s+u) x = φ u (φ s x) := by rw [add_comm, φ.map_add]
      simpa only [V,N,eqflow] using hsol _ (hInv _ hx s)
    have sqbounds (s : ℝ) := feedback_square_box (pd _ (hInv _ hx s)).posSemidef ha.le
      (ha.le.trans ab) (hbox _ (hInv _ hx s)).1 (hbox _ (hInv _ hx s)).2
    have hb (v : Fin k → ℝ) : ∃ R : ℝ, ∀ s, |star v ⬝ᵥ
        (HebbianCone.defect τ (Matrix.of (V s)) (Matrix.of (N s)) *ᵥ v)| ≤ R := by
      let e (y : X) := |star v ⬝ᵥ (HebbianCone.defect τ (W y) (M y) *ᵥ v)|
      have hc : ContinuousOn e K := by
        unfold e HebbianCone.defect Matrix.mulVec dotProduct
        fun_prop
      obtain ⟨y,_,hy⟩ := hK.exists_isMaxOn ⟨x,hx⟩ hc
      exact ⟨e y, fun s => hy (hInv _ hx s)⟩
    have hg := HebbianCompleteHistory.gram_box_of_translated_solutions hτ hhalf hA V N rest
      (fun s => (sqbounds s).1) (fun s => (sqbounds s).2) hb 0
    simpa only [V,φ.map_zero_apply, Matrix.of.apply_symm_apply] using hg
  have extreme (x) (hx : x ∈ K) (v : Fin k → ℝ) {m : ℝ}
      (he : M x *ᵥ v = m • v)
      (h : (∀ y ∈ K, (M y - m • 1).PosSemidef) ∨ (∀ y ∈ K, (m • 1 - M y).PosSemidef)) :
      v ⬝ᵥ (rhsM τ A (W x) (M x) *ᵥ v) = 0 := by
    let f (s : ℝ) := v ⬝ᵥ (M (φ s (φ (-1) x)) *ᵥ v)
    have h1 : f 1 = m*(v ⬝ᵥ v) := by
      dsimp [f]; rw [← φ.map_add]; simp [he, dotProduct_smul]
    have hy (s : ℝ) : φ s (φ (-1) x) ∈ K := hInv _ (hInv x hx _) _
    obtain hlo|hhi := h
    · have hmin : IsMinOn f univ 1 := by
        intro s _
        change f 1 ≤ f s
        rw [h1]
        have hg := (hlo _ (hy s)).dotProduct_mulVec_nonneg v
        simpa only [f, star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec,
          Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] using hg
      exact hmin.isLocalMin (by simp) |>.hasDerivAt_eq_zero (rayleigh_rhs φ W M hsol hInv hx v)
    · have hmax : IsMaxOn f univ 1 := by
        intro s _
        change f s ≤ f 1
        rw [h1]
        have hg := (hhi _ (hy s)).dotProduct_mulVec_nonneg v
        simpa only [f, star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec,
          Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] using hg
      exact hmax.isLocalMax (by simp) |>.hasDerivAt_eq_zero (rayleigh_rhs φ W M hsol hInv hx v)
  have nz (v : Fin k → ℝ) (hn : v ⬝ᵥ v = 1) : v ≠ 0 := by
    rintro rfl; simp at hn
  have low := HebbianBoxExtrema.min_at_stationary_compression (W xL) hτ (pd xL hxL) heL
    (nz vL hnL) hμ hAlo (extreme xL hxL vL heL (.inl fun y hy => (hbox y hy).1))
    (by simpa only [star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] using
          (initG xL hxL).1.dotProduct_mulVec_nonneg vL)
  have high := HebbianBoxExtrema.max_at_stationary_compression (W xU) hτ (pd xU hxU) heU
    (nz vU hnU) hH hAhi (extreme xU hxU vU heU (.inr fun y hy => (hbox y hy).2))
    (by simpa only [star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] using
          (initG xU hxU).2.dotProduct_mulVec_nonneg vU)
  intro x hx
  have hfb := weaken_box (M x) low high (hbox x hx).1 (hbox x hx).2
  have hg := weaken_box (W x * (W x)ᵀ) (sq_le_sq' (by linarith) low)
    (sq_le_sq' (by linarith) high) (initG x hx).1 (initG x hx).2
  exact ⟨hfb.1,hfb.2,hg⟩

theorem compact_invariant_orbit_boxes (φ : Flow ℝ X) {K : Set X} (hK : IsCompact K)
    (hk : 0 < k) (hne : K.Nonempty) (hInv : ∀ x ∈ K, ∀ s : ℝ, φ s x ∈ K)
    (W : X → Matrix (Fin k) (Fin n) ℝ) (M : X → Matrix (Fin k) (Fin k) ℝ)
    (hW : ContinuousOn W K) (hM : ContinuousOn M K)
    {τ μ H : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1/2) (hμ : 0 ≤ μ) (hH : 0 ≤ H)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (hAlo : (A - μ • 1).PosSemidef) (hAhi : (H • 1 - A).PosSemidef)
    (hsol : ∀ x ∈ K, IsSolution τ A
      (fun s => Matrix.of.symm (W (φ s x))) (fun s => Matrix.of.symm (M (φ s x)))) :
    ∀ x ∈ K, (M x - μ • 1).PosSemidef ∧ (H • 1 - M x).PosSemidef ∧
      (W x * (W x)ᵀ - μ^2 • 1).PosSemidef ∧ (H^2 • 1 - W x * (W x)ᵀ).PosSemidef := by
  have pd (x) (hx : x ∈ K) : (M x).PosDef := by
    simpa only [φ.map_zero_apply, Matrix.of.apply_symm_apply] using (hsol x hx 0 le_rfl).1
  obtain ⟨a,b,ha,hbox,hmin,hmax⟩ := HebbianCompactRayleigh.compact_extrema hk hK hne hM pd
  exact orbit_boxes_of_attained_extrema φ hK hInv W M hW hM hτ hhalf hμ hH hA
    hAlo hAhi hsol ha hbox hmin hmax

end HebbianOrbitFloors
end

section
namespace HebbianCompactInduction

open Matrix Filter Set HebbianIteratedFreezing
open scoped Topology

variable {X : Type*} [MetricSpace X] {k n : ℕ}

private theorem sector_posDef {A : Input n} (S : Sector A) : A.PosDef := by
  have h : (S.μ • (1 : Input n)).PosDef := Matrix.PosDef.one.smul S.positive
  have hh := h.add_posSemidef S.lower
  convert hh using 1
  abel

private theorem scalar_upper {A : Input n} (hn : 0 < n) (hA : A.PosDef) :
    ∃ H : ℝ, 0 ≤ H ∧ (H • 1 - A).PosSemidef := by
  obtain ⟨_,H,_,hb,_,z,_,v,hv,he⟩ :=
    HebbianCompactRayleigh.compact_extrema (X := Unit) (K := univ)
      (M := fun _ => A) hn isCompact_univ univ_nonempty continuousOn_const (fun _ _ => hA)
  have hq := hA.posSemidef.dotProduct_mulVec_nonneg v
  change A *ᵥ v = H • v at he
  refine ⟨H,?_,(hb () (mem_univ ())).2⟩
  simpa only [star_trivial, he, dotProduct_smul,smul_eq_mul,hv,mul_one] using hq

theorem omega_floors (φ : Flow ℝ X) (x₀ : X) {C : Set X} (hc : IsCompact C)
    (htail : ∀ᶠ t in atTop, φ t x₀ ∈ C) (hk : 0 < k) (hn : 0 < n)
    {τ : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1/2) :
    HasFloors φ (omegaLimit atTop φ {x₀}) τ k n := by
  intro A S W M hw hm sol x hx
  have ha := sector_posDef S
  obtain ⟨H,hH,hhi⟩ := scalar_upper hn ha
  have boxes := HebbianOrbitFloors.compact_invariant_orbit_boxes φ
    (HebbianOmegaChains.compact_limit φ x₀ hc htail) hk ⟨x,hx⟩
    (fun y hy s => (HebbianOmegaChains.limitFlow φ x₀ s ⟨y,hy⟩).property)
    W M hw.continuousOn hm.continuousOn hτ hhalf S.positive.le hH ha S.lower hhi sol x hx
  exact ⟨boxes.1, boxes.2.2.1⟩

theorem equilibria_on_omega (φ : Flow ℝ X) (x₀ : X) {C : Set X}
    (hc : IsCompact C) (htail : ∀ᶠ t in atTop, φ t x₀ ∈ C) (hk : 0 < k) (hn : 0 < n)
    {τ : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1/2) {A : Input n} (ladder : Ladder n A)
    (W : X → Feed k n) (M : X → Input k) (hW : Continuous W) (hM : Continuous M)
    (sol : SolOn φ (omegaLimit atTop φ {x₀}) τ A W M) :
    ∀ x ∈ omegaLimit atTop φ {x₀}, (M x).PosDef ∧
      OMA.S_aist_hebbian_antihebbian_global_stability.rhsW A (W x) (M x) = 0 ∧
      OMA.S_aist_hebbian_antihebbian_global_stability.rhsM τ A (W x) (M x) = 0 := by
  have fixed := constant_along_limit φ x₀ hc htail hτ.ne' ladder
    (omega_floors φ x₀ hc htail hk hn hτ hhalf) W M hW hM sol
  exact fun x hx => stationary_of_frozen φ _ A W M sol hx (fixed x hx)

end HebbianCompactInduction
end

section
namespace HebbianInteriorConclusion

open Matrix Set Filter OMA.S_aist_hebbian_antihebbian_global_stability
open HebbianPhysicalPath HebbianPhysicalHull HebbianTranslationFlow
open scoped Topology

theorem cluster_equilibrium {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    {τ : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1/2)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M) {K : Set (State k n)} (hK : IsCompact K)
    (hreg : ∀ z ∈ K, (Matrix.of z.2).PosDef)
    (htail : ∀ᶠ t in atTop, (W t, M t) ∈ K)
    {z : State k n} (hz : MapClusterPt z atTop (fun t => (W t,M t))) :
    (Matrix.of z.2).PosDef ∧ rhsW A (Matrix.of z.1) (Matrix.of z.2) = 0 ∧
      rhsM τ A (Matrix.of z.1) (Matrix.of z.2) = 0 := by
  let Y := State k n
  let X := C(ℝ,Y)
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let φ := translation Y
  let p := forwardPath sol
  let w (g : X) := Matrix.of (g 0).1
  let m (g : X) := Matrix.of (g 0).2
  obtain ⟨K',hc,hp,hr⟩ := enlarge_tail sol hK hreg htail
  obtain ⟨L,hL,htrans⟩ := compact_translates sol hc hp hr
  obtain ⟨ladder⟩ := HebbianSpectralLadder.exists_ladder hn hA
  have hs : HebbianIteratedFreezing.SolOn φ (omegaLimit atTop φ {p}) τ A w m := by
    intro g hg
    have go := (complete_omega sol hc hp hr hg).2 0
    change IsSolution τ A (fun t => (g (0+t)).1) (fun t => (g (0+t)).2)
    simpa only [zero_add,add_zero] using go
  have hw : Continuous w := (continuous_eval_const (0:ℝ)).fst
  have hm : Continuous m := (continuous_eval_const (0:ℝ)).snd
  have h := HebbianCompactInduction.equilibria_on_omega φ p hL
    (Eventually.of_forall htrans) hk hn hτ hhalf ladder w m hw hm hs
  have hmemb : z ∈ (fun g : X => g 0) '' omegaLimit atTop φ {p} := by
    rw [show (fun g : X => g 0) '' omegaLimit atTop φ {p} = _ from
      physical_clusters sol hc hp hr]
    exact hz
  obtain ⟨g,hg,rfl⟩ := hmemb
  exact h g hg

end HebbianInteriorConclusion
end

section
namespace HebbianAsymptoticRest

open Filter Set Matrix OMA.S_aist_hebbian_antihebbian_global_stability
open HebbianPhysicalPath HebbianInteriorConclusion
open scoped Topology

theorem observable_tendsto {X Y I : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {l : Filter I} {f : I → X} {g : X → Y} {K : Set X} {b : Y} (hK : IsCompact K)
    (ht : ∀ᶠ t in l, f t ∈ K)
    (h : ∀ x ∈ K, MapClusterPt x l f → Tendsto g (𝓝 x) (𝓝 b)) :
    Tendsto (fun t => g (f t)) l (𝓝 b) := by
  let C := {x : X | x ∈ K ∧ MapClusterPt x l f}
  have hf : Tendsto f l (𝓝ˢ C) := hK.tendsto_nhdsSet_of_mapClusterPt ht (fun _ hx hz => ⟨hx,hz⟩)
  have hg : Tendsto g (𝓝ˢ C) (𝓝 b) := by
    rw [tendsto_iff_comap, nhdsSet_le]
    exact fun x hx => tendsto_iff_comap.mp (h x hx.1 hx.2)
  exact hg.comp hf

variable {k n : ℕ} {τ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}

theorem field_tendsto_zero (hk : 0 < k) (hn : 0 < n) (hτ : 0 < τ) (hhalf : τ ≤ 1/2)
    (hA : A.PosDef) (sol : IsSolution τ A W M) {K : Set (State k n)} (hK : IsCompact K)
    (hreg : ∀ z ∈ K, (Matrix.of z.2).PosDef) (ht : ∀ᶠ t in atTop, (W t,M t) ∈ K) :
    Tendsto (fun t => field τ A (W t,M t)) atTop (𝓝 0) := by
  apply observable_tendsto hK ht
  intro z _ hz
  obtain ⟨hp,hw,hm⟩ := cluster_equilibrium hk hn hτ hhalf hA sol hK hreg ht hz
  have hz0 : field τ A z = 0 := by
    simp only [field, hw, hm]
    rfl
  exact hz0 ▸ (continuousAt_field τ A hp)

end HebbianAsymptoticRest
end

section
namespace HebbianCompactPointLimit

open Matrix Filter Set OMA.S_aist_hebbian_antihebbian_global_stability
open scoped Matrix.Norms.Frobenius Topology

variable {k n : ℕ}

noncomputable def coordinate : HebbianPhysicalPath.State k n ≃L[ℝ] HebbianEnergyTaylor.State k n :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun x => (Matrix.of x.1,Matrix.of x.2)
    invFun := fun x => (Matrix.of.symm x.1,Matrix.of.symm x.2)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

private theorem box_bound {K : Set (HebbianPhysicalPath.State k n)} (hK : IsCompact K)
    (hpos : ∀ x ∈ K, (Matrix.of x.2).PosDef) :
    ∃ B>0, ∀ x ∈ K, ‖Matrix.of x.2‖ ≤ B ∧ ‖(Matrix.of x.2)⁻¹‖ ≤ B ∧ ‖Matrix.of x.1‖ ≤ B := by
  let f := fun x : HebbianPhysicalPath.State k n =>
    max ‖(coordinate x).2‖ (max ‖(coordinate x).2⁻¹‖ ‖(coordinate x).1‖)
  have hcont : ContinuousOn f K := by
    intro x hx
    have hM := (coordinate (k:=k) (n:=n)).continuous.snd.continuousAt (x:=x)
    have hi : ContinuousAt (fun y : Matrix (Fin k) (Fin k) ℝ => y⁻¹) ((coordinate x).2) :=
      continuousAt_matrix_inv _ (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (hpos x hx).det_pos.ne')
    have hinv : ContinuousAt (fun y : HebbianPhysicalPath.State k n => ((coordinate y).2)⁻¹) x :=
      hi.comp (f:=fun y : HebbianPhysicalPath.State k n => (coordinate y).2) hM
    have hw : ContinuousAt (fun y : HebbianPhysicalPath.State k n => (coordinate y).1) x :=
      coordinate.continuous.fst.continuousAt
    have hF : ContinuousAt f x := hM.norm.sup (hinv.norm.sup hw.norm)
    exact hF.continuousWithinAt
  obtain ⟨B,hB⟩ := hK.bddAbove_image hcont
  refine ⟨max 1 B,lt_of_lt_of_le zero_lt_one (le_max_left ..),?_⟩
  intro x hx
  have h := (hB (Set.mem_image_of_mem f hx)).trans (le_max_right 1 B)
  exact ⟨(le_max_left _ _).trans h,((le_max_left _ _).trans (le_max_right _ _)).trans h,
    ((le_max_right _ _).trans (le_max_right _ _)).trans h⟩

theorem of_strong_dissipation (hk : 0<k) (hn : 0<n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {τ a c : ℝ} (hτ : 0<τ) (hhalf : τ ≤ 1/2) (hc : 0<c)
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ} (sol : IsSolution τ A W M)
    {K : Set (HebbianPhysicalPath.State k n)} (hK : IsCompact K)
    (hpos : ∀ x ∈ K, (Matrix.of x.2).PosDef) (hstay : ∀ᶠ t in atTop,(W t,M t)∈K)
    (hdiss : ∀ᶠ t in atTop, ∃ d, HasDerivAt (fun u => HebbianEnergyTaylor.energy a A (coordinate (W u,M u))) d t ∧
      c*‖coordinate (HebbianPhysicalPath.field τ A (W t,M t))‖^2 ≤ d) :
    ∃ p : HebbianPhysicalPath.State k n, Tendsto (fun t => (W t,M t)) atTop (𝓝 p) ∧
      (Matrix.of p.2).PosDef ∧ rhsW A (Matrix.of p.1) (Matrix.of p.2)=0 ∧
      rhsM τ A (Matrix.of p.1) (Matrix.of p.2)=0 := by
  let z := fun t => coordinate (W t,M t)
  let v := fun t => coordinate (HebbianPhysicalPath.field τ A (W t,M t))
  let V := fun t => HebbianEnergyTaylor.energy a A (z t)
  obtain ⟨B,hB,hbox⟩ := box_bound hK hpos
  obtain ⟨ε,hε,L,hL,happrox⟩ :=
    HebbianPhysicalEnergyGap.approximation_by_levels (k:=k) a A hA τ hτ.ne' B hB
  have hv : Tendsto v atTop (𝓝 0) := by
    have hh := coordinate.continuous.continuousAt.tendsto.comp
      (HebbianAsymptoticRest.field_tendsto_zero hk hn hτ hhalf hA sol hK hpos hstay)
    simpa only [v,Function.comp_def,map_zero] using hh
  have hv0 : ∀ᶠ t in atTop, ‖v t‖<ε := hv.norm.eventually_lt_const (by simpa using hε)
  have hnear : ∀ᶠ t in atTop, ∃ q ∈ HebbianQuarticLevels.levels k hA, |V t-q| ≤ (L*‖v t‖)^2 := by
    filter_upwards [hstay,hv0] with t ht hnorm
    obtain ⟨hm,hi,hw⟩ := hbox (W t,M t) ht
    exact happrox _ _ (hpos _ ht) hm hi hw hnorm
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((hdiss.and hstay).and (eventually_gt_atTop (0:ℝ)))
  have hd (t : ℝ) (ht : T ≤ t) : HasDerivAt V (deriv V t) t ∧ c*‖v t‖^2 ≤ deriv V t := by
    obtain ⟨d,hh,hs⟩ := (hT t ht).1.1
    change HasDerivAt V d t at hh
    rw [hh.deriv]
    exact ⟨hh,hs⟩
  have hz (t : ℝ) (ht : T ≤ t) : HasDerivAt z (v t) t := by
    have hs := sol t (hT t ht).2.le
    exact coordinate.hasFDerivAt.comp_hasDerivAt t
      ((hs.2.1.prodMk hs.2.2).hasDerivAt (Ici_mem_nhds (hT t ht).2))
  have hmono : MonotoneOn V (Ici T) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici T)
      (fun u hu => (hd u hu).1.continuousAt.continuousWithinAt)
      (fun u hu => (hd u (interior_subset hu)).1.hasDerivWithinAt)
    intro u hu
    exact (mul_nonneg hc.le (sq_nonneg _)).trans (hd u (interior_subset hu)).2
  let g := fun t => V (max T t)
  have hmg : Monotone g := by
    intro i j hij
    exact hmono (show max T i ∈ Ici T from le_max_left T i)
      (show max T j ∈ Ici T from le_max_left T j) (max_le_max_left T hij)
  have hbdd : BddAbove (range g) := by
    obtain ⟨D,hD⟩ := hK.bddAbove_image ((HebbianEnergyTaylor.smooth_energy (k:=k) a A).continuous.comp coordinate.continuous).continuousOn
    refine ⟨D,?_⟩
    rintro _ ⟨t,rfl⟩
    exact hD (Set.mem_image_of_mem _ (hT (max T t) (le_max_left ..)).1.2)
  let h := ⨆ t, g t
  have hclamp : g =ᶠ[atTop] V := by
    filter_upwards [eventually_ge_atTop T] with t ht using congrArg V (max_eq_right ht)
  have hlim : Tendsto V atTop (𝓝 h) := (tendsto_atTop_ciSup hmg hbdd).congr' hclamp
  have hle : ∀ᶠ t in atTop,V t ≤ h := by
    filter_upwards [hclamp] with t ht using ht ▸ (le_ciSup hbdd t)
  obtain ⟨p,hp⟩ := HebbianFiniteEnergyLevels.point_of_quadratic_rounding hL hc hz
    (fun t ht => (hd t ht).1) (fun t ht => (hd t ht).2) hv hlim hle
    (HebbianQuarticLevels.levels k hA) hnear
  have hr : Tendsto (fun t => (W t,M t)) atTop (𝓝 (coordinate.symm p)) :=
    coordinate.symm.continuous.continuousAt.tendsto.comp hp
  obtain ⟨hpd,hw,hm⟩ := HebbianInteriorConclusion.cluster_equilibrium hk hn hτ hhalf hA sol hK hpos hstay hr.mapClusterPt
  exact ⟨coordinate.symm p,hr,hpd,hw,hm⟩

theorem compact_interior_point_limit (hk : 0<k) (hn : 0<n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {τ : ℝ} (hτ : 0<τ) (hhalf : τ ≤ 1/2)
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ} (sol : IsSolution τ A W M)
    {K : Set (HebbianPhysicalPath.State k n)} (hK : IsCompact K)
    (hpos : ∀ x ∈ K, (Matrix.of x.2).PosDef) (hstay : ∀ᶠ t in atTop,(W t,M t)∈K) :
    ∃ p : HebbianPhysicalPath.State k n, Tendsto (fun t => (W t,M t)) atTop (𝓝 p) ∧
      (Matrix.of p.2).PosDef ∧ rhsW A (Matrix.of p.1) (Matrix.of p.2)=0 ∧
      rhsM τ A (Matrix.of p.1) (Matrix.of p.2)=0 := by
  let f := fun z : HebbianPhysicalPath.State k n => (coordinate z).2
  have hs : IsCompact (f '' K) := hK.image coordinate.continuous.snd
  have hpd : ∀ M ∈ f '' K, M.PosDef := by rintro _ ⟨x,hx,rfl⟩; exact hpos x hx
  obtain ⟨a,_,c,hc,hd⟩ := HebbianCompactDissipation.strong_dissipation_state hA hτ hhalf hs hpd
  apply of_strong_dissipation (a:=a) hk hn hA hτ hhalf hc sol hK hpos hstay
  filter_upwards [hstay,eventually_gt_atTop (0:ℝ)] with t ht ht'
  exact hd sol ht' (Set.mem_image_of_mem f ht)

end HebbianCompactPointLimit
end

section
namespace HebbianPersistentInterior

open Matrix Set Filter MeasureTheory
open OMA.S_aist_hebbian_antihebbian_global_stability HebbianClosedPersistence

variable {k n : ℕ} {τ μ ℓ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
  {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}

abbrev State (k n : ℕ) := (Fin k → Fin n → ℝ) × (Fin k → Fin k → ℝ)

private theorem entry_box {a b : ℕ} (B : Matrix (Fin a) (Fin b) ℝ) {C : ℝ}
    (h : (B * Bᵀ).trace ≤ C) :
    (Matrix.of.symm B) ∈ Icc (fun _ _ => -(1+C)) (fun _ _ => 1+C) := by
  change (∑ i, ∑ j, B i j * B i j) ≤ C at h
  have hentry (i : Fin a) (j : Fin b) : B i j * B i j ≤ C := by
    have hrow : ∑ j, B i j * B i j ≤ ∑ i, ∑ j, B i j * B i j :=
      Finset.single_le_sum (fun l _ => Finset.sum_nonneg (fun m _ => mul_self_nonneg (B l m))) (Finset.mem_univ i)
    exact (Finset.single_le_sum (fun l _ => mul_self_nonneg (B i l)) (Finset.mem_univ j)).trans (hrow.trans h)
  constructor <;> intro i j
  · change -(1+C) ≤ B i j
    nlinarith [hentry i j, sq_nonneg (B i j + 1)]
  · change B i j ≤ 1+C
    nlinarith [hentry i j, sq_nonneg (B i j - 1)]

theorem compact_tail_of_floor (hτ : 0 < τ) (hhalf : τ ≤ 1/2) (hℓ : 0 < ℓ)
    (hA : A.PosDef) (sol : IsSolution τ A W M) (floor : TailFloor τ ℓ M) :
    ∃ K : Set (State k n), IsCompact K ∧ (∀ z ∈ K, (Matrix.of z.2).PosDef) ∧
      ∀ᶠ t in atTop, (W t, M t) ∈ K := by
  obtain ⟨C,_,hC⟩ := CodexHebbianUniformBounds.uniform_trace_bounds hτ hhalf hA sol
  obtain ⟨T,hT,hle⟩ := floor
  let c := 2*τ*ℓ*(1-Real.exp (-1))
  have hc : 0 < c := mul_pos (by positivity) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))
  let box : Set (State k n) :=
    Icc (fun _ _ => -(1+C)) (fun _ _ => 1+C) ×ˢ Icc (fun _ _ => -(1+C)) (fun _ _ => 1+C)
  let symm : Set (State k n) := {z | (Matrix.of z.2)ᵀ = Matrix.of z.2}
  let reg : Set (State k n) := ⋂ v : Fin k → ℝ, {z | c*(v ⬝ᵥ v) ≤ v ⬝ᵥ ((Matrix.of z.2) *ᵥ v)}
  have bcomp : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have symclosed : IsClosed symm := by
    apply isClosed_eq (f := fun z : State k n => (Matrix.of z.2)ᵀ) (g := fun z => Matrix.of z.2)
    · exact (continuous_snd : Continuous (fun z : State k n => Matrix.of z.2)).matrix_transpose
    · exact continuous_snd
  have regclosed : IsClosed reg := by
    apply isClosed_iInter
    intro v
    apply isClosed_le continuous_const
    exact continuous_const.dotProduct ((continuous_snd : Continuous (fun z : State k n =>
      Matrix.of z.2)).matrix_mulVec continuous_const)
  refine ⟨(box ∩ symm) ∩ reg, (bcomp.inter_right symclosed).inter_right regclosed, ?_, ?_⟩
  · intro z hz
    apply Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr hz.1.2)
    intro v hv
    have hq := (Matrix.PosDef.one : (1 : Matrix (Fin k) (Fin k) ℝ).PosDef).dotProduct_mulVec_pos hv
    simp only [star_trivial, Matrix.one_mulVec] at hq ⊢
    exact (mul_pos hc hq).trans_le (mem_iInter.mp hz.2 v)
  · apply eventually_atTop.2
    refine ⟨T+τ, fun t ht => ?_⟩
    have hTt : T ≤ t := by linarith
    have h0 := hT.trans hTt
    have hM := (sol t h0).1
    have hmT := (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian).eq
    have bounds := hC t h0
    refine ⟨⟨⟨entry_box (Matrix.of (W t)) bounds.1,
      entry_box (Matrix.of (M t)) (by rw [hmT]; exact bounds.2)⟩, hmT⟩, mem_iInter.mpr ?_⟩
    intro v
    have he : Real.exp (-(t-T)/τ) ≤ Real.exp (-1) :=
      Real.exp_le_exp.mpr ((div_le_iff₀ hτ).mpr (by linarith))
    have hn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i))
    have hsmall : c ≤ 2*τ*ℓ*(1-Real.exp (-(t-T)/τ)) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left he 1) (by positivity)
    exact (mul_le_mul_of_nonneg_right hsmall hn).trans (hle t hTt v)

end HebbianPersistentInterior
end

section
namespace HebbianCertifiedInterior

open Matrix OMA.S_aist_hebbian_antihebbian_global_stability

theorem floor_to_compact {k n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {τ : ℝ}
    (hA : A.PosDef) (hτ : 0<τ) (hhalf : τ ≤ 1/2)
    {W : ℝ → Fin k → Fin n → ℝ} {M : ℝ → Fin k → Fin k → ℝ}
    (sol : IsSolution τ A W M) (hf : ClaudeHebbianEndgame.HasFloor M) :
    ∃ K : Set (HebbianPhysicalPath.State k n), IsCompact K ∧
      (∀ x ∈ K, (Matrix.of x.2).PosDef) ∧ ∀ᶠ t in Filter.atTop,(W t,M t)∈K := by
  obtain ⟨ε,hε,T,hT,hf⟩ := hf
  apply HebbianPersistentInterior.compact_tail_of_floor hτ hhalf hε hA sol
  refine ⟨T,hT,?_⟩
  intro t ht v
  have h := (hf t ht).dotProduct_mulVec_nonneg v
  simp only [star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    dotProduct_sub,dotProduct_smul,smul_eq_mul] at h
  have hsmall : 2*τ*ε*(1-Real.exp (-(t-T)/τ)) ≤ ε := by
    have hτ' : 2*τ ≤ 1 := by linarith
    have h₂ := mul_le_mul_of_nonneg_right hτ' hε.le
    nlinarith only [h₂,mul_nonneg (show 0 ≤ 2*τ*ε by positivity) (Real.exp_pos (-(t-T)/τ)).le]
  have hnorm : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  exact (mul_le_mul_of_nonneg_right hsmall hnorm).trans (sub_nonneg.mp h)

theorem interior_convergence : ClaudeHebbianEndgame.InteriorConvergence := by
  intro n k hk hkn A hA _c _hgap τ hτ hhalf W M sol hf
  obtain ⟨K,hK,hp,hs⟩ := floor_to_compact hA hτ hhalf sol hf
  obtain ⟨z,hz,hpd,_,_⟩ := HebbianCompactPointLimit.compact_interior_point_limit
    (by omega : 0<k) (by omega : 0<n) hA hτ hhalf sol hK hp hs
  exact ⟨z.1,z.2,hz,hpd⟩

end HebbianCertifiedInterior
end

section
namespace ClaudeHebbianBridges

open Matrix Set Filter Topology MeasureTheory
open OMA.S_aist_hebbian_antihebbian_global_stability ClaudeHebbianEndgame

variable {k n : ℕ}

theorem eigenvalue_gt_of_mem_topSpace {A : Matrix (Fin n) (Fin n) ℝ} {c μ : ℝ}
    {x : Fin n → ℝ} (hx : x ≠ 0) (hmem : x ∈ topSpace A c) (heig : A *ᵥ x = μ • x) :
    c < μ := by
  by_contra hlt
  have hdisj := (iSupIndep_def.mp (Module.End.eigenspaces_iSupIndep (Matrix.toLin' A))) μ
  have hxe : x ∈ Module.End.eigenspace (Matrix.toLin' A) μ := by
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    exact heig
  have hsub : topSpace A c ≤
      ⨆ (ν : ℝ) (_ : ν ≠ μ), Module.End.eigenspace (Matrix.toLin' A) ν := by
    unfold topSpace
    refine iSup_le fun ν => iSup_le fun hν => ?_
    exact le_iSup_of_le ν (le_iSup_of_le (fun h => hlt (h ▸ hν)) le_rfl)
  exact hx (Submodule.disjoint_def.mp hdisj x hxe (hsub hmem))

theorem gap_of_span_eq_topSpace {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.IsHermitian) {F : Matrix (Fin k) (Fin n) ℝ}
    (hFA : F * A = M * F) (hFF : F * Fᵀ = 1) {c : ℝ}
    (hspan : Submodule.span ℝ (Set.range fun i => F i) = topSpace A c) :
    (M - c • (1 : Matrix (Fin k) (Fin k) ℝ)).PosDef := by
  classical
  have hAT : Aᵀ = A := (Matrix.isHermitian_iff_isSymm.mp hA).eq
  have hMT : Mᵀ = M := (Matrix.isHermitian_iff_isSymm.mp hM).eq
  have hN : (M - c • (1 : Matrix (Fin k) (Fin k) ℝ)).IsHermitian :=
    hM.sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all c))
  rw [hN.posDef_iff_eigenvalues_pos]
  intro i
  set w : Fin k → ℝ := ⇑(hN.eigenvectorBasis i) with hw
  have hw₀ : w ≠ 0 := by
    intro hz
    apply hN.eigenvectorBasis.toBasis.ne_zero i
    ext j
    exact congrFun hz j
  have hNw : (M - c • (1 : Matrix (Fin k) (Fin k) ℝ)) *ᵥ w = hN.eigenvalues i • w :=
    hN.mulVec_eigenvectorBasis i
  have hMw : M *ᵥ w = (hN.eigenvalues i + c) • w := by
    have h : M *ᵥ w - c • w = hN.eigenvalues i • w := by
      rw [← hNw, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [add_smul, ← h]
    abel
  have hx₀ : w ᵥ* F ≠ 0 := by
    intro hz
    apply hw₀
    calc w = w ᵥ* (1 : Matrix (Fin k) (Fin k) ℝ) := (Matrix.vecMul_one w).symm
      _ = (w ᵥ* F) ᵥ* Fᵀ := by rw [Matrix.vecMul_vecMul, hFF]
      _ = 0 := by rw [hz, Matrix.zero_vecMul]
  have hxmem : w ᵥ* F ∈ topSpace A c := by
    rw [← hspan]
    have hsum : w ᵥ* F = ∑ j, w j • F j := by
      funext l
      simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
    rw [hsum]
    exact Submodule.sum_mem _
      (fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  have hxeig : A *ᵥ (w ᵥ* F) = (hN.eigenvalues i + c) • (w ᵥ* F) := by
    calc A *ᵥ (w ᵥ* F) = Aᵀ *ᵥ (w ᵥ* F) := by rw [hAT]
      _ = (w ᵥ* F) ᵥ* A := Matrix.mulVec_transpose A _
      _ = w ᵥ* (F * A) := Matrix.vecMul_vecMul _ _ _
      _ = w ᵥ* (M * F) := by rw [hFA]
      _ = (w ᵥ* M) ᵥ* F := (Matrix.vecMul_vecMul _ _ _).symm
      _ = (w ᵥ* Mᵀ) ᵥ* F := by rw [hMT]
      _ = (M *ᵥ w) ᵥ* F := by rw [Matrix.vecMul_transpose]
      _ = (hN.eigenvalues i + c) • (w ᵥ* F) := by rw [hMw, Matrix.smul_vecMul]
  have h := eigenvalue_gt_of_mem_topSpace hx₀ hxmem hxeig
  linarith

def SaddleAvoidanceSpan : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k < n →
  ∀ A : Matrix (Fin n) (Fin n) ℝ, A.PosDef →
  ∀ c : ℝ, Module.finrank ℝ (topSpace A c) = k →
  ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 →
  ∃ Z : Set (Init k n), volume Z = 0 ∧
    ∀ W₀ : Fin k → Fin n → ℝ, ∀ u : UT k → ℝ, (W₀, u) ∉ Z → (symOf u).PosDef →
    ∀ W : ℝ → Fin k → Fin n → ℝ, ∀ M : ℝ → Fin k → Fin k → ℝ,
      IsSolution τ A W M → W 0 = W₀ → Matrix.of (M 0) = symOf u →
      ∀ Wst : Fin k → Fin n → ℝ, ∀ Mst : Fin k → Fin k → ℝ,
        Tendsto (fun t => (W t, M t)) atTop (𝓝 (Wst, Mst)) → (Matrix.of Mst).PosDef →
        Submodule.span ℝ (Set.range fun i => ((Matrix.of Mst)⁻¹ * Matrix.of Wst) i) =
          topSpace A c

theorem saddleAvoidance_of_span (h : SaddleAvoidanceSpan) : SaddleAvoidance := by
  intro n k hk hkn A hA c hc τ hτ hτ2
  obtain ⟨Z, hZ, s⟩ := h n k hk hkn A hA c hc τ hτ hτ2
  refine ⟨Z, hZ, ?_⟩
  intro W₀ u hu hpd W M sol hW hM Wst Mst hlim hMst
  obtain ⟨e1, e2⟩ := limit_is_equilibrium sol hlim hMst
  obtain ⟨hFA, hFF⟩ := equilibrium_filter hτ.ne' hMst e1 e2
  exact gap_of_span_eq_topSpace hA.isHermitian hMst.isHermitian hFA hFF
    (s W₀ u hu hpd W M sol hW hM Wst Mst hlim hMst)

end ClaudeHebbianBridges
end

section
namespace HebbianQuadraticTrapping

open Set Filter
open scoped Topology NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def trapped (F : E → E) (S : Set E) : Set E :=
  {x | ∃ f : ℝ → E, f 0=x ∧ ∀ t ≥ 0, f t ∈ S ∧ HasDerivWithinAt f (F (f t)) (Ici 0) t}

theorem pair_nonpos_of_secants (B : E →L[ℝ] E →L[ℝ] ℝ) {F : E → E} {S : Set E}
    {r C : ℝ} (hr : 0 < r)
    (hb : ∀ x ∈ S, ∀ y ∈ S, B (x-y) (x-y) ≤ C)
    (hsec : ∀ x ∈ S, ∀ y ∈ S, r*B (x-y) (x-y) ≤ B (F x-F y) (x-y)+B (x-y) (F x-F y))
    {x y : E} (hx : x ∈ trapped F S) (hy : y ∈ trapped F S) :
    B (x-y) (x-y) ≤ 0 := by
  obtain ⟨f,rfl,hf⟩ := hx
  obtain ⟨g,rfl,hg⟩ := hy
  let z t := f t-g t
  let w t := F (f t)-F (g t)
  let H t := Real.exp (-r*t)*B (z t) (z t)
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt H
      (Real.exp (-r*t)*(B (w t) (z t)+B (z t) (w t)-r*B (z t) (z t))) (Ici 0) t := by
    have hz : HasDerivWithinAt z (w t) (Ici 0) t := (hf t ht).2.sub (hg t ht).2
    have hq := (B.hasFDerivAt.comp_hasDerivWithinAt t hz).clm_apply hz
    have he := ((hasDerivWithinAt_id t (Ici 0)).const_mul (-r)).exp
    apply (he.mul hq).congr_deriv
    change Real.exp (-r*t)*(-r*1)*B (z t) (z t) +
      Real.exp (-r*t)*(B (w t) (z t)+B (z t) (w t)) = _
    ring
  have hmon : MonotoneOn H (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t ht => (hd t ht).continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).mono interior_subset)
    intro t ht
    have ht' := interior_subset ht
    exact mul_nonneg (Real.exp_pos _).le
      (sub_nonneg.mpr (hsec _ (hf t ht').1 _ (hg t ht').1))
  have hup (t : ℝ) (ht : 0 ≤ t) : B (z 0) (z 0) ≤ Real.exp (-r*t)*C := by
    have h := hmon (a:=0) (b:=t) (by simp) ht ht
    simp only [H,mul_zero,Real.exp_zero,one_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hb _ (hf t ht).1 _ (hg t ht).1) (Real.exp_pos _).le)
  have hlim : Tendsto (fun t : ℝ => Real.exp (-r*t)*C) atTop (𝓝 0) := by
    have hh := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hr)
    simpa [Function.comp_def,neg_mul] using hh.mul_const C
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim (eventually_atTop.2 ⟨0,hup⟩)

theorem local_pair_nonpos (B : E →L[ℝ] E →L[ℝ] ℝ) {F : E → E} {L : E →L[ℝ] E}
    {p : E} (hd : HasStrictFDerivAt F L p) {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hL : ∀ z, r*B z z+c*‖z‖^2 ≤ B (L z) z+B z (L z)) :
    ∃ R > 0, ∀ x ∈ trapped F (Metric.ball p R), ∀ y ∈ trapped F (Metric.ball p R),
      B (x-y) (x-y) ≤ 0 := by
  let K := 1+2*‖B‖
  have hK : 0 < K := by dsimp [K]; positivity
  let ε : ℝ≥0 := ⟨c/K,(div_pos hc hK).le⟩
  have hε : 0 < ε := show 0 < c/K from div_pos hc hK
  obtain ⟨s,hs,ha⟩ := hd.approximates_deriv_on_nhds (Or.inr hε)
  obtain ⟨R,hR,hsub⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨R,hR,?_⟩
  intro x hx y hy
  apply pair_nonpos_of_secants B hr (C:=‖B‖*(R+R)^2) ?_ ?_ hx hy
  · intro a ha b hb
    have hdist : ‖a-b‖ ≤ R+R := by
      rw [← dist_eq_norm]
      exact (dist_triangle a p b).trans (add_le_add (Metric.mem_ball.mp ha).le
        (dist_comm b p ▸ (Metric.mem_ball.mp hb).le))
    have hv := (le_abs_self (B (a-b) (a-b))).trans (B.le_opNorm₂ (a-b) (a-b))
    have hq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdist 2) (norm_nonneg B)
    nlinarith only [hv,hq]
  · intro a ha' b hb'
    let z := a-b
    let w := F a-F b
    let e := w-L z
    have he : ‖e‖ ≤ ε*‖z‖ := ha a (hsub ha') b (hsub hb')
    have hwe : w = L z+e := by dsimp only [e]; abel
    have hb1 := (neg_le_of_abs_le (B.le_opNorm₂ e z))
    have hb2 := (neg_le_of_abs_le (B.le_opNorm₂ z e))
    have hco : 2*‖B‖*‖z‖*‖e‖ ≤ c*‖z‖^2 := by
      have h₁ := mul_le_mul_of_nonneg_left he (show 0 ≤ 2*‖B‖*‖z‖ by positivity)
      have h₂ : 2*‖B‖*(ε:ℝ) ≤ c := by
        change 2*‖B‖*(c/K) ≤ c
        calc 2*‖B‖*(c/K) ≤ K*(c/K) := mul_le_mul_of_nonneg_right
              (by dsimp [K]; linarith) (div_pos hc hK).le
             _ = c := by field_simp
      nlinarith only [h₁,mul_le_mul_of_nonneg_right h₂ (sq_nonneg ‖z‖)]
    change r*B z z ≤ B w z+B z w
    rw [hwe,map_add,map_add]
    change r*B z z ≤ (B (L z) z+B e z)+(B z (L z)+B z e)
    have hh := hL z
    change -(‖B‖*‖e‖*‖z‖) ≤ B e z at hb1
    change -(‖B‖*‖z‖*‖e‖) ≤ B z e at hb2
    linarith only [hh,hb1,hb2,hco]

end HebbianQuadraticTrapping
end

section
namespace HebbianTranslateNull

open Set MeasureTheory Function
open scoped Function

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]

theorem null_of_disjoint_translates (μ : Measure E) [SFinite μ] [μ.IsAddLeftInvariant]
    {S : Set E} (hs : MeasurableSet S) (v : E)
    (hline : ∀ (t u : ℝ) (x : E), t • v+x ∈ S → u • v+x ∈ S → t = u) : μ S = 0 := by
  let P (t : ℝ) : Set E := (fun x => t • v + x) ⁻¹' S
  have hm (t : ℝ) : MeasurableSet (P t) := hs.preimage (continuous_const.add continuous_id).measurable
  have hd : Pairwise (Disjoint on P) := by
    intro t u htu
    apply Set.disjoint_left.mpr
    exact fun x ht hu => htu (hline t u x ht hu)
  have hh := Measure.countable_meas_pos_of_disjoint_iUnion (μ:=μ) hm hd
  by_contra h
  apply Set.not_countable_univ (α:=ℝ)
  apply hh.mono
  intro t _
  change 0 < μ ((fun x => t • v + x) ⁻¹' S)
  rw [measure_preimage_add]
  exact pos_iff_ne_zero.mpr h

theorem null_of_pairwise_nonpos (μ : Measure E) [SFinite μ] [μ.IsAddLeftInvariant]
    {S : Set E} (q : E → ℝ) (hq : Continuous q) (v : E)
    (hpos : ∀ t : ℝ, t ≠ 0 → 0 < q (t • v))
    (hdiff : ∀ x ∈ S, ∀ y ∈ S, q (x-y) ≤ 0) : μ S = 0 := by
  let D : Set (E × E) := {p | q (p.1-p.2) ≤ 0}
  have hD : IsClosed D := isClosed_le (hq.comp (continuous_fst.sub continuous_snd)) continuous_const
  have hs : S ×ˢ S ⊆ D := fun p hp => hdiff p.1 hp.1 p.2 hp.2
  have hh := closure_minimal hs hD
  rw [closure_prod_eq] at hh
  apply measure_mono_null subset_closure
  apply null_of_disjoint_translates μ isClosed_closure.measurableSet v
  intro t u x ht hu
  by_contra h
  have hn : q ((t • v+x)-(u • v+x)) ≤ 0 := hh (Set.mk_mem_prod ht hu)
  rw [add_sub_add_right_eq_sub,← sub_smul] at hn
  exact (not_lt_of_ge hn) (hpos _ (sub_ne_zero.mpr h))

end HebbianTranslateNull
end

section
namespace HebbianUnstableMode

open Matrix OMA.S_aist_hebbian_antihebbian_global_stability HebbianPhysicalPath

variable {k n : ℕ} {τ μ γ : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    {W : Matrix (Fin k) (Fin n) ℝ} {M : Matrix (Fin k) (Fin k) ℝ}
    {u : Fin n → ℝ} {v : Fin k → ℝ}

private theorem inverse_mode (hp : M.PosDef) (hμ : μ ≠ 0) (hv : M *ᵥ v = μ • v) :
    M⁻¹ *ᵥ v = μ⁻¹ • v := by
  calc M⁻¹ *ᵥ v = μ⁻¹ • (M⁻¹ *ᵥ (μ • v)) := by rw [Matrix.mulVec_smul, inv_smul_smul₀ hμ]
       _ = μ⁻¹ • v := by rw [← hv, Matrix.mulVec_mulVec,
         Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hp.isUnit), Matrix.one_mulVec]

theorem transverse_line (hp : M.PosDef) (hμ : μ ≠ 0) (hA : Aᵀ = A)
    (hu : A *ᵥ u = γ • u) (hv : M *ᵥ v = μ • v) (hw : W *ᵥ u = 0)
    (eW : rhsW A W M = 0) (eM : rhsM τ A W M = 0) (s : ℝ) :
    let V := vecMulVec v u
    rhsW A (W + s • V) M = (2 * (γ/μ-1) * s) • V ∧
    rhsM τ A (W + s • V) M = s^2 • (τ⁻¹ • (M⁻¹ * (V * A * Vᵀ) * M⁻¹)) := by
  let V := vecMulVec v u
  have hA' : u ᵥ* A = γ • u := by rw [← Matrix.mulVec_transpose, hA, hu]
  have hV : M⁻¹ * V * A = (γ/μ) • V := by
    dsimp only [V]
    rw [Matrix.mul_vecMulVec, inverse_mode hp hμ hv, Matrix.vecMulVec_mul, hA',
      Matrix.smul_vecMulVec, Matrix.vecMulVec_smul, smul_smul, div_eq_mul_inv, mul_comm μ⁻¹]
  have hbase : M⁻¹ * W * A = W := sub_eq_zero.mp <|
    (smul_eq_zero.mp eW).resolve_left (by norm_num)
  have hl : W * A * Vᵀ = 0 := by
    dsimp only [V]
    rw [Matrix.transpose_vecMulVec, Matrix.mul_vecMulVec, ← Matrix.mulVec_mulVec,
      hu, Matrix.mulVec_smul, hw, smul_zero, Matrix.zero_vecMulVec]
  have hr : V * A * Wᵀ = 0 := by
    have h := congrArg Matrix.transpose hl
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, hA, Matrix.transpose_zero,
      Matrix.mul_assoc] using h
  have hcov : (W + s • V) * A * (W + s • V)ᵀ =
      W * A * Wᵀ + s^2 • (V * A * Vᵀ) := by
    simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, hl, hr, smul_zero, zero_add, add_zero, smul_smul, pow_two]
  constructor
  · change rhsW A (W+s • V) M = _
    rw [rhsW, Matrix.mul_add, Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul, hbase, hV,
      add_sub_add_left_eq_sub, smul_smul, ← sub_smul, smul_smul]
    congr 1
    ring
  · change rhsM τ A (W+s • V) M = _
    have normalize_rhs (U : Matrix (Fin k) (Fin n) ℝ) :
        rhsM τ A U M = τ⁻¹ • (M⁻¹ * (U * A * Uᵀ) * M⁻¹ - M) := by
      simp only [rhsM, Matrix.mul_assoc]
    rw [normalize_rhs, hcov, Matrix.mul_add, Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul,
      add_sub_right_comm, smul_add, ← normalize_rhs W, eM, zero_add, smul_comm]

theorem mode_ne_zero (hu : u ≠ 0) (hv : v ≠ 0) :
    ((Matrix.of.symm (vecMulVec v u), 0) : State k n) ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hu
  intro hz
  exact mul_ne_zero hi hj (congrArg (fun z : State k n => z.1 i j) hz)

theorem positive_mode (hp : M.PosDef) (hμ : 0 < μ) (hgap : μ < γ) (hA : Aᵀ = A)
    (hu : A *ᵥ u = γ • u) (hv : M *ᵥ v = μ • v) (hw : W *ᵥ u = 0)
    (hu₀ : u ≠ 0) (hv₀ : v ≠ 0) (eW : rhsW A W M = 0) (eM : rhsM τ A W M = 0) :
    let X : State k n := (Matrix.of.symm W, Matrix.of.symm M)
    let d : State k n := (Matrix.of.symm (vecMulVec v u), 0)
    let r := 2 * (γ/μ-1)
    d ≠ 0 ∧ 0 < r ∧ HasDerivAt (fun s : ℝ => field τ A (X+s • d)) (r • d) 0 := by
  let V := vecMulVec v u
  let R := 2 * (γ/μ-1)
  let C := τ⁻¹ • (M⁻¹ * (V * A * Vᵀ) * M⁻¹)
  refine ⟨mode_ne_zero hu₀ hv₀, mul_pos (by norm_num) (sub_pos.mpr ((one_lt_div hμ).mpr hgap)), ?_⟩
  have eq (s : ℝ) : field τ A ((Matrix.of.symm W, Matrix.of.symm M) +
      s • ((Matrix.of.symm V,0) : State k n)) =
      ((R*s) • Matrix.of.symm V, s^2 • Matrix.of.symm C) := by
    have hs := transverse_line hp hμ.ne' hA hu hv hw eW eM s
    change (Matrix.of.symm (rhsW A (W + s • V) (M + s • 0)),
      Matrix.of.symm (rhsM τ A (W + s • V) (M + s • 0))) = _
    simpa only [smul_zero, add_zero] using
      (show (Matrix.of.symm (rhsW A (W+s • V) M), Matrix.of.symm (rhsM τ A (W+s • V) M)) = _
        from Prod.ext (congrArg Matrix.of.symm hs.1) (congrArg Matrix.of.symm hs.2))
  have h1 : HasDerivAt (fun s : ℝ => (R*s) • Matrix.of.symm V) (R • Matrix.of.symm V) 0 := by
    simpa only [id_eq, mul_one] using (((hasDerivAt_id (0:ℝ)).const_mul R).smul_const (Matrix.of.symm V))
  have h2 : HasDerivAt (fun s : ℝ => s^2 • Matrix.of.symm C) 0 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).pow 2).smul_const (Matrix.of.symm C))
  change HasDerivAt (fun s : ℝ => field τ A ((Matrix.of.symm W, Matrix.of.symm M) +
    s • ((Matrix.of.symm V,0) : State k n))) (R • ((Matrix.of.symm V,0) : State k n)) 0
  rw [funext eq]
  simpa only [Prod.smul_mk, smul_zero] using h1.prodMk h2

private theorem det_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Matrix (Fin k) (Fin k) ℝ} {x : E} (m : ℕ)
    (h : ∀ i j, ContDiffAt ℝ m (fun y => F y i j) x) :
    ContDiffAt ℝ m (fun y => (F y).det) x := by
  simp only [Matrix.det_apply']
  fun_prop

private theorem product_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c : ℕ} {F : E → Matrix (Fin a) (Fin b) ℝ} {G : E → Matrix (Fin b) (Fin c) ℝ}
    {x : E} {m : ℕ} (hf : ∀ i j, ContDiffAt ℝ m (fun y => F y i j) x)
    (hg : ∀ i j, ContDiffAt ℝ m (fun y => G y i j) x) (i : Fin a) (j : Fin c) :
    ContDiffAt ℝ m (fun y => (F y * G y) i j) x := by
  simp only [Matrix.mul_apply]
  fun_prop

theorem field_contDiffAt (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) {z : State k n}
    (hp : (Matrix.of z.2).PosDef) : ContDiffAt ℝ m (field τ A) z := by
  have hget (i j : Fin k) : ContDiffAt ℝ m (fun x : State k n => Matrix.of x.2 i j) z := by
    change ContDiffAt ℝ m (fun x : State k n => x.2 i j) z
    fun_prop
  have hd : ContDiffAt ℝ m (fun x : State k n => (Matrix.of x.2).det) z :=
    det_contDiffAt m hget
  have hi (i j : Fin k) : ContDiffAt ℝ m (fun x : State k n => (Matrix.of x.2)⁻¹ i j) z := by
    simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
      Matrix.adjugate_apply]
    apply (hd.inv hp.det_pos.ne').mul
    apply det_contDiffAt
    intro a b
    simp only [Matrix.updateRow_apply]
    split <;> first | exact contDiffAt_const | exact hget _ _
  have hw (i : Fin k) (j : Fin n) :
      ContDiffAt ℝ m (fun y : State k n => Matrix.of y.1 i j) z := by
    change ContDiffAt ℝ m (fun y : State k n => y.1 i j) z
    fun_prop
  have ha (i j : Fin n) : ContDiffAt ℝ m (fun _ : State k n => A i j) z := contDiffAt_const
  have ht (i : Fin n) (j : Fin k) :
      ContDiffAt ℝ m (fun y : State k n => (Matrix.of y.1)ᵀ i j) z := hw j i
  have hwa := product_contDiffAt (product_contDiffAt hi hw) ha
  have hma := product_contDiffAt (product_contDiffAt hwa ht) hi
  apply ContDiffAt.prodMk
  · exact contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
      (contDiffAt_const (c:=(2:ℝ))).mul ((hwa i j).sub (hw i j))
  · exact contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
      (contDiffAt_const (c:=τ⁻¹)).mul ((hma i j).sub (hget i j))

theorem jacobian_positive_mode (hp : M.PosDef) (hμ : 0 < μ) (hgap : μ < γ) (hA : Aᵀ = A)
    (hu : A *ᵥ u = γ • u) (hv : M *ᵥ v = μ • v) (hw : W *ᵥ u = 0)
    (hu₀ : u ≠ 0) (hv₀ : v ≠ 0) (eW : rhsW A W M = 0) (eM : rhsM τ A W M = 0) :
    let X : State k n := (Matrix.of.symm W, Matrix.of.symm M)
    let d : State k n := (Matrix.of.symm (vecMulVec v u), 0)
    let r := 2 * (γ/μ-1)
    d ≠ 0 ∧ 0 < r ∧ fderiv ℝ (field τ A) X d = r • d := by
  obtain ⟨hd,hr,he⟩ := positive_mode hp hμ hgap hA hu hv hw hu₀ hv₀ eW eM
  refine ⟨hd,hr,?_⟩
  let X : State k n := (Matrix.of.symm W, Matrix.of.symm M)
  let d : State k n := (Matrix.of.symm (vecMulVec v u), 0)
  have diff : DifferentiableAt ℝ (field τ A) X :=
    (field_contDiffAt τ A 1 (z:=X) hp).differentiableAt (by norm_num)
  exact (diff.lineDeriv_eq_fderiv (v:=d)).symm.trans he.deriv

end HebbianUnstableMode
end

section
namespace HebbianNonprincipalSaddle

open Matrix OMA.S_aist_hebbian_antihebbian_global_stability HebbianPhysicalPath

variable {k n : ℕ} {τ c : ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    {W : Matrix (Fin k) (Fin n) ℝ} {M : Matrix (Fin k) (Fin k) ℝ}

theorem nonprincipal_positive_jacobian (hτ : τ ≠ 0) (hA : A.PosDef) (hp : M.PosDef)
    (eW : rhsW A W M = 0) (eM : rhsM τ A W M = 0)
    (hk : Module.finrank ℝ (topSpace A c) = k)
    (hwrong : Submodule.span ℝ (Set.range fun i => (M⁻¹ * W) i) ≠ topSpace A c) :
    let X : State k n := (Matrix.of.symm W, Matrix.of.symm M)
    ∃ (d : State k n) (r : ℝ), d ≠ 0 ∧ d.2 = 0 ∧ 0 < r ∧
      fderiv ℝ (field τ A) X d = r • d := by
  have ha := (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian).eq
  have hm := (Matrix.isHermitian_iff_isSymm.mp hp.isHermitian).eq
  have hF := OMA.HebbianLemmas.eq_filter_orthonormal τ hτ A W M hp eW eM
  have hFA := HebbianEquilibriumCluster.equilibrium_intertwines hp eW
  obtain ⟨γ,hγ,u,hu₀,hu,hFu⟩ :=
    HebbianEquilibriumCluster.missing_high_eigenvector ha hm hF hFA hk hwrong
  obtain ⟨i,hi⟩ := HebbianEquilibriumCluster.selected_low_eigenvalue ha hp hF hFA hk hwrong
  let μ := hp.isHermitian.eigenvalues i
  let v : Fin k → ℝ := hp.isHermitian.eigenvectorBasis i
  have hv₀ : v ≠ 0 := by
    intro hz
    apply hp.isHermitian.eigenvectorBasis.toBasis.ne_zero i
    ext j
    exact congrFun hz j
  have hv : M *ᵥ v = μ • v := hp.isHermitian.mulVec_eigenvectorBasis i
  have hWu : W *ᵥ u = 0 := by
    have h := congrArg (fun a => M *ᵥ a) hFu
    simpa only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det M).mp hp.isUnit),
      Matrix.one_mul, Matrix.mulVec_zero] using h
  let d : State k n := (Matrix.of.symm (vecMulVec v u), 0)
  let r := 2 * (γ/μ-1)
  obtain ⟨hd,hr,hder⟩ := HebbianUnstableMode.jacobian_positive_mode
    hp (hp.eigenvalues_pos i) (lt_of_le_of_lt hi hγ) ha hu hv hWu hu₀ hv₀ eW eM
  exact ⟨d,r,hd,rfl,hr,hder⟩

noncomputable def pack : State k n →L[ℝ] HebbianPhysicalPullback.State k n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => (x.1, HebbianPhysicalPullback.upper (Matrix.of x.2))
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

noncomputable def unpack : HebbianPhysicalPullback.State k n →L[ℝ] State k n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => (x.1, Matrix.of.symm (symOf x.2))
    map_add' := by
      intro x y
      apply Prod.ext
      · rfl
      funext i j
      by_cases hij : i ≤ j <;> simp [symOf, hij]
    map_smul' := by
      intro a x
      apply Prod.ext
      · rfl
      funext i j
      by_cases hij : i ≤ j <;> simp [symOf, hij] }

private theorem unpack_pack {x : State k n} (h : (Matrix.of x.2).IsHermitian) :
    unpack (pack x) = x := by
  apply Prod.ext
  · rfl
  funext i j
  change symOf (HebbianPhysicalPullback.upper (Matrix.of x.2)) i j = x.2 i j
  by_cases hij : i ≤ j
  · simp [symOf, HebbianPhysicalPullback.upper, hij]
  · simpa [symOf, HebbianPhysicalPullback.upper, hij] using
      congrFun (congrFun (Matrix.isHermitian_iff_isSymm.mp h).eq i) j

theorem nonprincipal_packed_jacobian (hτ : τ ≠ 0) (hA : A.PosDef) (hp : M.PosDef)
    (eW : rhsW A W M = 0) (eM : rhsM τ A W M = 0)
    (hk : Module.finrank ℝ (topSpace A c) = k)
    (hwrong : Submodule.span ℝ (Set.range fun i => (M⁻¹ * W) i) ≠ topSpace A c) :
    let P : HebbianPhysicalPullback.State k n := (Matrix.of.symm W, HebbianPhysicalPullback.upper M)
    ∃ (d : HebbianPhysicalPullback.State k n) (r : ℝ), d ≠ 0 ∧ d.2 = 0 ∧ 0 < r ∧
      fderiv ℝ (HebbianPhysicalPullback.field τ A) P d = r • d := by
  let X : State k n := (Matrix.of.symm W, Matrix.of.symm M)
  let P := pack X
  have hPX : unpack P = X := unpack_pack hp.isHermitian
  obtain ⟨d,r,hd,hd₂,hr,he⟩ := nonprincipal_positive_jacobian hτ hA hp eW eM hk hwrong
  have hdu : unpack (pack d) = d := unpack_pack (by
    rw [hd₂]
    exact Matrix.isHermitian_zero)
  refine ⟨pack d,r,?_,?_,hr,?_⟩
  · intro h
    exact hd (by rw [← hdu,h,map_zero])
  · change HebbianPhysicalPullback.upper (Matrix.of d.2) = 0
    rw [hd₂]
    rfl
  · have hreg : DifferentiableAt ℝ (field τ A) (unpack P) := by
      rw [hPX]
      exact (HebbianUnstableMode.field_contDiffAt τ A 1 (z:=X) hp).differentiableAt (by norm_num)
    have hcomp := pack.hasFDerivAt.comp P (hreg.hasFDerivAt.comp P unpack.hasFDerivAt)
    change fderiv ℝ (pack ∘ (field τ A) ∘ unpack) P (pack d) = r • pack d
    rw [hcomp.fderiv]
    change fderiv ℝ (field τ A) X d = r • d at he
    simp only [ContinuousLinearMap.comp_apply,hdu,hPX,he,map_smul]

end HebbianNonprincipalSaddle
end

section
namespace HebbianSaddleAvoidance

open Matrix Set Filter MeasureTheory
open OMA.S_aist_hebbian_antihebbian_global_stability
open scoped Topology RealInnerProductSpace

section LyapunovCertificate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private abbrev BilinForm (E : Type*) [AddCommGroup E] [Module ℝ E] :=
  E →ₗ[ℝ] E →ₗ[ℝ] ℝ

private def driftOp (L : E →L[ℝ] E) : Module.End ℝ (BilinForm E) where
  toFun B := B.comp L.toLinearMap + (B.flip.comp L.toLinearMap).flip
  map_add' B C := by
    ext x y
    change (B (L x) y + C (L x) y) + (B x (L y) + C x (L y)) =
      (B (L x) y + B x (L y)) + (C (L x) y + C x (L y))
    ring
  map_smul' a B := by
    ext x y
    change a * B (L x) y + a * B x (L y) = a * (B (L x) y + B x (L y))
    ring

private noncomputable def toContinuousBilin (B : BilinForm E) : E →L[ℝ] E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (B x).toContinuousLinearMap
      map_add' := fun x y => by ext z; simp
      map_smul' := fun a x => by ext z; simp }

private noncomputable def euclideanBilin : BilinForm E :=
  LinearMap.mk₂ ℝ (fun x y : E => ⟪toEuclidean x, toEuclidean y⟫)
    (by intros; simp [inner_add_left])
    (by intros; simp [real_inner_smul_left])
    (by intros; simp [inner_add_right])
    (by intros; simp [real_inner_smul_right])

private theorem euclideanBilin_coercive :
    ∃ c : ℝ, 0 < c ∧ ∀ x : E, c * ‖x‖ ^ 2 ≤ euclideanBilin x x := by
  let K := ‖(toEuclidean (E := E)).symm.toContinuousLinearMap‖ + 1
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨1 / K ^ 2, by positivity, fun x => ?_⟩
  change 1 / K ^ 2 * ‖x‖ ^ 2 ≤ ⟪toEuclidean x, toEuclidean x⟫
  rw [real_inner_self_eq_norm_sq, one_div, ← div_eq_inv_mul, div_le_iff₀ (sq_pos_of_pos hK)]
  have hb := (toEuclidean (E := E)).symm.toContinuousLinearMap.le_opNorm (toEuclidean x)
  change ‖(toEuclidean (E := E)).symm (toEuclidean x)‖ ≤ _ at hb
  rw [ContinuousLinearEquiv.symm_apply_apply] at hb
  have h : ‖x‖ ≤ ‖toEuclidean x‖ * K := by
    dsimp [K]
    nlinarith [norm_nonneg (toEuclidean x)]
  simpa only [mul_pow] using (sq_le_sq₀ (norm_nonneg x) (by positivity)).2 h

private theorem solve_shift {Q : Type*} [AddCommGroup Q] [Module ℝ Q] [FiniteDimensional ℝ Q]
    (G : Module.End ℝ Q) (P : Q) {upper : ℝ} (hupper : 0 < upper) :
    ∃ r ∈ Set.Ioo 0 upper, ∃ D, r • D - G D = -P := by
  obtain ⟨r, hr, hres⟩ := (Set.Ioo_infinite hupper).exists_notMem_finite
    (Module.End.finite_spectrum G)
  obtain ⟨u, hu⟩ := spectrum.notMem_iff.mp hres
  let D : Q := (↑u⁻¹ : Module.End ℝ Q) (-P)
  refine ⟨r, hr, D, ?_⟩
  change (algebraMap ℝ (Module.End ℝ Q) r - G) D = -P
  rw [← hu]
  change ((↑u : Module.End ℝ Q) * ↑u⁻¹) (-P) = -P
  rw [Units.mul_inv]
  rfl

private theorem exists_lyapunov_certificate (L : E →L[ℝ] E) (e : E) {γ : ℝ}
    (hγ : 0 < γ) (he : e ≠ 0) (hLe : L e = γ • e) :
    ∃ (r c : ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ), 0 < r ∧ 0 < c ∧ 0 < B e e ∧
      ∀ x, r * B x x + c * ‖x‖ ^ 2 ≤ B (L x) x + B x (L x) := by
  classical
  let P : BilinForm E := euclideanBilin
  obtain ⟨r, ⟨hr, hrγ⟩, D, sol⟩ := solve_shift (Q := BilinForm E) (driftOp L) P
    (show 0 < 2 * γ by positivity)
  have eqn (x y : E) : D (L x) y + D x (L y) = r * D x y + P x y := by
    have h := congrArg (fun C : BilinForm E => C x y) sol
    change r * D x y - (D (L x) y + D x (L y)) = -(P x y) at h
    linarith
  obtain ⟨c, hc, hP⟩ := euclideanBilin_coercive (E := E)
  have hPe : 0 < P e e := (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr he))).trans_le (hP e)
  have heq := eqn e e
  rw [hLe] at heq
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at heq
  refine ⟨r, c, toContinuousBilin D, hr, hc, ?_, fun x => ?_⟩
  · change 0 < D e e
    by_contra! hneg
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hrγ.le) hneg]
  · change r * D x x + c * ‖x‖ ^ 2 ≤ D (L x) x + D x (L x)
    rw [eqn]
    exact add_le_add_right (hP x) _

end LyapunovCertificate

private theorem symOf_upper {k : ℕ} {Y : Matrix (Fin k) (Fin k) ℝ} (hY : Y.IsHermitian) :
    symOf (HebbianPhysicalPullback.upper Y) = Y := by
  ext i j
  by_cases hij : i ≤ j
  · simp [symOf, HebbianPhysicalPullback.upper, hij]
  · simpa [symOf, HebbianPhysicalPullback.upper, hij] using
      congrFun (congrFun (Matrix.isHermitian_iff_isSymm.mp hY).eq i) j

private theorem upper_symOf {k : ℕ} (y : UT k → ℝ) :
    HebbianPhysicalPullback.upper (symOf y) = y := by
  funext e
  simp [HebbianPhysicalPullback.upper, symOf, e.2]

private theorem hasStrictFDerivAt_packed_field {k n : ℕ} (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    {p : HebbianPhysicalPullback.State k n} (hM : (symOf p.2).PosDef) :
    HasStrictFDerivAt (HebbianPhysicalPullback.field τ A)
      (fderiv ℝ (HebbianPhysicalPullback.field τ A) p) p := by
  have hcomp : HebbianPhysicalPullback.field (k := k) τ A =
      HebbianNonprincipalSaddle.pack (k := k) ∘
        (HebbianPhysicalPath.field (k := k) τ A ∘ HebbianNonprincipalSaddle.unpack (k := k)) := rfl
  have hcd : ContDiffAt ℝ 1 (HebbianPhysicalPullback.field τ A) p := by
    rw [hcomp]
    have h1 : ContDiffAt ℝ 1 (HebbianPhysicalPath.field (k := k) τ A)
        (HebbianNonprincipalSaddle.unpack p) :=
      HebbianUnstableMode.field_contDiffAt τ A 1 (z := HebbianNonprincipalSaddle.unpack p) hM
    exact (HebbianNonprincipalSaddle.pack (k := k)).contDiff.contDiffAt.comp p
      (h1.comp p (HebbianNonprincipalSaddle.unpack (k := k)).contDiff.contDiffAt)
  exact hcd.hasStrictFDerivAt (by norm_num)

private theorem local_trap_of_nonprincipal {k n : ℕ} {τ c : ℝ} (hτ : τ ≠ 0)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (hk : Module.finrank ℝ (topSpace A c) = k)
    {p : HebbianPhysicalPullback.State k n}
    (hM : (symOf p.2).PosDef)
    (eW : rhsW A (Matrix.of p.1) (symOf p.2) = 0)
    (eM : rhsM τ A (Matrix.of p.1) (symOf p.2) = 0)
    (hwrong : Submodule.span ℝ (Set.range fun i => ((symOf p.2)⁻¹ * Matrix.of p.1) i) ≠
      topSpace A c) :
    ∃ S : Set (HebbianPhysicalPullback.State k n),
      IsOpen S ∧ p ∈ S ∧ volume (HebbianPhysicalPullback.trappedStates τ A S) = 0 := by
  have hp_eq : (Matrix.of.symm (Matrix.of p.1), HebbianPhysicalPullback.upper (symOf p.2)) = p :=
    Prod.ext rfl (upper_symOf p.2)
  obtain ⟨d, γ, hd0, _, hγ, heig⟩ :=
    HebbianNonprincipalSaddle.nonprincipal_packed_jacobian hτ hA hM eW eM hk hwrong
  rw [hp_eq] at heig
  let L := fderiv ℝ (HebbianPhysicalPullback.field τ A) p
  have hd : HasStrictFDerivAt (HebbianPhysicalPullback.field τ A) L p :=
    hasStrictFDerivAt_packed_field τ A hM
  obtain ⟨r, c₀, B, hr, hc₀, hBdd, hL⟩ := exists_lyapunov_certificate L d hγ hd0 heig
  obtain ⟨R, hR, hpair⟩ := HebbianQuadraticTrapping.local_pair_nonpos B hd hr hc₀ hL
  have hV : Measure.IsAddHaarMeasure (volume : Measure (HebbianPhysicalPullback.State k n)) :=
    HebbianPhysicalPullback.official_volume_haar
  refine ⟨Metric.ball p R, Metric.isOpen_ball, Metric.mem_ball_self hR, ?_⟩
  have hq : Continuous (fun z : HebbianPhysicalPullback.State k n => B z z) :=
    (B.continuous.clm_apply continuous_id)
  have hpos : ∀ t : ℝ, t ≠ 0 → 0 < B (t • d) (t • d) := by
    intro t ht
    rw [map_smul, map_smul, _root_.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    exact mul_pos (mul_self_pos.mpr ht) hBdd
  exact HebbianTranslateNull.null_of_pairwise_nonpos
    (volume : Measure (HebbianPhysicalPullback.State k n))
    (fun z => B z z) hq d hpos hpair

theorem saddle_avoidance_span : ClaudeHebbianBridges.SaddleAvoidanceSpan := by
  intro n k _hk1 _hkn A hA c hc τ hτ _hhalf
  let P : Set (HebbianPhysicalPullback.State k n) :=
    {p | (symOf p.2).PosDef ∧
      rhsW A (Matrix.of p.1) (symOf p.2) = 0 ∧
      rhsM τ A (Matrix.of p.1) (symOf p.2) = 0 ∧
      Submodule.span ℝ (Set.range fun i => ((symOf p.2)⁻¹ * Matrix.of p.1) i) ≠ topSpace A c}
  have hP : ∀ p ∈ P, ∃ S : Set (HebbianPhysicalPullback.State k n),
      IsOpen S ∧ p ∈ S ∧ volume (HebbianPhysicalPullback.trappedStates τ A S) = 0 := by
    intro p ⟨hM, eW, eM, hwrong⟩
    exact local_trap_of_nonprincipal hτ.ne' hA hc hM eW eM hwrong
  obtain ⟨Z, hZ, havoid⟩ := HebbianPhysicalPullback.null_local_traps_exclude_limits τ A P hP
  refine ⟨Z, hZ, ?_⟩
  intro W₀ u hu _hpd0 W M sol hW0 hM0 Wst Mst hlim hMst
  by_contra hwrong
  obtain ⟨eW, eM⟩ := ClaudeHebbianEndgame.limit_is_equilibrium sol hlim hMst
  let p : HebbianPhysicalPullback.State k n :=
    (Wst, HebbianPhysicalPullback.upper (Matrix.of Mst))
  have hpM : symOf p.2 = Matrix.of Mst := symOf_upper hMst.isHermitian
  have hp_mem : p ∈ P := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simpa only [p, hpM] using ‹_›
  have hlim_p : Tendsto (HebbianPhysicalPullback.state W M) atTop (𝓝 p) := by
    have heq : HebbianPhysicalPullback.state W M =
        fun t => HebbianNonprincipalSaddle.pack (W t, M t) := rfl
    rw [heq]
    exact (HebbianNonprincipalSaddle.pack.continuous.tendsto (Wst, Mst)).comp hlim
  exact havoid (W₀, u) hu W M sol hW0 hM0 p hp_mem hlim_p

theorem saddle_avoidance : ClaudeHebbianEndgame.SaddleAvoidance :=
  ClaudeHebbianBridges.saddleAvoidance_of_span saddle_avoidance_span

end HebbianSaddleAvoidance
end

section
namespace HebbianFullSolution

theorem persistence : ClaudeHebbianEndgame.Persistence :=
  HebbianConditionalPersistence.persistence fun _ _ hk hkn _ hA _ hτ hhalf =>
    HebbianConditionalPhysicalGain.gain hk hkn hτ hhalf hA

theorem solution : type_of% @OMA.S_aist_hebbian_antihebbian_global_stability.main :=
  ClaudeHebbianEndgame.main_of_parts persistence HebbianCertifiedInterior.interior_convergence
    HebbianSaddleAvoidance.saddle_avoidance

end HebbianFullSolution
end

theorem OMA.solution : type_of% @OMA.S_aist_hebbian_antihebbian_global_stability.main :=
  HebbianFullSolution.solution
