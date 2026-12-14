import OMAStatements.S_arxiv_2304_01306


open Matrix
open scoped BigOperators

namespace RigidityCounterexample

theorem eigenvalue_gt_of_rank_update {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (B : Matrix ι (Fin 6) ℝ)
    (k : ℕ) (hk : k + 7 = Fintype.card ι) (t : ℝ)
    (hpos : (A + B * Bᵀ - t • 1).PosDef) :
    t < hA.eigenvalues₀ ⟨k, by omega⟩ := by
  classical
  by_contra! hle
  let e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _)
  let last : Fin 7 → Fin (Fintype.card ι) := fun i => ⟨k + i.val, by omega⟩
  let f : Fin 7 → ι := e ∘ last
  have hf : Function.Injective f := by
    intro i j hij
    have he := congrArg Fin.val (e.injective hij)
    apply Fin.ext
    change k + i.val = k + j.val at he
    omega
  let U : Matrix ι ι ℝ := hA.eigenvectorUnitary
  let W : Matrix ι (Fin 7) ℝ := U.submatrix id f
  have hU : Uᵀ * U = 1 := by
    change (star U) * U = 1
    have hu : U ∈ unitary (Matrix ι ι ℝ) := hA.eigenvectorUnitary.property
    exact Unitary.star_mul_self_of_mem hu
  have hdiag : Uᵀ * A * U = diagonal hA.eigenvalues := by
    change star U * A * U = _
    simpa [U, Unitary.conjStarAlgAut_apply] using hA.conjStarAlgAut_star_eigenvectorUnitary
  have hW : Wᵀ * W = 1 := by
    have h := congrArg (fun M : Matrix ι ι ℝ => M.submatrix f f) hU
    rw [Matrix.submatrix_mul _ _ f id f Function.bijective_id] at h
    change Wᵀ * W = (1 : Matrix ι ι ℝ).submatrix f f at h
    rw [h]
    ext i j
    simp [Matrix.submatrix_apply, Matrix.one_apply, hf.eq_iff]
  have hWA : Wᵀ * A * W = diagonal (hA.eigenvalues ∘ f) := by
    have h := congrArg (fun M : Matrix ι ι ℝ => M.submatrix f f) hdiag
    rw [Matrix.submatrix_mul _ _ f id f Function.bijective_id,
        Matrix.submatrix_mul _ _ f id id Function.bijective_id,
        Matrix.submatrix_diagonal _ _ hf] at h
    exact h
  have hWinj : Function.Injective W.mulVec := by
    intro x y h
    simpa only [Matrix.mulVec_mulVec, hW, Matrix.one_mulVec] using congrArg Wᵀ.mulVec h
  let C : Matrix (Fin 6) (Fin 7) ℝ := Bᵀ * W
  have hker : (C.mulVecLin).ker ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp
  obtain ⟨x, hxker, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hCx : C *ᵥ x = 0 := hxker
  have hC : Wᵀ * (B * Bᵀ) * W = Cᵀ * C := by
    simp [C, Matrix.transpose_mul, Matrix.mul_assoc]
  have hS : Wᵀ * (A + B * Bᵀ - t • 1) * W =
      diagonal (hA.eigenvalues ∘ f) + Cᵀ * C - t • 1 := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
      hWA, hC, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hW]
  have hP := hpos.conjTranspose_mul_mul_same hWinj
  change (Wᵀ * (A + B * Bᵀ - t • 1) * W).PosDef at hP
  rw [hS] at hP
  have hPx := hP.dotProduct_mulVec_pos hx
  have heig (i : Fin 7) : hA.eigenvalues (f i) ≤ t := by
    change hA.eigenvalues₀ (e.symm (e (last i))) ≤ t
    rw [Equiv.symm_apply_apply]
    exact (hA.eigenvalues₀_antitone (show (⟨k, by omega⟩ : Fin (Fintype.card ι)) ≤ last i
      from Nat.le_add_right _ _)).trans hle
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
    hCx, Matrix.mulVec_zero, add_zero, Matrix.smul_mulVec, Matrix.one_mulVec] at hPx
  apply not_lt_of_ge _ hPx
  unfold dotProduct
  apply Finset.sum_nonpos
  intro i _
  simp only [Pi.sub_apply, Matrix.mulVec_diagonal, Function.comp_apply, Pi.smul_apply, smul_eq_mul]
  have hsq : 0 ≤ x i ^ 2 := sq_nonneg _
  nlinarith [mul_nonneg (sub_nonneg.mpr (heig i)) hsq]

theorem posDef_of_strict_diagonal_dominance {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℝ) (hD : Dᵀ = D)
    (hd : ∀ i, (∑ j, if i = j then 0 else |D i j|) < D i i) : D.PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · exact hD
  intro x hx
  simp only [star_trivial]
  let w : ι → ι → ℝ := fun i j => if i = j then 0 else |D i j|
  let a : ι → ℝ := fun i => D i i - ∑ j, w i j
  have hs (i j : ι) : w j i = w i j := by
    have hij : D j i = D i j := congrFun (congrFun hD i) j
    simp [w, eq_comm, hij]
  have ha (i) : 0 < a i := sub_pos.mpr (hd i)
  have hbound (i j : ι) : -(w i j * ((x i)^2 + (x j)^2) / 2) ≤
      if i = j then 0 else D i j * x i * x j := by
    by_cases hij : i = j
    · simp [w, hij]
    · simp only [w, if_neg hij]
      have habs : |x i * x j| ≤ ((x i)^2 + (x j)^2) / 2 := by
        rw [abs_le]
        constructor
        · nlinarith [sq_nonneg (x i + x j)]
        · nlinarith [sq_nonneg (x i - x j)]
      have h := mul_le_mul_of_nonneg_left habs (abs_nonneg (D i j))
      have h' := neg_abs_le (D i j * (x i * x j))
      rw [abs_mul] at h'
      linarith only [h, h']
  have hdouble : (∑ i, ∑ j, w i j * ((x i)^2 + (x j)^2) / 2) =
      ∑ i, (∑ j, w i j) * (x i)^2 := by
    simp only [mul_add, add_div, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => w i j * (x j)^2 / 2)]
    simp only [hs, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hform : x ⬝ᵥ D *ᵥ x = (∑ i, D i i * (x i)^2) +
      ∑ i, ∑ j, if i = j then 0 else D i j * x i * x j := by
    unfold dotProduct Matrix.mulVec
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change x i * (∑ j, D i j * x j) = _
    rw [Finset.mul_sum]
    calc
      _ = (∑ j, if i = j then D i i * (x i)^2 else 0) +
          ∑ j, if i = j then 0 else D i j * x i * x j := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hij : i = j
        · subst j
          simp
          ring
        · simp [hij]
          ring
      _ = _ := by simp
  have hpos : 0 < ∑ i, a i * (x i)^2 := by
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! h
      exact hx (funext h)
    exact Finset.sum_pos' (fun j _ => mul_nonneg (ha j).le (sq_nonneg _))
      ⟨i, Finset.mem_univ _, mul_pos (ha i) (sq_pos_of_ne_zero hi)⟩
  have hb := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset ι)) =>
    Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset ι)) => hbound i j))
  simp only [Finset.sum_neg_distrib, hdouble] at hb
  simp only [a, sub_mul, Finset.sum_sub_distrib] at hpos
  linarith only [hform, hb, hpos]

end RigidityCounterexample

open Matrix
open scoped BigOperators

namespace RigidityCounterexample

abbrev Row := Fin 9 × Fin 3

def pointsQ : Fin 9 → Fin 3 → ℚ :=
  ![
  ![0, 0, 0],
  ![18555466, 0, 0],
  ![12766129, 14997505, 0],
  ![10976707, 1897696, -15955383],
  ![-501163, 7623998, -7328383],
  ![10970545, 1875934, -15920766],
  ![-45, 42, 52],
  ![18556400, -74, -64],
  ![12763312, 14970165, -55664]]

def factorInt : Fin 27 → Fin 27 → ℤ :=
  ![
  ![1814201, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![425344, 1134071, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![-691677, -25740, 1122301, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 1969138, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 881779, 20223, -582766, 1927633, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 891026, 505075, -15597, 1903418, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![319620, -555107, 184251, 441977, -883765, -210772, 1421097, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![-272066, 472516, -156838, 170612, 1133227, 37432, 131312, 1887231, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 891026, 0, -9348, 1352693, 442438, 848112, 1419889, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![375817, -189461, 639384, 415417, 46516, 944964, 697159, -135283, -49893, 1228476, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![-30322, 884765, 72852, 23142, 1170977, 19753, -129909, 144202, 1239973, -44864, 875937, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![254941, -25110, 448537, -194569, -2274, 1013311, 37298, -181355, 323934, -91001, 343054, 2073252, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![549972, -176212, 305710, 119565, -461662, 381320, 572392, -330359, -121329, 397867, 467030, 196256, 1682140, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![18791, 417443, 465322, 155336, 258170, -195131, -7615, 166767, 438453, 176373, 812299, -200777, -419631, 575347, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![-18062, 446332, 463186, -149313, -193149, 238324, -160804, -40706, 886804, 102781, -347730, 74893, 327111, -224410, 790869, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![375400, -188889, 639455, 414945, 48035, 941270, 695671, -134884, -49410, 1138081, -16795, 331378, -13340, 156916, 22127, 283895, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![-30062, 884831, 72290, 22974, 1170424, 19542, -129784, 143145, 1237226, -52727, 836770, 31668, 9671, 72171, -3285, -14395, 244892, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![255135, -25899, 449148, -194980, -2550, 1012903, 36647, -180997, 322389, 469837, 430960, -17468, 85949, -965132, -143671, -1677078, 72793, 480609, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![379300, 114411, 557502, 0, -58188, -261458, 220170, -164368, -71580, 223809, 44580, 180233, 224399, -349488, -461234, 99131, 85573, -32167, 1477574, 0, 0, 0, 0, 0, 0, 0, 0],
  ![160447, 582043, -187475, 1, 254483, 89845, 39843, -72919, 64865, -13275, 147185, -19355, 53661, 277966, 506927, -162778, -60147, 45589, 752904, 158178, 0, 0, 0, 0, 0, 0, 0],
  ![198648, -371102, 633876, 1, 163108, 229973, -136278, 81211, 82444, -164874, 38326, -137123, -133248, 384559, 571347, -150249, -90731, 45212, -683833, 40644, 80929, 0, 0, 0, 0, 0, 0],
  ![0, 4, 3, 5512, 42327, 34498, 642117, 106764, -296437, 271165, 505707, -228779, -253403, -335458, 316073, 532856, 259192, -119648, -114382, 333926, 176036, 1477769, 0, 0, 0, 0, 0],
  ![2, 881778, 20225, 39799, 1910254, -7197, -205572, -31317, 89508, -87493, -149444, 69786, 76865, 93657, -94481, -159100, -75637, 35926, 35600, -87223, -46799, -487516, 119047, 0, 0, 0, 0],
  ![2, -1, 891027, 34421, -1727, 1905646, 155334, 23367, -64315, 68820, 107590, -50660, -56344, -65897, 66526, 116064, 54340, -26366, -27983, 76520, 39722, 372556, -111047, 99159, 0, 0, 0],
  ![319191, -555053, 185624, 441712, -880956, -206553, 1253565, -416899, -90752, 48431, 173999, -45345, -86496, -153138, 112654, 150296, 91409, -33577, -36974, 30526, 26177, -150784, -87047, 17632, 354803, 0, 0],
  ![-272133, 473235, -154944, 170902, 1132971, 38166, -437795, 453821, -338554, 149807, 646964, -163000, -308818, -569198, 442023, 541498, 337267, -120236, -122329, 7486, 50084, -548788, -302340, 83921, 1043527, 233590, 0],
  ![1012, 1519, 891678, -635, -8564, 1352282, 51563, -160583, 1098756, 97378, 559974, -119585, -252200, -517421, 429973, 444257, 294767, -96887, -84853, -137716, -19964, -496042, -244187, 99994, 411266, 70378, 139937]]

def rowIndex (a : Row) : Fin 27 := ⟨3 * a.1.val + a.2.val, by omega⟩

def factorQ : Matrix Row (Fin 27) ℚ :=
  fun a k => (factorInt (rowIndex a) k : ℚ) / 1000000

def modesQ : Matrix Row (Fin 6) ℚ := fun (u,i) =>
  let a := pointsQ u 0 / 10000000
  let b := pointsQ u 1 / 10000000
  let c := pointsQ u 2 / 10000000
  (![![1, 0, 0, 0, c, -b], ![0, 1, 0, -c, 0, a], ![0, 0, 1, b, -a, 0]] :
    Fin 3 → Fin 6 → ℚ) i

def signedEdge {K : Type} [Ring K] (p : Fin 9 → Fin 3 → K)
    (a : Row × (Fin 9 × Fin 9)) : K :=
  let ((v,i),(u,w)) := a
  let x := p u i - p w i
  if v = u then x else if v = w then -x else 0

def edgeTerm (a b : Row) (e : Fin 9 × Fin 9) : ℚ :=
  if e.1 < e.2 then
    signedEdge pointsQ (a,e) * signedEdge pointsQ (b,e) /
      ∑ k : Fin 3, (pointsQ e.1 k - pointsQ e.2 k) ^ 2
  else 0

def stiffQ : Matrix Row Row ℚ := fun a b => ∑ e, edgeTerm a b e

def residualQ : Matrix Row Row ℚ :=
  stiffQ + modesQ * modesQᵀ - (3/2 : ℚ) • 1 - factorQ * factorQᵀ

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem residual_diag : ∀ a : Row, (1/2000 : ℚ) < residualQ a a := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem residual_offdiag : ∀ a b : Row, a ≠ b → |residualQ a b| < (1/60000 : ℚ) := by
  decide +kernel

end RigidityCounterexample

open Matrix
open scoped BigOperators

namespace RigidityCounterexample

noncomputable def rigidity {n d : ℕ} (p : Fin n → Fin d → ℝ) :
    Matrix (Fin n × Fin d) (Fin n × Fin n) ℝ :=
  fun (v, j) (u, w) =>
    if u < w then
      let length := Real.sqrt (∑ i : Fin d, (p u i - p w i) ^ 2)
      let direction := (p u j - p w j) / length
      if v = u then direction else if v = w then -direction else 0
    else 0

noncomputable def pointsR (u : Fin 9) (i : Fin 3) : ℝ := (pointsQ u i : ℝ)

noncomputable def liftQ {ι κ : Type} (M : Matrix ι κ ℚ) : Matrix ι κ ℝ :=
  M.map Rat.cast

theorem rigidity_apply (a : Row) (e : Fin 9 × Fin 9) (he : e.1 < e.2) :
    rigidity pointsR a e = signedEdge pointsR (a,e) /
      Real.sqrt (∑ k : Fin 3, (pointsR e.1 k - pointsR e.2 k) ^ 2) := by
  rcases a with ⟨v, i⟩
  rcases e with ⟨u, w⟩
  simp only [rigidity, signedEdge, he, if_true]
  split_ifs
  · rfl
  · rw [← neg_div]
  · simp

theorem signedEdge_cast (a : Row) (e : Fin 9 × Fin 9) :
    ((signedEdge pointsQ (a,e) : ℚ) : ℝ) = signedEdge pointsR (a,e) := by
  rcases a with ⟨v, i⟩
  rcases e with ⟨u, w⟩
  simp only [signedEdge]
  split_ifs <;> simp [pointsR]

theorem lift_stiff : liftQ stiffQ = rigidity pointsR * (rigidity pointsR)ᵀ := by
  ext a b
  simp only [liftQ, stiffQ, Matrix.map_apply, Matrix.mul_apply, Rat.cast_sum, Matrix.transpose_apply]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : e.1 < e.2
  · simp only [edgeTerm, if_pos he, Rat.cast_div, Rat.cast_mul, Rat.cast_sum, Rat.cast_pow,
      Rat.cast_sub, signedEdge_cast]
    have hn : 0 ≤ ∑ k : Fin 3, (pointsR e.1 k - pointsR e.2 k) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    rw [rigidity_apply _ _ he, rigidity_apply _ _ he, div_mul_div_comm, Real.mul_self_sqrt hn]
    rfl
  · rcases a with ⟨v,i⟩
    rcases b with ⟨v',i'⟩
    rcases e with ⟨u,w⟩
    simp [rigidity, edgeTerm, he]

theorem lift_residual :
    liftQ residualQ =
      liftQ stiffQ + liftQ modesQ * (liftQ modesQ)ᵀ - (3/2 : ℝ) • 1 -
        liftQ factorQ * (liftQ factorQ)ᵀ := by
  ext a b
  simp only [liftQ, residualQ, Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Rat.cast_sum,
    Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, smul_eq_mul]
  split_ifs <;> simp

theorem residual_posDef : (liftQ residualQ).PosDef := by
  apply posDef_of_strict_diagonal_dominance
  · rw [lift_residual, lift_stiff]
    simp [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_mul]
  intro a
  have hdiag : (1/2000 : ℝ) < liftQ residualQ a a := by
    simpa [liftQ] using (Rat.cast_lt (K := ℝ)).2 (residual_diag a)
  have hoff (b : Row) : (if a = b then 0 else |liftQ residualQ a b|) ≤ (1/60000 : ℝ) := by
    split_ifs with h
    · norm_num
    exact le_of_lt (by
      simpa only [liftQ, Matrix.map_apply, Rat.cast_abs, Rat.cast_div, Rat.cast_one,
        Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).2 (residual_offdiag a b h))
  calc
    _ ≤ ∑ _b : Row, (1/60000 : ℝ) := Finset.sum_le_sum (fun b _ => hoff b)
    _ < (1/2000 : ℝ) := by norm_num [Fintype.card_prod]
    _ < _ := hdiag

theorem shifted_posDef :
    (rigidity pointsR * (rigidity pointsR)ᵀ + liftQ modesQ * (liftQ modesQ)ᵀ -
      (3/2 : ℝ) • 1).PosDef := by
  have hp := residual_posDef.add_posSemidef (Matrix.posSemidef_self_mul_conjTranspose (liftQ factorQ))
  have hEq :
      liftQ residualQ + liftQ factorQ * (liftQ factorQ)ᴴ =
        rigidity pointsR * (rigidity pointsR)ᵀ + liftQ modesQ * (liftQ modesQ)ᵀ -
          (3/2 : ℝ) • 1 := by
    change liftQ residualQ + liftQ factorQ * (liftQ factorQ)ᵀ = _
    rw [lift_residual, lift_stiff, sub_add_cancel]
  rwa [hEq] at hp

end RigidityCounterexample

open Matrix
open scoped BigOperators

namespace RigidityCounterexample

noncomputable def score (p : Fin 9 → Fin 3 → ℝ) : ℝ :=
  (Matrix.isHermitian_mul_conjTranspose_self (rigidity p)).eigenvalues₀ ⟨20, by decide⟩

theorem score_gt : (3/2 : ℝ) < score pointsR := by
  let R := rigidity pointsR
  let L := R * Rᴴ
  change (3/2 : ℝ) < (Matrix.isHermitian_mul_conjTranspose_self R).eigenvalues₀ ⟨20, by decide⟩
  exact eigenvalue_gt_of_rank_update L (Matrix.isHermitian_mul_conjTranspose_self R)
    (liftQ modesQ) 20 (by decide) (3/2) shifted_posDef

theorem rigidity_abs_le_one (p : Fin 9 → Fin 3 → ℝ)
    (a : Row) (e : Fin 9 × Fin 9) : |rigidity p a e| ≤ 1 := by
  rcases a with ⟨v, j⟩
  rcases e with ⟨u, w⟩
  let s : ℝ := ∑ i : Fin 3, (p u i - p w i) ^ 2
  have hn : |p u j - p w j| ≤ Real.sqrt s := by
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    exact Finset.single_le_sum (fun i _ => sq_nonneg (p u i - p w i)) (Finset.mem_univ j)
  have hd : |(p u j - p w j) / Real.sqrt s| ≤ 1 := by
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    rcases (Real.sqrt_nonneg s).eq_or_lt with h | h
    · rw [← h, div_zero]
      norm_num
    · apply (div_le_iff₀ h).2
      simpa only [one_mul] using hn
  simp only [rigidity]
  split_ifs <;> first | exact hd | simpa only [abs_neg] using hd | norm_num

theorem score_le (p : Fin 9 → Fin 3 → ℝ) : score p ≤ 2187 := by
  let R := rigidity p
  let L : Matrix Row Row ℝ := R * Rᴴ
  let hL : L.IsHermitian := Matrix.isHermitian_mul_conjTranspose_self R
  have hPSD : L.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose R
  have hdiag (i : Row) : L i i ≤ 81 := by
    calc
      L i i = ∑ e, (R i e)^2 := by
        simp [L, Matrix.mul_apply, pow_two]
      _ ≤ ∑ _e : Fin 9 × Fin 9, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro e _
        have h := abs_le.mp (rigidity_abs_le_one p i e)
        change -(1 : ℝ) ≤ R i e ∧ R i e ≤ 1 at h
        nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr h.1)]
      _ = 81 := by norm_num [Fintype.card_prod]
  have htrace : L.trace ≤ 2187 := by
    calc
      L.trace ≤ ∑ _i : Row, (81 : ℝ) := Finset.sum_le_sum (fun i _ => hdiag i)
      _ = 2187 := by norm_num [Fintype.card_prod]
  let k : Fin (Fintype.card Row) := ⟨20, by decide⟩
  let e : Fin (Fintype.card Row) ≃ Row := Fintype.equivOfCardEq (Fintype.card_fin _)
  have he : hL.eigenvalues (e k) = score p := by
    change hL.eigenvalues₀ (e.symm (e k)) = hL.eigenvalues₀ k
    rw [Equiv.symm_apply_apply]
  rw [← he]
  refine le_trans ?_ htrace
  rw [hL.trace_eq_sum_eigenvalues]
  exact Finset.single_le_sum (fun i _ => hPSD.eigenvalues_nonneg i) (Finset.mem_univ _)

theorem placement_spans : affineSpan ℝ (Set.range pointsR) = ⊤ := by
  let S : AffineSubspace ℝ (Fin 3 → ℝ) := affineSpan ℝ (Set.range pointsR)
  have hmem (i : Fin 9) : pointsR i ∈ S := subset_affineSpan ℝ _ ⟨i, rfl⟩
  have hp0 : pointsR 0 = 0 := by
    ext i
    fin_cases i <;> norm_num [pointsR, pointsQ]
  have hzero : (0 : Fin 3 → ℝ) ∈ S := hp0 ▸ hmem 0
  have hdir (i : Fin 9) : pointsR i ∈ S.direction := by
    simpa using S.vsub_mem_direction (hmem i) hzero
  let e (i : Fin 3) : Fin 3 → ℝ := Pi.single i 1
  have he0 : e 0 ∈ S.direction := by
    have h := S.direction.smul_mem ((18555466 : ℝ)⁻¹) (hdir 1)
    convert h using 1
    ext i
    fin_cases i
    · change (1 : ℝ) = (18555466 : ℝ)⁻¹ * ((18555466 : ℚ) : ℝ)
      norm_num
    · change (0 : ℝ) = (18555466 : ℝ)⁻¹ * ((0 : ℚ) : ℝ)
      norm_num
    · change (0 : ℝ) = (18555466 : ℝ)⁻¹ * ((0 : ℚ) : ℝ)
      norm_num
  have he1 : e 1 ∈ S.direction := by
    have h := S.direction.smul_mem ((14997505 : ℝ)⁻¹)
      (S.direction.sub_mem (hdir 2) (S.direction.smul_mem (12766129 : ℝ) he0))
    convert h using 1
    ext i
    fin_cases i
    · change (0 : ℝ) = (14997505 : ℝ)⁻¹ * (((12766129 : ℚ) : ℝ) - 12766129 * 1)
      norm_num
    · change (1 : ℝ) = (14997505 : ℝ)⁻¹ * (((14997505 : ℚ) : ℝ) - 12766129 * 0)
      norm_num
    · change (0 : ℝ) = (14997505 : ℝ)⁻¹ * (((0 : ℚ) : ℝ) - 12766129 * 0)
      norm_num
  have he2 : e 2 ∈ S.direction := by
    have h := S.direction.smul_mem ((-15955383 : ℝ)⁻¹)
      (S.direction.sub_mem
        (S.direction.sub_mem (hdir 3) (S.direction.smul_mem (10976707 : ℝ) he0))
        (S.direction.smul_mem (1897696 : ℝ) he1))
    convert h using 1
    ext i
    fin_cases i
    · change (0 : ℝ) = (-15955383 : ℝ)⁻¹ *
        (((10976707 : ℚ) : ℝ) - 10976707 * 1 - 1897696 * 0)
      norm_num
    · change (0 : ℝ) = (-15955383 : ℝ)⁻¹ *
        (((1897696 : ℚ) : ℝ) - 10976707 * 0 - 1897696 * 1)
      norm_num
    · change (1 : ℝ) = (-15955383 : ℝ)⁻¹ *
        (((-15955383 : ℚ) : ℝ) - 10976707 * 0 - 1897696 * 0)
      norm_num
  apply top_unique
  intro x _
  have hx : x 0 • e 0 + x 1 • e 1 + x 2 • e 2 = x := by
    ext i
    fin_cases i <;> simp [e]
  have hxdir : x ∈ S.direction := hx ▸ S.direction.add_mem
    (S.direction.add_mem (S.direction.smul_mem (x 0) he0) (S.direction.smul_mem (x 1) he1))
    (S.direction.smul_mem (x 2) he2)
  simpa using S.vadd_mem_of_mem_direction hxdir hzero

end RigidityCounterexample

open RigidityCounterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2304_01306.main) := by
  intro h
  have heq := h 3 9 (by decide) (by decide)
  let scores : Set ℝ := {a | ∃ p : Fin 9 → Fin 3 → ℝ,
    affineSpan ℝ (Set.range p) = ⊤ ∧ score p = a}
  change sSup scores = (if (9 : ℕ) ≤ 2 * 3 then 1 else (9 : ℝ) / (2 * 3)) at heq
  norm_num at heq
  have hb : BddAbove scores := by
    refine ⟨2187, ?_⟩
    rintro _ ⟨p, _, rfl⟩
    exact score_le p
  have hmem : score pointsR ∈ scores := ⟨pointsR, placement_spans, rfl⟩
  exact (not_le_of_gt score_gt) (heq ▸ le_csSup hb hmem)
