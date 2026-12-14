import OMAStatements.S_arxiv_2412_15611

/- Crux: For every a b c d : Fin 3 → ℝ with 0 < a ⬝ᵥ b, there cannot
   exist two closed four-segment velocity loops, one with successive jumps
   a,b,c,d and one with b,a,c,d. In each loop there must exist four
   velocities of equal squared norm and four strictly positive real
   segment times such that the time-weighted sum of velocities is zero. -/

open scoped BigOperators

namespace OMA.S_arxiv_2412_15611

private structure VelocityLoop (a b c d : Vec) where
  u : Vec
  v : Vec
  w : Vec
  z : Vec
  s : ℝ
  t : ℝ
  j : ℝ
  k : ℝ
  hs : 0 < s
  ht : 0 < t
  hj : 0 < j
  hk : 0 < k
  closed : s • u + t • v + j • w + k • z = 0
  nu : u ⬝ᵥ u = z ⬝ᵥ z
  nv : v ⬝ᵥ v = z ⬝ᵥ z
  nw : w ⬝ᵥ w = z ⬝ᵥ z
  da : u - z = a
  db : v - u = b
  dc : w - v = c
  dd : z - w = d

private def VelocityLoop.rotate {a b c d : Vec} (L : VelocityLoop a b c d) :
    VelocityLoop b c d a where
  u := L.v
  v := L.w
  w := L.z
  z := L.u
  s := L.t
  t := L.j
  j := L.k
  k := L.s
  hs := L.ht
  ht := L.hj
  hj := L.hk
  hk := L.hs
  closed := by rw [← L.closed]; abel
  nu := L.nv.trans L.nu.symm
  nv := L.nw.trans L.nu.symm
  nw := L.nu.symm
  da := L.db
  db := L.dc
  dc := L.dd
  dd := L.da

private def VelocityLoop.reverse {a b c d : Vec} (L : VelocityLoop a b c d) :
    VelocityLoop a d c b where
  u := -L.z
  v := -L.w
  w := -L.v
  z := -L.u
  s := L.k
  t := L.j
  j := L.t
  k := L.s
  hs := L.hk
  ht := L.hj
  hj := L.ht
  hk := L.hs
  closed := by
    simp only [smul_neg]
    linear_combination -L.closed
  nu := by simpa only [neg_dotProduct, dotProduct_neg, neg_neg] using L.nu.symm
  nv := by
    simpa only [neg_dotProduct, dotProduct_neg, neg_neg] using L.nw.trans L.nu.symm
  nw := by
    simpa only [neg_dotProduct, dotProduct_neg, neg_neg] using L.nv.trans L.nu.symm
  da := by simpa only [neg_sub_neg] using L.da
  db := by simpa only [neg_sub_neg] using L.dd
  dc := by simpa only [neg_sub_neg] using L.dc
  dd := by simpa only [neg_sub_neg] using L.db

private theorem self_nonneg (x : Vec) : 0 ≤ x ⬝ᵥ x := by
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))

private theorem step_dot (x y a : Vec) (h : x - y = a)
    (hn : x ⬝ᵥ x = y ⬝ᵥ y) :
    2 * (a ⬝ᵥ y) = -(a ⬝ᵥ a) := by
  rw [← h]
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm x y]
  linarith

private theorem VelocityLoop.project {a b c d : Vec} (L : VelocityLoop a b c d)
    (x : Vec) :
    L.s * (x ⬝ᵥ L.u) + L.t * (x ⬝ᵥ L.v) + L.j * (x ⬝ᵥ L.w) +
      L.k * (x ⬝ᵥ L.z) = 0 := by
  simpa only [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_zero] using
    congrArg (fun y : Vec => x ⬝ᵥ y) L.closed

private theorem VelocityLoop.steps {a b c d : Vec} (L : VelocityLoop a b c d) :
    L.u = L.z + a ∧ L.v = L.z + (a + b) ∧ L.w = L.z + (a + b) + c := by
  have hu := sub_eq_iff_eq_add.mp L.da
  have hv := sub_eq_iff_eq_add.mp L.db
  have hw := sub_eq_iff_eq_add.mp L.dc
  constructor
  · rw [hu]; abel
  constructor
  · rw [hv, hu]; abel
  · rw [hw, hv, hu]; abel

private theorem no_swap {a b c d : Vec} (L : VelocityLoop a b c d)
    (M : VelocityLoop b a c d) (g : 0 < a ⬝ᵥ b) : False := by
  obtain ⟨hu, hv, hw⟩ := L.steps
  obtain ⟨mu, mv, mw⟩ := M.steps
  let delta := M.z - L.z
  have ha : delta ⬝ᵥ a = -(a ⬝ᵥ b) := by
    have h := step_dot _ _ _ L.da L.nu
    have h' := step_dot _ _ _ M.db (M.nv.trans M.nu.symm)
    rw [mu, dotProduct_add] at h'
    simp only [delta, sub_dotProduct, dotProduct_comm M.z a, dotProduct_comm L.z a]
    linarith
  have hb : delta ⬝ᵥ b = a ⬝ᵥ b := by
    have h := step_dot _ _ _ M.da M.nu
    have h' := step_dot _ _ _ L.db (L.nv.trans L.nu.symm)
    rw [hu, dotProduct_add, dotProduct_comm b a] at h'
    simp only [delta, sub_dotProduct, dotProduct_comm M.z b, dotProduct_comm L.z b]
    linarith
  have hc : delta ⬝ᵥ c = 0 := by
    have h := step_dot _ _ _ L.dc (L.nw.trans L.nv.symm)
    have h' := step_dot _ _ _ M.dc (M.nw.trans M.nv.symm)
    rw [hv, dotProduct_add] at h
    rw [mv, add_comm b a, dotProduct_add] at h'
    simp only [delta, sub_dotProduct, dotProduct_comm M.z c, dotProduct_comm L.z c]
    linarith
  have h₁ := L.project delta
  have h₂ := M.project delta
  rw [hu, hv, hw] at h₁
  rw [mu, mv, mw] at h₂
  simp only [dotProduct_add, ha, hb, hc] at h₁ h₂
  -- Closure puts the initial velocities on opposite sides along their difference.
  have hz : 0 < delta ⬝ᵥ L.z := by
    by_contra! H
    nlinarith only [h₁, mul_pos L.hs g,
      mul_nonpos_of_nonneg_of_nonpos
        (by linarith only [L.hs, L.ht, L.hj, L.hk] : 0 ≤ L.s + L.t + L.j + L.k) H]
  have mz : delta ⬝ᵥ M.z < 0 := by
    by_contra! H
    nlinarith only [h₂, mul_pos M.hs g,
      mul_nonneg
        (by linarith only [M.hs, M.ht, M.hj, M.hk] : 0 ≤ M.s + M.t + M.j + M.k) H]
  have nn := self_nonneg delta
  change 0 ≤ delta ⬝ᵥ (M.z - L.z) at nn
  rw [dotProduct_sub] at nn
  linarith

private theorem no_disjoint_adjacent {a b c d : Vec} (L : VelocityLoop a b c d)
    (g : 0 < a ⬝ᵥ b) (h : 0 < c ⬝ᵥ d) : False := by
  -- Project along twice the midpoint of the common velocity diagonal.
  let m := L.v + L.z
  have mv : m ⬝ᵥ L.v = m ⬝ᵥ L.z := by
    simp only [m, add_dotProduct, dotProduct_comm L.z L.v, L.nv]
    ring
  have mu : m ⬝ᵥ L.u = m ⬝ᵥ L.z + a ⬝ᵥ b := by
    rw [← congrArg₂ dotProduct L.da L.db]
    simp only [m, add_dotProduct, sub_dotProduct, dotProduct_sub,
      dotProduct_comm L.u L.v, dotProduct_comm L.z L.u, dotProduct_comm L.z L.v]
    linarith only [L.nu]
  have mw : m ⬝ᵥ L.w = m ⬝ᵥ L.z + c ⬝ᵥ d := by
    rw [← congrArg₂ dotProduct L.dc L.dd]
    simp only [m, add_dotProduct, sub_dotProduct, dotProduct_sub,
      dotProduct_comm L.w L.z, dotProduct_comm L.w L.v]
    linarith only [L.nw]
  have nn := self_nonneg m
  change 0 ≤ m ⬝ᵥ (L.v + L.z) at nn
  rw [dotProduct_add, mv] at nn
  have hclose := L.project m
  rw [mu, mv, mw] at hclose
  nlinarith only [hclose, mul_pos L.hs g, mul_pos L.hj h,
    mul_nonneg (by linarith only [L.hs, L.ht, L.hj, L.hk] : 0 ≤ L.s + L.t + L.j + L.k)
      (by linarith only [nn] : 0 ≤ m ⬝ᵥ L.z)]

private theorem no_mixed {a b c d : Vec} (L : VelocityLoop a b c d)
    (g : 0 < a ⬝ᵥ b) (h : 0 < a ⬝ᵥ c) : False := by
  have zn : 0 < L.z ⬝ᵥ L.z := by
    by_contra! H
    have Hz : L.z = 0 := dotProduct_self_eq_zero.mp (le_antisymm H (self_nonneg L.z))
    have Hu : L.u = 0 := dotProduct_self_eq_zero.mp (by simpa [Hz] using L.nu)
    have Ha : a = 0 := by simpa [Hz, Hu] using L.da.symm
    simpa [Ha] using g
  have bound (x : Vec) (hx : x ⬝ᵥ x = L.z ⬝ᵥ L.z) :
      0 ≤ (L.z ⬝ᵥ x) + (L.z ⬝ᵥ L.z) := by
    have H := self_nonneg (x + L.z)
    simp only [add_dotProduct, dotProduct_add, dotProduct_comm x L.z, hx] at H
    linarith only [H]
  have kt : L.k ≤ L.s + L.t + L.j := by
    by_contra! H
    nlinarith only [L.project L.z,
      mul_nonneg L.hs.le (bound L.u L.nu),
      mul_nonneg L.ht.le (bound L.v L.nv),
      mul_nonneg L.hj.le (bound L.w L.nw),
      mul_pos (sub_pos.mpr H) zn]
  obtain ⟨hu, hv, hw⟩ := L.steps
  have H := step_dot _ _ _ L.da L.nu
  have hc := L.project a
  rw [hu, hv, hw] at hc
  simp only [dotProduct_add] at hc
  have ha : a ⬝ᵥ L.z = -(a ⬝ᵥ a) / 2 := by linarith only [H]
  rw [ha] at hc
  nlinarith only [hc, mul_nonneg (sub_nonneg.mpr kt) (self_nonneg a),
    mul_pos L.ht g, mul_pos L.hj g, mul_pos L.hj h]

private theorem equal_impulse (P : Pyramid) (o : Fin 3) (r : Fin 4 → ℝ)
    (h : ∑ i, r i • P.normal (orders o i) = 0) (j : Fin 4) : r j = r 0 := by
  have inj : Function.Injective (orders o) := by
    fin_cases o <;> decide
  have pairing (k : Fin 4) : r k - ∑ i, r i * P.offset (orders o i) = 0 := by
    have e := congrArg (fun z : Vec => z ⬝ᵥ P.vertex (orders o k)) h
    change (∑ i, r i • P.normal (orders o i)) ⬝ᵥ P.vertex (orders o k) = _ at e
    rw [sum_dotProduct] at e
    simp only [smul_dotProduct, zero_dotProduct, smul_eq_mul] at e
    have value (i : Fin 4) : P.normal (orders o i) ⬝ᵥ P.vertex (orders o k) =
        (if i = k then 1 else 0) - P.offset (orders o i) := by
      have H := P.atVertex (orders o i) (orders o k)
      simp only [inj.eq_iff] at H
      linarith only [H]
    simp_rw [value, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero] at e
    simpa using e
  linarith only [pairing j, pairing 0]

private theorem cycle_loop (P : Pyramid) (o : Fin 3) (h : HasCycle P o) :
    Nonempty (VelocityLoop (P.normal (orders o 0)) (P.normal (orders o 1))
      (P.normal (orders o 2)) (P.normal (orders o 3))) := by
  obtain ⟨x, v, t, r, h⟩ := h
  have X (i : Fin 4) := (h i).2.2.2.1
  have I (i : Fin 4) := (h i).2.2.2.2.2.2
  have V (i : Fin 4) := (h i).2.2.2.2.1
  have R : 0 < r 0 := (h 0).2.2.2.2.2.1
  have I0 : v 0 - v 3 = r 0 • P.normal (orders o 0) := I 0
  have I1 : v 1 - v 0 = r 1 • P.normal (orders o 1) := I 1
  have I2 : v 2 - v 1 = r 2 • P.normal (orders o 2) := I 2
  have I3 : v 3 - v 2 = r 3 • P.normal (orders o 3) := I 3
  have sumI : ∑ i : Fin 4, r i • P.normal (orders o i) = 0 := by
    rw [Fin.sum_univ_four, ← I0, ← I1, ← I2, ← I3]
    abel
  have E := equal_impulse P o r sumI
  rw [E 1] at I1
  rw [E 2] at I2
  rw [E 3] at I3
  let w (i : Fin 4) : Vec := (r 0)⁻¹ • v i
  have move (i k : Fin 4) (n : Vec) (H : v i - v k = r 0 • n) : w i - w k = n := by
    change (r 0)⁻¹ • v i - (r 0)⁻¹ • v k = n
    rw [← smul_sub, H, smul_smul, inv_mul_cancel₀ R.ne', one_smul]
  have norms (i : Fin 4) : w i ⬝ᵥ w i = w 3 ⬝ᵥ w 3 := by
    simp only [w, smul_dotProduct, dotProduct_smul, V]
  have X0 : x 1 = x 0 + t 0 • v 0 := X 0
  have X1 : x 2 = x 1 + t 1 • v 1 := X 1
  have X2 : x 3 = x 2 + t 2 • v 2 := X 2
  have X3 : x 0 = x 3 + t 3 • v 3 := X 3
  have closev : t 0 • v 0 + t 1 • v 1 + t 2 • v 2 + t 3 • v 3 = 0 := by
    have eq := X3
    rw [X2, X1, X0] at eq
    linear_combination -eq
  have closew : t 0 • w 0 + t 1 • w 1 + t 2 • w 2 + t 3 • w 3 = 0 := by
    have C := congrArg (fun y : Vec => (r 0)⁻¹ • y) closev
    simp only [w, smul_add, smul_zero, smul_smul] at C ⊢
    simpa only [mul_comm (r 0)⁻¹] using C
  exact ⟨{
    u := w 0
    v := w 1
    w := w 2
    z := w 3
    s := t 0
    t := t 1
    j := t 2
    k := t 3
    hs := (h 0).2.2.1
    ht := (h 1).2.2.1
    hj := (h 2).2.2.1
    hk := (h 3).2.2.1
    closed := closew
    nu := norms 0
    nv := norms 1
    nw := norms 2
    da := move _ _ _ I0
    db := move _ _ _ I1
    dc := move _ _ _ I2
    dd := move _ _ _ I3 }⟩

private def allowed (ab bc cd da ac bd : Bool) : Bool :=
  !(((ab || bc || cd || da) && (ac || bd)) || (ab && cd) || (bc && da))

private theorem loop_allowed {a b c d : Vec} (L : VelocityLoop a b c d) :
    allowed (decide (0 < a ⬝ᵥ b)) (decide (0 < b ⬝ᵥ c))
      (decide (0 < c ⬝ᵥ d)) (decide (0 < d ⬝ᵥ a))
      (decide (0 < a ⬝ᵥ c)) (decide (0 < b ⬝ᵥ d)) = true := by
  have mixed : ¬ ((0 < a ⬝ᵥ b ∨ 0 < b ⬝ᵥ c ∨ 0 < c ⬝ᵥ d ∨ 0 < d ⬝ᵥ a) ∧
      (0 < a ⬝ᵥ c ∨ 0 < b ⬝ᵥ d)) := by
    rintro ⟨h | h | h | h, k | k⟩
    · exact no_mixed L h k
    · exact no_mixed L.rotate.reverse (by rwa [dotProduct_comm b a]) k
    · exact no_mixed L.rotate.rotate.reverse (by rwa [dotProduct_comm c b])
        (by rwa [dotProduct_comm c a])
    · exact no_mixed L.rotate h k
    · exact no_mixed L.rotate.rotate h (by rwa [dotProduct_comm c a])
    · exact no_mixed L.rotate.rotate.rotate.reverse (by rwa [dotProduct_comm d c])
        (by rwa [dotProduct_comm d b])
    · exact no_mixed L.reverse (by rwa [dotProduct_comm a d]) k
    · exact no_mixed L.rotate.rotate.rotate h (by rwa [dotProduct_comm d b])
  have disj₁ : ¬ (0 < a ⬝ᵥ b ∧ 0 < c ⬝ᵥ d) :=
    fun h => no_disjoint_adjacent L h.1 h.2
  have disj₂ : ¬ (0 < b ⬝ᵥ c ∧ 0 < d ⬝ᵥ a) :=
    fun h => no_disjoint_adjacent L.rotate h.1 h.2
  simp [allowed]
  simp only [← not_lt]
  tauto

private theorem count_bound :
    ∀ (ab ac ad bc bd cd l m n : Bool),
      (l → allowed ab bc cd ad ac bd) →
      (m → allowed ab bd cd ac ad bc) →
      (n → allowed ac bc bd ad ab cd) →
      (l → m → ¬ (ab ∨ cd)) →
      (l → n → ¬ (ad ∨ bc)) →
      (m → n → ¬ (ac ∨ bd)) →
      l.toNat + m.toNat + n.toNat ≤
        3 - (ab.toNat + ac.toNat + ad.toNat + bc.toNat + bd.toNat + cd.toNat) := by
  decide

private theorem indicator (p : Prop) [Decidable p] :
    (decide p).toNat = if p then 1 else 0 := by
  by_cases h : p <;> simp [h]

private theorem sum_six (f : Fin 6 → ℕ) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_four]
  change f 0 + (f 1 + (f 2 + f 3 + f 4 + f 5)) = _
  ac_rfl

end OMA.S_arxiv_2412_15611

open OMA.S_arxiv_2412_15611 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2412_15611.main := by
  intro P
  classical
  let e (i j : Fin 4) : Bool := decide (0 < P.normal i ⬝ᵥ P.normal j)
  let has (o : Fin 3) : Bool := decide (HasCycle P o)
  have sym (i j : Fin 4) : e i j = e j i := by
    simp only [e, dotProduct_comm (P.normal i) (P.normal j)]
  have positive {i j : Fin 4} (h : e i j) : 0 < P.normal i ⬝ᵥ P.normal j :=
    of_decide_eq_true h
  have loop₀ (h : has 0) :
      Nonempty (VelocityLoop (P.normal 0) (P.normal 1) (P.normal 2) (P.normal 3)) :=
    cycle_loop P 0 (of_decide_eq_true h)
  have loop₁ (h : has 1) :
      Nonempty (VelocityLoop (P.normal 0) (P.normal 1) (P.normal 3) (P.normal 2)) :=
    cycle_loop P 1 (of_decide_eq_true h)
  have loop₂ (h : has 2) :
      Nonempty (VelocityLoop (P.normal 0) (P.normal 2) (P.normal 1) (P.normal 3)) :=
    cycle_loop P 2 (of_decide_eq_true h)
  have a₀ (h : has 0) : allowed (e 0 1) (e 1 2) (e 2 3) (e 0 3) (e 0 2) (e 1 3) := by
    obtain ⟨L⟩ := loop₀ h
    have H := loop_allowed L
    change allowed (e 0 1) (e 1 2) (e 2 3) (e 3 0) (e 0 2) (e 1 3) = true at H
    rwa [sym 3 0] at H
  have a₁ (h : has 1) : allowed (e 0 1) (e 1 3) (e 2 3) (e 0 2) (e 0 3) (e 1 2) := by
    obtain ⟨L⟩ := loop₁ h
    have H := loop_allowed L
    change allowed (e 0 1) (e 1 3) (e 3 2) (e 2 0) (e 0 3) (e 1 2) = true at H
    rwa [sym 3 2, sym 2 0] at H
  have a₂ (h : has 2) : allowed (e 0 2) (e 1 2) (e 1 3) (e 0 3) (e 0 1) (e 2 3) := by
    obtain ⟨L⟩ := loop₂ h
    have H := loop_allowed L
    change allowed (e 0 2) (e 2 1) (e 1 3) (e 3 0) (e 0 1) (e 2 3) = true at H
    rwa [sym 2 1, sym 3 0] at H
  have s₀₁ (h : has 0) (k : has 1) : ¬ (e 0 1 ∨ e 2 3) := by
    obtain ⟨L⟩ := loop₀ h
    obtain ⟨M⟩ := loop₁ k
    rintro (g | g)
    · exact no_swap L M.rotate.reverse (positive g)
    · exact no_swap L.rotate.rotate M.rotate.rotate (positive g)
  have s₀₂ (h : has 0) (k : has 2) : ¬ (e 0 3 ∨ e 1 2) := by
    obtain ⟨L⟩ := loop₀ h
    obtain ⟨M⟩ := loop₂ k
    rintro (g | g)
    · exact no_swap L.reverse M.rotate.rotate.rotate (positive g)
    · exact no_swap L.rotate M.rotate (positive g)
  have s₁₂ (h : has 1) (k : has 2) : ¬ (e 0 2 ∨ e 1 3) := by
    obtain ⟨L⟩ := loop₁ h
    obtain ⟨M⟩ := loop₂ k
    rintro (g | g)
    · exact no_swap M L.rotate.rotate.rotate (positive g)
    · exact no_swap L.rotate M.rotate.rotate.rotate.reverse (positive g)
  have cycles : cycleCount P = (has 0).toNat + (has 1).toNat + (has 2).toNat := by
    simp only [cycleCount, Finset.card_filter, Fin.sum_univ_three, has, indicator]
  have angles : obtuseCount P =
      (e 0 1).toNat + (e 0 2).toNat + (e 0 3).toNat +
        (e 1 2).toNat + (e 1 3).toNat + (e 2 3).toNat := by
    simp only [obtuseCount, Finset.card_filter, sum_six, e, indicator]
    rfl
  rw [cycles, angles]
  exact count_bound (e 0 1) (e 0 2) (e 0 3) (e 1 2) (e 1 3) (e 2 3)
    (has 0) (has 1) (has 2) a₀ a₁ a₂ s₀₁ s₀₂ s₁₂
