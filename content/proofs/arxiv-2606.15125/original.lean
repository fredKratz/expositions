import OMAStatements.S_arxiv_2606_15125


open MvPolynomial OMA.S_arxiv_2606_15125
open scoped DualNumber

abbrev V := Fin 4
abbrev R := MvPolynomial V ℚ
noncomputable abbrev x (i : V) : R := X i

def q1 (i : V) : Bool := decide (i < 2)
def q2 : SimpleGraph V where
  Adj i j := q1 i ≠ q1 j
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ => not_ne_iff.mpr rfl⟩

def q3 (_ : Fin 1) : Finset V := {0, 2, 3}
noncomputable def f : R := x 0 + x 2 + x 3
noncomputable abbrev I := edgeIdeal ℚ q2
noncomputable abbrev L : Ideal R := Ideal.span {f}
noncomputable abbrev J := I ⊔ L
noncomputable abbrev m : Ideal R := RingHom.ker constantCoeff

lemma q4 : linearForms ℚ q3 = L := by
  unfold linearForms q3 L f
  congr 1
  ext p
  simp [Finset.sum_insert, add_assoc]

lemma q5 {i j : V} (h : q1 i ≠ q1 j) : x i * x j ∈ I :=
  Ideal.subset_span ⟨i, j, h, rfl⟩

lemma q6 {i j : V} (h : q1 i ≠ q1 j) :
    Ideal.Quotient.mk I (x i) * Ideal.Quotient.mk I (x j) = 0 :=
  (map_mul _ _ _).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr (q5 h))

noncomputable abbrev z (i : V) := Ideal.Quotient.mk J (x i)

lemma q7 {i j : V} (h : q1 i ≠ q1 j) : z i * z j = 0 :=
  (map_mul _ _ _).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left (q5 h)))

lemma q8 : z 0 + z 2 + z 3 = 0 := by
  have hf : f ∈ J := Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton f))
  simpa [f] using Ideal.Quotient.eq_zero_iff_mem.mpr hf

lemma q9 (i : V) : z i * z 0 = 0 := by
  by_cases h : q1 i = q1 0
  · have h₂ : z i * z 2 = 0 := q7 (h ▸ (by decide : q1 0 ≠ q1 2))
    have h₃ : z i * z 3 = 0 := q7 (h ▸ (by decide : q1 0 ≠ q1 3))
    linear_combination z i * q8 - h₂ - h₃
  · exact q7 h

/-- Mapping to the dual numbers detects the surviving linear class. -/
lemma q10 : z 0 ≠ 0 := by
  let φ := aeval (R := ℚ) (![ε, 0, -ε, 0] : V → DualNumber ℚ)
  have hI : I ≤ RingHom.ker φ.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, j, hij, rfl⟩
    change φ (x i * x j) = 0
    change q1 i ≠ q1 j at hij
    fin_cases i <;> fin_cases j <;> simp_all [φ, x, q1]
  have hL : L ≤ RingHom.ker φ.toRingHom := by
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    change φ f = 0
    simp [φ, f, x]
  intro hz
  have hd := (sup_le hI hL) (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  change φ (x 0) = 0 at hd
  have he : (ε : DualNumber ℚ) = 0 := by simpa [φ, x] using hd
  simpa using congrArg TrivSqZeroExt.snd he

/-- In the quotient, multiplication on the class of the center depends only
on the constant coefficient. -/
lemma q11 (p : R) :
    Ideal.Quotient.mk J p * z 0 = Ideal.Quotient.mk J (C (constantCoeff p)) * z 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, add_mul, hp, hq]
  | mul_X p i _ =>
    simp only [map_mul, mul_assoc, constantCoeff_X, mul_zero, map_zero, zero_mul]
    change Ideal.Quotient.mk J p * (z i * z 0) = 0
    rw [q9, mul_zero]

lemma q12 : m ∈ associatedPrimes R (R ⧸ J) := by
  have hm : m.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ (fun a => ⟨C a, by simp⟩)
  apply isAssociatedPrime_iff.mpr
  refine ⟨hm.isPrime, z 0, hm.eq_of_le ?_ ?_⟩
  · intro ht
    have h : (1 : R) ∈ (⊥ : Submodule R (R ⧸ J)).colon {z 0} := ht ▸ Submodule.mem_top
    simp [Submodule.mem_colon_singleton, q10] at h
  · intro p hp
    change constantCoeff p = 0 at hp
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot, Algebra.smul_def]
    change Ideal.Quotient.mk J p * z 0 = 0
    simp [q11 p, hp]

/-- Restriction to the coordinate plane indexed by one side of the graph. -/
noncomputable def proj (b : Bool) : R →ₐ[ℚ] R :=
  aeval (fun i => if q1 i = b then x i else 0)

@[simp] lemma q13 (b : Bool) (i : V) :
    proj b (x i) = if q1 i = b then x i else 0 := by simp [proj, x]

lemma q14 (b : Bool) : I ≤ RingHom.ker (proj b).toRingHom := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i, j, hij, rfl⟩
  change proj b (x i * x j) = 0
  change q1 i ≠ q1 j at hij
  by_cases hi : q1 i = b
  · have hj : q1 j ≠ b := fun h => hij (hi.trans h.symm)
    simp [hi, hj]
  · simp [hi]

/-- A variable kills every monomial involving the opposite side modulo I. -/
lemma q15 (p : R) (i : V) :
    Ideal.Quotient.mk I p * Ideal.Quotient.mk I (x i) =
    Ideal.Quotient.mk I (proj (q1 i) p) * Ideal.Quotient.mk I (x i) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, add_mul, hp, hq]
  | mul_X p j hp =>
    change Ideal.Quotient.mk I (p * x j) * _ = Ideal.Quotient.mk I (proj (q1 i) (p * x j)) * _
    by_cases hj : q1 j = q1 i
    · simp only [map_mul, q13, if_pos hj]
      linear_combination Ideal.Quotient.mk I (x j) * hp
    · simp only [map_mul, q13, if_neg hj, map_zero, mul_zero, zero_mul, mul_assoc, q6 hj]

lemma q16 (p : R) :
    Ideal.Quotient.mk I p + Ideal.Quotient.mk I (C (constantCoeff p)) =
      Ideal.Quotient.mk I (proj true p) + Ideal.Quotient.mk I (proj false p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add]; linear_combination hp + hq
  | mul_X p i _ =>
    have h := q15 p i
    change Ideal.Quotient.mk I (p * x i) + _ = _ + _
    cases hi : q1 i <;>
      simp [map_mul, q13, x, hi] at h ⊢ <;> exact h

lemma q17 (p : R) : constantCoeff (proj true p) = constantCoeff p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i _ =>
    change constantCoeff (proj true (p * x i)) = _
    by_cases hi : q1 i = true <;> simp [hi, x, proj]

lemma q18 {p : R} (hl : proj true p = 0) (hr : proj false p = 0) : p ∈ I := by
  have hc : constantCoeff p = 0 := by rw [← q17, hl, map_zero]
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  simpa [hl, hr, hc] using q16 p

lemma q19 {Q : Ideal R} (hQ : Q ∈ associatedPrimes R (R ⧸ I)) :
    ∃ b, Q ≤ RingHom.ker (proj b).toRingHom := by
  obtain ⟨hprime, t, ht⟩ := isAssociatedPrime_iff.mp hQ
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective t
  have hp : p ∉ I := by
    intro h
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr h, Submodule.colon_singleton_zero] at ht
    exact hprime.ne_top ht
  have hb : ∃ b, proj b p ≠ 0 := by
    by_contra! hn
    exact hp (q18 (hn true) (hn false))
  obtain ⟨b, hb⟩ := hb
  refine ⟨b, fun y hy => ?_⟩
  rw [ht, Submodule.mem_colon_singleton, Submodule.mem_bot] at hy
  change Ideal.Quotient.mk I (y * p) = 0 at hy
  have h := q14 b (Ideal.Quotient.eq_zero_iff_mem.mp hy)
  change proj b (y * p) = 0 at h
  exact (mul_eq_zero.mp ((map_mul _ _ _).symm.trans h)).resolve_right hb

/-- On either plane the star vanishes at an explicit non-origin point. -/
def q20 (b : Bool) : V → ℚ :=
  if b then ![0, 1, 0, 0] else ![0, 0, 1, -1]

lemma q21 (b : Bool) (p : R) : eval (q20 b) (proj b p) = eval (q20 b) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    change eval (q20 b) (proj b (p * x i)) = _
    cases b <;> fin_cases i <;> simp_all [proj, x, q1, q20]

lemma q22 {Q : Ideal R} (hQ : Q ∈ associatedPrimes R (R ⧸ I)) :
    m ≠ Q ⊔ L := by
  obtain ⟨b, hb⟩ := q19 hQ
  let e := eval (q20 b)
  have heQ : Q ≤ RingHom.ker e := by
    intro p hp
    have h : proj b p = 0 := hb hp
    change eval (q20 b) p = 0
    rw [← q21 b p, h, map_zero]
  have heL : L ≤ RingHom.ker e := by
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    change eval (q20 b) f = 0
    simp only [f, x, map_add, eval_X]
    cases b with
    | false => change (0 + 1 + (-1) : ℚ) = 0; norm_num
    | true => change (0 + 0 + 0 : ℚ) = 0; norm_num
  intro h
  have hm : m ≤ RingHom.ker e := h ▸ sup_le heQ heL
  have vanish (i : V) : q20 b i = 0 := by
    have hv : x i ∈ m := by change constantCoeff (x i) = 0; simp [x]
    simpa [e, x, RingHom.mem_ker] using hm hv
  cases b with
  | false => exact (one_ne_zero : (1 : ℚ) ≠ 0) (vanish 2)
  | true => exact (one_ne_zero : (1 : ℚ) ≠ 0) (vanish 1)


open OMA.S_arxiv_2606_15125 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2606_15125.main) := by
  intro claim
  have hs (i : Fin 1) : IsStar q2 (0 : V) (q3 i) := by
    refine ⟨by simp [q3], ?_⟩
    intro j hj
    change q1 0 ≠ q1 j at hj
    fin_cases j <;> simp_all [q1, q3]
  have hd : Pairwise fun i j : Fin 1 => Disjoint (q3 i) (q3 j) :=
    fun i j hij => (hij (Subsingleton.elim i j)).elim
  have equivalence := claim ℚ V q2 1 (fun _ => 0) q3 hs hd m
  rw [q4] at equivalence
  obtain ⟨Q, hQ, h⟩ := equivalence.mp q12
  exact q22 hQ h
