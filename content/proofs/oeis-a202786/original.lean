import OMAStatements.S_oeis_a202786

-- Problem: A202786: Number of 4 X 4 0..n arrays with row and column sums equal.
-- Upstream: formal-conjectures statements/oeis-a202786.lean:0 (declaration OMA.S_oeis_a202786.main)
-- Credit: @rgoldman73-dev

namespace OMA.P_oeis_a202786

open OMA.S_oeis_a202786 Finset

/-! ## Section 1: Multivariate Polynomiality, Faulhaber Sums, and Interpolation -/

/-- A function `(Fin k → ℕ) → ℚ` is a polynomial of total degree at most `d`. -/
def IsPoly (k d : ℕ) (f : (Fin k → ℕ) → ℚ) : Prop :=
  ∃ p : MvPolynomial (Fin k) ℚ, p.totalDegree ≤ d ∧
    ∀ x : Fin k → ℕ, f x = MvPolynomial.eval (fun i => (x i : ℚ)) p

private lemma IsPoly.mono {k d₁ d₂ : ℕ} {f : (Fin k → ℕ) → ℚ}
    (h : IsPoly k d₁ f) (hle : d₁ ≤ d₂) : IsPoly k d₂ f := by
  rcases h with ⟨p, hd, hp⟩
  exact ⟨p, le_trans hd hle, hp⟩

private lemma IsPoly.const (k d : ℕ) (c : ℚ) : IsPoly k d (fun _ => c) := by
  refine ⟨MvPolynomial.C c, ?_, fun _ => by simp⟩
  rw [MvPolynomial.totalDegree_C]
  exact Nat.zero_le d

private lemma IsPoly.var (k : ℕ) (i : Fin k) : IsPoly k 1 (fun x => (x i : ℚ)) := by
  refine ⟨MvPolynomial.X i, ?_, fun _ => by simp⟩
  exact le_of_eq (MvPolynomial.totalDegree_X i)

private lemma IsPoly.add {k d : ℕ} {f g : (Fin k → ℕ) → ℚ}
    (hf : IsPoly k d f) (hg : IsPoly k d g) : IsPoly k d (fun x => f x + g x) := by
  rcases hf with ⟨p, hp, hfp⟩
  rcases hg with ⟨q, hq, hgq⟩
  refine ⟨p + q, le_trans (MvPolynomial.totalDegree_add p q) (max_le hp hq), fun x => ?_⟩
  simp [hfp x, hgq x]

private lemma IsPoly.sub {k d : ℕ} {f g : (Fin k → ℕ) → ℚ}
    (hf : IsPoly k d f) (hg : IsPoly k d g) : IsPoly k d (fun x => f x - g x) := by
  rcases hf with ⟨p, hp, hfp⟩
  rcases hg with ⟨q, hq, hgq⟩
  refine ⟨p - q, le_trans (MvPolynomial.totalDegree_sub p q) (max_le hp hq), fun x => ?_⟩
  simp [hfp x, hgq x]

private lemma IsPoly.neg {k d : ℕ} {f : (Fin k → ℕ) → ℚ}
    (hf : IsPoly k d f) : IsPoly k d (fun x => -f x) := by
  rcases hf with ⟨p, hp, hfp⟩
  refine ⟨-p, by rwa [MvPolynomial.totalDegree_neg], fun x => by simp [hfp x]⟩

private lemma IsPoly.smul {k d : ℕ} (c : ℚ) {f : (Fin k → ℕ) → ℚ}
    (hf : IsPoly k d f) : IsPoly k d (fun x => c * f x) := by
  rcases hf with ⟨p, hp, hfp⟩
  refine ⟨MvPolynomial.C c * p, ?_, fun x => by simp [hfp x]⟩
  calc (MvPolynomial.C c * p).totalDegree
      ≤ (MvPolynomial.C c).totalDegree + p.totalDegree := MvPolynomial.totalDegree_mul _ _
    _ = 0 + p.totalDegree := by rw [MvPolynomial.totalDegree_C]
    _ = p.totalDegree := zero_add _
    _ ≤ d := hp

private lemma IsPoly.mul {k d₁ d₂ : ℕ} {f g : (Fin k → ℕ) → ℚ}
    (hf : IsPoly k d₁ f) (hg : IsPoly k d₂ g) :
    IsPoly k (d₁ + d₂) (fun x => f x * g x) := by
  rcases hf with ⟨p, hp, hfp⟩
  rcases hg with ⟨q, hq, hgq⟩
  refine ⟨p * q, le_trans (MvPolynomial.totalDegree_mul p q) (Nat.add_le_add hp hq), fun x => ?_⟩
  simp [hfp x, hgq x]

private lemma IsPoly.finset_sum {ι : Type*} (s : Finset ι) {k d : ℕ}
    (f : ι → (Fin k → ℕ) → ℚ) (hf : ∀ i ∈ s, IsPoly k d (f i)) :
    IsPoly k d (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using IsPoly.const k d 0
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = (fun x => f a x + ∑ i ∈ s, f i x) := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact h1.add h2

private lemma IsPoly.congr {k d : ℕ} {f g : (Fin k → ℕ) → ℚ}
    (hf : IsPoly k d f) (h : ∀ x, f x = g x) : IsPoly k d g := by
  rcases hf with ⟨p, hp, hfp⟩
  exact ⟨p, hp, fun x => (h x).symm ▸ hfp x⟩

/-- Substituting degree-1 polynomials into a degree-`d` polynomial preserves degree `≤ d`. -/
private lemma totalDegree_eval₂_le_of_le_one {σ τ : Type*} [Fintype σ]
    (f : σ → MvPolynomial τ ℚ) (hf : ∀ i, (f i).totalDegree ≤ 1)
    (p : MvPolynomial σ ℚ) : (MvPolynomial.eval₂ MvPolynomial.C f p).totalDegree ≤ p.totalDegree := by
  classical
  rw [MvPolynomial.eval₂_eq']
  calc (∑ s ∈ p.support, MvPolynomial.C (p.coeff s) * ∏ i : σ, (f i) ^ (s i)).totalDegree
      ≤ p.support.sup (fun s => (MvPolynomial.C (p.coeff s) * ∏ i : σ, (f i) ^ (s i)).totalDegree) :=
          MvPolynomial.totalDegree_finsetSum _ _
    _ ≤ p.totalDegree := by
          rw [Finset.sup_le_iff]
          intro s hs
          have h1 : (MvPolynomial.C (p.coeff s) * ∏ i : σ, (f i) ^ (s i)).totalDegree ≤
              (∏ i : σ, (f i) ^ (s i)).totalDegree := by
            calc _ ≤ (MvPolynomial.C (p.coeff s)).totalDegree + (∏ i : σ, (f i) ^ (s i)).totalDegree :=
                  MvPolynomial.totalDegree_mul _ _
              _ = (∏ i : σ, (f i) ^ (s i)).totalDegree := by rw [MvPolynomial.totalDegree_C, zero_add]
          have h2 : (∏ i : σ, (f i) ^ (s i)).totalDegree ≤ s.sum (fun _ e => e) := by
            rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
            calc (∏ i : σ, (f i) ^ (s i)).totalDegree
                ≤ ∑ i : σ, ((f i) ^ (s i)).totalDegree :=
                  MvPolynomial.totalDegree_finsetProd _ _
              _ ≤ ∑ i : σ, s i * (f i).totalDegree := by
                  apply Finset.sum_le_sum; intro i _; exact MvPolynomial.totalDegree_pow _ _
              _ ≤ ∑ i : σ, s i := by
                  apply Finset.sum_le_sum; intro i _
                  calc s i * (f i).totalDegree ≤ s i * 1 := Nat.mul_le_mul_left _ (hf i)
                    _ = s i := mul_one _
          exact le_trans (le_trans h1 h2) (MvPolynomial.le_totalDegree hs)

private lemma eval_eval₂_C {σ τ : Type*} (q : σ → MvPolynomial τ ℚ) (v : τ → ℚ)
    (p : MvPolynomial σ ℚ) :
    MvPolynomial.eval v (MvPolynomial.eval₂ MvPolynomial.C q p) =
      MvPolynomial.eval (fun i => MvPolynomial.eval v (q i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p1 p2 ih1 ih2 => simp [MvPolynomial.eval₂_add, ih1, ih2]
  | mul_X p1 i ih => simp [MvPolynomial.eval₂_mul, ih]

private lemma IsPoly.comp_linear {k m d : ℕ} {f : (Fin m → ℕ) → ℚ}
    (hf : IsPoly m d f) (g : Fin m → (Fin k → ℕ) → ℕ)
    (hg : ∀ i, IsPoly k 1 (fun x => (g i x : ℚ))) :
    IsPoly k d (fun x => f (fun i => g i x)) := by
  classical
  rcases hf with ⟨p, hp, hfp⟩
  choose q hq hgq using hg
  refine ⟨MvPolynomial.eval₂ MvPolynomial.C q p,
    le_trans (totalDegree_eval₂_le_of_le_one q hq p) hp, fun x => ?_⟩
  dsimp only
  rw [hfp, eval_eval₂_C]
  congr 2
  funext i
  exact hgq i x

/-- Classical Faulhaber polynomial: `∑ t ∈ range m, t^r` is a polynomial in `m` of degree `≤ r + 1`. -/
private lemma exists_faulhaber (r : ℕ) :
    ∃ P : Polynomial ℚ, P.natDegree ≤ r + 1 ∧
      ∀ m : ℕ, (∑ t ∈ Finset.range m, (t : ℚ) ^ r) = P.eval (m : ℚ) := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    -- Use (t + 1)^(r + 1) - t^(r + 1) = ∑ j ∈ range (r + 1), C(r+1, j) * t^j
    choose Q hQdeg hQeval using fun j (hj : j < r) => ih j hj
    let sumLower : Polynomial ℚ :=
      ∑ j ∈ (Finset.range r).attach,
        Polynomial.C ((Nat.choose (r + 1) j.val : ℚ)) * Q j.val (Finset.mem_range.mp j.prop)
    let P : Polynomial ℚ :=
      Polynomial.C ((1 : ℚ) / ((r + 1 : ℕ) : ℚ)) * (Polynomial.X ^ (r + 1) - sumLower)
    refine ⟨P, ?_, ?_⟩
    · have hsum_deg : sumLower.natDegree ≤ r := by
        apply Polynomial.natDegree_sum_le_of_forall_le
        intro j _
        calc (Polynomial.C ((Nat.choose (r + 1) j.val : ℚ)) * Q j.val _).natDegree
            ≤ (Polynomial.C _).natDegree + (Q j.val _).natDegree := Polynomial.natDegree_mul_le
          _ ≤ 0 + (j.val + 1) := by rw [Polynomial.natDegree_C]; exact Nat.add_le_add_left (hQdeg _ _) 0
          _ ≤ r := by have := Finset.mem_range.mp j.prop; omega
      have hsub_deg : (Polynomial.X ^ (r + 1) - sumLower).natDegree ≤ r + 1 := by
        refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (le_trans hsum_deg (Nat.le_succ r)))
        simp
      calc P.natDegree
          ≤ (Polynomial.C ((1 : ℚ) / ((r + 1 : ℕ) : ℚ))).natDegree +
              (Polynomial.X ^ (r + 1) - sumLower).natDegree := Polynomial.natDegree_mul_le
        _ ≤ 0 + (r + 1) := by rw [Polynomial.natDegree_C]; exact Nat.add_le_add_left hsub_deg 0
        _ = r + 1 := zero_add _
    · intro m
      have htel : (m : ℚ) ^ (r + 1) =
          ∑ t ∈ Finset.range m, (((t + 1 : ℕ) : ℚ) ^ (r + 1) - (t : ℚ) ^ (r + 1)) := by
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ, ← ihm]
          ring
      have hbin : ∀ t : ℕ, (((t + 1 : ℕ) : ℚ) ^ (r + 1) - (t : ℚ) ^ (r + 1)) =
          ((r + 1 : ℕ) : ℚ) * (t : ℚ) ^ r +
            ∑ j ∈ Finset.range r, (Nat.choose (r + 1) j : ℚ) * (t : ℚ) ^ j := by
        intro t
        have h1 : (((t + 1 : ℕ) : ℚ) ^ (r + 1)) = ((t : ℚ) + 1) ^ (r + 1) := by push_cast; rfl
        rw [h1, add_pow]
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, Nat.choose_succ_self_right]
        ring
      have hsum_eq : (m : ℚ) ^ (r + 1) =
          ((r + 1 : ℕ) : ℚ) * (∑ t ∈ Finset.range m, (t : ℚ) ^ r) +
            ∑ j ∈ Finset.range r, (Nat.choose (r + 1) j : ℚ) * (∑ t ∈ Finset.range m, (t : ℚ) ^ j) := by
        rw [htel]
        simp_rw [hbin]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        rw [← Finset.mul_sum]
      have heval_lower : sumLower.eval (m : ℚ) =
          ∑ j ∈ Finset.range r, (Nat.choose (r + 1) j : ℚ) * (∑ t ∈ Finset.range m, (t : ℚ) ^ j) := by
        simp only [sumLower, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
        rw [← Finset.sum_attach (Finset.range r)]
        apply Finset.sum_congr rfl
        intro j _
        rw [hQeval j.val (Finset.mem_range.mp j.prop) m]
      have hr0 : ((r + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      simp only [P, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, heval_lower]
      rw [hsum_eq]
      field_simp [hr0]
      ring

private lemma IsPoly.sum_range {k d : ℕ} {f : (Fin (k + 1) → ℕ) → ℚ}
    (hf : IsPoly (k + 1) d f) (M : (Fin k → ℕ) → ℕ)
    (hM : IsPoly k 1 (fun x => (M x : ℚ))) :
    IsPoly k (d + 1) (fun x => ∑ t ∈ Finset.range (M x), f (Fin.cons t x)) := by
  classical
  rcases hf with ⟨p, hp, hfp⟩
  rcases hM with ⟨qM, hqM, hMq⟩
  -- Expand p as sum of monomials
  have hrewrite : ∀ x : Fin k → ℕ,
      (∑ t ∈ Finset.range (M x), f (Fin.cons t x)) =
        ∑ s ∈ p.support,
          (p.coeff s * ∏ i : Fin k, (x i : ℚ) ^ (s i.succ)) *
            (∑ t ∈ Finset.range (M x), (t : ℚ) ^ (s 0)) := by
    intro x
    have hpt : ∀ t : ℕ, f (Fin.cons t x) =
        ∑ s ∈ p.support, (p.coeff s * ∏ i : Fin k, (x i : ℚ) ^ (s i.succ)) * (t : ℚ) ^ (s 0) := by
      intro t
      rw [hfp, MvPolynomial.eval_eq']
      apply Finset.sum_congr rfl
      intro s _
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      ring
    simp_rw [hpt]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    rw [← Finset.mul_sum]
  refine IsPoly.congr ?_ (fun x => (hrewrite x).symm)
  apply IsPoly.finset_sum p.support
  intro s hs
  have hs_le : s 0 + ∑ i : Fin k, s i.succ ≤ d := by
    have h1 : s.sum (fun _ e => e) ≤ d := le_trans (MvPolynomial.le_totalDegree hs) hp
    have h2 : s.sum (fun _ e => e) = ∑ i : Fin (k + 1), s i := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    rw [h2, Fin.sum_univ_succ] at h1
    exact h1
  -- First factor has degree ≤ ∑ i, s i.succ
  have hfac1 : IsPoly k (∑ i : Fin k, s i.succ)
      (fun x => p.coeff s * ∏ i : Fin k, (x i : ℚ) ^ (s i.succ)) := by
    refine ⟨MvPolynomial.C (p.coeff s) * ∏ i : Fin k, (MvPolynomial.X i) ^ (s i.succ), ?_,
      fun x => by simp⟩
    calc (MvPolynomial.C (p.coeff s) * ∏ i : Fin k, (MvPolynomial.X i) ^ (s i.succ)).totalDegree
        ≤ (MvPolynomial.C (p.coeff s)).totalDegree +
            (∏ i : Fin k, (MvPolynomial.X i) ^ (s i.succ)).totalDegree := MvPolynomial.totalDegree_mul _ _
      _ = (∏ i : Fin k, (MvPolynomial.X i) ^ (s i.succ)).totalDegree := by
            rw [MvPolynomial.totalDegree_C, zero_add]
      _ ≤ ∑ i : Fin k, ((MvPolynomial.X i : MvPolynomial (Fin k) ℚ) ^ (s i.succ)).totalDegree :=
            MvPolynomial.totalDegree_finsetProd _ _
      _ ≤ ∑ i : Fin k, s i.succ := by
            apply Finset.sum_le_sum; intro i _
            calc ((MvPolynomial.X i : MvPolynomial (Fin k) ℚ) ^ (s i.succ)).totalDegree
                ≤ s i.succ * (MvPolynomial.X i : MvPolynomial (Fin k) ℚ).totalDegree :=
                  MvPolynomial.totalDegree_pow _ _
              _ ≤ s i.succ * 1 := Nat.mul_le_mul_left _ (le_of_eq (MvPolynomial.totalDegree_X i))
              _ = s i.succ := mul_one _
  -- Second factor: Faulhaber polynomial evaluated at qM has degree ≤ s 0 + 1
  obtain ⟨P, hPdeg, hPeval⟩ := exists_faulhaber (s 0)
  have hfac2 : IsPoly k (s 0 + 1) (fun x => ∑ t ∈ Finset.range (M x), (t : ℚ) ^ (s 0)) := by
    refine ⟨Polynomial.aeval qM P, ?_, fun x => ?_⟩
    · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
      refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
      rw [Finset.sup_le_iff]
      intro j hj
      rw [Finset.mem_range] at hj
      calc (MvPolynomial.C (P.coeff j) * qM ^ j).totalDegree
          ≤ (MvPolynomial.C (P.coeff j)).totalDegree + (qM ^ j).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ = (qM ^ j).totalDegree := by rw [MvPolynomial.totalDegree_C, zero_add]
        _ ≤ j * qM.totalDegree := MvPolynomial.totalDegree_pow _ _
        _ ≤ j * 1 := Nat.mul_le_mul_left _ hqM
        _ = j := mul_one _
        _ ≤ P.natDegree := by omega
        _ ≤ s 0 + 1 := hPdeg
    · dsimp only
      have hMx : (M x : ℚ) = MvPolynomial.eval (fun i => (x i : ℚ)) qM := hMq x
      rw [hPeval (M x), hMx]
      have : ∀ (Q : Polynomial ℚ) (r : MvPolynomial (Fin k) ℚ) (v : Fin k → ℚ),
          MvPolynomial.eval v (Polynomial.aeval r Q) = Q.eval (MvPolynomial.eval v r) := by
        intro Q r v
        induction Q using Polynomial.induction_on' with
        | add p1 p2 ih1 ih2 => simp [ih1, ih2]
        | monomial n a => simp
      exact (this P qM _).symm
  exact (hfac1.mul hfac2).mono (by omega)

private lemma IsPoly.sum_Icc {k d : ℕ} {f : (Fin (k + 1) → ℕ) → ℚ}
    (hf : IsPoly (k + 1) d f) (L U : (Fin k → ℕ) → ℕ)
    (hL : IsPoly k 1 (fun x => (L x : ℚ)))
    (hU : IsPoly k 1 (fun x => (U x : ℚ)))
    (hle : ∀ x, L x ≤ U x + 1) :
    IsPoly k (d + 1) (fun x => ∑ t ∈ Finset.Icc (L x) (U x), f (Fin.cons t x)) := by
  have hshift : ∀ x : Fin k → ℕ,
      (∑ t ∈ Finset.Icc (L x) (U x), f (Fin.cons t x)) =
        ∑ s ∈ Finset.range (U x + 1 - L x), f (Fin.cons (L x + s) x) := by
    intro x
    refine Finset.sum_bij (fun t _ => t - L x) ?_ ?_ ?_ ?_
    · intro t ht; rw [Finset.mem_Icc] at ht; rw [Finset.mem_range]; omega
    · intro t1 ht1 t2 ht2 hEq; rw [Finset.mem_Icc] at ht1 ht2; omega
    · intro s hs; rw [Finset.mem_range] at hs
      refine ⟨L x + s, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro t ht; rw [Finset.mem_Icc] at ht
      have : L x + (t - L x) = t := by omega
      rw [this]
  refine IsPoly.congr ?_ (fun x => (hshift x).symm)
  have hf' : IsPoly (k + 1) d (fun y : Fin (k + 1) → ℕ =>
      f (Fin.cons (L (fun i => y i.succ) + y 0) (fun i => y i.succ))) := by
    refine hf.comp_linear
      (fun j (y : Fin (k + 1) → ℕ) => Fin.cases (L (fun i => y i.succ) + y 0) (fun i => y i.succ) j)
      (fun j => ?_)
    refine Fin.cases ?_ ?_ j
    · simp only [Fin.cases_zero, Nat.cast_add]
      have hL' : IsPoly (k + 1) 1 (fun y : Fin (k + 1) → ℕ => (L (fun i => y i.succ) : ℚ)) :=
        hL.comp_linear (fun i y => y i.succ) (fun i => IsPoly.var (k + 1) i.succ)
      exact hL'.add (IsPoly.var (k + 1) 0)
    · intro i
      simpa using IsPoly.var (k + 1) i.succ
  have hM : IsPoly k 1 (fun x => ((U x + 1 - L x : ℕ) : ℚ)) := by
    have h1 := ((hU.add (IsPoly.const k 1 1)).sub hL)
    refine h1.congr (fun x => ?_)
    have hle' := hle x
    rw [Nat.cast_sub hle', Nat.cast_add, Nat.cast_one]
  simpa using hf'.sum_range (fun x => U x + 1 - L x) hM

/-- 3D nested box `Finset (ℕ × ℕ × ℕ)`. -/
def box3Set (L0 U0 : ℕ) (L1 U1 : ℕ → ℕ) (L2 U2 : ℕ → ℕ → ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.Icc L0 U0).biUnion fun a =>
    (Finset.Icc (L1 a) (U1 a)).biUnion fun b =>
      (Finset.Icc (L2 a b) (U2 a b)).image fun c => (a, b, c)

private lemma mem_box3Set {L0 U0 : ℕ} {L1 U1 : ℕ → ℕ} {L2 U2 : ℕ → ℕ → ℕ} {a b c : ℕ} :
    (a, b, c) ∈ box3Set L0 U0 L1 U1 L2 U2 ↔
      L0 ≤ a ∧ a ≤ U0 ∧ L1 a ≤ b ∧ b ≤ U1 a ∧ L2 a b ≤ c ∧ c ≤ U2 a b := by
  simp only [box3Set, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨a', ha', b', hb', c', hc', rfl, rfl, rfl⟩
    exact ⟨ha'.1, ha'.2, hb'.1, hb'.2, hc'.1, hc'.2⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨a, ⟨h1, h2⟩, b, ⟨h3, h4⟩, c, ⟨h5, h6⟩, rfl, rfl, rfl⟩

private lemma sum_box3Set {R : Type*} [AddCommMonoid R]
    (L0 U0 : ℕ) (L1 U1 : ℕ → ℕ) (L2 U2 : ℕ → ℕ → ℕ) (g : ℕ → ℕ → ℕ → R) :
    (∑ p ∈ box3Set L0 U0 L1 U1 L2 U2, g p.1 p.2.1 p.2.2) =
      ∑ a ∈ Finset.Icc L0 U0, ∑ b ∈ Finset.Icc (L1 a) (U1 a),
        ∑ c ∈ Finset.Icc (L2 a b) (U2 a b), g a b c := by
  unfold box3Set
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_biUnion]
    · apply Finset.sum_congr rfl; intro b _
      rw [Finset.sum_image]
      intro c1 _ c2 _ h; exact (Prod.mk.inj (Prod.mk.inj h).2).2
    · intro b1 _ b2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro ⟨a', b', c'⟩ h1 h2
      simp only [Finset.mem_image, Prod.mk.injEq] at h1 h2
      rcases h1 with ⟨_, _, _, rfl, _⟩
      rcases h2 with ⟨_, _, _, hb, _⟩
      exact hne hb.symm
  · intro a1 _ a2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    rintro ⟨a', b', c'⟩ h1 h2
    simp only [Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨_, _, _, _, rfl, _, _⟩
    rcases h2 with ⟨_, _, _, _, ha, _, _⟩
    exact hne ha.symm

/-- 1D polynomial uniqueness on `0..d`. -/
private lemma IsPoly1_eq_of_eq_on_range {d : ℕ} {f g : ℕ → ℚ}
    (hf : IsPoly 1 d (fun x => f (x 0)))
    (hg : IsPoly 1 d (fun x => g (x 0)))
    (heq : ∀ n ≤ d, f n = g n) : ∀ n : ℕ, f n = g n := by
  have hdiff : IsPoly 1 d (fun x => f (x 0) - g (x 0)) := hf.sub hg
  rcases hdiff with ⟨p, hp, hpe⟩
  let q : Polynomial ℚ := MvPolynomial.aeval (fun _ : Fin 1 => Polynomial.X) p
  have hqdeg : q.natDegree ≤ d := by
    dsimp only [q]
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro s hs
    have hC : (algebraMap ℚ (Polynomial ℚ)) (p.coeff s) = Polynomial.C (p.coeff s) := rfl
    rw [hC]
    calc (Polynomial.C (p.coeff s) * ∏ i : Fin 1, (Polynomial.X : Polynomial ℚ) ^ (s i)).natDegree
        ≤ (Polynomial.C (p.coeff s)).natDegree +
            (∏ i : Fin 1, (Polynomial.X : Polynomial ℚ) ^ (s i)).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 0 + s.sum (fun _ e => e) := by
          rw [Polynomial.natDegree_C]
          refine Nat.add_le_add_left ?_ 0
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
          calc (∏ i : Fin 1, (Polynomial.X : Polynomial ℚ) ^ (s i)).natDegree
              ≤ ∑ i : Fin 1, ((Polynomial.X : Polynomial ℚ) ^ (s i)).natDegree :=
                Polynomial.natDegree_prod_le _ _
            _ = ∑ i : Fin 1, s i := by
                apply Finset.sum_congr rfl; intro i _; exact Polynomial.natDegree_X_pow (s i)
      _ = s.sum (fun _ e => e) := zero_add _
      _ ≤ d := le_trans (MvPolynomial.le_totalDegree hs) hp
  have hqeval : ∀ n : ℕ, q.eval (n : ℚ) = f n - g n := by
    intro n
    have h1 : q.eval (n : ℚ) = MvPolynomial.eval (fun _ : Fin 1 => (n : ℚ)) p := by
      have : ∀ (r : MvPolynomial (Fin 1) ℚ),
          (MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial ℚ)) r).eval (n : ℚ) =
            MvPolynomial.eval (fun _ : Fin 1 => (n : ℚ)) r := by
        intro r
        induction r using MvPolynomial.induction_on with
        | C a => simp
        | add r1 r2 ih1 ih2 => simp [ih1, ih2]
        | mul_X r1 i ih => simp [ih]
      exact this p
    rw [h1]
    have h2 := hpe (fun _ => n)
    exact h2.symm
  have hq0 : q = 0 := by
    by_contra hne
    have hcard : (Finset.image (fun n : ℕ => (n : ℚ)) (Finset.range (d + 1))).card ≤ q.roots.card := by
      have hsub : Finset.image (fun n : ℕ => (n : ℚ)) (Finset.range (d + 1)) ⊆ q.roots.toFinset := by
        intro x hx
        rw [Finset.mem_image] at hx
        rcases hx with ⟨n, hn, rfl⟩
        rw [Finset.mem_range] at hn
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def, hqeval n]
        linarith [heq n (by omega)]
      calc (Finset.image (fun n : ℕ => (n : ℚ)) (Finset.range (d + 1))).card
          ≤ q.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ q.roots.card := Multiset.toFinset_card_le _
    have himg : (Finset.image (fun n : ℕ => (n : ℚ)) (Finset.range (d + 1))).card = d + 1 := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    have hroots : q.roots.card ≤ q.natDegree := Polynomial.card_roots' q
    omega
  intro n
  have h0 : f n - g n = 0 := by rw [← hqeval n, hq0, Polynomial.eval_zero]
  linarith

/-- 2D polynomial uniqueness on the square `0..d × 0..d` (actually `a ≤ d, b ≤ d`). -/
private lemma IsPoly2_eq_of_eq_on_square {d : ℕ} {f g : ℕ → ℕ → ℚ}
    (hf : IsPoly 2 d (fun x => f (x 0) (x 1)))
    (hg : IsPoly 2 d (fun x => g (x 0) (x 1)))
    (heq : ∀ a ≤ d, ∀ b ≤ d, f a b = g a b) : ∀ a b : ℕ, f a b = g a b := by
  have hfixB : ∀ b ≤ d, ∀ a : ℕ, f a b = g a b := by
    intro b hb
    apply IsPoly1_eq_of_eq_on_range (d := d)
    · exact hf.comp_linear (fun i x => Fin.cases (x 0) (fun _ => b) i)
        (fun i => Fin.cases (IsPoly.var 1 0) (fun _ => IsPoly.const 1 1 (b : ℚ)) i)
    · exact hg.comp_linear (fun i x => Fin.cases (x 0) (fun _ => b) i)
        (fun i => Fin.cases (IsPoly.var 1 0) (fun _ => IsPoly.const 1 1 (b : ℚ)) i)
    · intro a ha; exact heq a ha b hb
  intro a
  apply IsPoly1_eq_of_eq_on_range (d := d)
  · exact hf.comp_linear (fun i x => Fin.cases a (fun _ => x 0) i)
      (fun i => Fin.cases (IsPoly.const 1 1 (a : ℚ)) (fun _ => by simpa using IsPoly.var 1 0) i)
  · exact hg.comp_linear (fun i x => Fin.cases a (fun _ => x 0) i)
      (fun i => Fin.cases (IsPoly.const 1 1 (a : ℚ)) (fun _ => by simpa using IsPoly.var 1 0) i)
  · intro b hb; exact hfixB b hb a

/-! ## Section 2: `2 × 4` Inclusion-Exclusion and `4 × 4` Matrix Decomposition -/

/-- Cubic polynomial `(x + 1)(x + 2)(x + 3) / 6` over `ℤ`. -/
def p3 (x : ℤ) : ℤ := (x + 1) * (x + 2) * (x + 3) / 6

/-- Clamped cubic `p3 x` for `x ≥ 0` and `0` for `x < 0`. -/
def b3 (x : ℤ) : ℤ := if 0 ≤ x then p3 x else 0

private lemma p3_eq_rat (x : ℤ) :
    (p3 x : ℚ) = ((x : ℚ) + 1) * ((x : ℚ) + 2) * ((x : ℚ) + 3) / 6 := by
  have hdvd : (6 : ℤ) ∣ (x + 1) * (x + 2) * (x + 3) := by
    have h2 : (2 : ℤ) ∣ (x + 1) * (x + 2) := by
      rcases Int.even_or_odd (x + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k * (x + 2), by linear_combination (x + 2) * hk⟩
      · exact ⟨(x + 1) * (k + 1), by linear_combination (x + 1) * hk⟩
    have h3 : (3 : ℤ) ∣ (x + 1) * (x + 2) * (x + 3) := by
      have hmod := Int.emod_nonneg (x + 1) (by omega : (3 : ℤ) ≠ 0)
      have hlt := Int.emod_lt_of_pos (x + 1) (by omega : (0 : ℤ) < 3)
      have hdiv := Int.mul_ediv_add_emod (x + 1) 3
      set q := (x + 1) / 3
      set r := (x + 1) % 3
      have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases hr with hr | hr | hr
      · exact ⟨q * (x + 2) * (x + 3), by linear_combination -(x + 2) * (x + 3) * hdiv + (x + 2) * (x + 3) * hr⟩
      · exact ⟨(x + 1) * (x + 2) * (q + 1), by linear_combination -(x + 1) * (x + 2) * hdiv + (x + 1) * (x + 2) * hr⟩
      · exact ⟨(x + 1) * (q + 1) * (x + 3), by linear_combination -(x + 1) * (x + 3) * hdiv + (x + 1) * (x + 3) * hr⟩
    rcases h2 with ⟨a, ha⟩
    rcases h3 with ⟨b, hb⟩
    refine ⟨a * (x + 3) - b, ?_⟩
    linear_combination 3 * (x + 3) * ha - 2 * hb
  unfold p3
  rcases hdvd with ⟨k, hk⟩
  rw [hk, Int.mul_ediv_cancel_left k (by omega : (6 : ℤ) ≠ 0)]
  have hkq : ((6 * k : ℤ) : ℚ) = ((x : ℚ) + 1) * ((x : ℚ) + 2) * ((x : ℚ) + 3) := by
    exact_mod_cast hk.symm
  push_cast at hkq
  linarith

private lemma b3_eq_p3_of_ge_neg3 {x : ℤ} (hx : -3 ≤ x) : b3 x = p3 x := by
  unfold b3
  by_cases h : 0 ≤ x
  · simp [h]
  · simp only [h, ↓reduceIte]
    have hx3 : x = -1 ∨ x = -2 ∨ x = -3 := by omega
    rcases hx3 with rfl | rfl | rfl <;> decide

/-- Number of `4`-tuples of naturals summing to `t` equals `p3 t`. -/
private lemma card_fin4_sum_eq (t : ℕ) :
    (Nat.card { u : Fin 4 → ℕ // ∑ j : Fin 4, u j = t } : ℤ) = p3 t := by
  have hfin : ∀ k : ℕ, Finite { u : Fin 4 → ℕ // ∑ j : Fin 4, u j = k } := fun k =>
    Finite.of_injective (fun u => fun j : Fin 4 => (⟨u.val j, by
      have := Finset.single_le_sum (f := u.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      have := u.prop; omega⟩ : Fin (k + 1)))
      (fun u1 u2 h => Subtype.ext (funext fun j => congrArg Fin.val (congrFun h j)))
  have hcard : Nat.card { u : Fin 4 → ℕ // ∑ j : Fin 4, u j = t } =
      ∑ a ∈ Finset.range (t + 1), ∑ b ∈ Finset.range (t + 1 - a), (t + 1 - a - b) := by
    let S := (Finset.range (t + 1)).biUnion fun a =>
      (Finset.range (t + 1 - a)).biUnion fun b =>
        (Finset.range (t + 1 - a - b)).image fun c => (a, b, c)
    have hbij : { u : Fin 4 → ℕ // ∑ j : Fin 4, u j = t } ≃ S :=
      { toFun := fun u =>
          ⟨(u.val 0, u.val 1, u.val 2), by
            have hs := u.prop
            rw [Fin.sum_univ_four] at hs
            simp only [S, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
            exact ⟨u.val 0, by omega, u.val 1, by omega, u.val 2, by omega, rfl, rfl, rfl⟩⟩
        invFun := fun q =>
          ⟨![q.val.1, q.val.2.1, q.val.2.2, t - q.val.1 - q.val.2.1 - q.val.2.2], by
            have hq := q.prop
            simp only [S, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hq
            rcases hq with ⟨a, ha, b, hb, c, hc, heq⟩
            have h1 : a = q.val.1 := congrArg Prod.fst heq
            have h2 : b = q.val.2.1 := congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) heq
            have h3 : c = q.val.2.2 := congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) heq
            rw [Fin.sum_univ_four]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            omega⟩
        left_inv := fun u => by
          apply Subtype.ext; funext j
          have hs := u.prop; rw [Fin.sum_univ_four] at hs
          fin_cases j
          · simp
          · simp
          · simp
          · simp; omega
        right_inv := fun q => by
          apply Subtype.ext; rfl }
    rw [Nat.card_congr hbij, Nat.card_eq_fintype_card, Fintype.card_coe]
    unfold S
    rw [Finset.card_biUnion]
    · apply Finset.sum_congr rfl; intro a _
      rw [Finset.card_biUnion]
      · apply Finset.sum_congr rfl; intro b _
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2),
          Finset.card_range]
      · intro b1 _ b2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; rintro ⟨_, _, _⟩ h1 h2
        simp only [Finset.mem_image, Prod.mk.injEq] at h1 h2
        rcases h1 with ⟨_, _, _, rfl, _⟩; rcases h2 with ⟨_, _, _, hb, _⟩
        exact hne hb.symm
    · intro a1 _ a2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; rintro ⟨_, _, _⟩ h1 h2
      simp only [Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq] at h1 h2
      rcases h1 with ⟨_, _, _, _, rfl, _, _⟩; rcases h2 with ⟨_, _, _, _, ha, _, _⟩
      exact hne ha.symm
  rw [hcard]
  -- Evaluate the explicit triple sum by induction on t
  have hval : ∀ n : ℕ,
      (6 : ℤ) * (∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1 - a), (n + 1 - a - b) : ℕ) =
        ((n : ℤ) + 1) * ((n : ℤ) + 2) * ((n : ℤ) + 3) := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      -- Sum for n+1 splits at a = 0 vs a = a' + 1
      have hsplit : (∑ a ∈ Finset.range (n + 2), ∑ b ∈ Finset.range (n + 2 - a), (n + 2 - a - b)) =
          (∑ b ∈ Finset.range (n + 2), (n + 2 - b)) +
            ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1 - a), (n + 1 - a - b) := by
        rw [Finset.sum_range_succ']
        have htail : (∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 2 - (a + 1)), (n + 2 - (a + 1) - b)) =
            ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1 - a), (n + 1 - a - b) := by
          apply Finset.sum_congr rfl; intro a _
          have : n + 2 - (a + 1) = n + 1 - a := by omega
          rw [this]
        rw [htail, Nat.sub_zero, add_comm]
      have htri : ∀ m : ℕ, 2 * (∑ b ∈ Finset.range (m + 1), (m + 1 - b)) = (m + 1) * (m + 2) := by
        intro m
        induction m with
        | zero => decide
        | succ m ihm =>
          rw [Finset.sum_range_succ']
          have : (∑ b ∈ Finset.range (m + 1), (m + 2 - (b + 1))) = ∑ b ∈ Finset.range (m + 1), (m + 1 - b) := by
            apply Finset.sum_congr rfl; intro b _; omega
          rw [this, Nat.sub_zero, mul_add, ihm]
          ring
      have htri' := htri (n + 1)
      rw [hsplit, Nat.cast_add, mul_add, ih]
      have htriZ : (2 : ℤ) * (∑ b ∈ Finset.range (n + 2), (n + 2 - b) : ℕ) = ((n : ℤ) + 2) * ((n : ℤ) + 3) := by
        exact_mod_cast htri'
      push_cast
      linarith
  have hv := hval t
  unfold p3
  omega

/-- The `2 × 4` exact inclusion-exclusion count. -/
def N24 (R0 : ℤ) (d0 d1 d2 d3 : ℤ) : ℤ :=
  let D : Fin 4 → ℤ := ![d0, d1, d2, d3]
  ∑ I : Finset (Fin 4), (-1 : ℤ) ^ I.card * b3 (R0 - ∑ j ∈ I, (D j + 1))

private lemma sum_neg_one_pow_powerset_int {α : Type*} [DecidableEq α] (S : Finset α) :
    (∑ Z ∈ S.powerset, (-1 : ℤ) ^ Z.card) = if S = ∅ then 1 else 0 := by
  induction S using Finset.induction with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have h2 : ∑ Z ∈ S.powerset, (-1 : ℤ) ^ (insert a Z).card =
            - ∑ Z ∈ S.powerset, (-1 : ℤ) ^ Z.card := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl; intro Z hZ
          have haZ : a ∉ Z := fun h => ha (Finset.mem_powerset.mp hZ h)
          rw [Finset.card_insert_of_notMem haZ, pow_succ]; ring
        rw [h2, add_neg_cancel, if_neg (Finset.insert_ne_empty a S)]
      · intro Z1 hZ1 Z2 hZ2 hEq
        have ha1 : a ∉ Z1 := fun h => ha (Finset.mem_powerset.mp hZ1 h)
        have ha2 : a ∉ Z2 := fun h => ha (Finset.mem_powerset.mp hZ2 h)
        have := congrArg (fun T => T.erase a) hEq
        simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
    · rw [Finset.disjoint_left]
      intro T hT1 hT2
      rw [Finset.mem_image] at hT2
      rcases hT2 with ⟨Z, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self a Z))

/-- Number of `u : Fin 4 → ℕ` with `∑ u = R0` and `∀ j, u j ≤ D j` equals `N24 R0`. -/
private lemma card_bounded_fin4 (R0 : ℕ) (D : Fin 4 → ℕ) :
    (Nat.card { u : Fin 4 → ℕ // (∀ j, u j ≤ D j) ∧ ∑ j : Fin 4, u j = R0 } : ℤ) =
      N24 R0 (D 0) (D 1) (D 2) (D 3) := by
  let U := { u : Fin 4 → ℕ // ∑ j : Fin 4, u j = R0 }
  have hfinU : Finite U := Finite.of_injective
    (fun u : U => fun j : Fin 4 => (⟨u.val j, by
      have := Finset.single_le_sum (f := u.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      have := u.prop; omega⟩ : Fin (R0 + 1)))
    (fun u1 u2 h => Subtype.ext (funext fun j => congrArg Fin.val (congrFun h j)))
  let _ : Fintype U := Fintype.ofFinite U
  -- For each I : Finset (Fin 4), count {u : U // ∀ j ∈ I, D j < u.val j} = b3 (R0 - ∑ j ∈ I, (D j + 1))
  have hsub_card : ∀ I : Finset (Fin 4),
      (Nat.card { u : U // ∀ j ∈ I, D j < u.val j } : ℤ) =
        b3 ((R0 : ℤ) - ∑ j ∈ I, ((D j : ℤ) + 1)) := by
    intro I
    let shift : ℕ := ∑ j ∈ I, (D j + 1)
    have hshiftZ : (shift : ℤ) = ∑ j ∈ I, ((D j : ℤ) + 1) := by simp [shift]
    rw [← hshiftZ]
    unfold b3
    by_cases hle : shift ≤ R0
    · have h0 : (0 : ℤ) ≤ (R0 : ℤ) - (shift : ℤ) := by omega
      rw [if_pos h0]
      have hcast : ((R0 - shift : ℕ) : ℤ) = (R0 : ℤ) - (shift : ℤ) := by omega
      rw [← hcast, ← card_fin4_sum_eq (R0 - shift)]
      congr 1
      apply Nat.card_congr
      exact
        { toFun := fun u =>
            ⟨fun j => if j ∈ I then u.val.val j - (D j + 1) else u.val.val j, by
              have hsum : (∑ j : Fin 4, if j ∈ I then u.val.val j - (D j + 1) else u.val.val j) + shift =
                  ∑ j : Fin 4, u.val.val j := by
                have h1 : shift = ∑ j : Fin 4, if j ∈ I then D j + 1 else 0 := by simp [shift]
                rw [h1, ← Finset.sum_add_distrib]
                apply Finset.sum_congr rfl; intro j _
                by_cases hj : j ∈ I
                · simp only [hj, ↓reduceIte]; have := u.prop j hj; omega
                · simp [hj]
              have := u.val.prop
              dsimp only
              omega⟩
          invFun := fun v =>
            ⟨⟨fun j => if j ∈ I then v.val j + (D j + 1) else v.val j, by
              have h1 : shift = ∑ j : Fin 4, if j ∈ I then D j + 1 else 0 := by simp [shift]
              have hsum : (∑ j : Fin 4, if j ∈ I then v.val j + (D j + 1) else v.val j) =
                  (∑ j : Fin 4, v.val j) + shift := by
                calc (∑ j : Fin 4, if j ∈ I then v.val j + (D j + 1) else v.val j)
                    = ∑ j : Fin 4, (v.val j + if j ∈ I then D j + 1 else 0) := by
                        apply Finset.sum_congr rfl; intro j _; by_cases hj : j ∈ I <;> simp [hj]
                  _ = (∑ j : Fin 4, v.val j) + ∑ j : Fin 4, if j ∈ I then D j + 1 else 0 :=
                        Finset.sum_add_distrib
                  _ = (∑ j : Fin 4, v.val j) + shift := by rw [← h1]
              rw [hsum, v.prop]; omega⟩,
             by intro j hj; simp [hj]; omega⟩
          left_inv := fun u => by
            apply Subtype.ext; apply Subtype.ext; funext j
            by_cases hj : j ∈ I
            · simp only [hj, ↓reduceIte]; have := u.prop j hj; omega
            · simp [hj]
          right_inv := fun v => by
            apply Subtype.ext; funext j
            by_cases hj : j ∈ I <;> simp [hj] }
    · have h0 : ¬ (0 : ℤ) ≤ (R0 : ℤ) - (shift : ℤ) := by omega
      rw [if_neg h0]
      have hemp : IsEmpty { u : U // ∀ j ∈ I, D j < u.val j } := by
        refine ⟨fun u => ?_⟩
        have h1 : shift ≤ ∑ j ∈ I, u.val.val j := by
          apply Finset.sum_le_sum; intro j hj; have := u.prop j hj; omega
        have h2 : ∑ j ∈ I, u.val.val j ≤ ∑ j : Fin 4, u.val.val j :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
        have := u.val.prop
        omega
      rw [Nat.card_eq_zero.mpr (Or.inl hemp)]
      rfl
  -- Apply IE on bad(u) = {j | D j < u j}
  have hDvec : (![(D 0 : ℤ), (D 1 : ℤ), (D 2 : ℤ), (D 3 : ℤ)] : Fin 4 → ℤ) = fun j => (D j : ℤ) := by
    funext j; fin_cases j <;> rfl
  unfold N24
  rw [hDvec]
  simp_rw [← hsub_card]
  have hcard_as_sum : ∀ I : Finset (Fin 4),
      (Nat.card { u : U // ∀ j ∈ I, D j < u.val j } : ℤ) =
        ∑ u : U, if ∀ j ∈ I, D j < u.val j then (1 : ℤ) else 0 := by
    intro I
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp [Finset.sum_boole]
  simp_rw [hcard_as_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ u : U,
      (∑ I : Finset (Fin 4), (-1 : ℤ) ^ I.card * if ∀ j ∈ I, D j < u.val j then (1 : ℤ) else 0) =
        if ∀ j : Fin 4, u.val j ≤ D j then (1 : ℤ) else 0 := by
    intro u
    let bad : Finset (Fin 4) := Finset.univ.filter (fun j : Fin 4 => D j < u.val j)
    have hflt : (∑ I : Finset (Fin 4), (-1 : ℤ) ^ I.card * if ∀ j ∈ I, D j < u.val j then (1 : ℤ) else 0) =
        ∑ I ∈ bad.powerset, (-1 : ℤ) ^ I.card := by
      simp_rw [mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter]
      congr 1; ext I
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset, Finset.subset_iff,
        bad]
    rw [hflt, sum_neg_one_pow_powerset_int]
    have hiff : bad = ∅ ↔ ∀ j : Fin 4, u.val j ≤ D j := by
      rw [Finset.eq_empty_iff_forall_notMem]
      simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    by_cases h : ∀ j : Fin 4, u.val j ≤ D j
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (mt hiff.mp h), if_neg h]
  simp_rw [hinner]
  have heq : { u : Fin 4 → ℕ // (∀ j, u j ≤ D j) ∧ ∑ j : Fin 4, u j = R0 } ≃
      { u : U // ∀ j : Fin 4, u.val j ≤ D j } :=
    { toFun := fun u => ⟨⟨u.val, u.prop.2⟩, u.prop.1⟩
      invFun := fun u => ⟨u.val.val, u.prop, u.val.prop⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp [Finset.sum_boole]

/-- Count of `4 × 4` non-negative integer matrices with given row and column sums. -/
noncomputable def matCount (r c : Fin 4 → ℕ) : ℕ :=
  Nat.card { M : Fin 4 → Fin 4 → ℕ // (∀ i, ∑ j, M i j = r i) ∧ (∀ j, ∑ i, M i j = c j) }

private lemma finite_matCount (r c : Fin 4 → ℕ) :
    Finite { M : Fin 4 → Fin 4 → ℕ // (∀ i, ∑ j, M i j = r i) ∧ (∀ j, ∑ i, M i j = c j) } := by
  let B := ∑ i : Fin 4, r i
  refine Finite.of_injective
    (fun M => fun i j : Fin 4 => (⟨M.val i j, by
      have h1 : M.val i j ≤ ∑ j' : Fin 4, M.val i j' :=
        Finset.single_le_sum (f := fun j' => M.val i j') (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      have h2 : r i ≤ B :=
        Finset.single_le_sum (f := r) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have h3 := M.prop.1 i
      omega⟩ : Fin (B + 1))) ?_
  intro M1 M2 h
  apply Subtype.ext; funext i j
  exact congrArg Fin.val (congrFun (congrFun h i) j)

/-- Splitting a `4 × 4` matrix into top 2 rows and bottom 2 rows reduces `matCount` to a sum of `N24 * N24`. -/
private lemma matCount_eq_sum_N24 (r c : Fin 4 → ℕ) (hsum : ∑ i, r i = ∑ j, c j) :
    (matCount r c : ℤ) =
      ∑ d ∈ (Fintype.piFinset (fun j : Fin 4 => Finset.range (c j + 1))).filter
          (fun d => ∑ j : Fin 4, d j = r 0 + r 1),
        N24 (r 0) (d 0) (d 1) (d 2) (d 3) *
          N24 (r 2) ((c 0 - d 0 : ℕ)) ((c 1 - d 1 : ℕ)) ((c 2 - d 2 : ℕ)) ((c 3 - d 3 : ℕ)) := by
  let Dset := (Fintype.piFinset (fun j : Fin 4 => Finset.range (c j + 1))).filter
    (fun d : Fin 4 → ℕ => ∑ j : Fin 4, d j = r 0 + r 1)
  let Top (d : Fin 4 → ℕ) := { u : Fin 4 → ℕ // (∀ j, u j ≤ d j) ∧ ∑ j, u j = r 0 }
  let Bot (d : Fin 4 → ℕ) := { v : Fin 4 → ℕ // (∀ j, v j ≤ c j - d j) ∧ ∑ j, v j = r 2 }
  have hfinT : ∀ d, Finite (Top d) := fun d =>
    Finite.of_injective (fun u : Top d => fun j => (⟨u.val j, Nat.lt_succ_of_le (u.prop.1 j)⟩ : Fin (d j + 1)))
      (fun a b h => Subtype.ext (funext fun j => congrArg Fin.val (congrFun h j)))
  have hfinB : ∀ d, Finite (Bot d) := fun d =>
    Finite.of_injective (fun v : Bot d => fun j => (⟨v.val j, Nat.lt_succ_of_le (v.prop.1 j)⟩ : Fin (c j - d j + 1)))
      (fun a b h => Subtype.ext (funext fun j => congrArg Fin.val (congrFun h j)))
  have heq : { M : Fin 4 → Fin 4 → ℕ // (∀ i, ∑ j, M i j = r i) ∧ (∀ j, ∑ i, M i j = c j) } ≃
      Σ d : Dset, Top d.val × Bot d.val :=
    { toFun := fun M =>
        let d : Fin 4 → ℕ := fun j => M.val 0 j + M.val 1 j
        have hd : d ∈ Dset := by
          simp only [Dset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
          refine ⟨fun j => ?_, ?_⟩
          · have hc := M.prop.2 j; rw [Fin.sum_univ_four] at hc; dsimp only [d]; omega
          · simp only [d, Finset.sum_add_distrib, M.prop.1 0, M.prop.1 1]
        ⟨⟨d, hd⟩,
         ⟨fun j => M.val 0 j, fun j => by dsimp only [d]; omega, M.prop.1 0⟩,
         ⟨fun j => M.val 2 j, fun j => by
            have hc := M.prop.2 j; rw [Fin.sum_univ_four] at hc; dsimp only [d]; omega, M.prop.1 2⟩⟩
      invFun := fun p =>
        have hd := Finset.mem_filter.mp p.1.prop
        have hd_le : ∀ j, p.1.val j ≤ c j := fun j => by
          have := (Fintype.mem_piFinset.mp hd.1) j
          rw [Finset.mem_range] at this; omega
        ⟨fun i j =>
          match i with
          | ⟨0, _⟩ => p.2.1.val j
          | ⟨1, _⟩ => p.1.val j - p.2.1.val j
          | ⟨2, _⟩ => p.2.2.val j
          | ⟨3, _⟩ => c j - p.1.val j - p.2.2.val j,
         by
          refine ⟨fun i => ?_, fun j => ?_⟩
          · fin_cases i
            · exact p.2.1.prop.2
            · have h1 : (∑ j : Fin 4, (p.1.val j - p.2.1.val j)) + ∑ j : Fin 4, p.2.1.val j =
                  ∑ j : Fin 4, p.1.val j := by
                rw [← Finset.sum_add_distrib]
                apply Finset.sum_congr rfl; intro j _; have := p.2.1.prop.1 j; omega
              have h2 := p.2.1.prop.2; have h3 := hd.2
              change ∑ j : Fin 4, (p.1.val j - p.2.1.val j) = r 1
              omega
            · exact p.2.2.prop.2
            · have h1 : (∑ j : Fin 4, (c j - p.1.val j - p.2.2.val j)) +
                  (∑ j : Fin 4, p.2.2.val j) + ∑ j : Fin 4, p.1.val j =
                  ∑ j : Fin 4, c j := by
                rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
                apply Finset.sum_congr rfl; intro j _
                have := p.2.2.prop.1 j; have := hd_le j; omega
              have h2 := p.2.2.prop.2; have h3 := hd.2
              rw [Fin.sum_univ_four] at hsum
              change ∑ j : Fin 4, (c j - p.1.val j - p.2.2.val j) = r 3
              omega
          · rw [Fin.sum_univ_four]
            have := p.2.1.prop.1 j; have := p.2.2.prop.1 j; have := hd_le j
            change p.2.1.val j + (p.1.val j - p.2.1.val j) + p.2.2.val j +
              (c j - p.1.val j - p.2.2.val j) = c j
            omega⟩
      left_inv := fun M => by
        apply Subtype.ext; funext i j
        have hc := M.prop.2 j; rw [Fin.sum_univ_four] at hc
        fin_cases i
        · rfl
        · change M.val 0 j + M.val 1 j - M.val 0 j = M.val 1 j; omega
        · rfl
        · change c j - (M.val 0 j + M.val 1 j) - M.val 2 j = M.val 3 j; omega
      right_inv := fun p => by
        rcases p with ⟨⟨d, hd⟩, ⟨u, hu⟩, ⟨v, hv⟩⟩
        have hd_eq : (fun j : Fin 4 => u j + (d j - u j)) = d := by
          funext j; have : u j ≤ d j := hu.1 j; omega
        refine Sigma.ext (Subtype.ext hd_eq) ?_
        have hheq : ∀ (d1 d2 : Dset) (h : d1 = d2)
            (p1 : Top d1.val × Bot d1.val) (p2 : Top d2.val × Bot d2.val),
            p1.1.val = p2.1.val → p1.2.val = p2.2.val → HEq p1 p2 := by
          intro d1 d2 h p1 p2 h1 h2; subst h
          exact heq_of_eq (Prod.ext (Subtype.ext h1) (Subtype.ext h2))
        exact hheq _ _ (Subtype.ext hd_eq) _ _ rfl rfl }
  have : ∀ d : Dset, Finite (Top d.val × Bot d.val) := fun d => by
    have := hfinT d.val
    have := hfinB d.val
    infer_instance
  unfold matCount
  rw [Nat.card_congr heq, Nat.card_sigma, Finset.sum_coe_sort Dset (fun d => Nat.card (Top d × Bot d))]
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [Nat.card_prod, Nat.cast_mul, card_bounded_fin4 (r 0) d, card_bounded_fin4 (r 2) (fun j => c j - d j)]

/-! ## Section 3: Exact Polynomial Formulas for `f₀`, `f₃`, `f₂`, `f₁` -/

/-- Fast kernel-evaluable `∑ i ∈ range n, f i`. -/
def sumRangeInt : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | n + 1, f => sumRangeInt n f + f n

private lemma sumRangeInt_eq (n : ℕ) (f : ℕ → ℤ) :
    sumRangeInt n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumRangeInt, Finset.sum_range_succ, ih]

/-- Fast kernel-evaluable `∑ i ∈ Icc lo hi, f i`. -/
def sumIccInt (lo hi : ℕ) (f : ℕ → ℤ) : ℤ :=
  if lo ≤ hi then sumRangeInt (hi + 1 - lo) (fun t => f (lo + t)) else 0

private lemma sumIccInt_eq (lo hi : ℕ) (f : ℕ → ℤ) :
    sumIccInt lo hi f = ∑ i ∈ Finset.Icc lo hi, f i := by
  unfold sumIccInt
  by_cases h : lo ≤ hi
  · rw [if_pos h, sumRangeInt_eq]
    refine Finset.sum_bij (fun t _ => lo + t) ?_ ?_ ?_ ?_
    · intro t ht; rw [Finset.mem_range] at ht; rw [Finset.mem_Icc]; omega
    · intro a _ b _ hab; omega
    · intro i hi'; rw [Finset.mem_Icc] at hi'
      exact ⟨i - lo, Finset.mem_range.mpr (by omega), by omega⟩
    · intro _ _; rfl
  · rw [if_neg h]
    have hemp : Finset.Icc lo hi = ∅ := Finset.Icc_eq_empty h
    rw [hemp, Finset.sum_empty]

/-- Explicit 16-term formula for `N24` (fast in the kernel). -/
def N24Fast (R0 d0 d1 d2 d3 : ℤ) : ℤ :=
  b3 R0
  - (b3 (R0 - (d0 + 1)) + b3 (R0 - (d1 + 1)) + b3 (R0 - (d2 + 1)) + b3 (R0 - (d3 + 1)))
  + (b3 (R0 - (d0 + d1 + 2)) + b3 (R0 - (d0 + d2 + 2)) + b3 (R0 - (d0 + d3 + 2))
     + b3 (R0 - (d1 + d2 + 2)) + b3 (R0 - (d1 + d3 + 2)) + b3 (R0 - (d2 + d3 + 2)))
  - (b3 (R0 - (d0 + d1 + d2 + 3)) + b3 (R0 - (d0 + d1 + d3 + 3))
     + b3 (R0 - (d0 + d2 + d3 + 3)) + b3 (R0 - (d1 + d2 + d3 + 3)))
  + b3 (R0 - (d0 + d1 + d2 + d3 + 4))

private lemma finset_fin4_univ_eq :
    (Finset.univ : Finset (Finset (Fin 4))) =
      {∅, {0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3},
       {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}, {0, 1, 2, 3}} := by
  decide

private lemma N24_eq_N24Fast (R0 d0 d1 d2 d3 : ℤ) :
    N24 R0 d0 d1 d2 d3 = N24Fast R0 d0 d1 d2 d3 := by
  unfold N24 N24Fast
  have hnd : ([∅, {0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3},
      {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}, {0, 1, 2, 3}] : List (Finset (Fin 4))).Nodup := by
    decide
  have hto : ([∅, {0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3},
      {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}, {0, 1, 2, 3}] : List (Finset (Fin 4))).toFinset =
      (Finset.univ : Finset (Finset (Fin 4))) := by
    decide
  rw [← hto, List.sum_toFinset _ hnd]
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  have h03 : (0 : Fin 4) ≠ 3 := by decide
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  have h13 : (1 : Fin 4) ≠ 3 := by decide
  have h23 : (2 : Fin 4) ≠ 3 := by decide
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Finset.sum_empty, Finset.sum_singleton, Finset.sum_insert, Finset.mem_insert,
    Finset.mem_singleton, h01, h02, h03, h12, h13, h23, or_self, not_false_eq_true,
    Finset.card_empty, Finset.card_singleton, Finset.card_insert_of_notMem,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hr1 : R0 - (d0 + 1 + (d1 + 1)) = R0 - (d0 + d1 + 2) := by ring
  have hr2 : R0 - (d0 + 1 + (d2 + 1)) = R0 - (d0 + d2 + 2) := by ring
  have hr3 : R0 - (d0 + 1 + (d3 + 1)) = R0 - (d0 + d3 + 2) := by ring
  have hr4 : R0 - (d1 + 1 + (d2 + 1)) = R0 - (d1 + d2 + 2) := by ring
  have hr5 : R0 - (d1 + 1 + (d3 + 1)) = R0 - (d1 + d3 + 2) := by ring
  have hr6 : R0 - (d2 + 1 + (d3 + 1)) = R0 - (d2 + d3 + 2) := by ring
  have hr7 : R0 - (d0 + 1 + (d1 + 1 + (d2 + 1))) = R0 - (d0 + d1 + d2 + 3) := by ring
  have hr8 : R0 - (d0 + 1 + (d1 + 1 + (d3 + 1))) = R0 - (d0 + d1 + d3 + 3) := by ring
  have hr9 : R0 - (d0 + 1 + (d2 + 1 + (d3 + 1))) = R0 - (d0 + d2 + d3 + 3) := by ring
  have hr10 : R0 - (d1 + 1 + (d2 + 1 + (d3 + 1))) = R0 - (d1 + d2 + d3 + 3) := by ring
  have hr11 : R0 - (d0 + 1 + (d1 + 1 + (d2 + 1 + (d3 + 1)))) = R0 - (d0 + d1 + d2 + d3 + 4) := by ring
  rw [hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10, hr11]
  ring

/-- Polynomial identity for `∑ t ∈ range m, p(t, x)` when `m = qM(x)`. -/
private lemma exists_poly_sum_range {k d : ℕ}
    (p : MvPolynomial (Fin (k + 1)) ℚ) (hp : p.totalDegree ≤ d)
    (qM : MvPolynomial (Fin k) ℚ) (hqM : qM.totalDegree ≤ 1) :
    ∃ r : MvPolynomial (Fin k) ℚ, r.totalDegree ≤ d + 1 ∧
      ∀ (x : Fin k → ℕ) (m : ℕ), (m : ℚ) = MvPolynomial.eval (fun i => (x i : ℚ)) qM →
        (∑ t ∈ Finset.range m, MvPolynomial.eval (fun i => ((Fin.cons t x : Fin (k + 1) → ℕ) i : ℚ)) p) =
          MvPolynomial.eval (fun i => (x i : ℚ)) r := by
  classical
  choose P hPdeg hPeval using exists_faulhaber
  let r : MvPolynomial (Fin k) ℚ :=
    ∑ s ∈ p.support,
      (MvPolynomial.C (p.coeff s) * ∏ i : Fin k, (MvPolynomial.X i) ^ (s i.succ)) *
        Polynomial.aeval qM (P (s 0))
  refine ⟨r, ?_, ?_⟩
  · refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
    rw [Finset.sup_le_iff]
    intro s hs
    have hs_le : s 0 + ∑ i : Fin k, s i.succ ≤ d := by
      have h1 : s.sum (fun _ e => e) ≤ d := le_trans (MvPolynomial.le_totalDegree hs) hp
      have h2 : s.sum (fun _ e => e) = ∑ i : Fin (k + 1), s i := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      rw [h2, Fin.sum_univ_succ] at h1
      exact h1
    have hdeg1 : (MvPolynomial.C (p.coeff s) * ∏ i : Fin k, (MvPolynomial.X i) ^ (s i.succ)).totalDegree ≤
        ∑ i : Fin k, s i.succ := by
      calc _ ≤ (MvPolynomial.C (p.coeff s)).totalDegree +
            (∏ i : Fin k, (MvPolynomial.X i) ^ (s i.succ)).totalDegree := MvPolynomial.totalDegree_mul _ _
        _ = (∏ i : Fin k, (MvPolynomial.X i) ^ (s i.succ)).totalDegree := by rw [MvPolynomial.totalDegree_C, zero_add]
        _ ≤ ∑ i : Fin k, ((MvPolynomial.X i : MvPolynomial (Fin k) ℚ) ^ (s i.succ)).totalDegree :=
              MvPolynomial.totalDegree_finsetProd _ _
        _ ≤ ∑ i : Fin k, s i.succ := by
              apply Finset.sum_le_sum; intro i _
              calc _ ≤ s i.succ * (MvPolynomial.X i : MvPolynomial (Fin k) ℚ).totalDegree :=
                    MvPolynomial.totalDegree_pow _ _
                _ ≤ s i.succ * 1 := Nat.mul_le_mul_left _ (le_of_eq (MvPolynomial.totalDegree_X i))
                _ = s i.succ := mul_one _
    have hdeg2 : (Polynomial.aeval qM (P (s 0))).totalDegree ≤ s 0 + 1 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
      refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
      rw [Finset.sup_le_iff]
      intro j hj
      rw [Finset.mem_range] at hj
      calc (MvPolynomial.C ((P (s 0)).coeff j) * qM ^ j).totalDegree
          ≤ (MvPolynomial.C _).totalDegree + (qM ^ j).totalDegree := MvPolynomial.totalDegree_mul _ _
        _ = (qM ^ j).totalDegree := by rw [MvPolynomial.totalDegree_C, zero_add]
        _ ≤ j * qM.totalDegree := MvPolynomial.totalDegree_pow _ _
        _ ≤ j * 1 := Nat.mul_le_mul_left _ hqM
        _ = j := mul_one _
        _ ≤ (P (s 0)).natDegree := by omega
        _ ≤ s 0 + 1 := hPdeg (s 0)
    calc ((MvPolynomial.C (p.coeff s) * ∏ i : Fin k, (MvPolynomial.X i) ^ (s i.succ)) *
            Polynomial.aeval qM (P (s 0))).totalDegree
        ≤ (MvPolynomial.C (p.coeff s) * ∏ i : Fin k, (MvPolynomial.X i) ^ (s i.succ)).totalDegree +
            (Polynomial.aeval qM (P (s 0))).totalDegree := MvPolynomial.totalDegree_mul _ _
      _ ≤ (∑ i : Fin k, s i.succ) + (s 0 + 1) := Nat.add_le_add hdeg1 hdeg2
      _ ≤ d + 1 := by omega
  · intro x m hm
    have hpt : ∀ t : ℕ, MvPolynomial.eval (fun i => ((Fin.cons t x : Fin (k + 1) → ℕ) i : ℚ)) p =
        ∑ s ∈ p.support, (p.coeff s * ∏ i : Fin k, (x i : ℚ) ^ (s i.succ)) * (t : ℚ) ^ (s 0) := by
      intro t
      rw [MvPolynomial.eval_eq']
      apply Finset.sum_congr rfl; intro s _
      rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; ring
    simp_rw [hpt]
    rw [Finset.sum_comm]
    simp only [r, map_sum, map_mul, MvPolynomial.eval_C, map_prod, map_pow, MvPolynomial.eval_X]
    apply Finset.sum_congr rfl
    intro s _
    rw [← Finset.mul_sum, hPeval (s 0) m, hm]
    congr 1
    have hpoly : ∀ (Q : Polynomial ℚ) (q : MvPolynomial (Fin k) ℚ) (v : Fin k → ℚ),
        Q.eval (MvPolynomial.eval v q) = MvPolynomial.eval v (Polynomial.aeval q Q) := by
      intro Q q v
      induction Q using Polynomial.induction_on' with
      | add p1 p2 ih1 ih2 => simp [ih1, ih2]
      | monomial n a => simp
    exact hpoly (P (s 0)) qM _

/-- A function agrees with a polynomial of total degree `≤ d` on `{x | P x}`. -/
def IsPolyOn (k d : ℕ) (P : (Fin k → ℕ) → Prop) (f : (Fin k → ℕ) → ℚ) : Prop :=
  ∃ p : MvPolynomial (Fin k) ℚ, p.totalDegree ≤ d ∧
    ∀ x : Fin k → ℕ, P x → f x = MvPolynomial.eval (fun i => (x i : ℚ)) p

private lemma IsPolyOn.sum_Icc {k d : ℕ} {P : (Fin k → ℕ) → Prop}
    {f : (Fin (k + 1) → ℕ) → ℚ} (L U : (Fin k → ℕ) → ℕ)
    (hf : IsPolyOn (k + 1) d (fun y => P (fun i => y i.succ) ∧ L (fun i => y i.succ) ≤ y 0 ∧ y 0 ≤ U (fun i => y i.succ)) f)
    (hL : IsPolyOn k 1 P (fun x => (L x : ℚ)))
    (hU : IsPolyOn k 1 P (fun x => (U x : ℚ)))
    (hle : ∀ x, P x → L x ≤ U x + 1) :
    IsPolyOn k (d + 1) P (fun x => ∑ t ∈ Finset.Icc (L x) (U x), f (Fin.cons t x)) := by
  classical
  rcases hf with ⟨p, hp, hfp⟩
  rcases hL with ⟨qL, hqL, hLq⟩
  rcases hU with ⟨qU, hqU, hUq⟩
  -- Shift polynomial p by X 0 ↦ qL(X.succ) + X 0
  let liftL : MvPolynomial (Fin (k + 1)) ℚ :=
    MvPolynomial.eval₂ MvPolynomial.C (fun i : Fin k => MvPolynomial.X i.succ) qL
  have hliftL_deg : liftL.totalDegree ≤ 1 := by
    refine le_trans (totalDegree_eval₂_le_of_le_one _ (fun i => le_of_eq (MvPolynomial.totalDegree_X _)) qL) hqL
  let sub : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℚ :=
    Fin.cons (liftL + MvPolynomial.X 0) (fun i => MvPolynomial.X i.succ)
  have hsub_deg : ∀ j : Fin (k + 1), (sub j).totalDegree ≤ 1 := by
    intro j
    refine Fin.cases ?_ ?_ j
    · simp only [sub, Fin.cons_zero]
      exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le hliftL_deg (le_of_eq (MvPolynomial.totalDegree_X 0)))
    · intro i
      simp only [sub, Fin.cons_succ]
      exact le_of_eq (MvPolynomial.totalDegree_X i.succ)
  let p' : MvPolynomial (Fin (k + 1)) ℚ := MvPolynomial.eval₂ MvPolynomial.C sub p
  have hp' : p'.totalDegree ≤ d := le_trans (totalDegree_eval₂_le_of_le_one sub hsub_deg p) hp
  let qM : MvPolynomial (Fin k) ℚ := qU + MvPolynomial.C 1 - qL
  have hqM : qM.totalDegree ≤ 1 := by
    refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ hqL)
    exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le hqU (by rw [MvPolynomial.totalDegree_C]; omega))
  obtain ⟨r, hrdeg, hreval⟩ := exists_poly_sum_range p' hp' qM hqM
  refine ⟨r, hrdeg, fun x hx => ?_⟩
  have hshift : (∑ t ∈ Finset.Icc (L x) (U x), f (Fin.cons t x)) =
      ∑ s ∈ Finset.range (U x + 1 - L x),
        MvPolynomial.eval (fun i => ((Fin.cons s x : Fin (k + 1) → ℕ) i : ℚ)) p' := by
    refine Finset.sum_bij (fun t _ => t - L x) ?_ ?_ ?_ ?_
    · intro t ht; rw [Finset.mem_Icc] at ht; rw [Finset.mem_range]; omega
    · intro t1 ht1 t2 ht2 hEq; rw [Finset.mem_Icc] at ht1 ht2; omega
    · intro s hs; rw [Finset.mem_range] at hs
      exact ⟨L x + s, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro t ht
      rw [Finset.mem_Icc] at ht
      have hmem : P (fun i => (Fin.cons t x : Fin (k + 1) → ℕ) i.succ) ∧
          L (fun i => (Fin.cons t x : Fin (k + 1) → ℕ) i.succ) ≤ (Fin.cons t x : Fin (k + 1) → ℕ) 0 ∧
          (Fin.cons t x : Fin (k + 1) → ℕ) 0 ≤ U (fun i => (Fin.cons t x : Fin (k + 1) → ℕ) i.succ) := by
        simpa using ⟨hx, ht.1, ht.2⟩
      rw [hfp _ hmem]
      dsimp only [p']
      rw [eval_eval₂_C]
      congr 2
      funext j
      refine Fin.cases ?_ ?_ j
      · simp only [sub, Fin.cons_zero, map_add, MvPolynomial.eval_X, liftL, eval_eval₂_C]
        have hLx : (L x : ℚ) = MvPolynomial.eval (fun i => (x i : ℚ)) qL := hLq x hx
        have hsubt : (L x : ℚ) + ((t - L x : ℕ) : ℚ) = (t : ℚ) := by
          rw [Nat.cast_sub ht.1]; ring
        rw [← hsubt, hLx]
        congr 2
      · intro i; simp [sub]
  dsimp only
  rw [hshift]
  apply hreval x (U x + 1 - L x)
  have hle' := hle x hx
  have hU := hUq x hx; have hL := hLq x hx; dsimp only at hU hL
  simp only [qM, map_sub, map_add, MvPolynomial.eval_C]
  rw [Nat.cast_sub hle', Nat.cast_add, Nat.cast_one, hU, hL]

/-- Polymorphic 3D nested box lemma for 1 parameter `A` (`Fin 1 → ℕ`). -/
private lemma isPoly_box3_1
    (L0 U0 : ℕ → ℕ) (L1 U1 : ℕ → ℕ → ℕ) (L2 U2 : ℕ → ℕ → ℕ → ℕ)
    {g : ℕ → ℕ → ℕ → ℕ → ℚ}
    (hL0 : IsPolyOn 1 1 (fun _ => True) (fun x => (L0 (x 0) : ℚ)))
    (hU0 : IsPolyOn 1 1 (fun _ => True) (fun x => (U0 (x 0) : ℚ)))
    (hle0 : ∀ A, L0 A ≤ U0 A + 1)
    (hL1 : IsPolyOn 2 1 (fun y => L0 (y 1) ≤ y 0 ∧ y 0 ≤ U0 (y 1)) (fun y => (L1 (y 1) (y 0) : ℚ)))
    (hU1 : IsPolyOn 2 1 (fun y => L0 (y 1) ≤ y 0 ∧ y 0 ≤ U0 (y 1)) (fun y => (U1 (y 1) (y 0) : ℚ)))
    (hle1 : ∀ A a, L0 A ≤ a → a ≤ U0 A → L1 A a ≤ U1 A a + 1)
    (hL2 : IsPolyOn 3 1 (fun y => L0 (y 2) ≤ y 1 ∧ y 1 ≤ U0 (y 2) ∧ L1 (y 2) (y 1) ≤ y 0 ∧ y 0 ≤ U1 (y 2) (y 1))
      (fun y => (L2 (y 2) (y 1) (y 0) : ℚ)))
    (hU2 : IsPolyOn 3 1 (fun y => L0 (y 2) ≤ y 1 ∧ y 1 ≤ U0 (y 2) ∧ L1 (y 2) (y 1) ≤ y 0 ∧ y 0 ≤ U1 (y 2) (y 1))
      (fun y => (U2 (y 2) (y 1) (y 0) : ℚ)))
    (hle2 : ∀ A a b, L0 A ≤ a → a ≤ U0 A → L1 A a ≤ b → b ≤ U1 A a → L2 A a b ≤ U2 A a b + 1)
    (hg : IsPoly 4 6 (fun y => g (y 0) (y 1) (y 2) (y 3))) :
    IsPoly 1 9 (fun x => ∑ p ∈ box3Set (L0 (x 0)) (U0 (x 0)) (L1 (x 0)) (U1 (x 0)) (L2 (x 0)) (U2 (x 0)),
      g (x 0) p.1 p.2.1 p.2.2) := by
  have hstep3 : IsPolyOn 3 7
      (fun y => (True ∧ L0 (y 2) ≤ y 1 ∧ y 1 ≤ U0 (y 2)) ∧ L1 (y 2) (y 1) ≤ y 0 ∧ y 0 ≤ U1 (y 2) (y 1))
      (fun y => ∑ c ∈ Finset.Icc (L2 (y 2) (y 1) (y 0)) (U2 (y 2) (y 1) (y 0)), g (y 2) (y 1) (y 0) c) := by
    have hg' : IsPoly 4 6 (fun z : Fin 4 → ℕ => g (z 3) (z 2) (z 1) (z 0)) :=
      hg.comp_linear (fun i z => ![z 3, z 2, z 1, z 0] i)
        (fun i => by fin_cases i <;> simpa using IsPoly.var 4 _)
    rcases hg' with ⟨pg, hpg, hge⟩
    refine IsPolyOn.sum_Icc (P := fun y : Fin 3 → ℕ => (True ∧ L0 (y 2) ≤ y 1 ∧ y 1 ≤ U0 (y 2)) ∧ L1 (y 2) (y 1) ≤ y 0 ∧ y 0 ≤ U1 (y 2) (y 1))
      (f := fun z : Fin 4 → ℕ => g (z 3) (z 2) (z 1) (z 0))
      (fun y => L2 (y 2) (y 1) (y 0)) (fun y => U2 (y 2) (y 1) (y 0))
      ⟨pg, hpg, fun z _ => hge z⟩
      (by rcases hL2 with ⟨p, hp, hpe⟩; exact ⟨p, hp, fun y hy => hpe y ⟨hy.1.2.1, hy.1.2.2, hy.2.1, hy.2.2⟩⟩)
      (by rcases hU2 with ⟨p, hp, hpe⟩; exact ⟨p, hp, fun y hy => hpe y ⟨hy.1.2.1, hy.1.2.2, hy.2.1, hy.2.2⟩⟩)
      (fun y hy => hle2 (y 2) (y 1) (y 0) hy.1.2.1 hy.1.2.2 hy.2.1 hy.2.2)
  have hstep2 : IsPolyOn 2 8 (fun y => True ∧ L0 (y 1) ≤ y 0 ∧ y 0 ≤ U0 (y 1))
      (fun y => ∑ b ∈ Finset.Icc (L1 (y 1) (y 0)) (U1 (y 1) (y 0)),
        ∑ c ∈ Finset.Icc (L2 (y 1) (y 0) b) (U2 (y 1) (y 0) b), g (y 1) (y 0) b c) :=
    IsPolyOn.sum_Icc (P := fun y : Fin 2 → ℕ => True ∧ L0 (y 1) ≤ y 0 ∧ y 0 ≤ U0 (y 1))
      (fun y => L1 (y 1) (y 0)) (fun y => U1 (y 1) (y 0)) hstep3
      (by rcases hL1 with ⟨p, hp, hpe⟩; exact ⟨p, hp, fun y hy => hpe y hy.2⟩)
      (by rcases hU1 with ⟨p, hp, hpe⟩; exact ⟨p, hp, fun y hy => hpe y hy.2⟩)
      (fun y hy => hle1 (y 1) (y 0) hy.2.1 hy.2.2)
  have hstep1 : IsPolyOn 1 9 (fun _ => True)
      (fun x => ∑ a ∈ Finset.Icc (L0 (x 0)) (U0 (x 0)),
        ∑ b ∈ Finset.Icc (L1 (x 0) a) (U1 (x 0) a),
          ∑ c ∈ Finset.Icc (L2 (x 0) a b) (U2 (x 0) a b), g (x 0) a b c) :=
    IsPolyOn.sum_Icc (P := fun _ : Fin 1 → ℕ => True)
      (fun x => L0 (x 0)) (fun x => U0 (x 0)) hstep2 hL0 hU0 (fun x _ => hle0 (x 0))
  rcases hstep1 with ⟨p, hp, hpe⟩
  refine ⟨p, hp, fun x => ?_⟩
  dsimp only
  rw [sum_box3Set]
  exact hpe x trivial

/-- Polymorphic 3D nested box lemma for 2 parameters `(A, D)` (`Fin 2 → ℕ`). -/
private lemma isPoly_box3_2
    (L0 U0 : ℕ → ℕ → ℕ) (L1 U1 : ℕ → ℕ → ℕ → ℕ) (L2 U2 : ℕ → ℕ → ℕ → ℕ → ℕ)
    {g : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ}
    (hL0 : IsPolyOn 2 1 (fun _ => True) (fun x => (L0 (x 0) (x 1) : ℚ)))
    (hU0 : IsPolyOn 2 1 (fun _ => True) (fun x => (U0 (x 0) (x 1) : ℚ)))
    (hle0 : ∀ A D, L0 A D ≤ U0 A D + 1)
    (hL1 : IsPolyOn 3 1 (fun y => L0 (y 1) (y 2) ≤ y 0 ∧ y 0 ≤ U0 (y 1) (y 2))
      (fun y => (L1 (y 1) (y 2) (y 0) : ℚ)))
    (hU1 : IsPolyOn 3 1 (fun y => L0 (y 1) (y 2) ≤ y 0 ∧ y 0 ≤ U0 (y 1) (y 2))
      (fun y => (U1 (y 1) (y 2) (y 0) : ℚ)))
    (hle1 : ∀ A D a, L0 A D ≤ a → a ≤ U0 A D → L1 A D a ≤ U1 A D a + 1)
    (hL2 : IsPolyOn 4 1
      (fun y => L0 (y 2) (y 3) ≤ y 1 ∧ y 1 ≤ U0 (y 2) (y 3) ∧ L1 (y 2) (y 3) (y 1) ≤ y 0 ∧ y 0 ≤ U1 (y 2) (y 3) (y 1))
      (fun y => (L2 (y 2) (y 3) (y 1) (y 0) : ℚ)))
    (hU2 : IsPolyOn 4 1
      (fun y => L0 (y 2) (y 3) ≤ y 1 ∧ y 1 ≤ U0 (y 2) (y 3) ∧ L1 (y 2) (y 3) (y 1) ≤ y 0 ∧ y 0 ≤ U1 (y 2) (y 3) (y 1))
      (fun y => (U2 (y 2) (y 3) (y 1) (y 0) : ℚ)))
    (hle2 : ∀ A D a b, L0 A D ≤ a → a ≤ U0 A D → L1 A D a ≤ b → b ≤ U1 A D a → L2 A D a b ≤ U2 A D a b + 1)
    (hg : IsPoly 5 6 (fun y => g (y 0) (y 1) (y 2) (y 3) (y 4))) :
    IsPoly 2 9 (fun x => ∑ p ∈ box3Set (L0 (x 0) (x 1)) (U0 (x 0) (x 1))
        (L1 (x 0) (x 1)) (U1 (x 0) (x 1)) (L2 (x 0) (x 1)) (U2 (x 0) (x 1)),
      g (x 0) (x 1) p.1 p.2.1 p.2.2) := by
  have hstep3 : IsPolyOn 4 7
      (fun y => (True ∧ L0 (y 2) (y 3) ≤ y 1 ∧ y 1 ≤ U0 (y 2) (y 3)) ∧
        L1 (y 2) (y 3) (y 1) ≤ y 0 ∧ y 0 ≤ U1 (y 2) (y 3) (y 1))
      (fun y => ∑ c ∈ Finset.Icc (L2 (y 2) (y 3) (y 1) (y 0)) (U2 (y 2) (y 3) (y 1) (y 0)),
        g (y 2) (y 3) (y 1) (y 0) c) := by
    have hg' : IsPoly 5 6 (fun z : Fin 5 → ℕ => g (z 3) (z 4) (z 2) (z 1) (z 0)) :=
      hg.comp_linear (fun i z => ![z 3, z 4, z 2, z 1, z 0] i)
        (fun i => by fin_cases i <;> simpa using IsPoly.var 5 _)
    rcases hg' with ⟨pg, hpg, hge⟩
    refine IsPolyOn.sum_Icc
      (P := fun y : Fin 4 → ℕ => (True ∧ L0 (y 2) (y 3) ≤ y 1 ∧ y 1 ≤ U0 (y 2) (y 3)) ∧
        L1 (y 2) (y 3) (y 1) ≤ y 0 ∧ y 0 ≤ U1 (y 2) (y 3) (y 1))
      (f := fun z : Fin 5 → ℕ => g (z 3) (z 4) (z 2) (z 1) (z 0))
      (fun y => L2 (y 2) (y 3) (y 1) (y 0)) (fun y => U2 (y 2) (y 3) (y 1) (y 0))
      ⟨pg, hpg, fun z _ => hge z⟩
      (by rcases hL2 with ⟨p, hp, hpe⟩; exact ⟨p, hp, fun y hy => hpe y ⟨hy.1.2.1, hy.1.2.2, hy.2.1, hy.2.2⟩⟩)
      (by rcases hU2 with ⟨p, hp, hpe⟩; exact ⟨p, hp, fun y hy => hpe y ⟨hy.1.2.1, hy.1.2.2, hy.2.1, hy.2.2⟩⟩)
      (fun y hy => hle2 (y 2) (y 3) (y 1) (y 0) hy.1.2.1 hy.1.2.2 hy.2.1 hy.2.2)
  have hstep2 : IsPolyOn 3 8 (fun y => True ∧ L0 (y 1) (y 2) ≤ y 0 ∧ y 0 ≤ U0 (y 1) (y 2))
      (fun y => ∑ b ∈ Finset.Icc (L1 (y 1) (y 2) (y 0)) (U1 (y 1) (y 2) (y 0)),
        ∑ c ∈ Finset.Icc (L2 (y 1) (y 2) (y 0) b) (U2 (y 1) (y 2) (y 0) b), g (y 1) (y 2) (y 0) b c) :=
    IsPolyOn.sum_Icc (P := fun y : Fin 3 → ℕ => True ∧ L0 (y 1) (y 2) ≤ y 0 ∧ y 0 ≤ U0 (y 1) (y 2))
      (fun y => L1 (y 1) (y 2) (y 0)) (fun y => U1 (y 1) (y 2) (y 0)) hstep3
      (by rcases hL1 with ⟨p, hp, hpe⟩; exact ⟨p, hp, fun y hy => hpe y hy.2⟩)
      (by rcases hU1 with ⟨p, hp, hpe⟩; exact ⟨p, hp, fun y hy => hpe y hy.2⟩)
      (fun y hy => hle1 (y 1) (y 2) (y 0) hy.2.1 hy.2.2)
  have hstep1 : IsPolyOn 2 9 (fun _ => True)
      (fun x => ∑ a ∈ Finset.Icc (L0 (x 0) (x 1)) (U0 (x 0) (x 1)),
        ∑ b ∈ Finset.Icc (L1 (x 0) (x 1) a) (U1 (x 0) (x 1) a),
          ∑ c ∈ Finset.Icc (L2 (x 0) (x 1) a b) (U2 (x 0) (x 1) a b), g (x 0) (x 1) a b c) :=
    IsPolyOn.sum_Icc (P := fun _ : Fin 2 → ℕ => True)
      (fun x => L0 (x 0) (x 1)) (fun x => U0 (x 0) (x 1)) hstep2 hL0 hU0 (fun x _ => hle0 (x 0) (x 1))
  rcases hstep1 with ⟨p, hp, hpe⟩
  refine ⟨p, hp, fun x => ?_⟩
  dsimp only
  rw [sum_box3Set]
  exact hpe x trivial

/-- 2D polynomial uniqueness on the triangle `a + b ≤ d`. -/
private lemma IsPoly2_eq_of_eq_on_tri {d : ℕ} {f g : ℕ → ℕ → ℚ}
    (hf : IsPoly 2 d (fun x => f (x 0) (x 1)))
    (hg : IsPoly 2 d (fun x => g (x 0) (x 1)))
    (heq : ∀ a b : ℕ, a + b ≤ d → f a b = g a b) : ∀ a b : ℕ, f a b = g a b := by
  suffices hzero : ∀ (n : ℕ) (p : MvPolynomial (Fin 2) ℚ), p.totalDegree ≤ n →
      (∀ a b : ℕ, a + b ≤ n → MvPolynomial.eval ![(a : ℚ), (b : ℚ)] p = 0) →
      ∀ a b : ℕ, MvPolynomial.eval ![(a : ℚ), (b : ℚ)] p = 0 by
    have hdiff := hf.sub hg
    rcases hdiff with ⟨p, hp, hpe⟩
    intro a b
    have h0 : MvPolynomial.eval ![(a : ℚ), (b : ℚ)] p = 0 := by
      apply hzero d p hp
      intro a' b' hab
      have h1 := hpe ![a', b']
      have h2 : MvPolynomial.eval (fun i : Fin 2 => ((![a', b'] i : ℕ) : ℚ)) p =
          MvPolynomial.eval ![(a' : ℚ), (b' : ℚ)] p := by
        congr 2; funext i; fin_cases i <;> rfl
      rw [← h2, ← h1]
      dsimp only
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith [heq a' b' hab]
    have h1 := hpe ![a, b]
    have h2 : MvPolynomial.eval (fun i : Fin 2 => ((![a, b] i : ℕ) : ℚ)) p =
        MvPolynomial.eval ![(a : ℚ), (b : ℚ)] p := by
      congr 2; funext i; fin_cases i <;> rfl
    rw [h2, h0] at h1
    dsimp only at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    linarith
  intro n
  induction n with
  | zero =>
    intro p hp hvan a b
    have hconst : p = MvPolynomial.C (p.coeff 0) := by
      ext s
      by_cases hs : s = 0
      · subst hs; simp
      · rw [MvPolynomial.coeff_C, if_neg (Ne.symm hs)]
        by_contra hne
        have hmem : s ∈ p.support := MvPolynomial.mem_support_iff.mpr hne
        have hle : s.sum (fun _ e => e) ≤ 0 := le_trans (MvPolynomial.le_totalDegree hmem) hp
        have hsum : s.sum (fun _ e => e) = s 0 + s 1 := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
        have hs0 : s = 0 := by ext i; fin_cases i <;> simp <;> omega
        exact hs hs0
    have hc : p.coeff 0 = 0 := by
      have h0 := hvan 0 0 (le_refl 0)
      rw [hconst, MvPolynomial.eval_C] at h0
      exact h0
    rw [hconst, hc, map_zero, map_zero]
  | succ n ih =>
    classical
    intro p hp hvan
    -- First show `p` vanishes when `b = 0` for all `a`, so `s 1 ≥ 1` for all `s ∈ p.support`.
    let p0 : Polynomial ℚ := MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, 0] p
    have hp0_eval : ∀ a : ℕ, p0.eval (a : ℚ) = MvPolynomial.eval ![(a : ℚ), 0] p := by
      intro a
      have : ∀ r : MvPolynomial (Fin 2) ℚ,
          (MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, 0] r).eval (a : ℚ) =
            MvPolynomial.eval ![(a : ℚ), 0] r := by
        intro r
        induction r using MvPolynomial.induction_on with
        | C c => simp
        | add r1 r2 ih1 ih2 => simp [MvPolynomial.eval₂_add, ih1, ih2]
        | mul_X r1 i ih1 =>
          simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Polynomial.eval_mul, ih1,
            map_mul, MvPolynomial.eval_X]
          fin_cases i <;> simp
      exact this p
    have hp0_deg : p0.natDegree ≤ n + 1 := by
      dsimp only [p0]
      rw [MvPolynomial.eval₂_eq']
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro s hs
      calc (Polynomial.C (p.coeff s) * ∏ i : Fin 2, (![Polynomial.X, 0] i) ^ (s i)).natDegree
          ≤ (Polynomial.C (p.coeff s)).natDegree +
              (∏ i : Fin 2, (![Polynomial.X, 0] i) ^ (s i)).natDegree := Polynomial.natDegree_mul_le
        _ ≤ 0 + s.sum (fun _ e => e) := by
            rw [Polynomial.natDegree_C]
            refine Nat.add_le_add_left ?_ 0
            rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
            calc (∏ i : Fin 2, (![Polynomial.X, 0] i) ^ (s i)).natDegree
                ≤ ∑ i : Fin 2, ((![Polynomial.X, 0] i) ^ (s i)).natDegree := Polynomial.natDegree_prod_le _ _
              _ ≤ ∑ i : Fin 2, s i := by
                  apply Finset.sum_le_sum; intro i _
                  fin_cases i
                  · simp
                  · cases s 1 <;> simp
        _ = s.sum (fun _ e => e) := zero_add _
        _ ≤ n + 1 := le_trans (MvPolynomial.le_totalDegree hs) hp
    have hp0_zero : p0 = 0 := by
      by_contra hne
      have hsub : Finset.image (fun a : ℕ => (a : ℚ)) (Finset.range (n + 2)) ⊆ p0.roots.toFinset := by
        intro x hx
        rw [Finset.mem_image] at hx; rcases hx with ⟨a, ha, rfl⟩
        rw [Finset.mem_range] at ha
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def, hp0_eval a]
        exact hvan a 0 (by omega)
      have hcard := le_trans (Finset.card_le_card hsub) (Multiset.toFinset_card_le _)
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range] at hcard
      have hroots := Polynomial.card_roots' p0
      omega
    have hs1_pos : ∀ s ∈ p.support, 1 ≤ s 1 := by
      intro s hs
      by_contra h0
      have hs1 : s 1 = 0 := by omega
      have hcoeff : p0.coeff (s 0) = p.coeff s := by
        dsimp only [p0]
        rw [MvPolynomial.eval₂_eq', Polynomial.finsetSum_coeff]
        rw [Finset.sum_eq_single s]
        · rw [Fin.prod_univ_two]
          simp [hs1]
        · intro t _ hts
          rw [Fin.prod_univ_two]
          by_cases ht1 : t 1 = 0
          · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ht1, pow_zero, mul_one,
              Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
            have hne0 : s 0 ≠ t 0 := by
              intro h; apply hts; ext i; fin_cases i <;> simp [h, hs1, ht1]
            simp [hne0]
          · simp [zero_pow ht1]
        · intro hnot; exact (hnot hs).elim
      rw [hp0_zero, Polynomial.coeff_zero] at hcoeff
      exact MvPolynomial.mem_support_iff.mp hs hcoeff.symm
    -- Factor p = X 1 * q
    let q : MvPolynomial (Fin 2) ℚ :=
      ∑ s ∈ p.support, MvPolynomial.monomial (s - Finsupp.single 1 1) (p.coeff s)
    have hp_eq : p = MvPolynomial.X 1 * q := by
      conv_lhs => rw [p.as_sum]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s hs
      have h1 := hs1_pos s hs
      rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
      have hs_eq : s = Finsupp.single 1 1 + (s - Finsupp.single 1 1) := by
        ext i; fin_cases i
        · simp
        · simp; omega
      rw [← hs_eq]
    have hq_deg : q.totalDegree ≤ n := by
      refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
      rw [Finset.sup_le_iff]
      intro s hs
      refine le_trans (MvPolynomial.totalDegree_monomial_le (s - Finsupp.single 1 1) (p.coeff s)) ?_
      have h1 := hs1_pos s hs
      have hle := le_trans (MvPolynomial.le_totalDegree hs) hp
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hle ⊢
      simp only [id_eq, Finsupp.tsub_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      omega
    -- Shift q by b ↦ b + 1
    let q' : MvPolynomial (Fin 2) ℚ :=
      MvPolynomial.eval₂ MvPolynomial.C ![MvPolynomial.X 0, MvPolynomial.X 1 + 1] q
    have hq'_deg : q'.totalDegree ≤ n := by
      refine le_trans (totalDegree_eval₂_le_of_le_one _ (fun i => ?_) q) hq_deg
      fin_cases i
      · exact le_of_eq (MvPolynomial.totalDegree_X 0)
      · exact le_trans (MvPolynomial.totalDegree_add _ _)
          (max_le (le_of_eq (MvPolynomial.totalDegree_X 1)) (by rw [show (1 : MvPolynomial (Fin 2) ℚ) = MvPolynomial.C 1 from rfl, MvPolynomial.totalDegree_C]; omega))
    have hq'_eval : ∀ a b : ℕ, MvPolynomial.eval ![(a : ℚ), (b : ℚ)] q' =
        MvPolynomial.eval ![(a : ℚ), ((b + 1 : ℕ) : ℚ)] q := by
      intro a b
      dsimp only [q']
      rw [eval_eval₂_C]
      congr 2; funext i; fin_cases i <;> simp
    have hq'_van : ∀ a b : ℕ, a + b ≤ n → MvPolynomial.eval ![(a : ℚ), (b : ℚ)] q' = 0 := by
      intro a b hab
      rw [hq'_eval a b]
      have h1 := hvan a (b + 1) (by omega)
      rw [hp_eq, map_mul, MvPolynomial.eval_X] at h1
      simp only [Matrix.cons_val_one] at h1
      have hpos : ((b + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      exact (mul_eq_zero.mp h1).resolve_left hpos
    have hq'_all := ih q' hq'_deg hq'_van
    intro a b
    cases b with
    | zero =>
      rw [hp_eq, map_mul, MvPolynomial.eval_X]
      simp
    | succ b =>
      rw [hp_eq, map_mul, MvPolynomial.eval_X]
      have h0 := hq'_all a b
      rw [hq'_eval a b] at h0
      rw [h0, mul_zero]

private lemma isPoly_p3_of_lin {k : ℕ} {e : (Fin k → ℕ) → ℤ}
    (he : IsPoly k 1 (fun x => (e x : ℚ))) :
    IsPoly k 3 (fun x => (p3 (e x) : ℚ)) := by
  have h1 := he.add (IsPoly.const k 1 1)
  have h2 := he.add (IsPoly.const k 1 2)
  have h3 := he.add (IsPoly.const k 1 3)
  have hmul : IsPoly k 3 (fun x => (((e x : ℚ) + 1) * ((e x : ℚ) + 2) * ((e x : ℚ) + 3)) / 6) := by
    have hm := ((h1.mul h2).mul h3).smul (1 / 6 : ℚ)
    exact hm.congr (fun x => by ring)
  exact hmul.congr (fun x => (p3_eq_rat (e x)).symm)

private lemma isPolyOn_lin {k : ℕ} {P : (Fin k → ℕ) → Prop} (f : (Fin k → ℕ) → ℕ)
    (g : (Fin k → ℕ) → ℚ) (hg : IsPoly k 1 g) (h : ∀ x, P x → (f x : ℚ) = g x) :
    IsPolyOn k 1 P (fun x => (f x : ℚ)) := by
  rcases hg with ⟨p, hp, hpe⟩
  exact ⟨p, hp, fun x hx => (h x hx).trans (hpe x)⟩

private lemma isPoly_lin1 (c0 c1 : ℚ) :
    IsPoly 1 1 (fun x => c0 + c1 * (x 0 : ℚ)) :=
  (IsPoly.const 1 1 c0).add ((IsPoly.var 1 0).smul c1)

private lemma isPoly_lin2 (c0 c1 c2 : ℚ) :
    IsPoly 2 1 (fun x => c0 + c1 * (x 0 : ℚ) + c2 * (x 1 : ℚ)) :=
  ((IsPoly.const 2 1 c0).add ((IsPoly.var 2 0).smul c1)).add ((IsPoly.var 2 1).smul c2)

private lemma isPoly_lin3 (c0 c1 c2 c3 : ℚ) :
    IsPoly 3 1 (fun x => c0 + c1 * (x 0 : ℚ) + c2 * (x 1 : ℚ) + c3 * (x 2 : ℚ)) :=
  (((IsPoly.const 3 1 c0).add ((IsPoly.var 3 0).smul c1)).add
    ((IsPoly.var 3 1).smul c2)).add ((IsPoly.var 3 2).smul c3)

private lemma isPoly_lin4 (c0 c1 c2 c3 c4 : ℚ) :
    IsPoly 4 1 (fun x => c0 + c1 * (x 0 : ℚ) + c2 * (x 1 : ℚ) + c3 * (x 2 : ℚ) + c4 * (x 3 : ℚ)) :=
  ((((IsPoly.const 4 1 c0).add ((IsPoly.var 4 0).smul c1)).add
    ((IsPoly.var 4 1).smul c2)).add ((IsPoly.var 4 2).smul c3)).add ((IsPoly.var 4 3).smul c4)

private lemma isPoly_lin5 (c0 c1 c2 c3 c4 c5 : ℚ) :
    IsPoly 5 1 (fun x => c0 + c1 * (x 0 : ℚ) + c2 * (x 1 : ℚ) + c3 * (x 2 : ℚ) +
      c4 * (x 3 : ℚ) + c5 * (x 4 : ℚ)) :=
  (((((IsPoly.const 5 1 c0).add ((IsPoly.var 5 0).smul c1)).add
    ((IsPoly.var 5 1).smul c2)).add ((IsPoly.var 5 2).smul c3)).add
    ((IsPoly.var 5 3).smul c4)).add ((IsPoly.var 5 4).smul c5)

private lemma isPoly_p3_4 (c0 c1 c2 c3 c4 : ℤ) :
    IsPoly 4 3 (fun x => (p3 (c0 + c1 * (x 0 : ℤ) + c2 * (x 1 : ℤ) + c3 * (x 2 : ℤ) + c4 * (x 3 : ℤ)) : ℚ)) :=
  isPoly_p3_of_lin ((isPoly_lin4 c0 c1 c2 c3 c4).congr (fun x => by push_cast; ring))

private lemma isPoly_p3_5 (c0 c1 c2 c3 c4 c5 : ℤ) :
    IsPoly 5 3 (fun x => (p3 (c0 + c1 * (x 0 : ℤ) + c2 * (x 1 : ℤ) + c3 * (x 2 : ℤ) +
      c4 * (x 3 : ℤ) + c5 * (x 4 : ℤ)) : ℚ)) :=
  isPoly_p3_of_lin ((isPoly_lin5 c0 c1 c2 c3 c4 c5).congr (fun x => by push_cast; ring))

/-! ### Subsection 3.1: `f₀(S)` (`4 × 4` magic squares of line sum `S`) -/

def f0Box1 (S : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  box3Set 0 S (fun _ => 0) (fun a => S - a) (fun a b => S - a - b) (fun _ _ => S)

def f0Box2 (S : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  box3Set 0 S (fun a => S - a + 1) (fun _ => S) (fun _ _ => 0) (fun a b => 2 * S - a - b)

def f0Dom (S : ℕ) : Finset (ℕ × ℕ × ℕ) := f0Box1 S ∪ f0Box2 S

private lemma f0Box_disj (S : ℕ) : Disjoint (f0Box1 S) (f0Box2 S) := by
  rw [Finset.disjoint_left]
  rintro ⟨a, b, c⟩ h1 h2
  simp only [f0Box1, f0Box2, mem_box3Set] at h1 h2
  omega

private lemma mem_f0Dom {S a b c : ℕ} :
    (a, b, c) ∈ f0Dom S ↔ a ≤ S ∧ b ≤ S ∧ c ≤ S ∧ S ≤ a + b + c ∧ a + b + c ≤ 2 * S := by
  simp only [f0Dom, f0Box1, f0Box2, Finset.mem_union, mem_box3Set]
  omega

def f0Term (S a b c : ℕ) : ℤ :=
  N24Fast S a b c (2 * (S : ℤ) - a - b - c) *
    N24Fast S ((S : ℤ) - a) ((S : ℤ) - b) ((S : ℤ) - c) ((a : ℤ) + b + c - S)

def f0Fast (S : ℕ) : ℤ :=
  sumIccInt 0 S (fun a => sumIccInt 0 (S - a) (fun b => sumIccInt (S - a - b) S (fun c => f0Term S a b c))) +
  sumIccInt 0 S (fun a => sumIccInt (S - a + 1) S (fun b => sumIccInt 0 (2 * S - a - b) (fun c => f0Term S a b c)))

private lemma f0Fast_eq_sum (S : ℕ) :
    f0Fast S = ∑ p ∈ f0Dom S, f0Term S p.1 p.2.1 p.2.2 := by
  rw [f0Dom, Finset.sum_union (f0Box_disj S), f0Box1, f0Box2, sum_box3Set, sum_box3Set]
  simp only [f0Fast, sumIccInt_eq]

private lemma matCount_f0_eq_f0Fast (S : ℕ) :
    (matCount ![S, S, S, S] ![S, S, S, S] : ℤ) = f0Fast S := by
  rw [matCount_eq_sum_N24 _ _ (by simp [Fin.sum_univ_four]), f0Fast_eq_sum]
  refine Finset.sum_bij (fun d _ => (d 0, d 1, d 2)) ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hd
    have h0 := hd.1 0; have h1 := hd.1 1; have h2 := hd.1 2; have h3 := hd.1 3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
    rw [mem_f0Dom]; omega
  · intro d1 hd1 d2 hd2 hEq
    simp only [Finset.mem_filter, Fin.sum_univ_four] at hd1 hd2
    have h0 : d1 0 = d2 0 := congrArg Prod.fst hEq
    have h1 : d1 1 = d2 1 := congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) hEq
    have h2 : d1 2 = d2 2 := congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) hEq
    funext j; fin_cases j <;> simp_all <;> omega
  · intro p hp
    rcases p with ⟨a, b, c⟩
    rw [mem_f0Dom] at hp
    refine ⟨![a, b, c, 2 * S - a - b - c], ?_, rfl⟩
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨fun j => ?_, by omega⟩
    fin_cases j <;> simp <;> omega
  · intro d hd
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hd
    have h0 := hd.1 0; have h1 := hd.1 1; have h2 := hd.1 2; have h3 := hd.1 3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
    rw [N24_eq_N24Fast, N24_eq_N24Fast]
    dsimp only [f0Term]
    have hd3 : (d 3 : ℤ) = 2 * (S : ℤ) - d 0 - d 1 - d 2 := by omega
    have hs0 : ((S - d 0 : ℕ) : ℤ) = (S : ℤ) - d 0 := by omega
    have hs1 : ((S - d 1 : ℕ) : ℤ) = (S : ℤ) - d 1 := by omega
    have hs2 : ((S - d 2 : ℕ) : ℤ) = (S : ℤ) - d 2 := by omega
    have hs3 : ((S - d 3 : ℕ) : ℤ) = (d 0 : ℤ) + d 1 + d 2 - S := by omega
    have hS0 : (![S, S, S, S] : Fin 4 → ℕ) 0 = S := rfl
    have hS1 : (![S, S, S, S] : Fin 4 → ℕ) 1 = S := rfl
    have hS2 : (![S, S, S, S] : Fin 4 → ℕ) 2 = S := rfl
    have hS3 : (![S, S, S, S] : Fin 4 → ℕ) 3 = S := rfl
    rw [hS0, hS1, hS2, hS3, hd3, hs0, hs1, hs2, hs3]

-- Polymorphic domain polynomiality lemmas for f0
private lemma isPoly_f0_base {g : ℕ → ℕ → ℕ → ℕ → ℚ}
    (hg : IsPoly 4 6 (fun x => g (x 0) (x 1) (x 2) (x 3))) :
    IsPoly 1 9 (fun x => ∑ p ∈ f0Dom (x 0), g (x 0) p.1 p.2.1 p.2.2) := by
  have h1 : IsPoly 1 9 (fun x => ∑ p ∈ f0Box1 (x 0), g (x 0) p.1 p.2.1 p.2.2) :=
    isPoly_box3_1 (fun _ => 0) (fun S => S) (fun _ _ => 0) (fun S a => S - a)
      (fun S a b => S - a - b) (fun S _ _ => S)
      (isPolyOn_lin _ _ (isPoly_lin1 0 0) (fun _ _ => by simp))
      (isPolyOn_lin _ _ (isPoly_lin1 0 1) (fun _ _ => by simp)) (fun _ => by omega)
      (isPolyOn_lin _ _ (isPoly_lin2 0 0 0) (fun _ _ => by simp))
      (isPolyOn_lin _ _ (isPoly_lin2 0 (-1) 1) (fun y hy => by rw [Nat.cast_sub hy.2]; ring))
      (fun _ _ _ _ => by omega)
      (isPolyOn_lin _ _ (isPoly_lin3 0 (-1) (-1) 1) (fun y hy => by
        have h1 : y 1 ≤ y 2 := hy.2.1; have h2 : y 0 ≤ y 2 - y 1 := hy.2.2.2
        rw [Nat.cast_sub h2, Nat.cast_sub h1]; ring))
      (isPolyOn_lin _ _ (isPoly_lin3 0 0 0 1) (fun _ _ => by simp))
      (fun _ _ _ _ _ _ _ => by omega) hg
  have h2 : IsPoly 1 9 (fun x => ∑ p ∈ f0Box2 (x 0), g (x 0) p.1 p.2.1 p.2.2) :=
    isPoly_box3_1 (fun _ => 0) (fun S => S) (fun S a => S - a + 1) (fun S _ => S)
      (fun _ _ _ => 0) (fun S a b => 2 * S - a - b)
      (isPolyOn_lin _ _ (isPoly_lin1 0 0) (fun _ _ => by simp))
      (isPolyOn_lin _ _ (isPoly_lin1 0 1) (fun _ _ => by simp)) (fun _ => by omega)
      (isPolyOn_lin _ _ (isPoly_lin2 1 (-1) 1) (fun y hy => by rw [Nat.cast_add, Nat.cast_sub hy.2]; push_cast; ring))
      (isPolyOn_lin _ _ (isPoly_lin2 0 0 1) (fun _ _ => by simp))
      (fun _ _ _ _ => by omega)
      (isPolyOn_lin _ _ (isPoly_lin3 0 0 0 0) (fun _ _ => by simp))
      (isPolyOn_lin _ _ (isPoly_lin3 0 (-1) (-1) 2) (fun y hy => by
        have h1 : y 1 ≤ 2 * y 2 := by omega
        have h2 : y 0 ≤ 2 * y 2 - y 1 := by omega
        rw [Nat.cast_sub h2, Nat.cast_sub h1]; push_cast; ring))
      (fun _ _ _ _ _ _ _ => by omega) hg
  exact (h1.add h2).congr (fun x => (Finset.sum_union (f0Box_disj (x 0))).symm)

private lemma isPoly_f0_ab_le {g : ℕ → ℕ → ℕ → ℕ → ℚ}
    (hg : IsPoly 4 6 (fun x => g (x 0) (x 1) (x 2) (x 3))) :
    IsPoly 1 9 (fun x => ∑ p ∈ (f0Dom (x 0)).filter (fun p => p.1 + p.2.1 ≤ x 0), g (x 0) p.1 p.2.1 p.2.2) := by
  have hdom : ∀ S, (f0Dom S).filter (fun p => p.1 + p.2.1 ≤ S) = f0Box1 S := by
    intro S; ext ⟨a, b, c⟩; simp only [Finset.mem_filter, mem_f0Dom, f0Box1, mem_box3Set]; omega
  simp_rw [hdom]
  exact isPoly_box3_1 (fun _ => 0) (fun S => S) (fun _ _ => 0) (fun S a => S - a)
    (fun S a b => S - a - b) (fun S _ _ => S)
    (isPolyOn_lin _ _ (isPoly_lin1 0 0) (fun _ _ => by simp))
    (isPolyOn_lin _ _ (isPoly_lin1 0 1) (fun _ _ => by simp)) (fun _ => by omega)
    (isPolyOn_lin _ _ (isPoly_lin2 0 0 0) (fun _ _ => by simp))
    (isPolyOn_lin _ _ (isPoly_lin2 0 (-1) 1) (fun y hy => by rw [Nat.cast_sub hy.2]; ring))
    (fun _ _ _ _ => by omega)
    (isPolyOn_lin _ _ (isPoly_lin3 0 (-1) (-1) 1) (fun y hy => by
      have h1 : y 1 ≤ y 2 := hy.2.1; have h2 : y 0 ≤ y 2 - y 1 := hy.2.2.2
      rw [Nat.cast_sub h2, Nat.cast_sub h1]; ring))
    (isPolyOn_lin _ _ (isPoly_lin3 0 0 0 1) (fun _ _ => by simp))
    (fun _ _ _ _ _ _ _ => by omega) hg

private lemma isPoly_f0_ab_le_ac_ge {g : ℕ → ℕ → ℕ → ℕ → ℚ}
    (hg : IsPoly 4 6 (fun x => g (x 0) (x 1) (x 2) (x 3))) :
    IsPoly 1 9 (fun x => ∑ p ∈ (f0Dom (x 0)).filter (fun p => p.1 + p.2.1 ≤ x 0 ∧ x 0 ≤ p.1 + p.2.2),
      g (x 0) p.1 p.2.1 p.2.2) := by
  have hdom : ∀ S, (f0Dom S).filter (fun p => p.1 + p.2.1 ≤ S ∧ S ≤ p.1 + p.2.2) =
      box3Set 0 S (fun _ => 0) (fun a => S - a) (fun a _ => S - a) (fun _ _ => S) := by
    intro S; ext ⟨a, b, c⟩; simp only [Finset.mem_filter, mem_f0Dom, mem_box3Set]; omega
  simp_rw [hdom]
  exact isPoly_box3_1 (fun _ => 0) (fun S => S) (fun _ _ => 0) (fun S a => S - a)
    (fun S a _ => S - a) (fun S _ _ => S)
    (isPolyOn_lin _ _ (isPoly_lin1 0 0) (fun _ _ => by simp))
    (isPolyOn_lin _ _ (isPoly_lin1 0 1) (fun _ _ => by simp)) (fun _ => by omega)
    (isPolyOn_lin _ _ (isPoly_lin2 0 0 0) (fun _ _ => by simp))
    (isPolyOn_lin _ _ (isPoly_lin2 0 (-1) 1) (fun y hy => by rw [Nat.cast_sub hy.2]; ring))
    (fun _ _ _ _ => by omega)
    (isPolyOn_lin _ _ (isPoly_lin3 0 0 (-1) 1) (fun y hy => by rw [Nat.cast_sub hy.2.1]; ring))
    (isPolyOn_lin _ _ (isPoly_lin3 0 0 0 1) (fun _ _ => by simp))
    (fun _ _ _ _ _ _ _ => by omega) hg

/-- Any `S₄` permutation of `(a, b, c, d)` preserves `f0Dom S` and `IsPoly 4 6`. -/
private lemma f0_perm_sum (S : ℕ) (σ : Equiv.Perm (Fin 4)) (g : (Fin 4 → ℕ) → ℚ) :
    (∑ p ∈ f0Dom S, g ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2]) =
      ∑ p ∈ f0Dom S, g (fun j => ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] (σ j)) := by
  let vec (p : ℕ × ℕ × ℕ) : Fin 4 → ℕ := ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2]
  refine Finset.sum_bij (fun p _ => (vec p (σ.symm 0), vec p (σ.symm 1), vec p (σ.symm 2))) ?_ ?_ ?_ ?_
  · intro p hp
    rcases p with ⟨a, b, c⟩
    rw [mem_f0Dom] at hp ⊢
    have hle : ∀ j : Fin 4, vec (a, b, c) j ≤ S := by intro j; fin_cases j <;> simp [vec] <;> omega
    have hsum : ∑ j : Fin 4, vec (a, b, c) (σ.symm j) = 2 * S := by
      rw [Equiv.sum_comp σ.symm (vec (a, b, c)), Fin.sum_univ_four]; simp [vec]; omega
    rw [Fin.sum_univ_four] at hsum
    have h3 := hle (σ.symm 3)
    exact ⟨hle _, hle _, hle _, by omega, by omega⟩
  · intro p1 hp1 p2 hp2 hEq
    rcases p1 with ⟨a1, b1, c1⟩; rcases p2 with ⟨a2, b2, c2⟩
    rw [mem_f0Dom] at hp1 hp2
    have h0 : vec (a1, b1, c1) (σ.symm 0) = vec (a2, b2, c2) (σ.symm 0) := congrArg Prod.fst hEq
    have h1 : vec (a1, b1, c1) (σ.symm 1) = vec (a2, b2, c2) (σ.symm 1) := congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) hEq
    have h2 : vec (a1, b1, c1) (σ.symm 2) = vec (a2, b2, c2) (σ.symm 2) := congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) hEq
    have hsum1 : ∑ j : Fin 4, vec (a1, b1, c1) (σ.symm j) = 2 * S := by
      rw [Equiv.sum_comp σ.symm, Fin.sum_univ_four]; simp [vec]; omega
    have hsum2 : ∑ j : Fin 4, vec (a2, b2, c2) (σ.symm j) = 2 * S := by
      rw [Equiv.sum_comp σ.symm, Fin.sum_univ_four]; simp [vec]; omega
    rw [Fin.sum_univ_four] at hsum1 hsum2
    have h3 : vec (a1, b1, c1) (σ.symm 3) = vec (a2, b2, c2) (σ.symm 3) := by omega
    have hall : ∀ j : Fin 4, vec (a1, b1, c1) j = vec (a2, b2, c2) j := by
      intro j
      have hj := Equiv.apply_symm_apply σ.symm j
      rw [← hj]
      have : ∀ k : Fin 4, vec (a1, b1, c1) (σ.symm k) = vec (a2, b2, c2) (σ.symm k) := by
        intro k; fin_cases k <;> assumption
      simpa using this (σ j)
    have ha := hall 0; have hb := hall 1; have hc := hall 2
    simp [vec] at ha hb hc
    exact Prod.ext ha (Prod.ext hb hc)
  · intro q hq
    rcases q with ⟨a, b, c⟩
    rw [mem_f0Dom] at hq
    have hle : ∀ j : Fin 4, vec (a, b, c) j ≤ S := by intro j; fin_cases j <;> simp [vec] <;> omega
    have hsum : ∑ j : Fin 4, vec (a, b, c) (σ j) = 2 * S := by
      rw [Equiv.sum_comp σ, Fin.sum_univ_four]; simp [vec]; omega
    rw [Fin.sum_univ_four] at hsum
    have h3 := hle (σ 3)
    refine ⟨(vec (a, b, c) (σ 0), vec (a, b, c) (σ 1), vec (a, b, c) (σ 2)),
      mem_f0Dom.mpr ⟨hle _, hle _, hle _, by omega, by omega⟩, ?_⟩
    have hvec_eq : ∀ j : Fin 4, vec (vec (a, b, c) (σ 0), vec (a, b, c) (σ 1), vec (a, b, c) (σ 2)) j =
        vec (a, b, c) (σ j) := by
      intro j
      set u := vec (a, b, c)
      fin_cases j
      · rfl
      · rfl
      · rfl
      · change 2 * S - u (σ 0) - u (σ 1) - u (σ 2) = u (σ 3); omega
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · dsimp only; rw [hvec_eq (σ.symm 0), Equiv.apply_symm_apply]; rfl
    · dsimp only; rw [hvec_eq (σ.symm 1), Equiv.apply_symm_apply]; rfl
    · dsimp only; rw [hvec_eq (σ.symm 2), Equiv.apply_symm_apply]; rfl
  · intro p hp
    rcases p with ⟨a, b, c⟩
    rw [mem_f0Dom] at hp
    have hsum : ∑ j : Fin 4, vec (a, b, c) (σ.symm j) = 2 * S := by
      rw [Equiv.sum_comp σ.symm, Fin.sum_univ_four]; simp [vec]; omega
    rw [Fin.sum_univ_four] at hsum
    congr 1; funext j
    have hvec_eq : ∀ k : Fin 4, vec (vec (a, b, c) (σ.symm 0), vec (a, b, c) (σ.symm 1), vec (a, b, c) (σ.symm 2)) k =
        vec (a, b, c) (σ.symm k) := by
      intro k
      set u := vec (a, b, c)
      fin_cases k
      · rfl
      · rfl
      · rfl
      · change 2 * S - u (σ.symm 0) - u (σ.symm 1) - u (σ.symm 2) = u (σ.symm 3); omega
    have hj := hvec_eq (σ j)
    rw [Equiv.symm_apply_apply] at hj
    exact hj.symm

/-- `f0Fast S` is a polynomial of degree `≤ 9` in `S`. -/
private lemma isPoly_f0Fast : IsPoly 1 9 (fun x => (f0Fast (x 0) : ℚ)) := by
  -- Express f0Term via homogeneous p3 sums on f0Dom S
  let T0 (S : ℕ) (v : Fin 4 → ℕ) : ℚ :=
    (p3 S : ℚ) - (p3 ((S : ℤ) - 1 - v 0) : ℚ) - (p3 ((S : ℤ) - 1 - v 1) : ℚ) -
      (p3 ((S : ℤ) - 1 - v 2) : ℚ) - (p3 ((S : ℤ) - 1 - v 3) : ℚ)
  let B0 (S : ℕ) (v : Fin 4 → ℕ) : ℚ :=
    (p3 S : ℚ) - (p3 ((v 0 : ℤ) - 1) : ℚ) - (p3 ((v 1 : ℤ) - 1) : ℚ) -
      (p3 ((v 2 : ℤ) - 1) : ℚ) - (p3 ((v 3 : ℤ) - 1) : ℚ)
  let pairT (S : ℕ) (v : Fin 4 → ℕ) (i j : Fin 4) : ℚ :=
    if v i + v j ≤ S then (p3 ((S : ℤ) - 2 - v i - v j) : ℚ) else 0
  let pairB (S : ℕ) (v : Fin 4 → ℕ) (i j : Fin 4) : ℚ :=
    if S ≤ v i + v j then (p3 ((v i : ℤ) + v j - S - 2) : ℚ) else 0
  let T (S : ℕ) (v : Fin 4 → ℕ) : ℚ :=
    T0 S v + pairT S v 0 1 + pairT S v 0 2 + pairT S v 0 3 +
      pairT S v 1 2 + pairT S v 1 3 + pairT S v 2 3
  let B (S : ℕ) (v : Fin 4 → ℕ) : ℚ :=
    B0 S v + pairB S v 0 1 + pairB S v 0 2 + pairB S v 0 3 +
      pairB S v 1 2 + pairB S v 1 3 + pairB S v 2 3
  have hterm : ∀ S a b c, (a, b, c) ∈ f0Dom S →
      (f0Term S a b c : ℚ) =
        T S ![a, b, c, 2 * S - a - b - c] * B S ![a, b, c, 2 * S - a - b - c] := by
    intro S a b c hmem
    rw [mem_f0Dom] at hmem
    set d := 2 * S - a - b - c
    have hd : (d : ℤ) = 2 * (S : ℤ) - a - b - c := by omega
    have hN1 : (N24Fast S a b c d : ℚ) = T S ![a, b, c, d] := by
      unfold N24Fast
      have hb0 : b3 (S : ℤ) = p3 S := b3_eq_p3_of_ge_neg3 (by omega)
      have hb1 : b3 ((S : ℤ) - ((a : ℤ) + 1)) = p3 ((S : ℤ) - 1 - a) := by
        rw [show (S : ℤ) - ((a : ℤ) + 1) = (S : ℤ) - 1 - a by ring]; exact b3_eq_p3_of_ge_neg3 (by omega)
      have hb2 : b3 ((S : ℤ) - ((b : ℤ) + 1)) = p3 ((S : ℤ) - 1 - b) := by
        rw [show (S : ℤ) - ((b : ℤ) + 1) = (S : ℤ) - 1 - b by ring]; exact b3_eq_p3_of_ge_neg3 (by omega)
      have hb3 : b3 ((S : ℤ) - ((c : ℤ) + 1)) = p3 ((S : ℤ) - 1 - c) := by
        rw [show (S : ℤ) - ((c : ℤ) + 1) = (S : ℤ) - 1 - c by ring]; exact b3_eq_p3_of_ge_neg3 (by omega)
      have hb4 : b3 ((S : ℤ) - ((d : ℤ) + 1)) = p3 ((S : ℤ) - 1 - d) := by
        rw [show (S : ℤ) - ((d : ℤ) + 1) = (S : ℤ) - 1 - d by ring]; exact b3_eq_p3_of_ge_neg3 (by omega)
      have hp2 : ∀ u v : ℕ, b3 ((S : ℤ) - ((u : ℤ) + v + 2)) =
          if u + v ≤ S then p3 ((S : ℤ) - 2 - u - v) else 0 := by
        intro u v
        by_cases h : u + v ≤ S
        · rw [if_pos h, show (S : ℤ) - ((u : ℤ) + v + 2) = (S : ℤ) - 2 - u - v by ring]
          exact b3_eq_p3_of_ge_neg3 (by omega)
        · rw [if_neg h]; unfold b3; rw [if_neg (by omega)]
      have h3_0 : b3 ((S : ℤ) - ((a : ℤ) + b + c + 3)) = 0 := by unfold b3; rw [if_neg (by omega)]
      have h3_1 : b3 ((S : ℤ) - ((a : ℤ) + b + d + 3)) = 0 := by unfold b3; rw [if_neg (by omega)]
      have h3_2 : b3 ((S : ℤ) - ((a : ℤ) + c + d + 3)) = 0 := by unfold b3; rw [if_neg (by omega)]
      have h3_3 : b3 ((S : ℤ) - ((b : ℤ) + c + d + 3)) = 0 := by unfold b3; rw [if_neg (by omega)]
      have h4_0 : b3 ((S : ℤ) - ((a : ℤ) + b + c + d + 4)) = 0 := by unfold b3; rw [if_neg (by omega)]
      rw [hb0, hb1, hb2, hb3, hb4, hp2 a b, hp2 a c, hp2 a d, hp2 b c, hp2 b d, hp2 c d,
        h3_0, h3_1, h3_2, h3_3, h4_0]
      simp only [T, T0, pairT, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      push_cast; ring
    have hN2 : (N24Fast S ((S : ℤ) - a) ((S : ℤ) - b) ((S : ℤ) - c) ((S : ℤ) - d) : ℚ) = B S ![a, b, c, d] := by
      unfold N24Fast
      have hb0 : b3 (S : ℤ) = p3 S := b3_eq_p3_of_ge_neg3 (by omega)
      have hb1 : ∀ u : ℕ, u ≤ S → b3 ((S : ℤ) - (((S : ℤ) - u) + 1)) = p3 ((u : ℤ) - 1) := by
        intro u hu; rw [show (S : ℤ) - (((S : ℤ) - u) + 1) = (u : ℤ) - 1 by ring]
        exact b3_eq_p3_of_ge_neg3 (by omega)
      have hp2 : ∀ u v : ℕ, b3 ((S : ℤ) - (((S : ℤ) - u) + ((S : ℤ) - v) + 2)) =
          if S ≤ u + v then p3 ((u : ℤ) + v - S - 2) else 0 := by
        intro u v
        rw [show (S : ℤ) - (((S : ℤ) - u) + ((S : ℤ) - v) + 2) = (u : ℤ) + v - S - 2 by ring]
        by_cases h : S ≤ u + v
        · rw [if_pos h]; exact b3_eq_p3_of_ge_neg3 (by omega)
        · rw [if_neg h]; unfold b3; rw [if_neg (by omega)]
      have h3_0 : b3 ((S : ℤ) - (((S : ℤ) - a) + ((S : ℤ) - b) + ((S : ℤ) - c) + 3)) = 0 := by
        unfold b3; rw [if_neg (by omega)]
      have h3_1 : b3 ((S : ℤ) - (((S : ℤ) - a) + ((S : ℤ) - b) + ((S : ℤ) - d) + 3)) = 0 := by
        unfold b3; rw [if_neg (by omega)]
      have h3_2 : b3 ((S : ℤ) - (((S : ℤ) - a) + ((S : ℤ) - c) + ((S : ℤ) - d) + 3)) = 0 := by
        unfold b3; rw [if_neg (by omega)]
      have h3_3 : b3 ((S : ℤ) - (((S : ℤ) - b) + ((S : ℤ) - c) + ((S : ℤ) - d) + 3)) = 0 := by
        unfold b3; rw [if_neg (by omega)]
      have h4_0 : b3 ((S : ℤ) - (((S : ℤ) - a) + ((S : ℤ) - b) + ((S : ℤ) - c) + ((S : ℤ) - d) + 4)) = 0 := by
        unfold b3; rw [if_neg (by omega)]
      rw [hb0, hb1 a hmem.1, hb1 b hmem.2.1, hb1 c hmem.2.2.1, hb1 d (by omega),
        hp2 a b, hp2 a c, hp2 a d, hp2 b c, hp2 b d, hp2 c d, h3_0, h3_1, h3_2, h3_3, h4_0]
      simp only [B, B0, pairB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      push_cast; ring
    have hd' : (a : ℤ) + b + c - S = (S : ℤ) - d := by omega
    unfold f0Term
    rw [← hd, hd', Int.cast_mul, hN1, hN2]
  -- By S₄ symmetry, B's 6 pair terms all have the same sum against T, and T's 6 pair terms all have the same sum against B0!
  have hsymB : ∀ S (i j : Fin 4), i ≠ j →
      (∑ p ∈ f0Dom S, T S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] *
          pairB S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] i j) =
      ∑ p ∈ f0Dom S, T S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] *
          pairB S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] 2 3 := by
    intro S i j hij
    -- Pick σ ∈ Perm (Fin 4) with σ 2 = i, σ 3 = j
    have hex : ∃ σ : Equiv.Perm (Fin 4), σ 2 = i ∧ σ 3 = j := by
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij |
        (exact ⟨Equiv.refl _, by decide, by decide⟩) |
        (exact ⟨Equiv.swap 0 2, by decide, by decide⟩) |
        (exact ⟨Equiv.swap 1 2, by decide, by decide⟩) |
        (exact ⟨Equiv.swap 0 3, by decide, by decide⟩) |
        (exact ⟨Equiv.swap 1 3, by decide, by decide⟩) |
        (exact ⟨Equiv.swap 2 3, by decide, by decide⟩) |
        (exact ⟨(Equiv.swap 0 2).trans (Equiv.swap 1 3), by decide, by decide⟩) |
        (exact ⟨(Equiv.swap 0 3).trans (Equiv.swap 1 2), by decide, by decide⟩) |
        (exact ⟨(Equiv.swap 0 2).trans (Equiv.swap 2 3), by decide, by decide⟩) |
        (exact ⟨(Equiv.swap 1 2).trans (Equiv.swap 2 3), by decide, by decide⟩) |
        (exact ⟨(Equiv.swap 0 3).trans (Equiv.swap 2 3), by decide, by decide⟩) |
        (exact ⟨(Equiv.swap 1 3).trans (Equiv.swap 2 3), by decide, by decide⟩)
    rcases hex with ⟨σ, hσ2, hσ3⟩
    rw [f0_perm_sum S σ (fun v => T S v * pairB S v 2 3)]
    apply Finset.sum_congr rfl
    intro p _
    have hTinv : T S (fun k => ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] (σ k)) =
        T S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] := by
      let v := ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2]
      have hT0 : T0 S (fun k => v (σ k)) = T0 S v := by
        dsimp only [T0]
        have hsum : ∑ k : Fin 4, (p3 ((S : ℤ) - 1 - v (σ k)) : ℚ) = ∑ k : Fin 4, (p3 ((S : ℤ) - 1 - v k) : ℚ) :=
          Equiv.sum_comp σ (fun k => (p3 ((S : ℤ) - 1 - v k) : ℚ))
        rw [Fin.sum_univ_four, Fin.sum_univ_four] at hsum
        linarith
      have hpair : pairT S (fun k => v (σ k)) 0 1 + pairT S (fun k => v (σ k)) 0 2 +
          pairT S (fun k => v (σ k)) 0 3 + pairT S (fun k => v (σ k)) 1 2 +
          pairT S (fun k => v (σ k)) 1 3 + pairT S (fun k => v (σ k)) 2 3 =
          pairT S v 0 1 + pairT S v 0 2 + pairT S v 0 3 +
          pairT S v 1 2 + pairT S v 1 3 + pairT S v 2 3 := by
        have hsym : ∀ a b : Fin 4, pairT S v a b = pairT S v b a := by
          intro a b; dsimp only [pairT]; rw [Nat.add_comm (v a) (v b)]
          by_cases h : v b + v a ≤ S <;> simp [h]; ring
        have htot : ∀ w : Fin 4 → ℕ,
            2 * (pairT S w 0 1 + pairT S w 0 2 + pairT S w 0 3 + pairT S w 1 2 + pairT S w 1 3 + pairT S w 2 3) =
            ∑ a : Fin 4, ∑ b : Fin 4, if a ≠ b then pairT S w a b else 0 := by
          intro w
          rw [Fin.sum_univ_four]; simp only [Fin.sum_univ_four]
          have hsymw : ∀ a b : Fin 4, pairT S w a b = pairT S w b a := by
            intro a b; dsimp only [pairT]; rw [Nat.add_comm (w a) (w b)]
            by_cases h : w b + w a ≤ S <;> simp [h]; ring
          simp only [ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte,
            show (0 : Fin 4) ≠ 1 by decide, show (0 : Fin 4) ≠ 2 by decide, show (0 : Fin 4) ≠ 3 by decide,
            show (1 : Fin 4) ≠ 0 by decide, show (1 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 3 by decide,
            show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide, show (2 : Fin 4) ≠ 3 by decide,
            show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide,
            hsymw 1 0, hsymw 2 0, hsymw 3 0, hsymw 2 1, hsymw 3 1, hsymw 3 2]
          ring
        have h1 := htot (fun k => v (σ k))
        have h2 := htot v
        have heq : (∑ a : Fin 4, ∑ b : Fin 4, if a ≠ b then pairT S (fun k => v (σ k)) a b else 0) =
            ∑ a : Fin 4, ∑ b : Fin 4, if a ≠ b then pairT S v a b else 0 := by
          rw [← Equiv.sum_comp σ (fun a => ∑ b : Fin 4, if a ≠ b then pairT S v a b else 0)]
          apply Finset.sum_congr rfl; intro a _
          rw [← Equiv.sum_comp σ (fun b => if σ a ≠ b then pairT S v (σ a) b else 0)]
          apply Finset.sum_congr rfl; intro b _
          simp [pairT, σ.injective.ne_iff]
        linarith
      dsimp only [T]; linarith
    rw [hTinv]
    simp only [pairB, hσ2, hσ3]
  -- Similarly T's 6 pair terms all have the same sum against B0
  have hsymT : ∀ S (i j : Fin 4), i ≠ j →
      (∑ p ∈ f0Dom S, pairT S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] i j *
          B0 S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2]) =
      ∑ p ∈ f0Dom S, pairT S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] 0 1 *
          B0 S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] := by
    intro S i j hij
    have hex : ∃ σ : Equiv.Perm (Fin 4), σ 0 = i ∧ σ 1 = j := by
      let σ1 : Equiv.Perm (Fin 4) := Equiv.swap 0 i
      let k : Fin 4 := σ1 1
      have hki : k ≠ i := by
        intro h
        have : (1 : Fin 4) = 0 := σ1.injective (by simp [k, σ1, h])
        exact absurd this (by decide)
      refine ⟨σ1.trans (Equiv.swap k j), ?_, ?_⟩
      · simp [σ1, Equiv.swap_apply_of_ne_of_ne hki.symm hij]
      · simp [k]
    rcases hex with ⟨σ, hσ0, hσ1⟩
    rw [f0_perm_sum S σ (fun v => pairT S v 0 1 * B0 S v)]
    apply Finset.sum_congr rfl; intro p _
    let v := ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2]
    have hB0 : B0 S (fun k => v (σ k)) = B0 S v := by
      dsimp only [B0]
      have hsum : ∑ k : Fin 4, (p3 ((v (σ k) : ℤ) - 1) : ℚ) = ∑ k : Fin 4, (p3 ((v k : ℤ) - 1) : ℚ) :=
        Equiv.sum_comp σ (fun k => (p3 ((v k : ℤ) - 1) : ℚ))
      rw [Fin.sum_univ_four, Fin.sum_univ_four] at hsum; linarith
    change pairT S v i j * B0 S v = pairT S (fun k => v (σ k)) 0 1 * B0 S (fun k => v (σ k))
    rw [hB0]; simp only [pairT, hσ0, hσ1]
  -- Also against pairB 2 3 (i.e. a+b ≤ S), the 4 overlap terms pairT 0 2, 0 3, 1 2, 1 3 are symmetric!
  have hsymOvlp : ∀ S,
      (∑ p ∈ f0Dom S, (pairT S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] 0 2 +
          pairT S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] 0 3 +
          pairT S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] 1 2 +
          pairT S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] 1 3) *
        pairB S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] 2 3) =
      4 * ∑ p ∈ f0Dom S, pairT S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] 0 3 *
        pairB S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] 2 3 := by
    intro S
    simp_rw [add_mul, Finset.sum_add_distrib]
    have h1 : (∑ p ∈ f0Dom S, pairT S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] 0 2 *
        pairB S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] 2 3) =
        ∑ p ∈ f0Dom S, pairT S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] 0 3 *
        pairB S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] 2 3 := by
      rw [f0_perm_sum S (Equiv.swap 2 3) (fun v => pairT S v 0 3 * pairB S v 2 3)]
      apply Finset.sum_congr rfl; intro p _
      let v := ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2]
      change pairT S v 0 2 * pairB S v 2 3 = pairT S (fun k => v (Equiv.swap 2 3 k)) 0 3 * pairB S (fun k => v (Equiv.swap 2 3 k)) 2 3
      simp only [pairT, pairB, Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 2) (by decide : (0 : Fin 4) ≠ 3)]
      rw [Nat.add_comm (v 2) (v 3)]
      by_cases h : S ≤ v 3 + v 2 <;> simp [h]; ring
    have h2 : (∑ p ∈ f0Dom S, pairT S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] 1 3 *
        pairB S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] 2 3) =
        ∑ p ∈ f0Dom S, pairT S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] 0 3 *
        pairB S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] 2 3 := by
      rw [f0_perm_sum S (Equiv.swap 0 1) (fun v => pairT S v 0 3 * pairB S v 2 3)]
      apply Finset.sum_congr rfl; intro p _
      simp only [pairT, pairB, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 4) ≠ 0) (by decide : (2 : Fin 4) ≠ 1),
        Equiv.swap_apply_of_ne_of_ne (by decide : (3 : Fin 4) ≠ 0) (by decide : (3 : Fin 4) ≠ 1)]
    have h3 : (∑ p ∈ f0Dom S, pairT S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] 1 2 *
        pairB S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] 2 3) =
        ∑ p ∈ f0Dom S, pairT S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] 0 3 *
        pairB S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] 2 3 := by
      rw [f0_perm_sum S ((Equiv.swap 0 1).trans (Equiv.swap 2 3)) (fun v => pairT S v 0 3 * pairB S v 2 3)]
      apply Finset.sum_congr rfl; intro p _
      let v := ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2]
      change pairT S v 1 2 * pairB S v 2 3 = pairT S (fun k => v (((Equiv.swap 0 1).trans (Equiv.swap 2 3)) k)) 0 3 *
        pairB S (fun k => v (((Equiv.swap 0 1).trans (Equiv.swap 2 3)) k)) 2 3
      simp only [pairT, pairB, Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 4) ≠ 2) (by decide : (1 : Fin 4) ≠ 3),
        Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 4) ≠ 0) (by decide : (2 : Fin 4) ≠ 1),
        Equiv.swap_apply_of_ne_of_ne (by decide : (3 : Fin 4) ≠ 0) (by decide : (3 : Fin 4) ≠ 1)]
      rw [Nat.add_comm (v 2) (v 3)]
      by_cases h : S ≤ v 3 + v 2 <;> simp [h]; ring
    rw [h1, h2, h3]; ring
  -- Now assemble f0Fast S as a linear combination of 5 IsPoly 1 9 sums!
  have hT0p : IsPoly 4 3 (fun x =>
      (p3 (x 0 : ℤ) : ℚ) - (p3 ((x 0 : ℤ) - 1 - x 1) : ℚ) - (p3 ((x 0 : ℤ) - 1 - x 2) : ℚ) -
        (p3 ((x 0 : ℤ) - 1 - x 3) : ℚ) - (p3 ((x 1 : ℤ) + x 2 + x 3 - x 0 - 1) : ℚ)) :=
    ((((isPoly_p3_4 0 1 0 0 0).congr (fun x => by simp)).sub
      ((isPoly_p3_4 (-1) 1 (-1) 0 0).congr (fun x => by congr 2; ring))).sub
      ((isPoly_p3_4 (-1) 1 0 (-1) 0).congr (fun x => by congr 2; ring))).sub
      ((isPoly_p3_4 (-1) 1 0 0 (-1)).congr (fun x => by congr 2; ring)) |>.sub
      ((isPoly_p3_4 (-1) (-1) 1 1 1).congr (fun x => by congr 2; ring))
  have hB0p : IsPoly 4 3 (fun x =>
      (p3 (x 0 : ℤ) : ℚ) - (p3 ((x 1 : ℤ) - 1) : ℚ) - (p3 ((x 2 : ℤ) - 1) : ℚ) -
        (p3 ((x 3 : ℤ) - 1) : ℚ) - (p3 (2 * (x 0 : ℤ) - x 1 - x 2 - x 3 - 1) : ℚ)) :=
    ((((isPoly_p3_4 0 1 0 0 0).congr (fun x => by simp)).sub
      ((isPoly_p3_4 (-1) 0 1 0 0).congr (fun x => by congr 2; ring))).sub
      ((isPoly_p3_4 (-1) 0 0 1 0).congr (fun x => by congr 2; ring))).sub
      ((isPoly_p3_4 (-1) 0 0 0 1).congr (fun x => by congr 2; ring)) |>.sub
      ((isPoly_p3_4 (-1) 2 (-1) (-1) (-1)).congr (fun x => by congr 2; ring))
  have hpab : IsPoly 4 3 (fun x => (p3 ((x 0 : ℤ) - 2 - x 1 - x 2) : ℚ)) :=
    (isPoly_p3_4 (-2) 1 (-1) (-1) 0).congr (fun x => by congr 2; ring)
  have hpad : IsPoly 4 3 (fun x => (p3 ((x 2 : ℤ) + x 3 - x 0 - 2) : ℚ)) :=
    (isPoly_p3_4 (-2) (-1) 0 1 1).congr (fun x => by congr 2; ring)
  -- The 5 sums:
  have hS1 := isPoly_f0_base (g := fun S a b c =>
      ((p3 (S : ℤ) : ℚ) - (p3 ((S : ℤ) - 1 - a) : ℚ) - (p3 ((S : ℤ) - 1 - b) : ℚ) -
        (p3 ((S : ℤ) - 1 - c) : ℚ) - (p3 ((a : ℤ) + b + c - S - 1) : ℚ)) *
      ((p3 (S : ℤ) : ℚ) - (p3 ((a : ℤ) - 1) : ℚ) - (p3 ((b : ℤ) - 1) : ℚ) -
        (p3 ((c : ℤ) - 1) : ℚ) - (p3 (2 * (S : ℤ) - a - b - c - 1) : ℚ))) (hT0p.mul hB0p)
  have hS2 := (isPoly_f0_ab_le (g := fun S a b c =>
      (p3 ((S : ℤ) - 2 - a - b) : ℚ) *
      ((p3 (S : ℤ) : ℚ) - (p3 ((a : ℤ) - 1) : ℚ) - (p3 ((b : ℤ) - 1) : ℚ) -
        (p3 ((c : ℤ) - 1) : ℚ) - (p3 (2 * (S : ℤ) - a - b - c - 1) : ℚ))) (hpab.mul hB0p)).smul 6
  have hS3 := (isPoly_f0_ab_le (g := fun S a b c =>
      ((p3 (S : ℤ) : ℚ) - (p3 ((S : ℤ) - 1 - a) : ℚ) - (p3 ((S : ℤ) - 1 - b) : ℚ) -
        (p3 ((S : ℤ) - 1 - c) : ℚ) - (p3 ((a : ℤ) + b + c - S - 1) : ℚ)) *
      (p3 ((S : ℤ) - 2 - a - b) : ℚ)) (hT0p.mul hpab)).smul 6
  have hS4 := (isPoly_f0_ab_le (g := fun S a b c =>
      (p3 ((S : ℤ) - 2 - a - b) : ℚ) * (p3 ((S : ℤ) - 2 - a - b) : ℚ)) (hpab.mul hpab)).smul 6
  have hpad13 : IsPoly 4 3 (fun x => (p3 ((x 1 : ℤ) + x 3 - x 0 - 2) : ℚ)) :=
    (isPoly_p3_4 (-2) (-1) 1 0 1).congr (fun x => by congr 2; ring)
  have hS5' := (isPoly_f0_ab_le_ac_ge (g := fun S a b c =>
      (p3 ((a : ℤ) + c - S - 2) : ℚ) * (p3 ((S : ℤ) - 2 - a - b) : ℚ)) (hpad13.mul hpab)).smul 24
  refine ((((hS1.add hS2).add hS3).add hS4).add hS5').congr (fun x => ?_)
  set S := x 0
  symm
  rw [f0Fast_eq_sum, Int.cast_sum]
  rw [Finset.sum_congr rfl (fun p hp => hterm S p.1 p.2.1 p.2.2 hp)]
  -- Expand B and apply hsymB, hsymT, hsymOvlp
  have hexpB : (∑ p ∈ f0Dom S, T S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] *
        B S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2]) =
      (∑ p ∈ f0Dom S, T S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] *
        B0 S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2]) +
      6 * (∑ p ∈ f0Dom S, T S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] *
        pairB S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] 2 3) := by
    simp only [B, mul_add, Finset.sum_add_distrib]
    rw [hsymB S 0 1 (by decide), hsymB S 0 2 (by decide), hsymB S 0 3 (by decide),
      hsymB S 1 2 (by decide), hsymB S 1 3 (by decide)]
    ring
  have hexpT1 : (∑ p ∈ f0Dom S, T S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] *
        B0 S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2]) =
      (∑ p ∈ f0Dom S, T0 S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] *
        B0 S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2]) +
      6 * (∑ p ∈ f0Dom S, pairT S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] 0 1 *
        B0 S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2]) := by
    simp only [T, add_mul, Finset.sum_add_distrib]
    rw [hsymT S 0 2 (by decide), hsymT S 0 3 (by decide), hsymT S 1 2 (by decide),
      hsymT S 1 3 (by decide), hsymT S 2 3 (by decide)]
    ring
  -- In hexpT2: note pairT 2 3 * pairB 2 3 = 0 everywhere!
  have hzero23 : ∀ p ∈ f0Dom S,
      pairT S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] 2 3 *
        pairB S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] 2 3 = 0 := by
    intro p _
    let v : Fin 4 → ℕ := ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2]
    change pairT S v 2 3 * pairB S v 2 3 = 0
    dsimp only [pairT, pairB]
    by_cases h1 : v 2 + v 3 ≤ S
    · by_cases h2 : S ≤ v 2 + v 3
      · rw [if_pos h1, if_pos h2]
        have harg : (S : ℤ) - 2 - v 2 - v 3 = -2 := by omega
        have hp3m2 : (p3 (-2) : ℚ) = 0 := by norm_num [p3]
        rw [harg, hp3m2, zero_mul]
      · rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]
  have h13_eq_03 : (∑ p ∈ f0Dom S, pairT S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] 0 3 *
        pairB S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] 2 3) =
      ∑ p ∈ f0Dom S, pairT S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] 1 3 *
        pairB S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] 2 3 := by
    rw [f0_perm_sum S (Equiv.swap 0 1) (fun v => pairT S v 1 3 * pairB S v 2 3)]
    apply Finset.sum_congr rfl; intro p _
    simp only [pairT, pairB, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 4) ≠ 0) (by decide : (2 : Fin 4) ≠ 1),
      Equiv.swap_apply_of_ne_of_ne (by decide : (3 : Fin 4) ≠ 0) (by decide : (3 : Fin 4) ≠ 1)]
  have hexpT2 : (∑ p ∈ f0Dom S, T S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] *
        pairB S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] 2 3) =
      (∑ p ∈ f0Dom S, T0 S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] *
        pairB S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] 2 3) +
      (∑ p ∈ f0Dom S, pairT S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] 0 1 *
        pairB S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] 2 3) +
      4 * (∑ p ∈ f0Dom S, pairT S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] 1 3 *
        pairB S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] 2 3) := by
    have hsplit : ∀ p ∈ f0Dom S,
        T S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] *
          pairB S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] 2 3 =
        T0 S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] *
          pairB S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] 2 3 +
        pairT S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] 0 1 *
          pairB S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] 2 3 +
        (pairT S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] 0 2 +
          pairT S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] 0 3 +
          pairT S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] 1 2 +
          pairT S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] 1 3) *
          pairB S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] 2 3 := by
      intro p hp
      have hz := hzero23 p hp
      dsimp only [T]; linarith
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib,
      hsymOvlp S, h13_eq_03]
  rw [hexpB, hexpT1, hexpT2]
  -- Match each of the 5 sums with our 5 IsPoly sums!
  have h1eq : (∑ p ∈ f0Dom S, T0 S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] *
        B0 S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2]) =
      ∑ p ∈ f0Dom S, ((p3 (S : ℤ) : ℚ) - (p3 ((S : ℤ) - 1 - p.1) : ℚ) - (p3 ((S : ℤ) - 1 - p.2.1) : ℚ) -
        (p3 ((S : ℤ) - 1 - p.2.2) : ℚ) - (p3 ((p.1 : ℤ) + p.2.1 + p.2.2 - S - 1) : ℚ)) *
        ((p3 (S : ℤ) : ℚ) - (p3 ((p.1 : ℤ) - 1) : ℚ) - (p3 ((p.2.1 : ℤ) - 1) : ℚ) -
        (p3 ((p.2.2 : ℤ) - 1) : ℚ) - (p3 (2 * (S : ℤ) - p.1 - p.2.1 - p.2.2 - 1) : ℚ)) := by
    apply Finset.sum_congr rfl; intro ⟨a, b, c⟩ hp; rw [mem_f0Dom] at hp
    simp only [T0, B0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hd : ((2 * S - a - b - c : ℕ) : ℤ) = 2 * (S : ℤ) - a - b - c := by omega
    rw [hd]; congr 1 <;> (congr 2; ring)
  have h2eq : (∑ p ∈ f0Dom S, pairT S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] 0 1 *
        B0 S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2]) =
      ∑ p ∈ (f0Dom S).filter (fun p => p.1 + p.2.1 ≤ S),
        (p3 ((S : ℤ) - 2 - p.1 - p.2.1) : ℚ) *
        ((p3 (S : ℤ) : ℚ) - (p3 ((p.1 : ℤ) - 1) : ℚ) - (p3 ((p.2.1 : ℤ) - 1) : ℚ) -
        (p3 ((p.2.2 : ℤ) - 1) : ℚ) - (p3 (2 * (S : ℤ) - p.1 - p.2.1 - p.2.2 - 1) : ℚ)) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro ⟨a, b, c⟩ hp; rw [mem_f0Dom] at hp
    simp only [pairT, B0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hd : ((2 * S - a - b - c : ℕ) : ℤ) = 2 * (S : ℤ) - a - b - c := by omega
    by_cases h : a + b ≤ S
    · simp only [h, ↓reduceIte, hd]
    · simp [h]
  have h3eq : (∑ p ∈ f0Dom S, T0 S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] *
        pairB S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] 2 3) =
      ∑ p ∈ (f0Dom S).filter (fun p => p.1 + p.2.1 ≤ S),
        ((p3 (S : ℤ) : ℚ) - (p3 ((S : ℤ) - 1 - p.1) : ℚ) - (p3 ((S : ℤ) - 1 - p.2.1) : ℚ) -
        (p3 ((S : ℤ) - 1 - p.2.2) : ℚ) - (p3 ((p.1 : ℤ) + p.2.1 + p.2.2 - S - 1) : ℚ)) *
        (p3 ((S : ℤ) - 2 - p.1 - p.2.1) : ℚ) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro ⟨a, b, c⟩ hp; rw [mem_f0Dom] at hp
    simp only [pairB, T0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hd : ((2 * S - a - b - c : ℕ) : ℤ) = 2 * (S : ℤ) - a - b - c := by omega
    have hiff : S ≤ c + (2 * S - a - b - c) ↔ a + b ≤ S := by omega
    by_cases h : a + b ≤ S
    · simp only [h, hiff.mpr h, ↓reduceIte, hd]
      congr 1 <;> (congr 2; ring)
    · simp [h, mt hiff.mp h]
  have h4eq : (∑ p ∈ f0Dom S, pairT S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] 0 1 *
        pairB S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] 2 3) =
      ∑ p ∈ (f0Dom S).filter (fun p => p.1 + p.2.1 ≤ S),
        (p3 ((S : ℤ) - 2 - p.1 - p.2.1) : ℚ) * (p3 ((S : ℤ) - 2 - p.1 - p.2.1) : ℚ) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro ⟨a, b, c⟩ hp; rw [mem_f0Dom] at hp
    simp only [pairT, pairB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hd : ((2 * S - a - b - c : ℕ) : ℤ) = 2 * (S : ℤ) - a - b - c := by omega
    have hiff : S ≤ c + (2 * S - a - b - c) ↔ a + b ≤ S := by omega
    by_cases h : a + b ≤ S
    · simp only [h, hiff.mpr h, ↓reduceIte, hd]; congr 2; ring
    · simp [h, mt hiff.mp h]
  have h5eq : (∑ p ∈ f0Dom S, pairT S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] 1 3 *
        pairB S ![p.1, p.2.1, p.2.2, 2 * S - p.1 - p.2.1 - p.2.2] 2 3) =
      ∑ p ∈ (f0Dom S).filter (fun p => p.1 + p.2.1 ≤ S ∧ S ≤ p.1 + p.2.2),
        (p3 ((p.1 : ℤ) + p.2.2 - S - 2) : ℚ) * (p3 ((S : ℤ) - 2 - p.1 - p.2.1) : ℚ) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro ⟨a, b, c⟩ hp; rw [mem_f0Dom] at hp
    simp only [pairT, pairB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hd : ((2 * S - a - b - c : ℕ) : ℤ) = 2 * (S : ℤ) - a - b - c := by omega
    have hiff1 : b + (2 * S - a - b - c) ≤ S ↔ S ≤ a + c := by omega
    have hiff2 : S ≤ c + (2 * S - a - b - c) ↔ a + b ≤ S := by omega
    by_cases h : a + b ≤ S ∧ S ≤ a + c
    · simp only [h, hiff1.mpr h.2, hiff2.mpr h.1, ↓reduceIte, hd]
      congr 1 <;> (congr 2; ring)
    · rw [if_neg h]
      by_cases h1 : b + (2 * S - a - b - c) ≤ S
      · by_cases h2 : S ≤ c + (2 * S - a - b - c)
        · exact absurd ⟨hiff2.mp h2, hiff1.mp h1⟩ h
        · simp [h2]
      · simp [h1]
  rw [h1eq, h2eq, h3eq, h4eq, h5eq]
  ring

def f0PolyInt (S : ℤ) : ℤ :=
  11340 + 40950 * S + 68220 * S ^ 2 + 70234 * S ^ 3 + 48762 * S ^ 4 +
    23289 * S ^ 5 + 7560 * S ^ 6 + 1596 * S ^ 7 + 198 * S ^ 8 + 11 * S ^ 9

private lemma f0Fast_eq_poly_small :
    ∀ S ∈ Finset.range 10, 11340 * f0Fast S = f0PolyInt S := by
  decide +kernel

private lemma f0Fast_eq_poly (S : ℕ) :
    (f0Fast S : ℚ) = (f0PolyInt S : ℚ) / 11340 := by
  have hpoly : IsPoly 1 9 (fun x => (f0PolyInt (x 0) : ℚ) / 11340) := by
    have hv := IsPoly.var 1 0
    have h2 := hv.mul hv; have h3 := h2.mul hv; have h4 := h3.mul hv; have h5 := h4.mul hv
    have h6 := h5.mul hv; have h7 := h6.mul hv; have h8 := h7.mul hv; have h9 := h8.mul hv
    have hsum := (((((((((IsPoly.const 1 9 11340).add ((hv.smul 40950).mono (by omega))).add
      ((h2.smul 68220).mono (by omega))).add ((h3.smul 70234).mono (by omega))).add
      ((h4.smul 48762).mono (by omega))).add ((h5.smul 23289).mono (by omega))).add
      ((h6.smul 7560).mono (by omega))).add ((h7.smul 1596).mono (by omega))).add
      ((h8.smul 198).mono (by omega))).add (h9.smul 11)
    exact (hsum.smul (1 / 11340 : ℚ)).congr (fun x => by unfold f0PolyInt; push_cast; ring)
  apply IsPoly1_eq_of_eq_on_range (f := fun n => (f0Fast n : ℚ))
    (g := fun n => (f0PolyInt n : ℚ) / 11340) isPoly_f0Fast hpoly
  intro n hn
  have h := f0Fast_eq_poly_small n (Finset.mem_range.mpr (by omega))
  have hq : (11340 : ℚ) * (f0Fast n : ℚ) = (f0PolyInt n : ℚ) := by exact_mod_cast h
  linarith

/-! ### Subsection 3.2: `f₃(A, B)` (`matCount ![A, A, A, B] ![A, A, A, B]`) -/

def f3Box1 (A : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  box3Set 0 A (fun _ => 0) (fun a => A - a) (fun _ _ => 0) (fun _ _ => A)

def f3Box2 (A : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  box3Set 0 A (fun a => A - a + 1) (fun _ => A) (fun _ _ => 0) (fun a b => 2 * A - a - b)

def f3Dom (A : ℕ) : Finset (ℕ × ℕ × ℕ) := f3Box1 A ∪ f3Box2 A

private lemma f3Box_disj (A : ℕ) : Disjoint (f3Box1 A) (f3Box2 A) := by
  rw [Finset.disjoint_left]
  rintro ⟨a, b, c⟩ h1 h2
  simp only [f3Box1, f3Box2, mem_box3Set] at h1 h2
  omega

private lemma mem_f3Dom {A a b c : ℕ} :
    (a, b, c) ∈ f3Dom A ↔ a ≤ A ∧ b ≤ A ∧ c ≤ A ∧ a + b + c ≤ 2 * A := by
  simp only [f3Dom, f3Box1, f3Box2, Finset.mem_union, mem_box3Set]
  omega

def f3Term (A a b c : ℕ) : ℤ :=
  N24Fast A a b c (2 * (A : ℤ) - a - b - c) *
    N24Fast A ((A : ℤ) - a) ((A : ℤ) - b) ((A : ℤ) - c) ((A : ℤ) + a + b + c)

def f3Fast (A : ℕ) : ℤ :=
  sumIccInt 0 A (fun a => sumIccInt 0 (A - a) (fun b => sumIccInt 0 A (fun c => f3Term A a b c))) +
  sumIccInt 0 A (fun a => sumIccInt (A - a + 1) A (fun b => sumIccInt 0 (2 * A - a - b) (fun c => f3Term A a b c)))

private lemma f3Fast_eq_sum (A : ℕ) :
    f3Fast A = ∑ p ∈ f3Dom A, f3Term A p.1 p.2.1 p.2.2 := by
  rw [f3Dom, Finset.sum_union (f3Box_disj A), f3Box1, f3Box2, sum_box3Set, sum_box3Set]
  simp only [f3Fast, sumIccInt_eq]

private lemma matCount_f3_eq_f3Fast (A : ℕ) :
    (matCount ![A, A, A, 3 * A] ![A, A, A, 3 * A] : ℤ) = f3Fast A := by
  rw [matCount_eq_sum_N24 _ _ rfl, f3Fast_eq_sum]
  refine Finset.sum_bij (fun d _ => (d 0, d 1, d 2)) ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hd
    have h0 := hd.1 0; have h1 := hd.1 1; have h2 := hd.1 2; have h3 := hd.1 3
    have hc0 : (![A, A, A, 3 * A] : Fin 4 → ℕ) 0 = A := rfl
    have hc1 : (![A, A, A, 3 * A] : Fin 4 → ℕ) 1 = A := rfl
    have hc2 : (![A, A, A, 3 * A] : Fin 4 → ℕ) 2 = A := rfl
    have hc3 : (![A, A, A, 3 * A] : Fin 4 → ℕ) 3 = 3 * A := rfl
    rw [hc0] at h0; rw [hc1] at h1; rw [hc2] at h2; rw [hc3] at h3
    rw [mem_f3Dom]; omega
  · intro d1 hd1 d2 hd2 hEq
    simp only [Finset.mem_filter, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one] at hd1 hd2
    have h0 : d1 0 = d2 0 := congrArg Prod.fst hEq
    have h1 : d1 1 = d2 1 := congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) hEq
    have h2 : d1 2 = d2 2 := congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) hEq
    funext i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · change d1 3 = d2 3; omega
  · rintro ⟨a, b, c⟩ hp
    rw [mem_f3Dom] at hp
    refine ⟨![a, b, c, 2 * A - a - b - c], ?_, rfl⟩
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨fun j => ?_, by change a + b + c + (2 * A - a - b - c) = A + A; omega⟩
    fin_cases j
    · change a < A + 1; omega
    · change b < A + 1; omega
    · change c < A + 1; omega
    · change 2 * A - a - b - c < 3 * A + 1; omega
  · intro d hd
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hd
    have h0 := hd.1 0; have h1 := hd.1 1; have h2 := hd.1 2; have h3 := hd.1 3
    have hc0 : (![A, A, A, 3 * A] : Fin 4 → ℕ) 0 = A := rfl
    have hc1 : (![A, A, A, 3 * A] : Fin 4 → ℕ) 1 = A := rfl
    have hc2 : (![A, A, A, 3 * A] : Fin 4 → ℕ) 2 = A := rfl
    have hc3 : (![A, A, A, 3 * A] : Fin 4 → ℕ) 3 = 3 * A := rfl
    rw [hc0] at h0; rw [hc1] at h1; rw [hc2] at h2; rw [hc3] at h3
    rw [N24_eq_N24Fast, N24_eq_N24Fast]
    dsimp only [f3Term]
    have hd3 : (d 3 : ℤ) = 2 * (A : ℤ) - d 0 - d 1 - d 2 := by omega
    have hs0 : ((A - d 0 : ℕ) : ℤ) = (A : ℤ) - d 0 := by omega
    have hs1 : ((A - d 1 : ℕ) : ℤ) = (A : ℤ) - d 1 := by omega
    have hs2 : ((A - d 2 : ℕ) : ℤ) = (A : ℤ) - d 2 := by omega
    have hs3 : ((3 * A - d 3 : ℕ) : ℤ) = (A : ℤ) + d 0 + d 1 + d 2 := by omega
    rw [hc0, hc1, hc2, hc3, hd3, hs0, hs1, hs2, hs3]

/-- Any `S₃` permutation of `(a, b, c)` preserves `f3Dom A`. -/
private lemma f3_perm_sum (A : ℕ) (σ : Equiv.Perm (Fin 3)) (g : (Fin 3 → ℕ) → ℚ) :
    (∑ p ∈ f3Dom A, g ![p.1, p.2.1, p.2.2]) =
      ∑ p ∈ f3Dom A, g (fun j => ![p.1, p.2.1, p.2.2] (σ j)) := by
  let vec (p : ℕ × ℕ × ℕ) : Fin 3 → ℕ := ![p.1, p.2.1, p.2.2]
  refine Finset.sum_bij (fun p _ => (vec p (σ.symm 0), vec p (σ.symm 1), vec p (σ.symm 2))) ?_ ?_ ?_ ?_
  · rintro ⟨a, b, c⟩ hp
    rw [mem_f3Dom] at hp ⊢
    have hle : ∀ j : Fin 3, vec (a, b, c) j ≤ A := by intro j; fin_cases j <;> simp [vec] <;> omega
    have hsum : ∑ j : Fin 3, vec (a, b, c) (σ.symm j) = a + b + c := by
      rw [Equiv.sum_comp σ.symm (vec (a, b, c)), Fin.sum_univ_three]; rfl
    rw [Fin.sum_univ_three] at hsum
    exact ⟨hle _, hle _, hle _, by omega⟩
  · rintro ⟨a1, b1, c1⟩ _ ⟨a2, b2, c2⟩ _ hEq
    have h0 : vec (a1, b1, c1) (σ.symm 0) = vec (a2, b2, c2) (σ.symm 0) := congrArg Prod.fst hEq
    have h1 : vec (a1, b1, c1) (σ.symm 1) = vec (a2, b2, c2) (σ.symm 1) := congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) hEq
    have h2 : vec (a1, b1, c1) (σ.symm 2) = vec (a2, b2, c2) (σ.symm 2) := congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) hEq
    have hall : ∀ j : Fin 3, vec (a1, b1, c1) j = vec (a2, b2, c2) j := by
      intro j
      rw [← Equiv.apply_symm_apply σ.symm j]
      have : ∀ k : Fin 3, vec (a1, b1, c1) (σ.symm k) = vec (a2, b2, c2) (σ.symm k) := by
        intro k; fin_cases k <;> assumption
      simpa using this (σ j)
    exact Prod.ext (hall 0) (Prod.ext (hall 1) (hall 2))
  · rintro ⟨a, b, c⟩ hq
    rw [mem_f3Dom] at hq
    have hle : ∀ j : Fin 3, vec (a, b, c) j ≤ A := by intro j; fin_cases j <;> simp [vec] <;> omega
    have hsum : ∑ j : Fin 3, vec (a, b, c) (σ j) = a + b + c := by
      rw [Equiv.sum_comp σ (vec (a, b, c)), Fin.sum_univ_three]; rfl
    rw [Fin.sum_univ_three] at hsum
    refine ⟨(vec (a, b, c) (σ 0), vec (a, b, c) (σ 1), vec (a, b, c) (σ 2)),
      mem_f3Dom.mpr ⟨hle _, hle _, hle _, by omega⟩, ?_⟩
    have hvec_eq : ∀ j : Fin 3, vec (vec (a, b, c) (σ 0), vec (a, b, c) (σ 1), vec (a, b, c) (σ 2)) j =
        vec (a, b, c) (σ j) := by
      intro j; fin_cases j <;> rfl
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · dsimp only; rw [hvec_eq (σ.symm 0), Equiv.apply_symm_apply]; rfl
    · dsimp only; rw [hvec_eq (σ.symm 1), Equiv.apply_symm_apply]; rfl
    · dsimp only; rw [hvec_eq (σ.symm 2), Equiv.apply_symm_apply]; rfl
  · rintro ⟨a, b, c⟩ _
    congr 1; funext j
    have hvec_eq : ∀ k : Fin 3, vec (vec (a, b, c) (σ.symm 0), vec (a, b, c) (σ.symm 1), vec (a, b, c) (σ.symm 2)) k =
        vec (a, b, c) (σ.symm k) := by
      intro k; fin_cases k <;> rfl
    have hj := hvec_eq (σ j)
    rw [Equiv.symm_apply_apply] at hj
    exact hj.symm

-- Polymorphic domain polynomiality lemmas for f3 (6 new domains; a+b+c ≥ A is f0Dom!)
private lemma isPoly_f3_ab_le {g : ℕ → ℕ → ℕ → ℕ → ℚ}
    (hg : IsPoly 4 6 (fun x => g (x 0) (x 1) (x 2) (x 3))) :
    IsPoly 1 9 (fun x => ∑ p ∈ (f3Dom (x 0)).filter (fun p => p.1 + p.2.1 ≤ x 0), g (x 0) p.1 p.2.1 p.2.2) := by
  have hdom : ∀ A, (f3Dom A).filter (fun p => p.1 + p.2.1 ≤ A) = f3Box1 A := by
    intro A; ext ⟨a, b, c⟩; simp only [Finset.mem_filter, mem_f3Dom, f3Box1, mem_box3Set]; omega
  simp_rw [hdom]
  exact isPoly_box3_1 (fun _ => 0) (fun A => A) (fun _ _ => 0) (fun A a => A - a)
    (fun _ _ _ => 0) (fun A _ _ => A)
    (isPolyOn_lin _ _ (isPoly_lin1 0 0) (fun _ _ => by simp))
    (isPolyOn_lin _ _ (isPoly_lin1 0 1) (fun _ _ => by simp)) (fun _ => by omega)
    (isPolyOn_lin _ _ (isPoly_lin2 0 0 0) (fun _ _ => by simp))
    (isPolyOn_lin _ _ (isPoly_lin2 0 (-1) 1) (fun y hy => by rw [Nat.cast_sub hy.2]; ring))
    (fun _ _ _ _ => by omega)
    (isPolyOn_lin _ _ (isPoly_lin3 0 0 0 0) (fun _ _ => by simp))
    (isPolyOn_lin _ _ (isPoly_lin3 0 0 0 1) (fun _ _ => by simp))
    (fun _ _ _ _ _ _ _ => by omega) hg

private lemma isPoly_f3_base {g : ℕ → ℕ → ℕ → ℕ → ℚ}
    (hg : IsPoly 4 6 (fun x => g (x 0) (x 1) (x 2) (x 3))) :
    IsPoly 1 9 (fun x => ∑ p ∈ f3Dom (x 0), g (x 0) p.1 p.2.1 p.2.2) := by
  have h1 : IsPoly 1 9 (fun x => ∑ p ∈ f3Box1 (x 0), g (x 0) p.1 p.2.1 p.2.2) := by
    have h := isPoly_f3_ab_le hg
    have hdom : ∀ A, (f3Dom A).filter (fun p => p.1 + p.2.1 ≤ A) = f3Box1 A := by
      intro A; ext ⟨a, b, c⟩; simp only [Finset.mem_filter, mem_f3Dom, f3Box1, mem_box3Set]; omega
    exact h.congr (fun x => by rw [hdom])
  have h2 : IsPoly 1 9 (fun x => ∑ p ∈ f3Box2 (x 0), g (x 0) p.1 p.2.1 p.2.2) :=
    isPoly_box3_1 (fun _ => 0) (fun A => A) (fun A a => A - a + 1) (fun A _ => A)
      (fun _ _ _ => 0) (fun A a b => 2 * A - a - b)
      (isPolyOn_lin _ _ (isPoly_lin1 0 0) (fun _ _ => by simp))
      (isPolyOn_lin _ _ (isPoly_lin1 0 1) (fun _ _ => by simp)) (fun _ => by omega)
      (isPolyOn_lin _ _ (isPoly_lin2 1 (-1) 1) (fun y hy => by rw [Nat.cast_add, Nat.cast_sub hy.2]; push_cast; ring))
      (isPolyOn_lin _ _ (isPoly_lin2 0 0 1) (fun _ _ => by simp))
      (fun _ _ _ _ => by omega)
      (isPolyOn_lin _ _ (isPoly_lin3 0 0 0 0) (fun _ _ => by simp))
      (isPolyOn_lin _ _ (isPoly_lin3 0 (-1) (-1) 2) (fun y hy => by
        have h1 : y 1 ≤ 2 * y 2 := by omega
        have h2 : y 0 ≤ 2 * y 2 - y 1 := by omega
        rw [Nat.cast_sub h2, Nat.cast_sub h1]; push_cast; ring))
      (fun _ _ _ _ _ _ _ => by omega) hg
  exact (h1.add h2).congr (fun x => (Finset.sum_union (f3Box_disj (x 0))).symm)

private lemma isPoly_f3_ab_ge {g : ℕ → ℕ → ℕ → ℕ → ℚ}
    (hg : IsPoly 4 6 (fun x => g (x 0) (x 1) (x 2) (x 3))) :
    IsPoly 1 9 (fun x => ∑ p ∈ (f3Dom (x 0)).filter (fun p => x 0 ≤ p.1 + p.2.1), g (x 0) p.1 p.2.1 p.2.2) := by
  have hdom : ∀ A, (f3Dom A).filter (fun p => A ≤ p.1 + p.2.1) =
      box3Set 0 A (fun a => A - a) (fun _ => A) (fun _ _ => 0) (fun a b => 2 * A - a - b) := by
    intro A; ext ⟨a, b, c⟩; simp only [Finset.mem_filter, mem_f3Dom, mem_box3Set]; omega
  simp_rw [hdom]
  exact isPoly_box3_1 (fun _ => 0) (fun A => A) (fun A a => A - a) (fun A _ => A)
    (fun _ _ _ => 0) (fun A a b => 2 * A - a - b)
    (isPolyOn_lin _ _ (isPoly_lin1 0 0) (fun _ _ => by simp))
    (isPolyOn_lin _ _ (isPoly_lin1 0 1) (fun _ _ => by simp)) (fun _ => by omega)
    (isPolyOn_lin _ _ (isPoly_lin2 0 (-1) 1) (fun y hy => by rw [Nat.cast_sub hy.2]; ring))
    (isPolyOn_lin _ _ (isPoly_lin2 0 0 1) (fun _ _ => by simp)) (fun _ _ _ _ => by omega)
    (isPolyOn_lin _ _ (isPoly_lin3 0 0 0 0) (fun _ _ => by simp))
    (isPolyOn_lin _ _ (isPoly_lin3 0 (-1) (-1) 2) (fun y hy => by
      have h1 : y 1 ≤ 2 * y 2 := by omega
      have h2 : y 0 ≤ 2 * y 2 - y 1 := by omega
      rw [Nat.cast_sub h2, Nat.cast_sub h1]; push_cast; ring))
    (fun _ _ _ _ _ _ _ => by omega) hg

private lemma isPoly_f3_abc_le {g : ℕ → ℕ → ℕ → ℕ → ℚ}
    (hg : IsPoly 4 6 (fun x => g (x 0) (x 1) (x 2) (x 3))) :
    IsPoly 1 9 (fun x => ∑ p ∈ (f3Dom (x 0)).filter (fun p => p.1 + p.2.1 + p.2.2 ≤ x 0), g (x 0) p.1 p.2.1 p.2.2) := by
  have hdom : ∀ A, (f3Dom A).filter (fun p => p.1 + p.2.1 + p.2.2 ≤ A) =
      box3Set 0 A (fun _ => 0) (fun a => A - a) (fun _ _ => 0) (fun a b => A - a - b) := by
    intro A; ext ⟨a, b, c⟩; simp only [Finset.mem_filter, mem_f3Dom, mem_box3Set]; omega
  simp_rw [hdom]
  exact isPoly_box3_1 (fun _ => 0) (fun A => A) (fun _ _ => 0) (fun A a => A - a)
    (fun _ _ _ => 0) (fun A a b => A - a - b)
    (isPolyOn_lin _ _ (isPoly_lin1 0 0) (fun _ _ => by simp))
    (isPolyOn_lin _ _ (isPoly_lin1 0 1) (fun _ _ => by simp)) (fun _ => by omega)
    (isPolyOn_lin _ _ (isPoly_lin2 0 0 0) (fun _ _ => by simp))
    (isPolyOn_lin _ _ (isPoly_lin2 0 (-1) 1) (fun y hy => by rw [Nat.cast_sub hy.2]; ring))
    (fun _ _ _ _ => by omega)
    (isPolyOn_lin _ _ (isPoly_lin3 0 0 0 0) (fun _ _ => by simp))
    (isPolyOn_lin _ _ (isPoly_lin3 0 (-1) (-1) 1) (fun y hy => by
      have h1 : y 1 ≤ y 2 := hy.2.1; have h2 : y 0 ≤ y 2 - y 1 := hy.2.2.2
      rw [Nat.cast_sub h2, Nat.cast_sub h1]; ring))
    (fun _ _ _ _ _ _ _ => by omega) hg

private lemma isPoly_f3_ab_ge_ac_le {g : ℕ → ℕ → ℕ → ℕ → ℚ}
    (hg : IsPoly 4 6 (fun x => g (x 0) (x 1) (x 2) (x 3))) :
    IsPoly 1 9 (fun x => ∑ p ∈ (f3Dom (x 0)).filter (fun p => x 0 ≤ p.1 + p.2.1 ∧ p.1 + p.2.2 ≤ x 0),
      g (x 0) p.1 p.2.1 p.2.2) := by
  have hdom : ∀ A, (f3Dom A).filter (fun p => A ≤ p.1 + p.2.1 ∧ p.1 + p.2.2 ≤ A) =
      box3Set 0 A (fun a => A - a) (fun _ => A) (fun _ _ => 0) (fun a _ => A - a) := by
    intro A; ext ⟨a, b, c⟩; simp only [Finset.mem_filter, mem_f3Dom, mem_box3Set]; omega
  simp_rw [hdom]
  exact isPoly_box3_1 (fun _ => 0) (fun A => A) (fun A a => A - a) (fun A _ => A)
    (fun _ _ _ => 0) (fun A a _ => A - a)
    (isPolyOn_lin _ _ (isPoly_lin1 0 0) (fun _ _ => by simp))
    (isPolyOn_lin _ _ (isPoly_lin1 0 1) (fun _ _ => by simp)) (fun _ => by omega)
    (isPolyOn_lin _ _ (isPoly_lin2 0 (-1) 1) (fun y hy => by rw [Nat.cast_sub hy.2]; ring))
    (isPolyOn_lin _ _ (isPoly_lin2 0 0 1) (fun _ _ => by simp)) (fun _ _ _ _ => by omega)
    (isPolyOn_lin _ _ (isPoly_lin3 0 0 0 0) (fun _ _ => by simp))
    (isPolyOn_lin _ _ (isPoly_lin3 0 0 (-1) 1) (fun y hy => by rw [Nat.cast_sub hy.2.1]; ring))
    (fun _ _ _ _ _ _ _ => by omega) hg

private lemma isPoly_f3_ab_ge_ac_ge {g : ℕ → ℕ → ℕ → ℕ → ℚ}
    (hg : IsPoly 4 6 (fun x => g (x 0) (x 1) (x 2) (x 3))) :
    IsPoly 1 9 (fun x => ∑ p ∈ (f3Dom (x 0)).filter (fun p => x 0 ≤ p.1 + p.2.1 ∧ x 0 ≤ p.1 + p.2.2),
      g (x 0) p.1 p.2.1 p.2.2) := by
  have hdom : ∀ A, (f3Dom A).filter (fun p => A ≤ p.1 + p.2.1 ∧ A ≤ p.1 + p.2.2) =
      box3Set 0 A (fun a => A - a) (fun _ => A) (fun a _ => A - a) (fun a b => 2 * A - a - b) := by
    intro A; ext ⟨a, b, c⟩; simp only [Finset.mem_filter, mem_f3Dom, mem_box3Set]; omega
  simp_rw [hdom]
  exact isPoly_box3_1 (fun _ => 0) (fun A => A) (fun A a => A - a) (fun A _ => A)
    (fun A a _ => A - a) (fun A a b => 2 * A - a - b)
    (isPolyOn_lin _ _ (isPoly_lin1 0 0) (fun _ _ => by simp))
    (isPolyOn_lin _ _ (isPoly_lin1 0 1) (fun _ _ => by simp)) (fun _ => by omega)
    (isPolyOn_lin _ _ (isPoly_lin2 0 (-1) 1) (fun y hy => by rw [Nat.cast_sub hy.2]; ring))
    (isPolyOn_lin _ _ (isPoly_lin2 0 0 1) (fun _ _ => by simp)) (fun _ _ _ _ => by omega)
    (isPolyOn_lin _ _ (isPoly_lin3 0 0 (-1) 1) (fun y hy => by rw [Nat.cast_sub hy.2.1]; ring))
    (isPolyOn_lin _ _ (isPoly_lin3 0 (-1) (-1) 2) (fun y hy => by
      have h1 : y 1 ≤ 2 * y 2 := by omega
      have h2 : y 0 ≤ 2 * y 2 - y 1 := by omega
      rw [Nat.cast_sub h2, Nat.cast_sub h1]; push_cast; ring))
    (fun _ _ _ _ _ _ _ => by omega) hg

/-- `f3Fast A` is a polynomial of degree `≤ 9` in `A`. -/
private lemma isPoly_f3Fast : IsPoly 1 9 (fun x => (f3Fast (x 0) : ℚ)) := by
  let T0 (A : ℕ) (v : Fin 3 → ℕ) : ℚ :=
    (p3 A : ℚ) - (p3 ((A : ℤ) - 1 - v 0) : ℚ) - (p3 ((A : ℤ) - 1 - v 1) : ℚ) - (p3 ((A : ℤ) - 1 - v 2) : ℚ)
  let B0 (A : ℕ) (v : Fin 3 → ℕ) : ℚ :=
    (p3 A : ℚ) - (p3 ((v 0 : ℤ) - 1) : ℚ) - (p3 ((v 1 : ℤ) - 1) : ℚ) - (p3 ((v 2 : ℤ) - 1) : ℚ)
  let sD (A : ℕ) (v : Fin 3 → ℕ) : ℚ :=
    if A ≤ v 0 + v 1 + v 2 then (p3 ((v 0 : ℤ) + v 1 + v 2 - A - 1) : ℚ) else 0
  let pLe (A : ℕ) (v : Fin 3 → ℕ) (i j : Fin 3) : ℚ :=
    if v i + v j ≤ A then (p3 ((A : ℤ) - 2 - v i - v j) : ℚ) else 0
  let pGe (A : ℕ) (v : Fin 3 → ℕ) (i j : Fin 3) : ℚ :=
    if A ≤ v i + v j then (p3 ((v i : ℤ) + v j - A - 2) : ℚ) else 0
  let tri (A : ℕ) (v : Fin 3 → ℕ) : ℚ :=
    if v 0 + v 1 + v 2 ≤ A then (p3 ((A : ℤ) - 3 - v 0 - v 1 - v 2) : ℚ) else 0
  let T (A : ℕ) (v : Fin 3 → ℕ) : ℚ :=
    T0 A v - sD A v + pLe A v 0 1 + pLe A v 0 2 + pLe A v 1 2 +
      pGe A v 0 1 + pGe A v 0 2 + pGe A v 1 2 - tri A v
  let B (A : ℕ) (v : Fin 3 → ℕ) : ℚ :=
    B0 A v + pGe A v 0 1 + pGe A v 0 2 + pGe A v 1 2
  have hterm : ∀ A a b c : ℕ, (a, b, c) ∈ f3Dom A →
      (f3Term A a b c : ℚ) = T A ![a, b, c] * B A ![a, b, c] := by
    intro A a b c hp
    rw [mem_f3Dom] at hp
    have hb_if_ge : ∀ x : ℤ, (-3 : ℤ) ≤ x → (b3 x : ℚ) = (p3 x : ℚ) := fun x hx => by
      exact_mod_cast b3_eq_p3_of_ge_neg3 hx
    have hb_zero : ∀ x : ℤ, x ≤ -1 → (b3 x : ℚ) = 0 := fun x hx => by
      unfold b3; rw [if_neg (by omega)]; simp
    have hb_cond : ∀ (P : Prop) [Decidable P] (x : ℤ), (P → (-3 : ℤ) ≤ x) → (¬ P → x ≤ -1) →
        (b3 x : ℚ) = if P then (p3 x : ℚ) else 0 := by
      intro P _ x h1 h2
      by_cases hP : P
      · rw [if_pos hP, hb_if_ge x (h1 hP)]
      · rw [if_neg hP, hb_zero x (h2 hP)]
    have hv0 : (![a, b, c] : Fin 3 → ℕ) 0 = a := rfl
    have hv1 : (![a, b, c] : Fin 3 → ℕ) 1 = b := rfl
    have hv2 : (![a, b, c] : Fin 3 → ℕ) 2 = c := rfl
    have hT : (N24Fast A a b c (2 * (A : ℤ) - a - b - c) : ℚ) = T A ![a, b, c] := by
      unfold N24Fast; push_cast
      have h0 : (b3 A : ℚ) = p3 A := hb_if_ge _ (by omega)
      have ha : (b3 ((A : ℤ) - (a + 1)) : ℚ) = p3 ((A : ℤ) - 1 - a) := by
        rw [hb_if_ge _ (by omega)]; exact congrArg (fun z => (p3 z : ℚ)) (by ring)
      have hb : (b3 ((A : ℤ) - (b + 1)) : ℚ) = p3 ((A : ℤ) - 1 - b) := by
        rw [hb_if_ge _ (by omega)]; exact congrArg (fun z => (p3 z : ℚ)) (by ring)
      have hc : (b3 ((A : ℤ) - (c + 1)) : ℚ) = p3 ((A : ℤ) - 1 - c) := by
        rw [hb_if_ge _ (by omega)]; exact congrArg (fun z => (p3 z : ℚ)) (by ring)
      have hd : (b3 ((A : ℤ) - (2 * (A : ℤ) - a - b - c + 1)) : ℚ) =
          if A ≤ a + b + c then p3 ((a : ℤ) + b + c - A - 1) else 0 := by
        rw [hb_cond (A ≤ a + b + c) _ (by omega) (by omega)]
        by_cases h : A ≤ a + b + c
        · rw [if_pos h, if_pos h]; exact congrArg (fun z => (p3 z : ℚ)) (by ring)
        · rw [if_neg h, if_neg h]; simp
      have hab : (b3 ((A : ℤ) - (a + b + 2)) : ℚ) = if a + b ≤ A then p3 ((A : ℤ) - 2 - a - b) else 0 := by
        rw [hb_cond (a + b ≤ A) _ (by omega) (by omega)]
        by_cases h : a + b ≤ A
        · rw [if_pos h, if_pos h]; exact congrArg (fun z => (p3 z : ℚ)) (by ring)
        · rw [if_neg h, if_neg h]; simp
      have hac : (b3 ((A : ℤ) - (a + c + 2)) : ℚ) = if a + c ≤ A then p3 ((A : ℤ) - 2 - a - c) else 0 := by
        rw [hb_cond (a + c ≤ A) _ (by omega) (by omega)]
        by_cases h : a + c ≤ A
        · rw [if_pos h, if_pos h]; exact congrArg (fun z => (p3 z : ℚ)) (by ring)
        · rw [if_neg h, if_neg h]; simp
      have hbc : (b3 ((A : ℤ) - (b + c + 2)) : ℚ) = if b + c ≤ A then p3 ((A : ℤ) - 2 - b - c) else 0 := by
        rw [hb_cond (b + c ≤ A) _ (by omega) (by omega)]
        by_cases h : b + c ≤ A
        · rw [if_pos h, if_pos h]; exact congrArg (fun z => (p3 z : ℚ)) (by ring)
        · rw [if_neg h, if_neg h]; simp
      have had : (b3 ((A : ℤ) - (a + (2 * (A : ℤ) - a - b - c) + 2)) : ℚ) =
          if A ≤ b + c then p3 ((b : ℤ) + c - A - 2) else 0 := by
        rw [hb_cond (A ≤ b + c) _ (by omega) (by omega)]
        by_cases h : A ≤ b + c
        · rw [if_pos h, if_pos h]; exact congrArg (fun z => (p3 z : ℚ)) (by ring)
        · rw [if_neg h, if_neg h]; simp
      have hbd : (b3 ((A : ℤ) - (b + (2 * (A : ℤ) - a - b - c) + 2)) : ℚ) =
          if A ≤ a + c then p3 ((a : ℤ) + c - A - 2) else 0 := by
        rw [hb_cond (A ≤ a + c) _ (by omega) (by omega)]
        by_cases h : A ≤ a + c
        · rw [if_pos h, if_pos h]; exact congrArg (fun z => (p3 z : ℚ)) (by ring)
        · rw [if_neg h, if_neg h]; simp
      have hcd : (b3 ((A : ℤ) - (c + (2 * (A : ℤ) - a - b - c) + 2)) : ℚ) =
          if A ≤ a + b then p3 ((a : ℤ) + b - A - 2) else 0 := by
        rw [hb_cond (A ≤ a + b) _ (by omega) (by omega)]
        by_cases h : A ≤ a + b
        · rw [if_pos h, if_pos h]; exact congrArg (fun z => (p3 z : ℚ)) (by ring)
        · rw [if_neg h, if_neg h]; simp
      have habc : (b3 ((A : ℤ) - (a + b + c + 3)) : ℚ) =
          if a + b + c ≤ A then p3 ((A : ℤ) - 3 - a - b - c) else 0 := by
        rw [hb_cond (a + b + c ≤ A) _ (by omega) (by omega)]
        by_cases h : a + b + c ≤ A
        · rw [if_pos h, if_pos h]; exact congrArg (fun z => (p3 z : ℚ)) (by ring)
        · rw [if_neg h, if_neg h]; simp
      have habd : (b3 ((A : ℤ) - (a + b + (2 * (A : ℤ) - a - b - c) + 3)) : ℚ) = 0 := hb_zero _ (by omega)
      have hacd : (b3 ((A : ℤ) - (a + c + (2 * (A : ℤ) - a - b - c) + 3)) : ℚ) = 0 := hb_zero _ (by omega)
      have hbcd : (b3 ((A : ℤ) - (b + c + (2 * (A : ℤ) - a - b - c) + 3)) : ℚ) = 0 := hb_zero _ (by omega)
      have hquad : (b3 ((A : ℤ) - (a + b + c + (2 * (A : ℤ) - a - b - c) + 4)) : ℚ) = 0 := hb_zero _ (by omega)
      rw [h0, ha, hb, hc, hd, hab, hac, hbc, had, hbd, hcd, habc, habd, hacd, hbcd, hquad]
      dsimp only [T, T0, sD, pLe, pGe, tri]
      rw [hv0, hv1, hv2]
      simp only [Int.cast_ite, Int.cast_zero]
      ring
    have hB : (N24Fast A ((A : ℤ) - a) ((A : ℤ) - b) ((A : ℤ) - c) ((A : ℤ) + a + b + c) : ℚ) = B A ![a, b, c] := by
      unfold N24Fast; push_cast
      have h0 : (b3 A : ℚ) = p3 A := hb_if_ge _ (by omega)
      have ha : (b3 ((A : ℤ) - ((A : ℤ) - a + 1)) : ℚ) = p3 ((a : ℤ) - 1) := by
        rw [hb_if_ge _ (by omega)]; exact congrArg (fun z => (p3 z : ℚ)) (by ring)
      have hb : (b3 ((A : ℤ) - ((A : ℤ) - b + 1)) : ℚ) = p3 ((b : ℤ) - 1) := by
        rw [hb_if_ge _ (by omega)]; exact congrArg (fun z => (p3 z : ℚ)) (by ring)
      have hc : (b3 ((A : ℤ) - ((A : ℤ) - c + 1)) : ℚ) = p3 ((c : ℤ) - 1) := by
        rw [hb_if_ge _ (by omega)]; exact congrArg (fun z => (p3 z : ℚ)) (by ring)
      have hd : (b3 ((A : ℤ) - ((A : ℤ) + a + b + c + 1)) : ℚ) = 0 := hb_zero _ (by omega)
      have hab : (b3 ((A : ℤ) - (((A : ℤ) - a) + ((A : ℤ) - b) + 2)) : ℚ) =
          if A ≤ a + b then p3 ((a : ℤ) + b - A - 2) else 0 := by
        rw [hb_cond (A ≤ a + b) _ (by omega) (by omega)]
        by_cases h : A ≤ a + b
        · rw [if_pos h, if_pos h]; exact congrArg (fun z => (p3 z : ℚ)) (by ring)
        · rw [if_neg h, if_neg h]; simp
      have hac : (b3 ((A : ℤ) - (((A : ℤ) - a) + ((A : ℤ) - c) + 2)) : ℚ) =
          if A ≤ a + c then p3 ((a : ℤ) + c - A - 2) else 0 := by
        rw [hb_cond (A ≤ a + c) _ (by omega) (by omega)]
        by_cases h : A ≤ a + c
        · rw [if_pos h, if_pos h]; exact congrArg (fun z => (p3 z : ℚ)) (by ring)
        · rw [if_neg h, if_neg h]; simp
      have hbc : (b3 ((A : ℤ) - (((A : ℤ) - b) + ((A : ℤ) - c) + 2)) : ℚ) =
          if A ≤ b + c then p3 ((b : ℤ) + c - A - 2) else 0 := by
        rw [hb_cond (A ≤ b + c) _ (by omega) (by omega)]
        by_cases h : A ≤ b + c
        · rw [if_pos h, if_pos h]; exact congrArg (fun z => (p3 z : ℚ)) (by ring)
        · rw [if_neg h, if_neg h]; simp
      have had : (b3 ((A : ℤ) - (((A : ℤ) - a) + ((A : ℤ) + a + b + c) + 2)) : ℚ) = 0 := hb_zero _ (by omega)
      have hbd : (b3 ((A : ℤ) - (((A : ℤ) - b) + ((A : ℤ) + a + b + c) + 2)) : ℚ) = 0 := hb_zero _ (by omega)
      have hcd : (b3 ((A : ℤ) - (((A : ℤ) - c) + ((A : ℤ) + a + b + c) + 2)) : ℚ) = 0 := hb_zero _ (by omega)
      have habc : (b3 ((A : ℤ) - (((A : ℤ) - a) + ((A : ℤ) - b) + ((A : ℤ) - c) + 3)) : ℚ) = 0 := hb_zero _ (by omega)
      have habd : (b3 ((A : ℤ) - (((A : ℤ) - a) + ((A : ℤ) - b) + ((A : ℤ) + a + b + c) + 3)) : ℚ) = 0 := hb_zero _ (by omega)
      have hacd : (b3 ((A : ℤ) - (((A : ℤ) - a) + ((A : ℤ) - c) + ((A : ℤ) + a + b + c) + 3)) : ℚ) = 0 := hb_zero _ (by omega)
      have hbcd : (b3 ((A : ℤ) - (((A : ℤ) - b) + ((A : ℤ) - c) + ((A : ℤ) + a + b + c) + 3)) : ℚ) = 0 := hb_zero _ (by omega)
      have hquad : (b3 ((A : ℤ) - (((A : ℤ) - a) + ((A : ℤ) - b) + ((A : ℤ) - c) + ((A : ℤ) + a + b + c) + 4)) : ℚ) = 0 :=
        hb_zero _ (by omega)
      rw [h0, ha, hb, hc, hd, hab, hac, hbc, had, hbd, hcd, habc, habd, hacd, hbcd, hquad]
      dsimp only [B, B0, pGe]
      rw [hv0, hv1, hv2]
      simp only [Int.cast_ite, Int.cast_zero]
      ring
    unfold f3Term; push_cast; rw [hT, hB]
  -- S3 invariance helpers for T and B0
  have hT_inv : ∀ A (σ : Equiv.Perm (Fin 3)) (v : Fin 3 → ℕ), T A (fun k => v (σ k)) = T A v := by
    intro A σ v
    have hT0 : T0 A (fun k => v (σ k)) = T0 A v := by
      dsimp only [T0]
      have h := Equiv.sum_comp σ (fun k : Fin 3 => (p3 ((A : ℤ) - 1 - v k) : ℚ))
      rw [Fin.sum_univ_three, Fin.sum_univ_three] at h; linarith
    have hsumv : v (σ 0) + v (σ 1) + v (σ 2) = v 0 + v 1 + v 2 := by
      have h := Equiv.sum_comp σ v
      rw [Fin.sum_univ_three, Fin.sum_univ_three] at h; exact h
    have hsD : sD A (fun k => v (σ k)) = sD A v := by
      dsimp only [sD]; rw [hsumv]
      by_cases h : A ≤ v 0 + v 1 + v 2
      · rw [if_pos h, if_pos h]; exact congrArg (fun z => (p3 z : ℚ)) (by omega)
      · rw [if_neg h, if_neg h]
    have htri : tri A (fun k => v (σ k)) = tri A v := by
      dsimp only [tri]; rw [hsumv]
      by_cases h : v 0 + v 1 + v 2 ≤ A
      · rw [if_pos h, if_pos h]; exact congrArg (fun z => (p3 z : ℚ)) (by omega)
      · rw [if_neg h, if_neg h]
    have hpair : ∀ (f : (Fin 3 → ℕ) → Fin 3 → Fin 3 → ℚ),
        (∀ w i j, f w i j = f w j i) → (∀ w i j, f (fun k => w (σ k)) i j = f w (σ i) (σ j)) →
        f (fun k => v (σ k)) 0 1 + f (fun k => v (σ k)) 0 2 + f (fun k => v (σ k)) 1 2 =
          f v 0 1 + f v 0 2 + f v 1 2 := by
      intro f hsym hcomp
      have htot : ∀ w : Fin 3 → ℕ, 2 * (f w 0 1 + f w 0 2 + f w 1 2) =
          ∑ i : Fin 3, ∑ j : Fin 3, if i ≠ j then f w i j else 0 := by
        intro w
        rw [Fin.sum_univ_three]; simp only [Fin.sum_univ_three, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte,
          show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
          show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
          show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
          hsym w 1 0, hsym w 2 0, hsym w 2 1]
        ring
      have h1 := htot (fun k => v (σ k)); have h2 := htot v
      have heq : (∑ i : Fin 3, ∑ j : Fin 3, if i ≠ j then f (fun k => v (σ k)) i j else 0) =
          ∑ i : Fin 3, ∑ j : Fin 3, if i ≠ j then f v i j else 0 := by
        rw [← Equiv.sum_comp σ (fun i => ∑ j : Fin 3, if i ≠ j then f v i j else 0)]
        apply Finset.sum_congr rfl; intro i _
        rw [← Equiv.sum_comp σ (fun j => if σ i ≠ j then f v (σ i) j else 0)]
        apply Finset.sum_congr rfl; intro j _
        simp only [hcomp, σ.injective.ne_iff]
      linarith
    have hpLe := hpair (pLe A) (fun w i j => by
      dsimp only [pLe]; rw [Nat.add_comm (w i) (w j)]
      by_cases h : w j + w i ≤ A
      · rw [if_pos h, if_pos h]; exact congrArg (fun z => (p3 z : ℚ)) (by ring)
      · rw [if_neg h, if_neg h]) (fun _ _ _ => rfl)
    have hpGe := hpair (pGe A) (fun w i j => by
      dsimp only [pGe]; rw [Nat.add_comm (w i) (w j)]
      by_cases h : A ≤ w j + w i
      · rw [if_pos h, if_pos h]; exact congrArg (fun z => (p3 z : ℚ)) (by ring)
      · rw [if_neg h, if_neg h]) (fun _ _ _ => rfl)
    dsimp only [T]; linarith
  have hB0_inv : ∀ A (σ : Equiv.Perm (Fin 3)) (v : Fin 3 → ℕ), B0 A (fun k => v (σ k)) = B0 A v := by
    intro A σ v
    dsimp only [B0]
    have h := Equiv.sum_comp σ (fun k : Fin 3 => (p3 ((v k : ℤ) - 1) : ℚ))
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at h; linarith
  -- Build the 7 IsPoly 1 9 sums
  have hT0p : IsPoly 4 3 (fun x =>
      (p3 (x 0 : ℤ) : ℚ) - (p3 ((x 0 : ℤ) - 1 - x 1) : ℚ) - (p3 ((x 0 : ℤ) - 1 - x 2) : ℚ) -
        (p3 ((x 0 : ℤ) - 1 - x 3) : ℚ)) :=
    (((isPoly_p3_4 0 1 0 0 0).congr (fun x => by simp)).sub
      ((isPoly_p3_4 (-1) 1 (-1) 0 0).congr (fun x => by congr 2; ring))).sub
      ((isPoly_p3_4 (-1) 1 0 (-1) 0).congr (fun x => by congr 2; ring)) |>.sub
      ((isPoly_p3_4 (-1) 1 0 0 (-1)).congr (fun x => by congr 2; ring))
  have hB0p : IsPoly 4 3 (fun x =>
      (p3 (x 0 : ℤ) : ℚ) - (p3 ((x 1 : ℤ) - 1) : ℚ) - (p3 ((x 2 : ℤ) - 1) : ℚ) - (p3 ((x 3 : ℤ) - 1) : ℚ)) :=
    (((isPoly_p3_4 0 1 0 0 0).congr (fun x => by simp)).sub
      ((isPoly_p3_4 (-1) 0 1 0 0).congr (fun x => by congr 2; ring))).sub
      ((isPoly_p3_4 (-1) 0 0 1 0).congr (fun x => by congr 2; ring)) |>.sub
      ((isPoly_p3_4 (-1) 0 0 0 1).congr (fun x => by congr 2; ring))
  have hsDp : IsPoly 4 3 (fun x => (p3 ((x 1 : ℤ) + x 2 + x 3 - x 0 - 1) : ℚ)) :=
    (isPoly_p3_4 (-1) (-1) 1 1 1).congr (fun x => by congr 2; ring)
  have hpLe_ab : IsPoly 4 3 (fun x => (p3 ((x 0 : ℤ) - 2 - x 1 - x 2) : ℚ)) :=
    (isPoly_p3_4 (-2) 1 (-1) (-1) 0).congr (fun x => by congr 2; ring)
  have hpLe_ac : IsPoly 4 3 (fun x => (p3 ((x 0 : ℤ) - 2 - x 1 - x 3) : ℚ)) :=
    (isPoly_p3_4 (-2) 1 (-1) 0 (-1)).congr (fun x => by congr 2; ring)
  have hpGe_ab : IsPoly 4 3 (fun x => (p3 ((x 1 : ℤ) + x 2 - x 0 - 2) : ℚ)) :=
    (isPoly_p3_4 (-2) (-1) 1 1 0).congr (fun x => by congr 2; ring)
  have hpGe_ac : IsPoly 4 3 (fun x => (p3 ((x 1 : ℤ) + x 3 - x 0 - 2) : ℚ)) :=
    (isPoly_p3_4 (-2) (-1) 1 0 1).congr (fun x => by congr 2; ring)
  have htrip : IsPoly 4 3 (fun x => (p3 ((x 0 : ℤ) - 3 - x 1 - x 2 - x 3) : ℚ)) :=
    (isPoly_p3_4 (-3) 1 (-1) (-1) (-1)).congr (fun x => by congr 2; ring)
  have hS1 := isPoly_f3_base (g := fun A a b c =>
      ((p3 (A : ℤ) : ℚ) - (p3 ((A : ℤ) - 1 - a) : ℚ) - (p3 ((A : ℤ) - 1 - b) : ℚ) - (p3 ((A : ℤ) - 1 - c) : ℚ)) *
      ((p3 (A : ℤ) : ℚ) - (p3 ((a : ℤ) - 1) : ℚ) - (p3 ((b : ℤ) - 1) : ℚ) - (p3 ((c : ℤ) - 1) : ℚ)))
    (hT0p.mul hB0p)
  have hS2 := (isPoly_f0_base (g := fun A a b c =>
      (p3 ((a : ℤ) + b + c - A - 1) : ℚ) *
      ((p3 (A : ℤ) : ℚ) - (p3 ((a : ℤ) - 1) : ℚ) - (p3 ((b : ℤ) - 1) : ℚ) - (p3 ((c : ℤ) - 1) : ℚ)))
    (hsDp.mul hB0p)).smul (-1)
  have hS3 := (isPoly_f3_ab_le (g := fun A a b c =>
      (p3 ((A : ℤ) - 2 - a - b) : ℚ) *
      ((p3 (A : ℤ) : ℚ) - (p3 ((a : ℤ) - 1) : ℚ) - (p3 ((b : ℤ) - 1) : ℚ) - (p3 ((c : ℤ) - 1) : ℚ)))
    (hpLe_ab.mul hB0p)).smul 3
  have hS4 := (isPoly_f3_ab_ge (g := fun A a b c =>
      (((p3 (A : ℤ) : ℚ) - (p3 ((a : ℤ) - 1) : ℚ) - (p3 ((b : ℤ) - 1) : ℚ) - (p3 ((c : ℤ) - 1) : ℚ)) +
       (((p3 (A : ℤ) : ℚ) - (p3 ((A : ℤ) - 1 - a) : ℚ) - (p3 ((A : ℤ) - 1 - b) : ℚ) - (p3 ((A : ℤ) - 1 - c) : ℚ)) -
        (p3 ((a : ℤ) + b + c - A - 1) : ℚ) + (p3 ((a : ℤ) + b - A - 2) : ℚ))) *
      (p3 ((a : ℤ) + b - A - 2) : ℚ))
    ((hB0p.add ((hT0p.sub hsDp).add hpGe_ab)).mul hpGe_ab)).smul 3
  have hS5 := (isPoly_f3_abc_le (g := fun A a b c =>
      (p3 ((A : ℤ) - 3 - a - b - c) : ℚ) *
      ((p3 (A : ℤ) : ℚ) - (p3 ((a : ℤ) - 1) : ℚ) - (p3 ((b : ℤ) - 1) : ℚ) - (p3 ((c : ℤ) - 1) : ℚ)))
    (htrip.mul hB0p)).smul (-1)
  have hS6 := (isPoly_f3_ab_ge_ac_le (g := fun A a b c =>
      (p3 ((A : ℤ) - 2 - a - c) : ℚ) * (p3 ((a : ℤ) + b - A - 2) : ℚ))
    (hpLe_ac.mul hpGe_ab)).smul 6
  have hS7 := (isPoly_f3_ab_ge_ac_ge (g := fun A a b c =>
      (p3 ((a : ℤ) + c - A - 2) : ℚ) * (p3 ((a : ℤ) + b - A - 2) : ℚ))
    (hpGe_ac.mul hpGe_ab)).smul 6
  refine ((((((hS1.add hS2).add hS3).add hS4).add hS5).add hS6).add hS7).congr (fun x => ?_)
  set A := x 0
  symm
  rw [f3Fast_eq_sum, Int.cast_sum, Finset.sum_congr rfl (fun p hp => hterm A p.1 p.2.1 p.2.2 hp)]
  -- S3 collapse of B's 3 pGe terms
  have hB_sym : ∀ (σ : Equiv.Perm (Fin 3)) (i j : Fin 3), σ 0 = i → σ 1 = j →
      (∑ p ∈ f3Dom A, T A ![p.1, p.2.1, p.2.2] * pGe A ![p.1, p.2.1, p.2.2] i j) =
      ∑ p ∈ f3Dom A, T A ![p.1, p.2.1, p.2.2] * pGe A ![p.1, p.2.1, p.2.2] 0 1 := by
    intro σ i j h0 h1
    rw [f3_perm_sum A σ (fun v => T A v * pGe A v 0 1)]
    apply Finset.sum_congr rfl; intro p _
    let v : Fin 3 → ℕ := ![p.1, p.2.1, p.2.2]
    change T A v * pGe A v i j = T A (fun k => v (σ k)) * pGe A (fun k => v (σ k)) 0 1
    rw [hT_inv A σ v]; simp only [pGe, h0, h1]
  have hB_exp : (∑ p ∈ f3Dom A, T A ![p.1, p.2.1, p.2.2] * B A ![p.1, p.2.1, p.2.2]) =
      (∑ p ∈ f3Dom A, T A ![p.1, p.2.1, p.2.2] * B0 A ![p.1, p.2.1, p.2.2]) +
      3 * (∑ p ∈ f3Dom A, T A ![p.1, p.2.1, p.2.2] * pGe A ![p.1, p.2.1, p.2.2] 0 1) := by
    simp only [B, mul_add, Finset.sum_add_distrib]
    rw [hB_sym (Equiv.swap 1 2) 0 2 (by decide) (by decide),
      hB_sym ((Equiv.swap 1 2).trans (Equiv.swap 0 1)) 1 2 (by decide) (by decide)]
    ring
  -- S3 collapse of T * B0
  have hTB0_pLe : ∀ (σ : Equiv.Perm (Fin 3)) (i j : Fin 3), σ 0 = i → σ 1 = j →
      (∑ p ∈ f3Dom A, pLe A ![p.1, p.2.1, p.2.2] i j * B0 A ![p.1, p.2.1, p.2.2]) =
      ∑ p ∈ f3Dom A, pLe A ![p.1, p.2.1, p.2.2] 0 1 * B0 A ![p.1, p.2.1, p.2.2] := by
    intro σ i j h0 h1
    rw [f3_perm_sum A σ (fun v => pLe A v 0 1 * B0 A v)]
    apply Finset.sum_congr rfl; intro p _
    let v : Fin 3 → ℕ := ![p.1, p.2.1, p.2.2]
    change pLe A v i j * B0 A v = pLe A (fun k => v (σ k)) 0 1 * B0 A (fun k => v (σ k))
    rw [hB0_inv A σ v]; simp only [pLe, h0, h1]
  have hTB0_pGe : ∀ (σ : Equiv.Perm (Fin 3)) (i j : Fin 3), σ 0 = i → σ 1 = j →
      (∑ p ∈ f3Dom A, pGe A ![p.1, p.2.1, p.2.2] i j * B0 A ![p.1, p.2.1, p.2.2]) =
      ∑ p ∈ f3Dom A, pGe A ![p.1, p.2.1, p.2.2] 0 1 * B0 A ![p.1, p.2.1, p.2.2] := by
    intro σ i j h0 h1
    rw [f3_perm_sum A σ (fun v => pGe A v 0 1 * B0 A v)]
    apply Finset.sum_congr rfl; intro p _
    let v : Fin 3 → ℕ := ![p.1, p.2.1, p.2.2]
    change pGe A v i j * B0 A v = pGe A (fun k => v (σ k)) 0 1 * B0 A (fun k => v (σ k))
    rw [hB0_inv A σ v]; simp only [pGe, h0, h1]
  have hTB0_exp : (∑ p ∈ f3Dom A, T A ![p.1, p.2.1, p.2.2] * B0 A ![p.1, p.2.1, p.2.2]) =
      (∑ p ∈ f3Dom A, T0 A ![p.1, p.2.1, p.2.2] * B0 A ![p.1, p.2.1, p.2.2]) -
      (∑ p ∈ f3Dom A, sD A ![p.1, p.2.1, p.2.2] * B0 A ![p.1, p.2.1, p.2.2]) +
      3 * (∑ p ∈ f3Dom A, pLe A ![p.1, p.2.1, p.2.2] 0 1 * B0 A ![p.1, p.2.1, p.2.2]) +
      3 * (∑ p ∈ f3Dom A, pGe A ![p.1, p.2.1, p.2.2] 0 1 * B0 A ![p.1, p.2.1, p.2.2]) -
      (∑ p ∈ f3Dom A, tri A ![p.1, p.2.1, p.2.2] * B0 A ![p.1, p.2.1, p.2.2]) := by
    simp only [T, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hTB0_pLe (Equiv.swap 1 2) 0 2 (by decide) (by decide),
      hTB0_pLe ((Equiv.swap 1 2).trans (Equiv.swap 0 1)) 1 2 (by decide) (by decide),
      hTB0_pGe (Equiv.swap 1 2) 0 2 (by decide) (by decide),
      hTB0_pGe ((Equiv.swap 1 2).trans (Equiv.swap 0 1)) 1 2 (by decide) (by decide)]
    ring
  -- S2 (swap 0 ↔ 1) collapse of T * pGe 0 1
  have hT_pGe_sym1 : (∑ p ∈ f3Dom A, pLe A ![p.1, p.2.1, p.2.2] 1 2 * pGe A ![p.1, p.2.1, p.2.2] 0 1) =
      ∑ p ∈ f3Dom A, pLe A ![p.1, p.2.1, p.2.2] 0 2 * pGe A ![p.1, p.2.1, p.2.2] 0 1 := by
    rw [f3_perm_sum A (Equiv.swap 0 1) (fun v => pLe A v 0 2 * pGe A v 0 1)]
    apply Finset.sum_congr rfl; intro p _
    let v : Fin 3 → ℕ := ![p.1, p.2.1, p.2.2]
    change pLe A v 1 2 * pGe A v 0 1 = pLe A (fun k => v (Equiv.swap 0 1 k)) 0 2 * pGe A (fun k => v (Equiv.swap 0 1 k)) 0 1
    simp only [pLe, pGe, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1)]
    rw [Nat.add_comm (v 0) (v 1)]
    by_cases h : A ≤ v 1 + v 0
    · rw [if_pos h, if_pos h]; congr 1; exact congrArg (fun z => (p3 z : ℚ)) (by ring)
    · rw [if_neg h, if_neg h]
  have hT_pGe_sym2 : (∑ p ∈ f3Dom A, pGe A ![p.1, p.2.1, p.2.2] 1 2 * pGe A ![p.1, p.2.1, p.2.2] 0 1) =
      ∑ p ∈ f3Dom A, pGe A ![p.1, p.2.1, p.2.2] 0 2 * pGe A ![p.1, p.2.1, p.2.2] 0 1 := by
    rw [f3_perm_sum A (Equiv.swap 0 1) (fun v => pGe A v 0 2 * pGe A v 0 1)]
    apply Finset.sum_congr rfl; intro p _
    let v : Fin 3 → ℕ := ![p.1, p.2.1, p.2.2]
    change pGe A v 1 2 * pGe A v 0 1 = pGe A (fun k => v (Equiv.swap 0 1 k)) 0 2 * pGe A (fun k => v (Equiv.swap 0 1 k)) 0 1
    simp only [pGe, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1)]
    rw [Nat.add_comm (v 0) (v 1)]
    by_cases h : A ≤ v 1 + v 0
    · rw [if_pos h, if_pos h]; congr 1; exact congrArg (fun z => (p3 z : ℚ)) (by ring)
    · rw [if_neg h, if_neg h]
  have hT_pGe_exp : (∑ p ∈ f3Dom A, T A ![p.1, p.2.1, p.2.2] * pGe A ![p.1, p.2.1, p.2.2] 0 1) =
      (∑ p ∈ (f3Dom A).filter (fun p => A ≤ p.1 + p.2.1),
        (((p3 (A : ℤ) : ℚ) - (p3 ((A : ℤ) - 1 - p.1) : ℚ) - (p3 ((A : ℤ) - 1 - p.2.1) : ℚ) - (p3 ((A : ℤ) - 1 - p.2.2) : ℚ)) -
          (p3 ((p.1 : ℤ) + p.2.1 + p.2.2 - A - 1) : ℚ) + (p3 ((p.1 : ℤ) + p.2.1 - A - 2) : ℚ)) *
          (p3 ((p.1 : ℤ) + p.2.1 - A - 2) : ℚ)) +
      2 * (∑ p ∈ (f3Dom A).filter (fun p => A ≤ p.1 + p.2.1 ∧ p.1 + p.2.2 ≤ A),
        (p3 ((A : ℤ) - 2 - p.1 - p.2.2) : ℚ) * (p3 ((p.1 : ℤ) + p.2.1 - A - 2) : ℚ)) +
      2 * (∑ p ∈ (f3Dom A).filter (fun p => A ≤ p.1 + p.2.1 ∧ A ≤ p.1 + p.2.2),
        (p3 ((p.1 : ℤ) + p.2.2 - A - 2) : ℚ) * (p3 ((p.1 : ℤ) + p.2.1 - A - 2) : ℚ)) := by
    have hsplit : ∀ p ∈ f3Dom A,
        T A ![p.1, p.2.1, p.2.2] * pGe A ![p.1, p.2.1, p.2.2] 0 1 =
        (if A ≤ p.1 + p.2.1 then
          (((p3 (A : ℤ) : ℚ) - (p3 ((A : ℤ) - 1 - p.1) : ℚ) - (p3 ((A : ℤ) - 1 - p.2.1) : ℚ) - (p3 ((A : ℤ) - 1 - p.2.2) : ℚ)) -
            (p3 ((p.1 : ℤ) + p.2.1 + p.2.2 - A - 1) : ℚ) + (p3 ((p.1 : ℤ) + p.2.1 - A - 2) : ℚ)) *
            (p3 ((p.1 : ℤ) + p.2.1 - A - 2) : ℚ) else 0) +
        pLe A ![p.1, p.2.1, p.2.2] 0 2 * pGe A ![p.1, p.2.1, p.2.2] 0 1 +
        pLe A ![p.1, p.2.1, p.2.2] 1 2 * pGe A ![p.1, p.2.1, p.2.2] 0 1 +
        pGe A ![p.1, p.2.1, p.2.2] 0 2 * pGe A ![p.1, p.2.1, p.2.2] 0 1 +
        pGe A ![p.1, p.2.1, p.2.2] 1 2 * pGe A ![p.1, p.2.1, p.2.2] 0 1 := by
      rintro ⟨a, b, c⟩ _
      have hv0 : (![a, b, c] : Fin 3 → ℕ) 0 = a := rfl
      have hv1 : (![a, b, c] : Fin 3 → ℕ) 1 = b := rfl
      have hv2 : (![a, b, c] : Fin 3 → ℕ) 2 = c := rfl
      dsimp only [T, T0, sD, pLe, pGe, tri]
      rw [hv0, hv1, hv2]
      by_cases hab : A ≤ a + b
      · have habc : A ≤ a + b + c := by omega
        simp only [hab, habc, ↓reduceIte]
        have hzero1 : (if a + b ≤ A then (p3 ((A : ℤ) - 2 - a - b) : ℚ) else 0) = 0 := by
          by_cases h : a + b ≤ A
          · rw [if_pos h, show (A : ℤ) - 2 - a - b = -2 by omega]; norm_num [p3]
          · rw [if_neg h]
        have hzero2 : (if a + b + c ≤ A then (p3 ((A : ℤ) - 3 - a - b - c) : ℚ) else 0) = 0 := by
          by_cases h : a + b + c ≤ A
          · rw [if_pos h, show (A : ℤ) - 3 - a - b - c = -3 by omega]; norm_num [p3]
          · rw [if_neg h]
        rw [hzero1, hzero2]; ring
      · simp only [hab, ↓reduceIte]; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_add_distrib, hT_pGe_sym1, hT_pGe_sym2]
    have h6 : (∑ p ∈ f3Dom A, pLe A ![p.1, p.2.1, p.2.2] 0 2 * pGe A ![p.1, p.2.1, p.2.2] 0 1) =
        ∑ p ∈ (f3Dom A).filter (fun p => A ≤ p.1 + p.2.1 ∧ p.1 + p.2.2 ≤ A),
          (p3 ((A : ℤ) - 2 - p.1 - p.2.2) : ℚ) * (p3 ((p.1 : ℤ) + p.2.1 - A - 2) : ℚ) := by
      rw [Finset.sum_filter]; apply Finset.sum_congr rfl; rintro ⟨a, b, c⟩ _
      have hv0 : (![a, b, c] : Fin 3 → ℕ) 0 = a := rfl
      have hv1 : (![a, b, c] : Fin 3 → ℕ) 1 = b := rfl
      have hv2 : (![a, b, c] : Fin 3 → ℕ) 2 = c := rfl
      dsimp only [pLe, pGe]; rw [hv0, hv1, hv2]
      by_cases h1 : A ≤ a + b <;> by_cases h2 : a + c ≤ A <;> simp [h1, h2]
    have h7 : (∑ p ∈ f3Dom A, pGe A ![p.1, p.2.1, p.2.2] 0 2 * pGe A ![p.1, p.2.1, p.2.2] 0 1) =
        ∑ p ∈ (f3Dom A).filter (fun p => A ≤ p.1 + p.2.1 ∧ A ≤ p.1 + p.2.2),
          (p3 ((p.1 : ℤ) + p.2.2 - A - 2) : ℚ) * (p3 ((p.1 : ℤ) + p.2.1 - A - 2) : ℚ) := by
      rw [Finset.sum_filter]; apply Finset.sum_congr rfl; rintro ⟨a, b, c⟩ _
      have hv0 : (![a, b, c] : Fin 3 → ℕ) 0 = a := rfl
      have hv1 : (![a, b, c] : Fin 3 → ℕ) 1 = b := rfl
      have hv2 : (![a, b, c] : Fin 3 → ℕ) 2 = c := rfl
      dsimp only [pGe]; rw [hv0, hv1, hv2]
      by_cases h1 : A ≤ a + b <;> by_cases h2 : A ≤ a + c <;> simp [h1, h2]
    rw [h6, h7, ← Finset.sum_filter]; ring
  rw [hB_exp, hTB0_exp, hT_pGe_exp]
  -- Match the remaining 5 sums with our IsPoly sums
  have hdom_f0 : (f3Dom A).filter (fun p => A ≤ p.1 + p.2.1 + p.2.2) = f0Dom A := by
    ext ⟨a, b, c⟩; simp only [Finset.mem_filter, mem_f3Dom, mem_f0Dom]; omega
  have heq1 : (∑ p ∈ f3Dom A, T0 A ![p.1, p.2.1, p.2.2] * B0 A ![p.1, p.2.1, p.2.2]) =
      ∑ p ∈ f3Dom A,
        ((p3 (A : ℤ) : ℚ) - (p3 ((A : ℤ) - 1 - p.1) : ℚ) - (p3 ((A : ℤ) - 1 - p.2.1) : ℚ) - (p3 ((A : ℤ) - 1 - p.2.2) : ℚ)) *
        ((p3 (A : ℤ) : ℚ) - (p3 ((p.1 : ℤ) - 1) : ℚ) - (p3 ((p.2.1 : ℤ) - 1) : ℚ) - (p3 ((p.2.2 : ℤ) - 1) : ℚ)) := rfl
  have heq2 : (∑ p ∈ f3Dom A, sD A ![p.1, p.2.1, p.2.2] * B0 A ![p.1, p.2.1, p.2.2]) =
      ∑ p ∈ f0Dom A, (p3 ((p.1 : ℤ) + p.2.1 + p.2.2 - A - 1) : ℚ) *
        ((p3 (A : ℤ) : ℚ) - (p3 ((p.1 : ℤ) - 1) : ℚ) - (p3 ((p.2.1 : ℤ) - 1) : ℚ) - (p3 ((p.2.2 : ℤ) - 1) : ℚ)) := by
    rw [← hdom_f0, Finset.sum_filter]; apply Finset.sum_congr rfl; rintro ⟨a, b, c⟩ _
    have hv0 : (![a, b, c] : Fin 3 → ℕ) 0 = a := rfl
    have hv1 : (![a, b, c] : Fin 3 → ℕ) 1 = b := rfl
    have hv2 : (![a, b, c] : Fin 3 → ℕ) 2 = c := rfl
    dsimp only [sD, B0]; rw [hv0, hv1, hv2]
    by_cases h : A ≤ a + b + c <;> simp [h]
  have heq3 : (∑ p ∈ f3Dom A, pLe A ![p.1, p.2.1, p.2.2] 0 1 * B0 A ![p.1, p.2.1, p.2.2]) =
      ∑ p ∈ (f3Dom A).filter (fun p => p.1 + p.2.1 ≤ A), (p3 ((A : ℤ) - 2 - p.1 - p.2.1) : ℚ) *
        ((p3 (A : ℤ) : ℚ) - (p3 ((p.1 : ℤ) - 1) : ℚ) - (p3 ((p.2.1 : ℤ) - 1) : ℚ) - (p3 ((p.2.2 : ℤ) - 1) : ℚ)) := by
    rw [Finset.sum_filter]; apply Finset.sum_congr rfl; rintro ⟨a, b, c⟩ _
    have hv0 : (![a, b, c] : Fin 3 → ℕ) 0 = a := rfl
    have hv1 : (![a, b, c] : Fin 3 → ℕ) 1 = b := rfl
    have hv2 : (![a, b, c] : Fin 3 → ℕ) 2 = c := rfl
    dsimp only [pLe, B0]; rw [hv0, hv1, hv2]
    by_cases h : a + b ≤ A <;> simp [h]
  have heq4 : (∑ p ∈ f3Dom A, pGe A ![p.1, p.2.1, p.2.2] 0 1 * B0 A ![p.1, p.2.1, p.2.2]) =
      ∑ p ∈ (f3Dom A).filter (fun p => A ≤ p.1 + p.2.1),
        ((p3 (A : ℤ) : ℚ) - (p3 ((p.1 : ℤ) - 1) : ℚ) - (p3 ((p.2.1 : ℤ) - 1) : ℚ) - (p3 ((p.2.2 : ℤ) - 1) : ℚ)) *
        (p3 ((p.1 : ℤ) + p.2.1 - A - 2) : ℚ) := by
    rw [Finset.sum_filter]; apply Finset.sum_congr rfl; rintro ⟨a, b, c⟩ _
    have hv0 : (![a, b, c] : Fin 3 → ℕ) 0 = a := rfl
    have hv1 : (![a, b, c] : Fin 3 → ℕ) 1 = b := rfl
    have hv2 : (![a, b, c] : Fin 3 → ℕ) 2 = c := rfl
    dsimp only [pGe, B0]; rw [hv0, hv1, hv2]
    by_cases h : A ≤ a + b <;> simp [h, mul_comm]
  have heq5 : (∑ p ∈ f3Dom A, tri A ![p.1, p.2.1, p.2.2] * B0 A ![p.1, p.2.1, p.2.2]) =
      ∑ p ∈ (f3Dom A).filter (fun p => p.1 + p.2.1 + p.2.2 ≤ A),
        (p3 ((A : ℤ) - 3 - p.1 - p.2.1 - p.2.2) : ℚ) *
        ((p3 (A : ℤ) : ℚ) - (p3 ((p.1 : ℤ) - 1) : ℚ) - (p3 ((p.2.1 : ℤ) - 1) : ℚ) - (p3 ((p.2.2 : ℤ) - 1) : ℚ)) := by
    rw [Finset.sum_filter]; apply Finset.sum_congr rfl; rintro ⟨a, b, c⟩ _
    have hv0 : (![a, b, c] : Fin 3 → ℕ) 0 = a := rfl
    have hv1 : (![a, b, c] : Fin 3 → ℕ) 1 = b := rfl
    have hv2 : (![a, b, c] : Fin 3 → ℕ) 2 = c := rfl
    dsimp only [tri, B0]; rw [hv0, hv1, hv2]
    by_cases h : a + b + c ≤ A <;> simp [h]
  rw [heq1, heq2, heq3, heq4, heq5]
  have hcomb : (∑ p ∈ (f3Dom A).filter (fun p => A ≤ p.1 + p.2.1),
        (((p3 (A : ℤ) : ℚ) - (p3 ((p.1 : ℤ) - 1) : ℚ) - (p3 ((p.2.1 : ℤ) - 1) : ℚ) - (p3 ((p.2.2 : ℤ) - 1) : ℚ)) +
         (((p3 (A : ℤ) : ℚ) - (p3 ((A : ℤ) - 1 - p.1) : ℚ) - (p3 ((A : ℤ) - 1 - p.2.1) : ℚ) - (p3 ((A : ℤ) - 1 - p.2.2) : ℚ)) -
          (p3 ((p.1 : ℤ) + p.2.1 + p.2.2 - A - 1) : ℚ) + (p3 ((p.1 : ℤ) + p.2.1 - A - 2) : ℚ))) *
        (p3 ((p.1 : ℤ) + p.2.1 - A - 2) : ℚ)) =
      (∑ p ∈ (f3Dom A).filter (fun p => A ≤ p.1 + p.2.1),
        ((p3 (A : ℤ) : ℚ) - (p3 ((p.1 : ℤ) - 1) : ℚ) - (p3 ((p.2.1 : ℤ) - 1) : ℚ) - (p3 ((p.2.2 : ℤ) - 1) : ℚ)) *
        (p3 ((p.1 : ℤ) + p.2.1 - A - 2) : ℚ)) +
      (∑ p ∈ (f3Dom A).filter (fun p => A ≤ p.1 + p.2.1),
        (((p3 (A : ℤ) : ℚ) - (p3 ((A : ℤ) - 1 - p.1) : ℚ) - (p3 ((A : ℤ) - 1 - p.2.1) : ℚ) - (p3 ((A : ℤ) - 1 - p.2.2) : ℚ)) -
          (p3 ((p.1 : ℤ) + p.2.1 + p.2.2 - A - 1) : ℚ) + (p3 ((p.1 : ℤ) + p.2.1 - A - 2) : ℚ)) *
        (p3 ((p.1 : ℤ) + p.2.1 - A - 2) : ℚ)) := by
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro p _; ring
  rw [hcomb]; ring

def f3PolyInt (A : ℤ) : ℤ :=
  60480 + 252000 * A + 480528 * A ^ 2 + 551080 * A ^ 3 + 414414 * A ^ 4 +
    209643 * A ^ 5 + 70812 * A ^ 6 + 15330 * A ^ 7 + 1926 * A ^ 8 + 107 * A ^ 9

private lemma f3Fast_eq_poly_small :
    ∀ A ∈ Finset.range 10, 60480 * f3Fast A = f3PolyInt A := by
  decide +kernel

private lemma f3Fast_eq_poly (A : ℕ) :
    (f3Fast A : ℚ) = (f3PolyInt A : ℚ) / 60480 := by
  have hpoly : IsPoly 1 9 (fun x => (f3PolyInt (x 0) : ℚ) / 60480) := by
    have hv := IsPoly.var 1 0
    have h2 := hv.mul hv; have h3 := h2.mul hv; have h4 := h3.mul hv; have h5 := h4.mul hv
    have h6 := h5.mul hv; have h7 := h6.mul hv; have h8 := h7.mul hv; have h9 := h8.mul hv
    have hsum := (((((((((IsPoly.const 1 9 60480).add ((hv.smul 252000).mono (by omega))).add
      ((h2.smul 480528).mono (by omega))).add ((h3.smul 551080).mono (by omega))).add
      ((h4.smul 414414).mono (by omega))).add ((h5.smul 209643).mono (by omega))).add
      ((h6.smul 70812).mono (by omega))).add ((h7.smul 15330).mono (by omega))).add
      ((h8.smul 1926).mono (by omega))).add (h9.smul 107)
    exact (hsum.smul (1 / 60480 : ℚ)).congr (fun x => by unfold f3PolyInt; push_cast; ring)
  apply IsPoly1_eq_of_eq_on_range (f := fun n => (f3Fast n : ℚ))
    (g := fun n => (f3PolyInt n : ℚ) / 60480) isPoly_f3Fast hpoly
  intro n hn
  have h := f3Fast_eq_poly_small n (Finset.mem_range.mpr (by omega))
  have hq : (60480 : ℚ) * (f3Fast n : ℚ) = (f3PolyInt n : ℚ) := by exact_mod_cast h
  linarith

/-- Stars-and-bars: number of `m + 1`-tuples of naturals summing to `S` is `Nat.choose (S + m) m`. -/
private lemma card_fin_sum_eq (m : ℕ) :
    ∀ S : ℕ, ((Fintype.piFinset (fun _ : Fin (m + 1) => Finset.range (S + 1))).filter
      (fun f => ∑ i : Fin (m + 1), f i = S)).card = Nat.choose (S + m) m := by
  induction m with
  | zero =>
    intro S
    have h : (Fintype.piFinset (fun _ : Fin 1 => Finset.range (S + 1))).filter
        (fun f => ∑ i : Fin 1, f i = S) = {fun _ => S} := by
      ext f
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Fin.sum_univ_one, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hS⟩; funext i; fin_cases i; exact hS
      · rintro rfl; exact ⟨fun _ => Nat.lt_succ_self S, rfl⟩
    rw [h, Finset.card_singleton, Nat.choose_zero_right]
  | succ m ih =>
    intro S
    have hcard_img : ∀ k ∈ Finset.range (S + 1),
        (Finset.image (fun g : Fin (m + 1) → ℕ => (k, g))
          ((Fintype.piFinset (fun _ : Fin (m + 1) => Finset.range (S - k + 1))).filter
            (fun g => ∑ i : Fin (m + 1), g i = S - k))).card =
        ((Fintype.piFinset (fun _ : Fin (m + 1) => Finset.range (S - k + 1))).filter
          (fun g => ∑ i : Fin (m + 1), g i = S - k)).card :=
      fun k _ => Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
    have hsplit : ((Fintype.piFinset (fun _ : Fin (m + 2) => Finset.range (S + 1))).filter
        (fun f => ∑ i : Fin (m + 2), f i = S)).card =
        ∑ k ∈ Finset.range (S + 1),
          ((Fintype.piFinset (fun _ : Fin (m + 1) => Finset.range (S - k + 1))).filter
            (fun g => ∑ i : Fin (m + 1), g i = S - k)).card := by
      rw [← Finset.sum_congr rfl hcard_img, ← Finset.card_biUnion]
      · refine Finset.card_bij (fun f _ => (f 0, fun i : Fin (m + 1) => f i.succ)) ?_ ?_ ?_
        · intro f hf
          simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Fin.sum_univ_succ] at hf
          rw [Finset.mem_biUnion]
          refine ⟨f 0, Finset.mem_range.mpr (by omega), ?_⟩
          simp only [Finset.mem_image, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
          refine ⟨fun i => f i.succ, ⟨fun i => ?_, by dsimp only; rw [Fin.sum_univ_succ]; omega⟩, rfl⟩
          have hle : f i.succ ≤ ∑ j : Fin (m + 1), f j.succ :=
            Finset.single_le_sum (f := fun j => f j.succ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          rw [Fin.sum_univ_succ] at hle
          dsimp only; omega
        · intro f1 _ f2 _ hEq
          have h0 : f1 0 = f2 0 := congrArg Prod.fst hEq
          have hs : (fun i : Fin (m + 1) => f1 i.succ) = fun i => f2 i.succ := congrArg Prod.snd hEq
          funext i; refine Fin.cases h0 (fun j => congrFun hs j) i
        · rintro ⟨k, g⟩ hkg
          rw [Finset.mem_biUnion] at hkg
          rcases hkg with ⟨k', hk', hmem⟩
          rw [Finset.mem_image] at hmem
          rcases hmem with ⟨g', hg', hEq⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
          simp only [Finset.mem_range] at hk'
          simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hg'
          refine ⟨Fin.cons k' g', ?_, ?_⟩
          · simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Fin.sum_univ_succ,
              Fin.cons_zero, Fin.cons_succ]
            refine ⟨fun i => Fin.cases (by simp only [Fin.cons_zero]; omega)
              (fun j => by simp only [Fin.cons_succ]; have := hg'.1 j; omega) i, ?_⟩
            have hgsum := hg'.2
            rw [Fin.sum_univ_succ] at hgsum
            omega
          · exact Prod.ext rfl (by funext j; rfl)
      · intro k1 _ k2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_image] at hx1 hx2
        rcases hx1 with ⟨_, _, rfl⟩; rcases hx2 with ⟨_, _, hEq⟩
        exact hne (congrArg Prod.fst hEq).symm
    have htot : ((Fintype.piFinset (fun _ : Fin (m + 2) => Finset.range (S + 1))).filter
        (fun f => ∑ i : Fin (m + 2), f i = S)).card =
        ∑ k ∈ Finset.range (S + 1), Nat.choose (S - k + m) m := by
      rw [hsplit]
      exact Finset.sum_congr rfl (fun k _ => ih (S - k))
    rw [htot]
    have hreidx : ∑ k ∈ Finset.range (S + 1), Nat.choose (S - k + m) m =
        ∑ t ∈ Finset.range (S + 1), Nat.choose (t + m) m := by
      refine Finset.sum_bij (fun k _ => S - k) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
      · intro k1 hk1 k2 hk2 h; rw [Finset.mem_range] at hk1 hk2; omega
      · intro t ht; rw [Finset.mem_range] at ht; exact ⟨S - t, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [hreidx]
    clear hsplit hcard_img htot hreidx
    induction S with
    | zero => simp
    | succ S ihS =>
      rw [Finset.sum_range_succ, ihS]
      have h1 : S + 1 + (m + 1) = (S + m + 1) + 1 := by omega
      have h2 : S + 1 + m = S + m + 1 := by omega
      have h3 : S + (m + 1) = S + m + 1 := by omega
      rw [h1, h2, h3, Nat.choose_succ_succ (S + m + 1) m, add_comm]

/-- Number of `3 × 3` matrices of naturals with total sum `< t` is `Nat.choose (t + 8) 9`. -/
private lemma card_mat3_sum_lt (t : ℕ) :
    Nat.card { Z : Fin 3 → Fin 3 → ℕ // ∑ i : Fin 3, ∑ j : Fin 3, Z i j < t } = Nat.choose (t + 8) 9 := by
  cases t with
  | zero =>
    haveI : IsEmpty { Z : Fin 3 → Fin 3 → ℕ // ∑ i : Fin 3, ∑ j : Fin 3, Z i j < 0 } :=
      ⟨fun ⟨_, h⟩ => Nat.not_lt_zero _ h⟩
    letI : Fintype { Z : Fin 3 → Fin 3 → ℕ // ∑ i : Fin 3, ∑ j : Fin 3, Z i j < 0 } := Fintype.ofIsEmpty
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]; decide
  | succ k =>
    let Sset := (Fintype.piFinset (fun _ : Fin 10 => Finset.range (k + 1))).filter
      (fun f : Fin 10 → ℕ => ∑ i : Fin 10, f i = k)
    have hidx : (Fin 3 × Fin 3) ≃ Fin 9 :=
      { toFun := fun ⟨i, j⟩ => ⟨3 * i.val + j.val, by omega⟩
        invFun := fun u => (⟨u.val / 3, by omega⟩, ⟨u.val % 3, by omega⟩)
        left_inv := fun ⟨i, j⟩ => by ext <;> simp <;> omega
        right_inv := fun u => by ext; simp; omega }
    have heq : { Z : Fin 3 → Fin 3 → ℕ // ∑ i : Fin 3, ∑ j : Fin 3, Z i j < k + 1 } ≃ Sset :=
      { toFun := fun Z =>
          ⟨fun u : Fin 10 =>
            if h : u.val < 9 then
              let p := hidx.symm ⟨u.val, h⟩
              Z.val p.1 p.2
            else k - ∑ i : Fin 3, ∑ j : Fin 3, Z.val i j, by
            simp only [Sset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
            have hsum9 : (∑ u : Fin 9, Z.val (hidx.symm u).1 (hidx.symm u).2) =
                ∑ i : Fin 3, ∑ j : Fin 3, Z.val i j := by
              rw [Equiv.sum_comp hidx.symm (fun p : Fin 3 × Fin 3 => Z.val p.1 p.2), Fintype.sum_prod_type]
            have hsum10 : (∑ u : Fin 10, if h : u.val < 9 then Z.val (hidx.symm ⟨u.val, h⟩).1 (hidx.symm ⟨u.val, h⟩).2
                else k - ∑ i : Fin 3, ∑ j : Fin 3, Z.val i j) = k := by
              rw [Fin.sum_univ_castSucc]
              have hcast : ∀ u : Fin 9,
                  (if h : (u.castSucc : Fin 10).val < 9 then Z.val (hidx.symm ⟨(u.castSucc : Fin 10).val, h⟩).1
                    (hidx.symm ⟨(u.castSucc : Fin 10).val, h⟩).2
                   else k - ∑ i : Fin 3, ∑ j : Fin 3, Z.val i j) =
                  Z.val (hidx.symm u).1 (hidx.symm u).2 := fun u => by
                rw [dif_pos (show (u.castSucc : Fin 10).val < 9 from u.isLt)]; rfl
              simp_rw [hcast, hsum9]
              rw [dif_neg (by decide : ¬ (Fin.last 9 : Fin 10).val < 9)]
              have := Z.prop; omega
            refine ⟨fun u => ?_, hsum10⟩
            by_cases h : u.val < 9
            · rw [dif_pos h]
              have hle : Z.val (hidx.symm ⟨u.val, h⟩).1 (hidx.symm ⟨u.val, h⟩).2 ≤
                  ∑ i : Fin 3, ∑ j : Fin 3, Z.val i j := by
                have h1 : Z.val (hidx.symm ⟨u.val, h⟩).1 (hidx.symm ⟨u.val, h⟩).2 ≤
                    ∑ j : Fin 3, Z.val (hidx.symm ⟨u.val, h⟩).1 j :=
                  Finset.single_le_sum (f := fun j => Z.val (hidx.symm ⟨u.val, h⟩).1 j)
                    (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
                have h2 : (∑ j : Fin 3, Z.val (hidx.symm ⟨u.val, h⟩).1 j) ≤
                    ∑ i : Fin 3, ∑ j : Fin 3, Z.val i j :=
                  Finset.single_le_sum (f := fun i => ∑ j : Fin 3, Z.val i j)
                    (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
                omega
              have := Z.prop; omega
            · rw [dif_neg h]; omega⟩
        invFun := fun f =>
          ⟨fun i j => f.val (hidx (i, j)).castSucc, by
            have hf := f.prop
            simp only [Sset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hf
            have hsum9 : (∑ i : Fin 3, ∑ j : Fin 3, f.val (hidx (i, j)).castSucc) =
                ∑ u : Fin 9, f.val u.castSucc := by
              rw [← Fintype.sum_prod_type (fun p : Fin 3 × Fin 3 => f.val (hidx p).castSucc),
                Equiv.sum_comp hidx (fun u : Fin 9 => f.val u.castSucc)]
            have hsum10 := hf.2
            rw [Fin.sum_univ_castSucc] at hsum10
            dsimp only; omega⟩
        left_inv := fun Z => by
          apply Subtype.ext; funext i j
          dsimp only
          rw [dif_pos (show ((hidx (i, j)).castSucc : Fin 10).val < 9 from (hidx (i, j)).isLt)]
          have h1 : (⟨((hidx (i, j)).castSucc : Fin 10).val, (hidx (i, j)).isLt⟩ : Fin 9) = hidx (i, j) := by
            ext; rfl
          rw [h1, Equiv.symm_apply_apply]
        right_inv := fun f => by
          apply Subtype.ext; funext u
          dsimp only
          by_cases h : u.val < 9
          · rw [dif_pos h]
            have hu : (hidx (hidx.symm ⟨u.val, h⟩)).castSucc = u := by
              rw [Equiv.apply_symm_apply]; ext; rfl
            rw [hu]
          · rw [dif_neg h]
            have hu : u = Fin.last 9 := by ext; simp [Fin.last]; omega
            rw [hu]
            have hf := f.prop
            simp only [Sset, Finset.mem_filter] at hf
            have hsum9 : (∑ i : Fin 3, ∑ j : Fin 3, f.val (hidx (i, j)).castSucc) =
                ∑ v : Fin 9, f.val v.castSucc := by
              rw [← Fintype.sum_prod_type (fun p : Fin 3 × Fin 3 => f.val (hidx p).castSucc),
                Equiv.sum_comp hidx (fun v : Fin 9 => f.val v.castSucc)]
            have hsum10 := hf.2
            rw [Fin.sum_univ_castSucc] at hsum10
            omega }
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe]
    simpa [Sset] using card_fin_sum_eq 9 k

/-- Bijection between `matCount ![A, A, A, B] ![A, A, A, B]` and constrained `3 × 3` top-left blocks. -/
private lemma matCount_f3_eq_Z3 (A B : ℕ) :
    matCount ![A, A, A, B] ![A, A, A, B] =
      Nat.card { Z : Fin 3 → Fin 3 → ℕ //
        (∀ i : Fin 3, ∑ j : Fin 3, Z i j ≤ A) ∧
        (∀ j : Fin 3, ∑ i : Fin 3, Z i j ≤ A) ∧
        3 * A ≤ B + ∑ i : Fin 3, ∑ j : Fin 3, Z i j } := by
  have hrc : ∀ i : Fin 3, (![A, A, A, B] : Fin 4 → ℕ) i.castSucc = A := fun i => by fin_cases i <;> rfl
  have hrc3 : (![A, A, A, B] : Fin 4 → ℕ) 3 = B := rfl
  unfold matCount
  refine Nat.card_congr
    { toFun := fun M =>
        ⟨fun i j => M.val i.castSucc j.castSucc, by
          have hr : ∀ i : Fin 3, ∑ j : Fin 3, M.val i.castSucc j.castSucc + M.val i.castSucc 3 = A := by
            intro i; have h := M.prop.1 i.castSucc; rw [Fin.sum_univ_castSucc, hrc i] at h; exact h
          have hc : ∀ j : Fin 3, ∑ i : Fin 3, M.val i.castSucc j.castSucc + M.val 3 j.castSucc = A := by
            intro j; have h := M.prop.2 j.castSucc; rw [Fin.sum_univ_castSucc, hrc j] at h; exact h
          have hr3 : ∑ j : Fin 3, M.val 3 j.castSucc + M.val 3 3 = B := by
            have h := M.prop.1 3; rw [Fin.sum_univ_castSucc, hrc3] at h; exact h
          have htot : (∑ j : Fin 3, ∑ i : Fin 3, M.val i.castSucc j.castSucc) + ∑ j : Fin 3, M.val 3 j.castSucc = 3 * A := by
            rw [← Finset.sum_add_distrib]
            have : ∑ j : Fin 3, (∑ i : Fin 3, M.val i.castSucc j.castSucc + M.val 3 j.castSucc) = ∑ _j : Fin 3, A :=
              Finset.sum_congr rfl (fun j _ => hc j)
            simpa using this
          rw [Finset.sum_comm] at htot
          exact ⟨fun i => by dsimp only; have := hr i; omega,
                 fun j => by dsimp only; have := hc j; omega,
                 by dsimp only; omega⟩⟩
      invFun := fun Z =>
        ⟨fun i j =>
          if hi : i.val < 3 then
            if hj : j.val < 3 then Z.val ⟨i.val, hi⟩ ⟨j.val, hj⟩
            else A - ∑ j' : Fin 3, Z.val ⟨i.val, hi⟩ j'
          else
            if hj : j.val < 3 then A - ∑ i' : Fin 3, Z.val i' ⟨j.val, hj⟩
            else B + (∑ i' : Fin 3, ∑ j' : Fin 3, Z.val i' j') - 3 * A, by
          constructor
          · intro i
            rw [Fin.sum_univ_castSucc]
            by_cases hi : i.val < 3
            · have hc : ∀ j : Fin 3, (if h : i.val < 3 then if hj : (j.castSucc : Fin 4).val < 3 then
                  Z.val ⟨i.val, h⟩ ⟨(j.castSucc : Fin 4).val, hj⟩ else A - ∑ j' : Fin 3, Z.val ⟨i.val, h⟩ j'
                  else if hj : (j.castSucc : Fin 4).val < 3 then A - ∑ i' : Fin 3, Z.val i' ⟨(j.castSucc : Fin 4).val, hj⟩
                  else B + (∑ i' : Fin 3, ∑ j' : Fin 3, Z.val i' j') - 3 * A) = Z.val ⟨i.val, hi⟩ j := fun j => by
                rw [dif_pos hi, dif_pos (show (j.castSucc : Fin 4).val < 3 from j.isLt)]; rfl
              simp_rw [hc]
              rw [dif_pos hi, dif_neg (by decide : ¬ (Fin.last 3 : Fin 4).val < 3)]
              have hieq : i = (⟨i.val, hi⟩ : Fin 3).castSucc := by ext; rfl
              have hri : (![A, A, A, B] : Fin 4 → ℕ) i = A := by rw [hieq, hrc]
              rw [hri]; have := Z.prop.1 ⟨i.val, hi⟩; omega
            · have hi3 : i = 3 := by ext; simp; omega
              have hc : ∀ j : Fin 3, (if h : i.val < 3 then if hj : (j.castSucc : Fin 4).val < 3 then
                  Z.val ⟨i.val, h⟩ ⟨(j.castSucc : Fin 4).val, hj⟩ else A - ∑ j' : Fin 3, Z.val ⟨i.val, h⟩ j'
                  else if hj : (j.castSucc : Fin 4).val < 3 then A - ∑ i' : Fin 3, Z.val i' ⟨(j.castSucc : Fin 4).val, hj⟩
                  else B + (∑ i' : Fin 3, ∑ j' : Fin 3, Z.val i' j') - 3 * A) =
                  A - ∑ i' : Fin 3, Z.val i' j := fun j => by
                rw [dif_neg hi, dif_pos (show (j.castSucc : Fin 4).val < 3 from j.isLt)]; rfl
              simp_rw [hc]
              rw [dif_neg hi, dif_neg (by decide : ¬ (Fin.last 3 : Fin 4).val < 3), hi3, hrc3]
              have hsum_sub : (∑ j : Fin 3, (A - ∑ i' : Fin 3, Z.val i' j)) +
                  (∑ j : Fin 3, ∑ i' : Fin 3, Z.val i' j) = 3 * A := by
                rw [← Finset.sum_add_distrib]
                have : ∑ j : Fin 3, (A - ∑ i' : Fin 3, Z.val i' j + ∑ i' : Fin 3, Z.val i' j) = ∑ _j : Fin 3, A :=
                  Finset.sum_congr rfl (fun j _ => Nat.sub_add_cancel (Z.prop.2.1 j))
                simpa using this
              rw [Finset.sum_comm] at hsum_sub
              have := Z.prop.2.2; omega
          · intro j
            rw [Fin.sum_univ_castSucc]
            by_cases hj : j.val < 3
            · have hc : ∀ i : Fin 3, (if h : (i.castSucc : Fin 4).val < 3 then if h' : j.val < 3 then
                  Z.val ⟨(i.castSucc : Fin 4).val, h⟩ ⟨j.val, h'⟩ else A - ∑ j' : Fin 3, Z.val ⟨(i.castSucc : Fin 4).val, h⟩ j'
                  else if h' : j.val < 3 then A - ∑ i' : Fin 3, Z.val i' ⟨j.val, h'⟩
                  else B + (∑ i' : Fin 3, ∑ j' : Fin 3, Z.val i' j') - 3 * A) = Z.val i ⟨j.val, hj⟩ := fun i => by
                rw [dif_pos (show (i.castSucc : Fin 4).val < 3 from i.isLt), dif_pos hj]; rfl
              simp_rw [hc]
              rw [dif_neg (by decide : ¬ (Fin.last 3 : Fin 4).val < 3), dif_pos hj]
              have hjeq : j = (⟨j.val, hj⟩ : Fin 3).castSucc := by ext; rfl
              have hcj : (![A, A, A, B] : Fin 4 → ℕ) j = A := by rw [hjeq, hrc]
              rw [hcj]; have := Z.prop.2.1 ⟨j.val, hj⟩; omega
            · have hj3 : j = 3 := by ext; simp; omega
              have hc : ∀ i : Fin 3, (if h : (i.castSucc : Fin 4).val < 3 then if h' : j.val < 3 then
                  Z.val ⟨(i.castSucc : Fin 4).val, h⟩ ⟨j.val, h'⟩ else A - ∑ j' : Fin 3, Z.val ⟨(i.castSucc : Fin 4).val, h⟩ j'
                  else if h' : j.val < 3 then A - ∑ i' : Fin 3, Z.val i' ⟨j.val, h'⟩
                  else B + (∑ i' : Fin 3, ∑ j' : Fin 3, Z.val i' j') - 3 * A) =
                  A - ∑ j' : Fin 3, Z.val i j' := fun i => by
                rw [dif_pos (show (i.castSucc : Fin 4).val < 3 from i.isLt), dif_neg hj]; rfl
              simp_rw [hc]
              rw [dif_neg (by decide : ¬ (Fin.last 3 : Fin 4).val < 3), dif_neg hj, hj3, hrc3]
              have hsum_sub : (∑ i : Fin 3, (A - ∑ j' : Fin 3, Z.val i j')) +
                  (∑ i : Fin 3, ∑ j' : Fin 3, Z.val i j') = 3 * A := by
                rw [← Finset.sum_add_distrib]
                have : ∑ i : Fin 3, (A - ∑ j' : Fin 3, Z.val i j' + ∑ j' : Fin 3, Z.val i j') = ∑ _i : Fin 3, A :=
                  Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (Z.prop.1 i))
                simpa using this
              have := Z.prop.2.2; omega⟩
      left_inv := fun M => by
        apply Subtype.ext; funext i j
        dsimp only
        by_cases hi : i.val < 3
        · by_cases hj : j.val < 3
          · rw [dif_pos hi, dif_pos hj]; rfl
          · rw [dif_pos hi, dif_neg hj]
            have hj3 : j = 3 := by ext; simp; omega
            rw [hj3]
            have hieq : (⟨i.val, hi⟩ : Fin 3).castSucc = i := by ext; rfl
            have h := M.prop.1 (⟨i.val, hi⟩ : Fin 3).castSucc
            rw [Fin.sum_univ_castSucc, hrc, hieq] at h
            change (∑ j' : Fin 3, M.val i j'.castSucc) + M.val i 3 = A at h
            change A - ∑ j' : Fin 3, M.val (⟨i.val, hi⟩ : Fin 3).castSucc j'.castSucc = M.val i 3
            rw [hieq]; omega
        · by_cases hj : j.val < 3
          · rw [dif_neg hi, dif_pos hj]
            have hi3 : i = 3 := by ext; simp; omega
            rw [hi3]
            have hjeq : (⟨j.val, hj⟩ : Fin 3).castSucc = j := by ext; rfl
            have h := M.prop.2 (⟨j.val, hj⟩ : Fin 3).castSucc
            rw [Fin.sum_univ_castSucc, hrc, hjeq] at h
            change (∑ i' : Fin 3, M.val i'.castSucc j) + M.val 3 j = A at h
            change A - ∑ i' : Fin 3, M.val i'.castSucc (⟨j.val, hj⟩ : Fin 3).castSucc = M.val 3 j
            rw [hjeq]; omega
          · rw [dif_neg hi, dif_neg hj]
            have hi3 : i = 3 := by ext; simp; omega
            have hj3 : j = 3 := by ext; simp; omega
            rw [hi3, hj3]
            have hr3 := M.prop.1 3; rw [Fin.sum_univ_castSucc, hrc3] at hr3
            have hc : ∀ j' : Fin 3, ∑ i' : Fin 3, M.val i'.castSucc j'.castSucc + M.val 3 j'.castSucc = A := by
              intro j'; have h := M.prop.2 j'.castSucc; rw [Fin.sum_univ_castSucc, hrc j'] at h; exact h
            have htot : (∑ j' : Fin 3, ∑ i' : Fin 3, M.val i'.castSucc j'.castSucc) + ∑ j' : Fin 3, M.val 3 j'.castSucc = 3 * A := by
              rw [← Finset.sum_add_distrib]
              have : ∑ j' : Fin 3, (∑ i' : Fin 3, M.val i'.castSucc j'.castSucc + M.val 3 j'.castSucc) = ∑ _j' : Fin 3, A :=
                Finset.sum_congr rfl (fun j' _ => hc j')
              simpa using this
            rw [Finset.sum_comm] at htot
            change B + (∑ i' : Fin 3, ∑ j' : Fin 3, M.val i'.castSucc j'.castSucc) - 3 * A = M.val 3 3
            change (∑ j' : Fin 3, M.val 3 j'.castSucc) + M.val 3 3 = B at hr3
            omega
      right_inv := fun Z => by
        apply Subtype.ext; funext i j
        dsimp only
        rw [dif_pos (show (i.castSucc : Fin 4).val < 3 from i.isLt),
            dif_pos (show (j.castSucc : Fin 4).val < 3 from j.isLt)]
        rfl }

/-- Exact closed form for `f₃(A, B)` when `B ≥ 3*A`. -/
private lemma matCount_f3_ge (A B : ℕ) (hB : 3 * A ≤ B) :
    (matCount ![A, A, A, B] ![A, A, A, B] : ℚ) = (f3PolyInt A : ℚ) / 60480 := by
  have heq : matCount ![A, A, A, B] ![A, A, A, B] = matCount ![A, A, A, 3 * A] ![A, A, A, 3 * A] := by
    rw [matCount_f3_eq_Z3, matCount_f3_eq_Z3]
    refine Nat.card_congr
      { toFun := fun Z => ⟨Z.val, Z.prop.1, Z.prop.2.1, by omega⟩
        invFun := fun Z => ⟨Z.val, Z.prop.1, Z.prop.2.1, by omega⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [heq]
  have hf := matCount_f3_eq_f3Fast A
  have hfq : (matCount ![A, A, A, 3 * A] ![A, A, A, 3 * A] : ℚ) = (f3Fast A : ℚ) := by exact_mod_cast hf
  rw [hfq, f3Fast_eq_poly]

/-- Exact closed form for `f₃(A, B)` when `2*A ≤ B ≤ 3*A`. -/
private lemma matCount_f3_mid (A B : ℕ) (hlo : 2 * A ≤ B) (hhi : B ≤ 3 * A) :
    (matCount ![A, A, A, B] ![A, A, A, B] : ℚ) =
      (f3PolyInt A : ℚ) / 60480 - (Nat.choose (3 * A - B + 8) 9 : ℚ) := by
  let S_all := { Z : Fin 3 → Fin 3 → ℕ //
    (∀ i : Fin 3, ∑ j : Fin 3, Z i j ≤ A) ∧ (∀ j : Fin 3, ∑ i : Fin 3, Z i j ≤ A) ∧
    3 * A ≤ 3 * A + ∑ i : Fin 3, ∑ j : Fin 3, Z i j }
  let S_good := { Z : Fin 3 → Fin 3 → ℕ //
    (∀ i : Fin 3, ∑ j : Fin 3, Z i j ≤ A) ∧ (∀ j : Fin 3, ∑ i : Fin 3, Z i j ≤ A) ∧
    3 * A ≤ B + ∑ i : Fin 3, ∑ j : Fin 3, Z i j }
  let S_bad := { Z : Fin 3 → Fin 3 → ℕ // ∑ i : Fin 3, ∑ j : Fin 3, Z i j < 3 * A - B }
  have hfin_all : Finite S_all :=
    Finite.of_injective (fun Z : S_all => fun i j => (⟨Z.val i j, by
      have h1 : Z.val i j ≤ ∑ j' : Fin 3, Z.val i j' :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      have h2 := Z.prop.1 i; omega⟩ : Fin (A + 1)))
      (fun a b h => Subtype.ext (funext fun i => funext fun j => congrArg Fin.val (congrFun (congrFun h i) j)))
  have hfin_good : Finite S_good :=
    Finite.of_injective (fun Z : S_good => (⟨Z.val, Z.prop.1, Z.prop.2.1, by omega⟩ : S_all))
      (fun _ _ h => Subtype.ext (congrArg Subtype.val h : _))
  have hfin_bad : Finite S_bad :=
    Finite.of_injective (fun Z : S_bad => fun i j => (⟨Z.val i j, by
      have h1 : Z.val i j ≤ ∑ j' : Fin 3, Z.val i j' :=
        Finset.single_le_sum (f := fun j' => Z.val i j') (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      have h2 : (∑ j' : Fin 3, Z.val i j') ≤ ∑ i' : Fin 3, ∑ j' : Fin 3, Z.val i' j' :=
        Finset.single_le_sum (f := fun i' => ∑ j' : Fin 3, Z.val i' j') (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have h3 := Z.prop; omega⟩ : Fin (3 * A - B + 1)))
      (fun a b h => Subtype.ext (funext fun i => funext fun j => congrArg Fin.val (congrFun (congrFun h i) j)))
  have hsum_equiv : S_all ≃ S_good ⊕ S_bad :=
    { toFun := fun Z =>
        if h : 3 * A ≤ B + ∑ i : Fin 3, ∑ j : Fin 3, Z.val i j then
          Sum.inl ⟨Z.val, Z.prop.1, Z.prop.2.1, h⟩
        else
          Sum.inr ⟨Z.val, by omega⟩
      invFun := fun x =>
        match x with
        | Sum.inl Z => ⟨Z.val, Z.prop.1, Z.prop.2.1, by omega⟩
        | Sum.inr Z => ⟨Z.val,
            fun i => by
              have hle : (∑ j : Fin 3, Z.val i j) ≤ ∑ i' : Fin 3, ∑ j : Fin 3, Z.val i' j :=
                Finset.single_le_sum (f := fun i' => ∑ j : Fin 3, Z.val i' j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
              have := Z.prop; omega,
            fun j => by
              have hle : (∑ i : Fin 3, Z.val i j) ≤ ∑ j' : Fin 3, ∑ i : Fin 3, Z.val i j' :=
                Finset.single_le_sum (f := fun j' => ∑ i : Fin 3, Z.val i j') (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
              rw [Finset.sum_comm] at hle
              have := Z.prop; omega,
            by omega⟩
      left_inv := fun Z => by
        dsimp only; split_ifs <;> rfl
      right_inv := fun x => by
        cases x with
        | inl Z => dsimp only; rw [dif_pos Z.prop.2.2]
        | inr Z => dsimp only; rw [dif_neg (by have := Z.prop; omega)] }
  have hcard : Nat.card S_all = Nat.card S_good + Nat.card S_bad := by
    rw [Nat.card_congr hsum_equiv, Nat.card_sum]
  have hgood : matCount ![A, A, A, B] ![A, A, A, B] = Nat.card S_good := matCount_f3_eq_Z3 A B
  have hall : matCount ![A, A, A, 3 * A] ![A, A, A, 3 * A] = Nat.card S_all := matCount_f3_eq_Z3 A (3 * A)
  have hbad : Nat.card S_bad = Nat.choose (3 * A - B + 8) 9 := card_mat3_sum_lt (3 * A - B)
  have hnat : matCount ![A, A, A, 3 * A] ![A, A, A, 3 * A] =
      matCount ![A, A, A, B] ![A, A, A, B] + Nat.choose (3 * A - B + 8) 9 := by omega
  have hq : (matCount ![A, A, A, 3 * A] ![A, A, A, 3 * A] : ℚ) =
      (matCount ![A, A, A, B] ![A, A, A, B] : ℚ) + (Nat.choose (3 * A - B + 8) 9 : ℚ) := by exact_mod_cast hnat
  have hf : (matCount ![A, A, A, 3 * A] ![A, A, A, 3 * A] : ℚ) = (f3PolyInt A : ℚ) / 60480 := by
    have h := matCount_f3_eq_f3Fast A
    have hfq : (matCount ![A, A, A, 3 * A] ![A, A, A, 3 * A] : ℚ) = (f3Fast A : ℚ) := by exact_mod_cast h
    rw [hfq, f3Fast_eq_poly]
  linarith

/-! ### Subsection 3.3: `f₂(A, 2A + D)` (`matCount ![A, A, 2A + D, 2A + D] ![A, A, 2A + D, 2A + D]`) -/

def f2Dom (A : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  box3Set 0 A (fun _ => 0) (fun _ => A) (fun _ _ => 0) (fun a b => 2 * A - a - b)

private lemma mem_f2Dom {A a b c : ℕ} :
    (a, b, c) ∈ f2Dom A ↔ a ≤ A ∧ b ≤ A ∧ a + b + c ≤ 2 * A := by
  simp only [f2Dom, mem_box3Set]
  omega

def f2Top (A a b c : ℕ) : ℤ :=
  N24Fast A a b c (2 * (A : ℤ) - a - b - c)

def f2Bot (A D a b c : ℕ) : ℤ :=
  N24Fast (2 * (A : ℤ) + D) ((A : ℤ) - a) ((A : ℤ) - b) (2 * (A : ℤ) + D - c) ((D : ℤ) + a + b + c)

def f2BaseFast (A : ℕ) : ℤ :=
  sumIccInt 0 A (fun a => sumIccInt 0 A (fun b => sumIccInt 0 (2 * A - a - b) (fun c =>
    f2Top A a b c * f2Bot A 0 a b c)))

def f2SlopeFast (A : ℕ) : ℤ :=
  sumIccInt 0 A (fun a => sumIccInt 0 A (fun b => sumIccInt 0 (2 * A - a - b) (fun c =>
    f2Top A a b c * (((A : ℤ) - a + 1) * ((A : ℤ) - b + 1)))))

private lemma f2BaseFast_eq_sum (A : ℕ) :
    f2BaseFast A = ∑ p ∈ f2Dom A, f2Top A p.1 p.2.1 p.2.2 * f2Bot A 0 p.1 p.2.1 p.2.2 := by
  rw [f2Dom, sum_box3Set (g := fun a b c => f2Top A a b c * f2Bot A 0 a b c)]
  simp only [f2BaseFast, sumIccInt_eq]

private lemma f2SlopeFast_eq_sum (A : ℕ) :
    f2SlopeFast A = ∑ p ∈ f2Dom A, f2Top A p.1 p.2.1 p.2.2 * (((A : ℤ) - p.1 + 1) * ((A : ℤ) - p.2.1 + 1)) := by
  rw [f2Dom, sum_box3Set (g := fun a b c => f2Top A a b c * (((A : ℤ) - a + 1) * ((A : ℤ) - b + 1)))]
  simp only [f2SlopeFast, sumIccInt_eq]

private lemma f2Bot_eq_exp (A D a b c : ℕ) (hp : (a, b, c) ∈ f2Dom A) :
    (f2Bot A D a b c : ℚ) =
      ((p3 (2 * (A : ℤ) + D) : ℚ) - (p3 ((A : ℤ) + D + a - 1) : ℚ) - (p3 ((A : ℤ) + D + b - 1) : ℚ) -
        (p3 ((c : ℤ) - 1) : ℚ) - (p3 (2 * (A : ℤ) - a - b - c - 1) : ℚ) + (p3 ((D : ℤ) + a + b - 2) : ℚ)) +
      (if A ≤ a + c then (p3 ((a : ℤ) + c - A - 2) : ℚ) else 0) +
      (if b + c ≤ A then (p3 ((A : ℤ) - 2 - b - c) : ℚ) else 0) +
      (if A ≤ b + c then (p3 ((b : ℤ) + c - A - 2) : ℚ) else 0) +
      (if a + c ≤ A then (p3 ((A : ℤ) - 2 - a - c) : ℚ) else 0) := by
  rw [mem_f2Dom] at hp
  have hb_if_ge : ∀ x : ℤ, (-3 : ℤ) ≤ x → (b3 x : ℚ) = (p3 x : ℚ) := fun x hx => by
    exact_mod_cast b3_eq_p3_of_ge_neg3 hx
  have hb_zero : ∀ x : ℤ, x ≤ -1 → (b3 x : ℚ) = 0 := fun x hx => by
    unfold b3; rw [if_neg (by omega)]; simp
  have hb_cond : ∀ (P : Prop) [Decidable P] (x : ℤ), (P → (-3 : ℤ) ≤ x) → (¬ P → x ≤ -1) →
      (b3 x : ℚ) = if P then (p3 x : ℚ) else 0 := by
    intro P _ x h1 h2
    by_cases hP : P
    · rw [if_pos hP, hb_if_ge x (h1 hP)]
    · rw [if_neg hP, hb_zero x (h2 hP)]
  unfold f2Bot N24Fast; push_cast
  have h0 : (b3 (2 * (A : ℤ) + D) : ℚ) = p3 (2 * (A : ℤ) + D) := hb_if_ge _ (by omega)
  have ha : (b3 (2 * (A : ℤ) + D - ((A : ℤ) - a + 1)) : ℚ) = p3 ((A : ℤ) + D + a - 1) := by
    rw [hb_if_ge _ (by omega)]; exact congrArg (fun z => (p3 z : ℚ)) (by ring)
  have hb : (b3 (2 * (A : ℤ) + D - ((A : ℤ) - b + 1)) : ℚ) = p3 ((A : ℤ) + D + b - 1) := by
    rw [hb_if_ge _ (by omega)]; exact congrArg (fun z => (p3 z : ℚ)) (by ring)
  have hc : (b3 (2 * (A : ℤ) + D - (2 * (A : ℤ) + D - c + 1)) : ℚ) = p3 ((c : ℤ) - 1) := by
    rw [hb_if_ge _ (by omega)]; exact congrArg (fun z => (p3 z : ℚ)) (by ring)
  have hd : (b3 (2 * (A : ℤ) + D - ((D : ℤ) + a + b + c + 1)) : ℚ) = p3 (2 * (A : ℤ) - a - b - c - 1) := by
    rw [hb_if_ge _ (by omega)]; exact congrArg (fun z => (p3 z : ℚ)) (by ring)
  have hab : (b3 (2 * (A : ℤ) + D - (((A : ℤ) - a) + ((A : ℤ) - b) + 2)) : ℚ) = p3 ((D : ℤ) + a + b - 2) := by
    rw [hb_if_ge _ (by omega)]; exact congrArg (fun z => (p3 z : ℚ)) (by ring)
  have hac : (b3 (2 * (A : ℤ) + D - (((A : ℤ) - a) + (2 * (A : ℤ) + D - c) + 2)) : ℚ) =
      if A ≤ a + c then p3 ((a : ℤ) + c - A - 2) else 0 := by
    rw [hb_cond (A ≤ a + c) _ (by omega) (by omega)]
    by_cases h : A ≤ a + c
    · rw [if_pos h, if_pos h]; exact congrArg (fun z => (p3 z : ℚ)) (by ring)
    · rw [if_neg h, if_neg h]; simp
  have had : (b3 (2 * (A : ℤ) + D - (((A : ℤ) - a) + ((D : ℤ) + a + b + c) + 2)) : ℚ) =
      if b + c ≤ A then p3 ((A : ℤ) - 2 - b - c) else 0 := by
    rw [hb_cond (b + c ≤ A) _ (by omega) (by omega)]
    by_cases h : b + c ≤ A
    · rw [if_pos h, if_pos h]; exact congrArg (fun z => (p3 z : ℚ)) (by ring)
    · rw [if_neg h, if_neg h]; simp
  have hbc : (b3 (2 * (A : ℤ) + D - (((A : ℤ) - b) + (2 * (A : ℤ) + D - c) + 2)) : ℚ) =
      if A ≤ b + c then p3 ((b : ℤ) + c - A - 2) else 0 := by
    rw [hb_cond (A ≤ b + c) _ (by omega) (by omega)]
    by_cases h : A ≤ b + c
    · rw [if_pos h, if_pos h]; exact congrArg (fun z => (p3 z : ℚ)) (by ring)
    · rw [if_neg h, if_neg h]; simp
  have hbd : (b3 (2 * (A : ℤ) + D - (((A : ℤ) - b) + ((D : ℤ) + a + b + c) + 2)) : ℚ) =
      if a + c ≤ A then p3 ((A : ℤ) - 2 - a - c) else 0 := by
    rw [hb_cond (a + c ≤ A) _ (by omega) (by omega)]
    by_cases h : a + c ≤ A
    · rw [if_pos h, if_pos h]; exact congrArg (fun z => (p3 z : ℚ)) (by ring)
    · rw [if_neg h, if_neg h]; simp
  have hcd : (b3 (2 * (A : ℤ) + D - ((2 * (A : ℤ) + D - c) + ((D : ℤ) + a + b + c) + 2)) : ℚ) = 0 := hb_zero _ (by omega)
  have habc : (b3 (2 * (A : ℤ) + D - (((A : ℤ) - a) + ((A : ℤ) - b) + (2 * (A : ℤ) + D - c) + 3)) : ℚ) = 0 := hb_zero _ (by omega)
  have habd : (b3 (2 * (A : ℤ) + D - (((A : ℤ) - a) + ((A : ℤ) - b) + ((D : ℤ) + a + b + c) + 3)) : ℚ) = 0 := hb_zero _ (by omega)
  have hacd : (b3 (2 * (A : ℤ) + D - (((A : ℤ) - a) + (2 * (A : ℤ) + D - c) + ((D : ℤ) + a + b + c) + 3)) : ℚ) = 0 := hb_zero _ (by omega)
  have hbcd : (b3 (2 * (A : ℤ) + D - (((A : ℤ) - b) + (2 * (A : ℤ) + D - c) + ((D : ℤ) + a + b + c) + 3)) : ℚ) = 0 := hb_zero _ (by omega)
  have hquad : (b3 (2 * (A : ℤ) + D - (((A : ℤ) - a) + ((A : ℤ) - b) + (2 * (A : ℤ) + D - c) + ((D : ℤ) + a + b + c) + 4)) : ℚ) = 0 :=
    hb_zero _ (by omega)
  rw [h0, ha, hb, hc, hd, hab, hac, had, hbc, hbd, hcd, habc, habd, hacd, hbcd, hquad]
  simp only [Int.cast_ite, Int.cast_zero]
  ring

private lemma f2Bot_linear (A D a b c : ℕ) (hp : (a, b, c) ∈ f2Dom A) :
    (f2Bot A D a b c : ℚ) = (f2Bot A 0 a b c : ℚ) + (D : ℚ) * (((A : ℚ) - a + 1) * ((A : ℚ) - b + 1)) := by
  rw [f2Bot_eq_exp A D a b c hp, f2Bot_eq_exp A 0 a b c hp]
  simp only [Nat.cast_zero, add_zero, zero_add]
  have hlin : ((p3 (2 * (A : ℤ) + D) : ℚ) - (p3 ((A : ℤ) + D + a - 1) : ℚ) -
      (p3 ((A : ℤ) + D + b - 1) : ℚ) + (p3 ((D : ℤ) + a + b - 2) : ℚ)) -
      ((p3 (2 * (A : ℤ)) : ℚ) - (p3 ((A : ℤ) + a - 1) : ℚ) -
      (p3 ((A : ℤ) + b - 1) : ℚ) + (p3 ((a : ℤ) + b - 2) : ℚ)) =
      (D : ℚ) * (((A : ℚ) - a + 1) * ((A : ℚ) - b + 1)) := by
    simp only [p3_eq_rat]; push_cast; ring
  linarith

private lemma matCount_f2_eq_linear (A D : ℕ) :
    (matCount ![A, A, 2 * A + D, 2 * A + D] ![A, A, 2 * A + D, 2 * A + D] : ℚ) =
      (f2BaseFast A : ℚ) + (D : ℚ) * (f2SlopeFast A : ℚ) := by
  have hraw : (matCount ![A, A, 2 * A + D, 2 * A + D] ![A, A, 2 * A + D, 2 * A + D] : ℤ) =
      ∑ p ∈ f2Dom A, f2Top A p.1 p.2.1 p.2.2 * f2Bot A D p.1 p.2.1 p.2.2 := by
    rw [matCount_eq_sum_N24 _ _ rfl]
    refine Finset.sum_bij (fun d _ => (d 0, d 1, d 2)) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Fin.sum_univ_four,
        Matrix.cons_val_zero, Matrix.cons_val_one] at hd
      have h0 := hd.1 0; have h1 := hd.1 1
      have hc0 : (![A, A, 2 * A + D, 2 * A + D] : Fin 4 → ℕ) 0 = A := rfl
      have hc1 : (![A, A, 2 * A + D, 2 * A + D] : Fin 4 → ℕ) 1 = A := rfl
      rw [hc0] at h0; rw [hc1] at h1
      rw [mem_f2Dom]; omega
    · intro d1 hd1 d2 hd2 hEq
      simp only [Finset.mem_filter, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one] at hd1 hd2
      have h0 : d1 0 = d2 0 := congrArg Prod.fst hEq
      have h1 : d1 1 = d2 1 := congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) hEq
      have h2 : d1 2 = d2 2 := congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) hEq
      funext i; fin_cases i
      · exact h0
      · exact h1
      · exact h2
      · change d1 3 = d2 3; omega
    · rintro ⟨a, b, c⟩ hp
      rw [mem_f2Dom] at hp
      refine ⟨![a, b, c, 2 * A - a - b - c], ?_, rfl⟩
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Fin.sum_univ_four,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      refine ⟨fun j => ?_, by change a + b + c + (2 * A - a - b - c) = A + A; omega⟩
      fin_cases j
      · change a < A + 1; omega
      · change b < A + 1; omega
      · change c < 2 * A + D + 1; omega
      · change 2 * A - a - b - c < 2 * A + D + 1; omega
    · intro d hd
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Fin.sum_univ_four,
        Matrix.cons_val_zero, Matrix.cons_val_one] at hd
      have h0 := hd.1 0; have h1 := hd.1 1; have h2 := hd.1 2; have h3 := hd.1 3
      have hc0 : (![A, A, 2 * A + D, 2 * A + D] : Fin 4 → ℕ) 0 = A := rfl
      have hc1 : (![A, A, 2 * A + D, 2 * A + D] : Fin 4 → ℕ) 1 = A := rfl
      have hc2 : (![A, A, 2 * A + D, 2 * A + D] : Fin 4 → ℕ) 2 = 2 * A + D := rfl
      have hc3 : (![A, A, 2 * A + D, 2 * A + D] : Fin 4 → ℕ) 3 = 2 * A + D := rfl
      rw [hc0] at h0; rw [hc1] at h1; rw [hc2] at h2; rw [hc3] at h3
      rw [N24_eq_N24Fast, N24_eq_N24Fast]
      dsimp only [f2Top, f2Bot]
      have hd3 : (d 3 : ℤ) = 2 * (A : ℤ) - d 0 - d 1 - d 2 := by omega
      have hs0 : ((A - d 0 : ℕ) : ℤ) = (A : ℤ) - d 0 := by omega
      have hs1 : ((A - d 1 : ℕ) : ℤ) = (A : ℤ) - d 1 := by omega
      have hs2 : ((2 * A + D - d 2 : ℕ) : ℤ) = 2 * (A : ℤ) + D - d 2 := by omega
      have hs3 : ((2 * A + D - d 3 : ℕ) : ℤ) = (D : ℤ) + d 0 + d 1 + d 2 := by omega
      have hBcast : ((2 * A + D : ℕ) : ℤ) = 2 * (A : ℤ) + D := by omega
      rw [hc0, hc1, hc2, hc3, hBcast, hd3, hs0, hs1, hs2, hs3]
  have hq : (matCount ![A, A, 2 * A + D, 2 * A + D] ![A, A, 2 * A + D, 2 * A + D] : ℚ) =
      ∑ p ∈ f2Dom A, (f2Top A p.1 p.2.1 p.2.2 : ℚ) * (f2Bot A D p.1 p.2.1 p.2.2 : ℚ) := by
    have h := congrArg (Int.cast (R := ℚ)) hraw
    simpa [Int.cast_sum, Int.cast_mul] using h
  rw [hq, f2BaseFast_eq_sum, f2SlopeFast_eq_sum]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro p hp
  rw [f2Bot_linear A D p.1 p.2.1 p.2.2 hp]; ring

-- S2 x S2 symmetries on f2Dom A
private lemma f2_swap_ab (A : ℕ) (g : ℕ → ℕ → ℕ → ℚ) :
    (∑ p ∈ f2Dom A, g p.1 p.2.1 p.2.2) = ∑ p ∈ f2Dom A, g p.2.1 p.1 p.2.2 := by
  refine Finset.sum_bij (fun p _ => (p.2.1, p.1, p.2.2)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b, c⟩ hp; rw [mem_f2Dom] at hp ⊢; dsimp only; omega
  · rintro ⟨a1, b1, c1⟩ _ ⟨a2, b2, c2⟩ _ h; rcases Prod.mk.inj h with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; rfl
  · rintro ⟨a, b, c⟩ hq; rw [mem_f2Dom] at hq; exact ⟨(b, a, c), mem_f2Dom.mpr (by omega), rfl⟩
  · intro _ _; rfl

private lemma f2_swap_cd (A : ℕ) (g : ℕ → ℕ → ℕ → ℚ) :
    (∑ p ∈ f2Dom A, g p.1 p.2.1 p.2.2) = ∑ p ∈ f2Dom A, g p.1 p.2.1 (2 * A - p.1 - p.2.1 - p.2.2) := by
  refine Finset.sum_bij (fun p _ => (p.1, p.2.1, 2 * A - p.1 - p.2.1 - p.2.2)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b, c⟩ hp; rw [mem_f2Dom] at hp ⊢; dsimp only; omega
  · rintro ⟨a1, b1, c1⟩ h1 ⟨a2, b2, c2⟩ h2 h
    rw [mem_f2Dom] at h1 h2
    dsimp only at h
    rcases Prod.mk.inj h with ⟨rfl, h'⟩; rcases Prod.mk.inj h' with ⟨rfl, hc⟩
    exact Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))
  · rintro ⟨a, b, c⟩ hq
    rw [mem_f2Dom] at hq
    refine ⟨(a, b, 2 * A - a - b - c), mem_f2Dom.mpr (by omega), ?_⟩
    exact Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))
  · rintro ⟨a, b, c⟩ hp
    rw [mem_f2Dom] at hp
    dsimp only; congr 1; omega

-- Helper: exact f2Top expansion
private lemma f2Top_eq_exp (A a b c : ℕ) (hp : (a, b, c) ∈ f2Dom A) :
    (f2Top A a b c : ℚ) =
      ((p3 A : ℚ) - (p3 ((A : ℤ) - 1 - a) : ℚ) - (p3 ((A : ℤ) - 1 - b) : ℚ)) -
      (if c ≤ A then (p3 ((A : ℤ) - 1 - c) : ℚ) else 0) -
      (if A ≤ a + b + c then (p3 ((a : ℤ) + b + c - A - 1) : ℚ) else 0) +
      (if a + b ≤ A then (p3 ((A : ℤ) - 2 - a - b) : ℚ) else 0) +
      (if A ≤ a + b then (p3 ((a : ℤ) + b - A - 2) : ℚ) else 0) +
      (if a + c ≤ A then (p3 ((A : ℤ) - 2 - a - c) : ℚ) else 0) +
      (if A ≤ b + c then (p3 ((b : ℤ) + c - A - 2) : ℚ) else 0) +
      (if b + c ≤ A then (p3 ((A : ℤ) - 2 - b - c) : ℚ) else 0) +
      (if A ≤ a + c then (p3 ((a : ℤ) + c - A - 2) : ℚ) else 0) -
      (if a + b + c ≤ A then (p3 ((A : ℤ) - 3 - a - b - c) : ℚ) else 0) -
      (if A ≤ c then (p3 ((c : ℤ) - A - 3) : ℚ) else 0) := by
  rw [mem_f2Dom] at hp
  have hb_if_ge : ∀ x : ℤ, (-3 : ℤ) ≤ x → (b3 x : ℚ) = (p3 x : ℚ) := fun x hx => by
    exact_mod_cast b3_eq_p3_of_ge_neg3 hx
  have hb_zero : ∀ x : ℤ, x ≤ -1 → (b3 x : ℚ) = 0 := fun x hx => by
    unfold b3; rw [if_neg (by omega)]; simp
  have hb_cond : ∀ (P : Prop) [Decidable P] (x : ℤ), (P → (-3 : ℤ) ≤ x) → (¬ P → x ≤ -1) →
      (b3 x : ℚ) = if P then (p3 x : ℚ) else 0 := by
    intro P _ x h1 h2
    by_cases hP : P
    · rw [if_pos hP, hb_if_ge x (h1 hP)]
    · rw [if_neg hP, hb_zero x (h2 hP)]
  unfold f2Top N24Fast; push_cast
  have h0 : (b3 A : ℚ) = p3 A := hb_if_ge _ (by omega)
  have ha : (b3 ((A : ℤ) - (a + 1)) : ℚ) = p3 ((A : ℤ) - 1 - a) := by
    rw [hb_if_ge _ (by omega)]; exact congrArg (fun z => (p3 z : ℚ)) (by ring)
  have hb : (b3 ((A : ℤ) - (b + 1)) : ℚ) = p3 ((A : ℤ) - 1 - b) := by
    rw [hb_if_ge _ (by omega)]; exact congrArg (fun z => (p3 z : ℚ)) (by ring)
  have hc : (b3 ((A : ℤ) - (c + 1)) : ℚ) = if c ≤ A then p3 ((A : ℤ) - 1 - c) else 0 := by
    rw [hb_cond (c ≤ A) _ (by omega) (by omega)]
    by_cases h : c ≤ A
    · rw [if_pos h, if_pos h]; exact congrArg (fun z => (p3 z : ℚ)) (by ring)
    · rw [if_neg h, if_neg h]; simp
  have hd : (b3 ((A : ℤ) - (2 * (A : ℤ) - a - b - c + 1)) : ℚ) =
      if A ≤ a + b + c then p3 ((a : ℤ) + b + c - A - 1) else 0 := by
    rw [hb_cond (A ≤ a + b + c) _ (by omega) (by omega)]
    by_cases h : A ≤ a + b + c
    · rw [if_pos h, if_pos h]; exact congrArg (fun z => (p3 z : ℚ)) (by ring)
    · rw [if_neg h, if_neg h]; simp
  have hab : (b3 ((A : ℤ) - (a + b + 2)) : ℚ) = if a + b ≤ A then p3 ((A : ℤ) - 2 - a - b) else 0 := by
    rw [hb_cond (a + b ≤ A) _ (by omega) (by omega)]
    by_cases h : a + b ≤ A
    · rw [if_pos h, if_pos h]; exact congrArg (fun z => (p3 z : ℚ)) (by ring)
    · rw [if_neg h, if_neg h]; simp
  have hac : (b3 ((A : ℤ) - (a + c + 2)) : ℚ) = if a + c ≤ A then p3 ((A : ℤ) - 2 - a - c) else 0 := by
    rw [hb_cond (a + c ≤ A) _ (by omega) (by omega)]
    by_cases h : a + c ≤ A
    · rw [if_pos h, if_pos h]; exact congrArg (fun z => (p3 z : ℚ)) (by ring)
    · rw [if_neg h, if_neg h]; simp
  have had : (b3 ((A : ℤ) - (a + (2 * (A : ℤ) - a - b - c) + 2)) : ℚ) =
      if A ≤ b + c then p3 ((b : ℤ) + c - A - 2) else 0 := by
    rw [hb_cond (A ≤ b + c) _ (by omega) (by omega)]
    by_cases h : A ≤ b + c
    · rw [if_pos h, if_pos h]; exact congrArg (fun z => (p3 z : ℚ)) (by ring)
    · rw [if_neg h, if_neg h]; simp
  have hbc : (b3 ((A : ℤ) - (b + c + 2)) : ℚ) = if b + c ≤ A then p3 ((A : ℤ) - 2 - b - c) else 0 := by
    rw [hb_cond (b + c ≤ A) _ (by omega) (by omega)]
    by_cases h : b + c ≤ A
    · rw [if_pos h, if_pos h]; exact congrArg (fun z => (p3 z : ℚ)) (by ring)
    · rw [if_neg h, if_neg h]; simp
  have hbd : (b3 ((A : ℤ) - (b + (2 * (A : ℤ) - a - b - c) + 2)) : ℚ) =
      if A ≤ a + c then p3 ((a : ℤ) + c - A - 2) else 0 := by
    rw [hb_cond (A ≤ a + c) _ (by omega) (by omega)]
    by_cases h : A ≤ a + c
    · rw [if_pos h, if_pos h]; exact congrArg (fun z => (p3 z : ℚ)) (by ring)
    · rw [if_neg h, if_neg h]; simp
  have hcd : (b3 ((A : ℤ) - (c + (2 * (A : ℤ) - a - b - c) + 2)) : ℚ) =
      if A ≤ a + b then p3 ((a : ℤ) + b - A - 2) else 0 := by
    rw [hb_cond (A ≤ a + b) _ (by omega) (by omega)]
    by_cases h : A ≤ a + b
    · rw [if_pos h, if_pos h]; exact congrArg (fun z => (p3 z : ℚ)) (by ring)
    · rw [if_neg h, if_neg h]; simp
  have habc : (b3 ((A : ℤ) - (a + b + c + 3)) : ℚ) =
      if a + b + c ≤ A then p3 ((A : ℤ) - 3 - a - b - c) else 0 := by
    rw [hb_cond (a + b + c ≤ A) _ (by omega) (by omega)]
    by_cases h : a + b + c ≤ A
    · rw [if_pos h, if_pos h]; exact congrArg (fun z => (p3 z : ℚ)) (by ring)
    · rw [if_neg h, if_neg h]; simp
  have habd : (b3 ((A : ℤ) - (a + b + (2 * (A : ℤ) - a - b - c) + 3)) : ℚ) =
      if A ≤ c then p3 ((c : ℤ) - A - 3) else 0 := by
    rw [hb_cond (A ≤ c) _ (by omega) (by omega)]
    by_cases h : A ≤ c
    · rw [if_pos h, if_pos h]; exact congrArg (fun z => (p3 z : ℚ)) (by ring)
    · rw [if_neg h, if_neg h]; simp
  have hacd : (b3 ((A : ℤ) - (a + c + (2 * (A : ℤ) - a - b - c) + 3)) : ℚ) = 0 := hb_zero _ (by omega)
  have hbcd : (b3 ((A : ℤ) - (b + c + (2 * (A : ℤ) - a - b - c) + 3)) : ℚ) = 0 := hb_zero _ (by omega)
  have hquad : (b3 ((A : ℤ) - (a + b + c + (2 * (A : ℤ) - a - b - c) + 4)) : ℚ) = 0 := hb_zero _ (by omega)
  rw [h0, ha, hb, hc, hd, hab, hac, had, hbc, hbd, hcd, habc, habd, hacd, hbcd, hquad]
  simp only [Int.cast_ite, Int.cast_zero]
  ring

-- Polymorphic domain polynomiality lemmas for f2 (13 domains, all 1-param box3Set!)
private lemma isPoly_f2_base {g : ℕ → ℕ → ℕ → ℕ → ℚ}
    (hg : IsPoly 4 6 (fun x => g (x 0) (x 1) (x 2) (x 3))) :
    IsPoly 1 9 (fun x => ∑ p ∈ f2Dom (x 0), g (x 0) p.1 p.2.1 p.2.2) :=
  isPoly_box3_1 (fun _ => 0) (fun A => A) (fun _ _ => 0) (fun A _ => A)
    (fun _ _ _ => 0) (fun A a b => 2 * A - a - b)
    (isPolyOn_lin _ _ (isPoly_lin1 0 0) (fun _ _ => by simp))
    (isPolyOn_lin _ _ (isPoly_lin1 0 1) (fun _ _ => by simp)) (fun _ => by omega)
    (isPolyOn_lin _ _ (isPoly_lin2 0 0 0) (fun _ _ => by simp))
    (isPolyOn_lin _ _ (isPoly_lin2 0 0 1) (fun _ _ => by simp)) (fun _ _ _ _ => by omega)
    (isPolyOn_lin _ _ (isPoly_lin3 0 0 0 0) (fun _ _ => by simp))
    (isPolyOn_lin _ _ (isPoly_lin3 0 (-1) (-1) 2) (fun y hy => by
      have h1 : y 1 ≤ 2 * y 2 := by omega
      have h2 : y 0 ≤ 2 * y 2 - y 1 := by omega
      rw [Nat.cast_sub h2, Nat.cast_sub h1]; push_cast; ring))
    (fun _ _ _ _ _ _ _ => by omega) hg

private lemma isPoly_f2_c_le {g : ℕ → ℕ → ℕ → ℕ → ℚ}
    (hg : IsPoly 4 6 (fun x => g (x 0) (x 1) (x 2) (x 3))) :
    IsPoly 1 9 (fun x => ∑ p ∈ (f2Dom (x 0)).filter (fun p => p.2.2 ≤ x 0), g (x 0) p.1 p.2.1 p.2.2) := by
  have hdom : ∀ A, (f2Dom A).filter (fun p => p.2.2 ≤ A) = f3Dom A := by
    intro A; ext ⟨a, b, c⟩; simp only [Finset.mem_filter, mem_f2Dom, mem_f3Dom]; omega
  simp_rw [hdom]
  exact isPoly_f3_base hg

private lemma isPoly_f2_ab_le {g : ℕ → ℕ → ℕ → ℕ → ℚ}
    (hg : IsPoly 4 6 (fun x => g (x 0) (x 1) (x 2) (x 3))) :
    IsPoly 1 9 (fun x => ∑ p ∈ (f2Dom (x 0)).filter (fun p => p.1 + p.2.1 ≤ x 0), g (x 0) p.1 p.2.1 p.2.2) := by
  have hdom : ∀ A, (f2Dom A).filter (fun p => p.1 + p.2.1 ≤ A) =
      box3Set 0 A (fun _ => 0) (fun a => A - a) (fun _ _ => 0) (fun a b => 2 * A - a - b) := by
    intro A; ext ⟨a, b, c⟩; simp only [Finset.mem_filter, mem_f2Dom, mem_box3Set]; omega
  simp_rw [hdom]
  exact isPoly_box3_1 (fun _ => 0) (fun A => A) (fun _ _ => 0) (fun A a => A - a)
    (fun _ _ _ => 0) (fun A a b => 2 * A - a - b)
    (isPolyOn_lin _ _ (isPoly_lin1 0 0) (fun _ _ => by simp))
    (isPolyOn_lin _ _ (isPoly_lin1 0 1) (fun _ _ => by simp)) (fun _ => by omega)
    (isPolyOn_lin _ _ (isPoly_lin2 0 0 0) (fun _ _ => by simp))
    (isPolyOn_lin _ _ (isPoly_lin2 0 (-1) 1) (fun y hy => by rw [Nat.cast_sub hy.2]; ring)) (fun _ _ _ _ => by omega)
    (isPolyOn_lin _ _ (isPoly_lin3 0 0 0 0) (fun _ _ => by simp))
    (isPolyOn_lin _ _ (isPoly_lin3 0 (-1) (-1) 2) (fun y hy => by
      have h1 : y 1 ≤ 2 * y 2 := by omega
      have h2 : y 0 ≤ 2 * y 2 - y 1 := by omega
      rw [Nat.cast_sub h2, Nat.cast_sub h1]; push_cast; ring))
    (fun _ _ _ _ _ _ _ => by omega) hg

private lemma isPoly_f2_ab_ge {g : ℕ → ℕ → ℕ → ℕ → ℚ}
    (hg : IsPoly 4 6 (fun x => g (x 0) (x 1) (x 2) (x 3))) :
    IsPoly 1 9 (fun x => ∑ p ∈ (f2Dom (x 0)).filter (fun p => x 0 ≤ p.1 + p.2.1), g (x 0) p.1 p.2.1 p.2.2) := by
  have hdom : ∀ A, (f2Dom A).filter (fun p => A ≤ p.1 + p.2.1) = (f3Dom A).filter (fun p => A ≤ p.1 + p.2.1) := by
    intro A; ext ⟨a, b, c⟩; simp only [Finset.mem_filter, mem_f2Dom, mem_f3Dom]; omega
  simp_rw [hdom]
  exact isPoly_f3_ab_ge hg

private lemma isPoly_f2_ac_le {g : ℕ → ℕ → ℕ → ℕ → ℚ}
    (hg : IsPoly 4 6 (fun x => g (x 0) (x 1) (x 2) (x 3))) :
    IsPoly 1 9 (fun x => ∑ p ∈ (f2Dom (x 0)).filter (fun p => p.1 + p.2.2 ≤ x 0), g (x 0) p.1 p.2.1 p.2.2) := by
  have hdom : ∀ A, (f2Dom A).filter (fun p => p.1 + p.2.2 ≤ A) =
      box3Set 0 A (fun _ => 0) (fun _ => A) (fun _ _ => 0) (fun a _ => A - a) := by
    intro A; ext ⟨a, b, c⟩; simp only [Finset.mem_filter, mem_f2Dom, mem_box3Set]; omega
  simp_rw [hdom]
  exact isPoly_box3_1 (fun _ => 0) (fun A => A) (fun _ _ => 0) (fun A _ => A)
    (fun _ _ _ => 0) (fun A a _ => A - a)
    (isPolyOn_lin _ _ (isPoly_lin1 0 0) (fun _ _ => by simp))
    (isPolyOn_lin _ _ (isPoly_lin1 0 1) (fun _ _ => by simp)) (fun _ => by omega)
    (isPolyOn_lin _ _ (isPoly_lin2 0 0 0) (fun _ _ => by simp))
    (isPolyOn_lin _ _ (isPoly_lin2 0 0 1) (fun _ _ => by simp)) (fun _ _ _ _ => by omega)
    (isPolyOn_lin _ _ (isPoly_lin3 0 0 0 0) (fun _ _ => by simp))
    (isPolyOn_lin _ _ (isPoly_lin3 0 0 (-1) 1) (fun y hy => by rw [Nat.cast_sub hy.2.1]; ring))
    (fun _ _ _ _ _ _ _ => by omega) hg

private lemma isPoly_f2_abc_le {g : ℕ → ℕ → ℕ → ℕ → ℚ}
    (hg : IsPoly 4 6 (fun x => g (x 0) (x 1) (x 2) (x 3))) :
    IsPoly 1 9 (fun x => ∑ p ∈ (f2Dom (x 0)).filter (fun p => p.1 + p.2.1 + p.2.2 ≤ x 0), g (x 0) p.1 p.2.1 p.2.2) := by
  have hdom : ∀ A, (f2Dom A).filter (fun p => p.1 + p.2.1 + p.2.2 ≤ A) =
      (f3Dom A).filter (fun p => p.1 + p.2.1 + p.2.2 ≤ A) := by
    intro A; ext ⟨a, b, c⟩; simp only [Finset.mem_filter, mem_f2Dom, mem_f3Dom]; omega
  simp_rw [hdom]
  exact isPoly_f3_abc_le hg

private lemma isPoly_f2_ac_ge {g : ℕ → ℕ → ℕ → ℕ → ℚ}
    (hg : IsPoly 4 6 (fun x => g (x 0) (x 1) (x 2) (x 3))) :
    IsPoly 1 9 (fun x => ∑ p ∈ (f2Dom (x 0)).filter (fun p => x 0 ≤ p.1 + p.2.2), g (x 0) p.1 p.2.1 p.2.2) := by
  have hdom : ∀ A, (f2Dom A).filter (fun p => A ≤ p.1 + p.2.2) =
      box3Set 0 A (fun _ => 0) (fun _ => A) (fun a _ => A - a) (fun a b => 2 * A - a - b) := by
    intro A; ext ⟨a, b, c⟩; simp only [Finset.mem_filter, mem_f2Dom, mem_box3Set]; omega
  simp_rw [hdom]
  exact isPoly_box3_1 (fun _ => 0) (fun A => A) (fun _ _ => 0) (fun A _ => A)
    (fun A a _ => A - a) (fun A a b => 2 * A - a - b)
    (isPolyOn_lin _ _ (isPoly_lin1 0 0) (fun _ _ => by simp))
    (isPolyOn_lin _ _ (isPoly_lin1 0 1) (fun _ _ => by simp)) (fun _ => by omega)
    (isPolyOn_lin _ _ (isPoly_lin2 0 0 0) (fun _ _ => by simp))
    (isPolyOn_lin _ _ (isPoly_lin2 0 0 1) (fun _ _ => by simp)) (fun _ _ _ _ => by omega)
    (isPolyOn_lin _ _ (isPoly_lin3 0 0 (-1) 1) (fun y hy => by rw [Nat.cast_sub hy.2.1]; ring))
    (isPolyOn_lin _ _ (isPoly_lin3 0 (-1) (-1) 2) (fun y hy => by
      have h1 : y 1 ≤ 2 * y 2 := by omega
      have h2 : y 0 ≤ 2 * y 2 - y 1 := by omega
      rw [Nat.cast_sub h2, Nat.cast_sub h1]; push_cast; ring))
    (fun _ _ _ _ _ _ _ => by omega) hg

private lemma isPoly_f2_c_le_ac_ge {g : ℕ → ℕ → ℕ → ℕ → ℚ}
    (hg : IsPoly 4 6 (fun x => g (x 0) (x 1) (x 2) (x 3))) :
    IsPoly 1 9 (fun x => ∑ p ∈ (f2Dom (x 0)).filter (fun p => p.2.2 ≤ x 0 ∧ x 0 ≤ p.1 + p.2.2),
      g (x 0) p.1 p.2.1 p.2.2) := by
  let B1 (A : ℕ) := box3Set 0 A (fun _ => 0) (fun a => A - a) (fun a _ => A - a) (fun _ _ => A)
  let B2 (A : ℕ) := box3Set 0 A (fun a => A - a + 1) (fun _ => A) (fun a _ => A - a) (fun a b => 2 * A - a - b)
  have hdisj : ∀ A, Disjoint (B1 A) (B2 A) := fun A => by
    rw [Finset.disjoint_left]; rintro ⟨a, b, c⟩ h1 h2; simp only [B1, B2, mem_box3Set] at h1 h2; omega
  have hdom : ∀ A, (f2Dom A).filter (fun p => p.2.2 ≤ A ∧ A ≤ p.1 + p.2.2) = B1 A ∪ B2 A := by
    intro A; ext ⟨a, b, c⟩; simp only [Finset.mem_filter, Finset.mem_union, mem_f2Dom, B1, B2, mem_box3Set]; omega
  have h1 : IsPoly 1 9 (fun x => ∑ p ∈ B1 (x 0), g (x 0) p.1 p.2.1 p.2.2) :=
    isPoly_box3_1 (fun _ => 0) (fun A => A) (fun _ _ => 0) (fun A a => A - a)
      (fun A a _ => A - a) (fun A _ _ => A)
      (isPolyOn_lin _ _ (isPoly_lin1 0 0) (fun _ _ => by simp))
      (isPolyOn_lin _ _ (isPoly_lin1 0 1) (fun _ _ => by simp)) (fun _ => by omega)
      (isPolyOn_lin _ _ (isPoly_lin2 0 0 0) (fun _ _ => by simp))
      (isPolyOn_lin _ _ (isPoly_lin2 0 (-1) 1) (fun y hy => by rw [Nat.cast_sub hy.2]; ring)) (fun _ _ _ _ => by omega)
      (isPolyOn_lin _ _ (isPoly_lin3 0 0 (-1) 1) (fun y hy => by rw [Nat.cast_sub hy.2.1]; ring))
      (isPolyOn_lin _ _ (isPoly_lin3 0 0 0 1) (fun _ _ => by simp)) (fun _ _ _ _ _ _ _ => by omega) hg
  have h2 : IsPoly 1 9 (fun x => ∑ p ∈ B2 (x 0), g (x 0) p.1 p.2.1 p.2.2) :=
    isPoly_box3_1 (fun _ => 0) (fun A => A) (fun A a => A - a + 1) (fun A _ => A)
      (fun A a _ => A - a) (fun A a b => 2 * A - a - b)
      (isPolyOn_lin _ _ (isPoly_lin1 0 0) (fun _ _ => by simp))
      (isPolyOn_lin _ _ (isPoly_lin1 0 1) (fun _ _ => by simp)) (fun _ => by omega)
      (isPolyOn_lin _ _ (isPoly_lin2 1 (-1) 1) (fun y hy => by rw [Nat.cast_add, Nat.cast_sub hy.2]; push_cast; ring))
      (isPolyOn_lin _ _ (isPoly_lin2 0 0 1) (fun _ _ => by simp)) (fun _ _ _ _ => by omega)
      (isPolyOn_lin _ _ (isPoly_lin3 0 0 (-1) 1) (fun y hy => by rw [Nat.cast_sub hy.2.1]; ring))
      (isPolyOn_lin _ _ (isPoly_lin3 0 (-1) (-1) 2) (fun y hy => by
        have h1 : y 1 ≤ 2 * y 2 := by omega
        have h2 : y 0 ≤ 2 * y 2 - y 1 := by omega
        rw [Nat.cast_sub h2, Nat.cast_sub h1]; push_cast; ring))
      (fun _ _ _ _ _ _ _ => by omega) hg
  exact (h1.add h2).congr (fun x => by rw [hdom, Finset.sum_union (hdisj _)])

private lemma isPoly_f2_ab_le_ac_ge {g : ℕ → ℕ → ℕ → ℕ → ℚ}
    (hg : IsPoly 4 6 (fun x => g (x 0) (x 1) (x 2) (x 3))) :
    IsPoly 1 9 (fun x => ∑ p ∈ (f2Dom (x 0)).filter (fun p => p.1 + p.2.1 ≤ x 0 ∧ x 0 ≤ p.1 + p.2.2),
      g (x 0) p.1 p.2.1 p.2.2) := by
  have hdom : ∀ A, (f2Dom A).filter (fun p => p.1 + p.2.1 ≤ A ∧ A ≤ p.1 + p.2.2) =
      box3Set 0 A (fun _ => 0) (fun a => A - a) (fun a _ => A - a) (fun a b => 2 * A - a - b) := by
    intro A; ext ⟨a, b, c⟩; simp only [Finset.mem_filter, mem_f2Dom, mem_box3Set]; omega
  simp_rw [hdom]
  exact isPoly_box3_1 (fun _ => 0) (fun A => A) (fun _ _ => 0) (fun A a => A - a)
    (fun A a _ => A - a) (fun A a b => 2 * A - a - b)
    (isPolyOn_lin _ _ (isPoly_lin1 0 0) (fun _ _ => by simp))
    (isPolyOn_lin _ _ (isPoly_lin1 0 1) (fun _ _ => by simp)) (fun _ => by omega)
    (isPolyOn_lin _ _ (isPoly_lin2 0 0 0) (fun _ _ => by simp))
    (isPolyOn_lin _ _ (isPoly_lin2 0 (-1) 1) (fun y hy => by rw [Nat.cast_sub hy.2]; ring)) (fun _ _ _ _ => by omega)
    (isPolyOn_lin _ _ (isPoly_lin3 0 0 (-1) 1) (fun y hy => by rw [Nat.cast_sub hy.2.1]; ring))
    (isPolyOn_lin _ _ (isPoly_lin3 0 (-1) (-1) 2) (fun y hy => by
      have h1 : y 1 ≤ 2 * y 2 := by omega
      have h2 : y 0 ≤ 2 * y 2 - y 1 := by omega
      rw [Nat.cast_sub h2, Nat.cast_sub h1]; push_cast; ring))
    (fun _ _ _ _ _ _ _ => by omega) hg

private lemma isPoly_f2_ab_ge_ac_ge {g : ℕ → ℕ → ℕ → ℕ → ℚ}
    (hg : IsPoly 4 6 (fun x => g (x 0) (x 1) (x 2) (x 3))) :
    IsPoly 1 9 (fun x => ∑ p ∈ (f2Dom (x 0)).filter (fun p => x 0 ≤ p.1 + p.2.1 ∧ x 0 ≤ p.1 + p.2.2),
      g (x 0) p.1 p.2.1 p.2.2) := by
  have hdom : ∀ A, (f2Dom A).filter (fun p => A ≤ p.1 + p.2.1 ∧ A ≤ p.1 + p.2.2) =
      (f3Dom A).filter (fun p => A ≤ p.1 + p.2.1 ∧ A ≤ p.1 + p.2.2) := by
    intro A; ext ⟨a, b, c⟩; simp only [Finset.mem_filter, mem_f2Dom, mem_f3Dom]; omega
  simp_rw [hdom]
  exact isPoly_f3_ab_ge_ac_ge hg

private lemma isPoly_f2_ac_ge_bc_le {g : ℕ → ℕ → ℕ → ℕ → ℚ}
    (hg : IsPoly 4 6 (fun x => g (x 0) (x 1) (x 2) (x 3))) :
    IsPoly 1 9 (fun x => ∑ p ∈ (f2Dom (x 0)).filter (fun p => x 0 ≤ p.1 + p.2.2 ∧ p.2.1 + p.2.2 ≤ x 0),
      g (x 0) p.1 p.2.1 p.2.2) := by
  have hdom : ∀ A, (f2Dom A).filter (fun p => A ≤ p.1 + p.2.2 ∧ p.2.1 + p.2.2 ≤ A) =
      box3Set 0 A (fun _ => 0) (fun a => a) (fun a _ => A - a) (fun _ b => A - b) := by
    intro A; ext ⟨a, b, c⟩; simp only [Finset.mem_filter, mem_f2Dom, mem_box3Set]; omega
  simp_rw [hdom]
  exact isPoly_box3_1 (fun _ => 0) (fun A => A) (fun _ _ => 0) (fun _ a => a)
    (fun A a _ => A - a) (fun A _ b => A - b)
    (isPolyOn_lin _ _ (isPoly_lin1 0 0) (fun _ _ => by simp))
    (isPolyOn_lin _ _ (isPoly_lin1 0 1) (fun _ _ => by simp)) (fun _ => by omega)
    (isPolyOn_lin _ _ (isPoly_lin2 0 0 0) (fun _ _ => by simp))
    (isPolyOn_lin _ _ (isPoly_lin2 0 1 0) (fun _ _ => by simp)) (fun _ _ _ _ => by omega)
    (isPolyOn_lin _ _ (isPoly_lin3 0 0 (-1) 1) (fun y hy => by rw [Nat.cast_sub hy.2.1]; ring))
    (isPolyOn_lin _ _ (isPoly_lin3 0 (-1) 0 1) (fun y hy => by
      have h : y 0 ≤ y 2 := by omega
      rw [Nat.cast_sub h]; ring))
    (fun _ _ _ _ _ _ _ => by omega) hg

private lemma isPoly_f2_ac_ge_bc_ge {g : ℕ → ℕ → ℕ → ℕ → ℚ}
    (hg : IsPoly 4 6 (fun x => g (x 0) (x 1) (x 2) (x 3))) :
    IsPoly 1 9 (fun x => ∑ p ∈ (f2Dom (x 0)).filter (fun p => x 0 ≤ p.1 + p.2.2 ∧ x 0 ≤ p.2.1 + p.2.2),
      g (x 0) p.1 p.2.1 p.2.2) := by
  let B1 (A : ℕ) := box3Set 0 A (fun _ => 0) (fun a => a) (fun _ b => A - b) (fun a b => 2 * A - a - b)
  let B2 (A : ℕ) := box3Set 0 A (fun a => a + 1) (fun _ => A) (fun a _ => A - a) (fun a b => 2 * A - a - b)
  have hdisj : ∀ A, Disjoint (B1 A) (B2 A) := fun A => by
    rw [Finset.disjoint_left]; rintro ⟨a, b, c⟩ h1 h2; simp only [B1, B2, mem_box3Set] at h1 h2; omega
  have hdom : ∀ A, (f2Dom A).filter (fun p => A ≤ p.1 + p.2.2 ∧ A ≤ p.2.1 + p.2.2) = B1 A ∪ B2 A := by
    intro A; ext ⟨a, b, c⟩; simp only [Finset.mem_filter, Finset.mem_union, mem_f2Dom, B1, B2, mem_box3Set]; omega
  have h1 : IsPoly 1 9 (fun x => ∑ p ∈ B1 (x 0), g (x 0) p.1 p.2.1 p.2.2) :=
    isPoly_box3_1 (fun _ => 0) (fun A => A) (fun _ _ => 0) (fun _ a => a)
      (fun A _ b => A - b) (fun A a b => 2 * A - a - b)
      (isPolyOn_lin _ _ (isPoly_lin1 0 0) (fun _ _ => by simp))
      (isPolyOn_lin _ _ (isPoly_lin1 0 1) (fun _ _ => by simp)) (fun _ => by omega)
      (isPolyOn_lin _ _ (isPoly_lin2 0 0 0) (fun _ _ => by simp))
      (isPolyOn_lin _ _ (isPoly_lin2 0 1 0) (fun _ _ => by simp)) (fun _ _ _ _ => by omega)
      (isPolyOn_lin _ _ (isPoly_lin3 0 (-1) 0 1) (fun y hy => by
        have h : y 0 ≤ y 2 := by omega
        rw [Nat.cast_sub h]; ring))
      (isPolyOn_lin _ _ (isPoly_lin3 0 (-1) (-1) 2) (fun y hy => by
        have h1 : y 1 ≤ 2 * y 2 := by omega
        have h2 : y 0 ≤ 2 * y 2 - y 1 := by omega
        rw [Nat.cast_sub h2, Nat.cast_sub h1]; push_cast; ring))
      (fun _ _ _ _ _ _ _ => by omega) hg
  have h2 : IsPoly 1 9 (fun x => ∑ p ∈ B2 (x 0), g (x 0) p.1 p.2.1 p.2.2) :=
    isPoly_box3_1 (fun _ => 0) (fun A => A) (fun _ a => a + 1) (fun A _ => A)
      (fun A a _ => A - a) (fun A a b => 2 * A - a - b)
      (isPolyOn_lin _ _ (isPoly_lin1 0 0) (fun _ _ => by simp))
      (isPolyOn_lin _ _ (isPoly_lin1 0 1) (fun _ _ => by simp)) (fun _ => by omega)
      (isPolyOn_lin _ _ (isPoly_lin2 1 1 0) (fun _ _ => by push_cast; ring))
      (isPolyOn_lin _ _ (isPoly_lin2 0 0 1) (fun _ _ => by simp)) (fun _ _ _ _ => by omega)
      (isPolyOn_lin _ _ (isPoly_lin3 0 0 (-1) 1) (fun y hy => by rw [Nat.cast_sub hy.2.1]; ring))
      (isPolyOn_lin _ _ (isPoly_lin3 0 (-1) (-1) 2) (fun y hy => by
        have h1 : y 1 ≤ 2 * y 2 := by omega
        have h2 : y 0 ≤ 2 * y 2 - y 1 := by omega
        rw [Nat.cast_sub h2, Nat.cast_sub h1]; push_cast; ring))
      (fun _ _ _ _ _ _ _ => by omega) hg
  exact (h1.add h2).congr (fun x => by rw [hdom, Finset.sum_union (hdisj _)])

private lemma isPoly_f2_c_ge {g : ℕ → ℕ → ℕ → ℕ → ℚ}
    (hg : IsPoly 4 6 (fun x => g (x 0) (x 1) (x 2) (x 3))) :
    IsPoly 1 9 (fun x => ∑ p ∈ (f2Dom (x 0)).filter (fun p => x 0 ≤ p.2.2), g (x 0) p.1 p.2.1 p.2.2) := by
  have hdom : ∀ A, (f2Dom A).filter (fun p => A ≤ p.2.2) =
      box3Set 0 A (fun _ => 0) (fun a => A - a) (fun _ _ => A) (fun a b => 2 * A - a - b) := by
    intro A; ext ⟨a, b, c⟩; simp only [Finset.mem_filter, mem_f2Dom, mem_box3Set]; omega
  simp_rw [hdom]
  exact isPoly_box3_1 (fun _ => 0) (fun A => A) (fun _ _ => 0) (fun A a => A - a)
    (fun A _ _ => A) (fun A a b => 2 * A - a - b)
    (isPolyOn_lin _ _ (isPoly_lin1 0 0) (fun _ _ => by simp))
    (isPolyOn_lin _ _ (isPoly_lin1 0 1) (fun _ _ => by simp)) (fun _ => by omega)
    (isPolyOn_lin _ _ (isPoly_lin2 0 0 0) (fun _ _ => by simp))
    (isPolyOn_lin _ _ (isPoly_lin2 0 (-1) 1) (fun y hy => by rw [Nat.cast_sub hy.2]; ring)) (fun _ _ _ _ => by omega)
    (isPolyOn_lin _ _ (isPoly_lin3 0 0 0 1) (fun _ _ => by simp))
    (isPolyOn_lin _ _ (isPoly_lin3 0 (-1) (-1) 2) (fun y hy => by
      have h1 : y 1 ≤ 2 * y 2 := by omega
      have h2 : y 0 ≤ 2 * y 2 - y 1 := by omega
      rw [Nat.cast_sub h2, Nat.cast_sub h1]; push_cast; ring))
    (fun _ _ _ _ _ _ _ => by omega) hg

/-- Universal helper: for any `S₂ × S₂`-symmetric degree-`≤ 3` function `W(A, a, b, c)`,
`∑_{p ∈ f2Dom A} f2Top A p * W(A, p)` is `IsPoly 1 9`. -/
private lemma isPoly_f2Top_mul_sym (W : ℕ → ℕ → ℕ → ℕ → ℚ)
    (hWp : IsPoly 4 3 (fun x => W (x 0) (x 1) (x 2) (x 3)))
    (hW_ab : ∀ A a b c, (a, b, c) ∈ f2Dom A → W A b a c = W A a b c)
    (hW_cd : ∀ A a b c, (a, b, c) ∈ f2Dom A → W A a b (2 * A - a - b - c) = W A a b c) :
    IsPoly 1 9 (fun x => ∑ p ∈ f2Dom (x 0), (f2Top (x 0) p.1 p.2.1 p.2.2 : ℚ) * W (x 0) p.1 p.2.1 p.2.2) := by
  have hT0p : IsPoly 4 3 (fun x =>
      (p3 (x 0 : ℤ) : ℚ) - (p3 ((x 0 : ℤ) - 1 - x 1) : ℚ) - (p3 ((x 0 : ℤ) - 1 - x 2) : ℚ)) :=
    ((isPoly_p3_4 0 1 0 0 0).congr (fun x => by simp)).sub
      ((isPoly_p3_4 (-1) 1 (-1) 0 0).congr (fun x => by exact congrArg (fun z => (p3 z : ℚ)) (by ring))) |>.sub
      ((isPoly_p3_4 (-1) 1 0 (-1) 0).congr (fun x => by exact congrArg (fun z => (p3 z : ℚ)) (by ring)))
  have hsc : IsPoly 4 3 (fun x => (p3 ((x 0 : ℤ) - 1 - x 3) : ℚ)) :=
    (isPoly_p3_4 (-1) 1 0 0 (-1)).congr (fun x => by exact congrArg (fun z => (p3 z : ℚ)) (by ring))
  have hpab_le : IsPoly 4 3 (fun x => (p3 ((x 0 : ℤ) - 2 - x 1 - x 2) : ℚ)) :=
    (isPoly_p3_4 (-2) 1 (-1) (-1) 0).congr (fun x => by exact congrArg (fun z => (p3 z : ℚ)) (by ring))
  have hpab_ge : IsPoly 4 3 (fun x => (p3 ((x 1 : ℤ) + x 2 - x 0 - 2) : ℚ)) :=
    (isPoly_p3_4 (-2) (-1) 1 1 0).congr (fun x => by exact congrArg (fun z => (p3 z : ℚ)) (by ring))
  have hpac_le : IsPoly 4 3 (fun x => (p3 ((x 0 : ℤ) - 2 - x 1 - x 3) : ℚ)) :=
    (isPoly_p3_4 (-2) 1 (-1) 0 (-1)).congr (fun x => by exact congrArg (fun z => (p3 z : ℚ)) (by ring))
  have htri : IsPoly 4 3 (fun x => (p3 ((x 0 : ℤ) - 3 - x 1 - x 2 - x 3) : ℚ)) :=
    (isPoly_p3_4 (-3) 1 (-1) (-1) (-1)).congr (fun x => by exact congrArg (fun z => (p3 z : ℚ)) (by ring))
  have hS1 := isPoly_f2_base (g := fun A a b c =>
      ((p3 (A : ℤ) : ℚ) - (p3 ((A : ℤ) - 1 - a) : ℚ) - (p3 ((A : ℤ) - 1 - b) : ℚ)) * W A a b c) (hT0p.mul hWp)
  have hS2 := (isPoly_f2_c_le (g := fun A a b c =>
      (p3 ((A : ℤ) - 1 - c) : ℚ) * W A a b c) (hsc.mul hWp)).smul (-2)
  have hS3 := isPoly_f2_ab_le (g := fun A a b c =>
      (p3 ((A : ℤ) - 2 - a - b) : ℚ) * W A a b c) (hpab_le.mul hWp)
  have hS4 := isPoly_f2_ab_ge (g := fun A a b c =>
      (p3 ((a : ℤ) + b - A - 2) : ℚ) * W A a b c) (hpab_ge.mul hWp)
  have hS5 := (isPoly_f2_ac_le (g := fun A a b c =>
      (p3 ((A : ℤ) - 2 - a - c) : ℚ) * W A a b c) (hpac_le.mul hWp)).smul 4
  have hS6 := (isPoly_f2_abc_le (g := fun A a b c =>
      (p3 ((A : ℤ) - 3 - a - b - c) : ℚ) * W A a b c) (htri.mul hWp)).smul (-2)
  refine (((((hS1.add hS2).add hS3).add hS4).add hS5).add hS6).congr (fun x => ?_)
  set A := x 0
  symm
  rw [Finset.sum_congr rfl (fun p hp => by rw [f2Top_eq_exp A p.1 p.2.1 p.2.2 hp])]
  simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  -- Collapse symmetric pairs via f2_swap_cd and f2_swap_ab
  have hc_sym : (∑ p ∈ f2Dom A, (if A ≤ p.1 + p.2.1 + p.2.2 then (p3 ((p.1 : ℤ) + p.2.1 + p.2.2 - A - 1) : ℚ) else 0) *
        W A p.1 p.2.1 p.2.2) =
      ∑ p ∈ f2Dom A, (if p.2.2 ≤ A then (p3 ((A : ℤ) - 1 - p.2.2) : ℚ) else 0) * W A p.1 p.2.1 p.2.2 := by
    rw [f2_swap_cd A (fun a b c => (if c ≤ A then (p3 ((A : ℤ) - 1 - c) : ℚ) else 0) * W A a b c)]
    apply Finset.sum_congr rfl; rintro ⟨a, b, c⟩ hp; rw [hW_cd A a b c hp]
    rw [mem_f2Dom] at hp
    have hiff : 2 * A - a - b - c ≤ A ↔ A ≤ a + b + c := by omega
    by_cases h : A ≤ a + b + c
    · dsimp only; rw [if_pos h, if_pos (hiff.mpr h)]; congr 1
      exact congrArg (fun z => (p3 z : ℚ)) (by omega)
    · dsimp only; rw [if_neg h, if_neg (mt hiff.mp h)]
  have hbc_sym : (∑ p ∈ f2Dom A, (if p.2.1 + p.2.2 ≤ A then (p3 ((A : ℤ) - 2 - p.2.1 - p.2.2) : ℚ) else 0) *
        W A p.1 p.2.1 p.2.2) =
      ∑ p ∈ f2Dom A, (if p.1 + p.2.2 ≤ A then (p3 ((A : ℤ) - 2 - p.1 - p.2.2) : ℚ) else 0) * W A p.1 p.2.1 p.2.2 := by
    rw [f2_swap_ab A (fun a b c => (if a + c ≤ A then (p3 ((A : ℤ) - 2 - a - c) : ℚ) else 0) * W A a b c)]
    apply Finset.sum_congr rfl; rintro ⟨a, b, c⟩ hp; rw [hW_ab A a b c hp]
  have hbcge_sym : (∑ p ∈ f2Dom A, (if A ≤ p.2.1 + p.2.2 then (p3 ((p.2.1 : ℤ) + p.2.2 - A - 2) : ℚ) else 0) *
        W A p.1 p.2.1 p.2.2) =
      ∑ p ∈ f2Dom A, (if p.1 + p.2.2 ≤ A then (p3 ((A : ℤ) - 2 - p.1 - p.2.2) : ℚ) else 0) * W A p.1 p.2.1 p.2.2 := by
    rw [f2_swap_cd A (fun a b c => (if a + c ≤ A then (p3 ((A : ℤ) - 2 - a - c) : ℚ) else 0) * W A a b c)]
    apply Finset.sum_congr rfl; rintro ⟨a, b, c⟩ hp; rw [hW_cd A a b c hp]
    rw [mem_f2Dom] at hp
    have hiff : a + (2 * A - a - b - c) ≤ A ↔ A ≤ b + c := by omega
    by_cases h : A ≤ b + c
    · dsimp only; rw [if_pos h, if_pos (hiff.mpr h)]; congr 1
      exact congrArg (fun z => (p3 z : ℚ)) (by omega)
    · dsimp only; rw [if_neg h, if_neg (mt hiff.mp h)]
  have hacge_sym : (∑ p ∈ f2Dom A, (if A ≤ p.1 + p.2.2 then (p3 ((p.1 : ℤ) + p.2.2 - A - 2) : ℚ) else 0) *
        W A p.1 p.2.1 p.2.2) =
      ∑ p ∈ f2Dom A, (if p.1 + p.2.2 ≤ A then (p3 ((A : ℤ) - 2 - p.1 - p.2.2) : ℚ) else 0) * W A p.1 p.2.1 p.2.2 := by
    rw [← hbcge_sym, f2_swap_ab A (fun a b c => (if A ≤ b + c then (p3 ((b : ℤ) + c - A - 2) : ℚ) else 0) * W A a b c)]
    apply Finset.sum_congr rfl; rintro ⟨a, b, c⟩ hp; rw [hW_ab A a b c hp]
  have htri_sym : (∑ p ∈ f2Dom A, (if A ≤ p.2.2 then (p3 ((p.2.2 : ℤ) - A - 3) : ℚ) else 0) *
        W A p.1 p.2.1 p.2.2) =
      ∑ p ∈ f2Dom A, (if p.1 + p.2.1 + p.2.2 ≤ A then (p3 ((A : ℤ) - 3 - p.1 - p.2.1 - p.2.2) : ℚ) else 0) *
        W A p.1 p.2.1 p.2.2 := by
    rw [f2_swap_cd A (fun a b c => (if a + b + c ≤ A then (p3 ((A : ℤ) - 3 - a - b - c) : ℚ) else 0) * W A a b c)]
    apply Finset.sum_congr rfl; rintro ⟨a, b, c⟩ hp; rw [hW_cd A a b c hp]
    rw [mem_f2Dom] at hp
    have hiff : a + b + (2 * A - a - b - c) ≤ A ↔ A ≤ c := by omega
    by_cases h : A ≤ c
    · dsimp only; rw [if_pos h, if_pos (hiff.mpr h)]; congr 1
      exact congrArg (fun z => (p3 z : ℚ)) (by omega)
    · dsimp only; rw [if_neg h, if_neg (mt hiff.mp h)]
  rw [hc_sym, hbc_sym, hbcge_sym, hacge_sym, htri_sym]
  have hf1 : ∀ (P : ℕ × ℕ × ℕ → Prop) [DecidablePred P] (h : ℕ × ℕ × ℕ → ℚ),
      (∑ p ∈ f2Dom A, (if P p then h p else 0) * W A p.1 p.2.1 p.2.2) =
      ∑ p ∈ (f2Dom A).filter P, h p * W A p.1 p.2.1 p.2.2 := fun P _ h => by
    rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro p _; by_cases hp : P p <;> simp [hp]
  rw [hf1 (fun p => p.2.2 ≤ A), hf1 (fun p => p.1 + p.2.1 ≤ A), hf1 (fun p => A ≤ p.1 + p.2.1),
      hf1 (fun p => p.1 + p.2.2 ≤ A), hf1 (fun p => p.1 + p.2.1 + p.2.2 ≤ A)]
  ring

/-- `f2SlopeFast A` is `IsPoly 1 9`. -/
private lemma isPoly_f2SlopeFast : IsPoly 1 9 (fun x => (f2SlopeFast (x 0) : ℚ)) := by
  have hWp : IsPoly 4 3 (fun x => (((x 0 : ℚ) - x 1 + 1) * ((x 0 : ℚ) - x 2 + 1))) :=
    (((isPoly_lin4 1 1 (-1) 0 0).congr (fun x => by ring)).mul
      ((isPoly_lin4 1 1 0 (-1) 0).congr (fun x => by ring))).mono (by omega)
  exact (isPoly_f2Top_mul_sym (fun A a b _ => (((A : ℚ) - a + 1) * ((A : ℚ) - b + 1))) hWp
    (fun _ _ _ _ _ => by ring) (fun _ _ _ _ _ => rfl)).congr (fun x => by
      rw [f2SlopeFast_eq_sum]; push_cast; rfl)

/-- `f2BaseFast A` is `IsPoly 1 9`. -/
private lemma isPoly_f2BaseFast : IsPoly 1 9 (fun x => (f2BaseFast (x 0) : ℚ)) := by
  let B0 (A a b c : ℕ) : ℚ :=
    (p3 (2 * (A : ℤ)) : ℚ) - (p3 ((A : ℤ) + a - 1) : ℚ) - (p3 ((A : ℤ) + b - 1) : ℚ) -
      (p3 ((c : ℤ) - 1) : ℚ) - (p3 (2 * (A : ℤ) - a - b - c - 1) : ℚ) + (p3 ((a : ℤ) + b - 2) : ℚ)
  have hB0p : IsPoly 4 3 (fun x => B0 (x 0) (x 1) (x 2) (x 3)) :=
    (((((isPoly_p3_4 0 2 0 0 0).congr (fun x => by exact congrArg (fun z => (p3 z : ℚ)) (by ring))).sub
      ((isPoly_p3_4 (-1) 1 1 0 0).congr (fun x => by exact congrArg (fun z => (p3 z : ℚ)) (by ring)))).sub
      ((isPoly_p3_4 (-1) 1 0 1 0).congr (fun x => by exact congrArg (fun z => (p3 z : ℚ)) (by ring)))).sub
      ((isPoly_p3_4 (-1) 0 0 0 1).congr (fun x => by exact congrArg (fun z => (p3 z : ℚ)) (by ring)))).sub
      ((isPoly_p3_4 (-1) 2 (-1) (-1) (-1)).congr (fun x => by exact congrArg (fun z => (p3 z : ℚ)) (by ring))) |>.add
      ((isPoly_p3_4 (-2) 0 1 1 0).congr (fun x => by exact congrArg (fun z => (p3 z : ℚ)) (by ring)))
  have hPart1 : IsPoly 1 9 (fun x => ∑ p ∈ f2Dom (x 0), (f2Top (x 0) p.1 p.2.1 p.2.2 : ℚ) * B0 (x 0) p.1 p.2.1 p.2.2) :=
    isPoly_f2Top_mul_sym B0 hB0p
      (fun A a b c _ => by dsimp only [B0]; ring_nf)
      (fun A a b c hp => by
        rw [mem_f2Dom] at hp; dsimp only [B0]
        have h1 : ((2 * A - a - b - c : ℕ) : ℤ) - 1 = 2 * (A : ℤ) - a - b - c - 1 := by omega
        have h2 : 2 * (A : ℤ) - a - b - ((2 * A - a - b - c : ℕ) : ℤ) - 1 = (c : ℤ) - 1 := by omega
        rw [h1, h2]; ring)
  -- Part 2: 4 * ∑ f2Top * [A ≤ a+c] p3(a+c-A-2) (7 sums!)
  have hT0p : IsPoly 4 3 (fun x =>
      (p3 (x 0 : ℤ) : ℚ) - (p3 ((x 0 : ℤ) - 1 - x 1) : ℚ) - (p3 ((x 0 : ℤ) - 1 - x 2) : ℚ)) :=
    ((isPoly_p3_4 0 1 0 0 0).congr (fun x => by simp)).sub
      ((isPoly_p3_4 (-1) 1 (-1) 0 0).congr (fun x => by exact congrArg (fun z => (p3 z : ℚ)) (by ring))) |>.sub
      ((isPoly_p3_4 (-1) 1 0 (-1) 0).congr (fun x => by exact congrArg (fun z => (p3 z : ℚ)) (by ring)))
  have hsd : IsPoly 4 3 (fun x => (p3 ((x 1 : ℤ) + x 2 + x 3 - x 0 - 1) : ℚ)) :=
    (isPoly_p3_4 (-1) (-1) 1 1 1).congr (fun x => by exact congrArg (fun z => (p3 z : ℚ)) (by ring))
  have hsc : IsPoly 4 3 (fun x => (p3 ((x 0 : ℤ) - 1 - x 3) : ℚ)) :=
    (isPoly_p3_4 (-1) 1 0 0 (-1)).congr (fun x => by exact congrArg (fun z => (p3 z : ℚ)) (by ring))
  have hpab_le : IsPoly 4 3 (fun x => (p3 ((x 0 : ℤ) - 2 - x 1 - x 2) : ℚ)) :=
    (isPoly_p3_4 (-2) 1 (-1) (-1) 0).congr (fun x => by exact congrArg (fun z => (p3 z : ℚ)) (by ring))
  have hpab_ge : IsPoly 4 3 (fun x => (p3 ((x 1 : ℤ) + x 2 - x 0 - 2) : ℚ)) :=
    (isPoly_p3_4 (-2) (-1) 1 1 0).congr (fun x => by exact congrArg (fun z => (p3 z : ℚ)) (by ring))
  have hpac_ge : IsPoly 4 3 (fun x => (p3 ((x 1 : ℤ) + x 3 - x 0 - 2) : ℚ)) :=
    (isPoly_p3_4 (-2) (-1) 1 0 1).congr (fun x => by exact congrArg (fun z => (p3 z : ℚ)) (by ring))
  have hpbc_le : IsPoly 4 3 (fun x => (p3 ((x 0 : ℤ) - 2 - x 2 - x 3) : ℚ)) :=
    (isPoly_p3_4 (-2) 1 0 (-1) (-1)).congr (fun x => by exact congrArg (fun z => (p3 z : ℚ)) (by ring))
  have hpbc_ge : IsPoly 4 3 (fun x => (p3 ((x 2 : ℤ) + x 3 - x 0 - 2) : ℚ)) :=
    (isPoly_p3_4 (-2) (-1) 0 1 1).congr (fun x => by exact congrArg (fun z => (p3 z : ℚ)) (by ring))
  have htric : IsPoly 4 3 (fun x => (p3 ((x 3 : ℤ) - x 0 - 3) : ℚ)) :=
    (isPoly_p3_4 (-3) (-1) 0 0 1).congr (fun x => by exact congrArg (fun z => (p3 z : ℚ)) (by ring))
  have hP1 := (isPoly_f2_ac_ge (g := fun A a b c =>
      (((p3 (A : ℤ) : ℚ) - (p3 ((A : ℤ) - 1 - a) : ℚ) - (p3 ((A : ℤ) - 1 - b) : ℚ)) -
        (p3 ((a : ℤ) + b + c - A - 1) : ℚ) + (p3 ((a : ℤ) + c - A - 2) : ℚ)) *
        (p3 ((a : ℤ) + c - A - 2) : ℚ)) (((hT0p.sub hsd).add hpac_ge).mul hpac_ge)).smul 4
  have hP2 := (isPoly_f2_c_le_ac_ge (g := fun A a b c =>
      (p3 ((A : ℤ) - 1 - c) : ℚ) * (p3 ((a : ℤ) + c - A - 2) : ℚ)) (hsc.mul hpac_ge)).smul (-4)
  have hP3 := (isPoly_f2_ab_le_ac_ge (g := fun A a b c =>
      (p3 ((A : ℤ) - 2 - a - b) : ℚ) * (p3 ((a : ℤ) + c - A - 2) : ℚ)) (hpab_le.mul hpac_ge)).smul 4
  have hP4 := (isPoly_f2_ab_ge_ac_ge (g := fun A a b c =>
      (p3 ((a : ℤ) + b - A - 2) : ℚ) * (p3 ((a : ℤ) + c - A - 2) : ℚ)) (hpab_ge.mul hpac_ge)).smul 4
  have hP5 := (isPoly_f2_ac_ge_bc_le (g := fun A a b c =>
      (p3 ((A : ℤ) - 2 - b - c) : ℚ) * (p3 ((a : ℤ) + c - A - 2) : ℚ)) (hpbc_le.mul hpac_ge)).smul 4
  have hP6 := (isPoly_f2_ac_ge_bc_ge (g := fun A a b c =>
      (p3 ((b : ℤ) + c - A - 2) : ℚ) * (p3 ((a : ℤ) + c - A - 2) : ℚ)) (hpbc_ge.mul hpac_ge)).smul 4
  have hP7 := (isPoly_f2_c_ge (g := fun A a b c =>
      (p3 ((c : ℤ) - A - 3) : ℚ) * (p3 ((a : ℤ) + c - A - 2) : ℚ)) (htric.mul hpac_ge)).smul (-4)
  refine (((((((hPart1.add hP1).add hP2).add hP3).add hP4).add hP5).add hP6).add hP7).congr (fun x => ?_)
  set A := x 0
  symm
  rw [f2BaseFast_eq_sum]; push_cast
  have htop_ab : ∀ a b c, (a, b, c) ∈ f2Dom A → (f2Top A b a c : ℚ) = (f2Top A a b c : ℚ) := by
    intro a b c hp
    have hp' : (b, a, c) ∈ f2Dom A := by rw [mem_f2Dom] at hp ⊢; omega
    rw [f2Top_eq_exp A a b c hp, f2Top_eq_exp A b a c hp']
    have h1 : b + a = a + b := Nat.add_comm b a
    rw [h1]
    have hp1 : (p3 ((A : ℤ) - 2 - b - a) : ℚ) = p3 ((A : ℤ) - 2 - a - b) := congrArg (fun z => (p3 z : ℚ)) (by ring)
    have hp2 : (p3 ((b : ℤ) + a - A - 2) : ℚ) = p3 ((a : ℤ) + b - A - 2) := congrArg (fun z => (p3 z : ℚ)) (by ring)
    have hp3 : (p3 ((b : ℤ) + a + c - A - 1) : ℚ) = p3 ((a : ℤ) + b + c - A - 1) := congrArg (fun z => (p3 z : ℚ)) (by ring)
    have hp4 : (p3 ((A : ℤ) - 3 - b - a - c) : ℚ) = p3 ((A : ℤ) - 3 - a - b - c) := congrArg (fun z => (p3 z : ℚ)) (by ring)
    rw [hp1, hp2, hp3, hp4]; ring
  have htop_cd : ∀ a b c, (a, b, c) ∈ f2Dom A → (f2Top A a b (2 * A - a - b - c) : ℚ) = (f2Top A a b c : ℚ) := by
    intro a b c hp
    have hp' : (a, b, 2 * A - a - b - c) ∈ f2Dom A := by rw [mem_f2Dom] at hp ⊢; omega
    rw [f2Top_eq_exp A a b c hp, f2Top_eq_exp A a b (2 * A - a - b - c) hp']
    rw [mem_f2Dom] at hp
    have hd : ((2 * A - a - b - c : ℕ) : ℤ) = 2 * (A : ℤ) - a - b - c := by omega
    have h1 : (2 * A - a - b - c ≤ A) ↔ (A ≤ a + b + c) := by omega
    have h2 : (A ≤ a + b + (2 * A - a - b - c)) ↔ (c ≤ A) := by omega
    have h3 : (a + (2 * A - a - b - c) ≤ A) ↔ (A ≤ b + c) := by omega
    have h4 : (A ≤ b + (2 * A - a - b - c)) ↔ (a + c ≤ A) := by omega
    have h5 : (b + (2 * A - a - b - c) ≤ A) ↔ (A ≤ a + c) := by omega
    have h6 : (A ≤ a + (2 * A - a - b - c)) ↔ (b + c ≤ A) := by omega
    have h7 : (a + b + (2 * A - a - b - c) ≤ A) ↔ (A ≤ c) := by omega
    have h8 : (A ≤ 2 * A - a - b - c) ↔ (a + b + c ≤ A) := by omega
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, hd]
    have e1 : (p3 ((A : ℤ) - 1 - (2 * (A : ℤ) - a - b - c)) : ℚ) = p3 ((a : ℤ) + b + c - A - 1) := congrArg (fun z => (p3 z : ℚ)) (by ring)
    have e2 : (p3 ((a : ℤ) + b + (2 * (A : ℤ) - a - b - c) - A - 1) : ℚ) = p3 ((A : ℤ) - 1 - c) := congrArg (fun z => (p3 z : ℚ)) (by ring)
    have e3 : (p3 ((A : ℤ) - 2 - a - (2 * (A : ℤ) - a - b - c)) : ℚ) = p3 ((b : ℤ) + c - A - 2) := congrArg (fun z => (p3 z : ℚ)) (by ring)
    have e4 : (p3 ((b : ℤ) + (2 * (A : ℤ) - a - b - c) - A - 2) : ℚ) = p3 ((A : ℤ) - 2 - a - c) := congrArg (fun z => (p3 z : ℚ)) (by ring)
    have e5 : (p3 ((A : ℤ) - 2 - b - (2 * (A : ℤ) - a - b - c)) : ℚ) = p3 ((a : ℤ) + c - A - 2) := congrArg (fun z => (p3 z : ℚ)) (by ring)
    have e6 : (p3 ((a : ℤ) + (2 * (A : ℤ) - a - b - c) - A - 2) : ℚ) = p3 ((A : ℤ) - 2 - b - c) := congrArg (fun z => (p3 z : ℚ)) (by ring)
    have e7 : (p3 ((A : ℤ) - 3 - a - b - (2 * (A : ℤ) - a - b - c)) : ℚ) = p3 ((c : ℤ) - A - 3) := congrArg (fun z => (p3 z : ℚ)) (by ring)
    have e8 : (p3 ((2 * (A : ℤ) - a - b - c) - A - 3) : ℚ) = p3 ((A : ℤ) - 3 - a - b - c) := congrArg (fun z => (p3 z : ℚ)) (by ring)
    rw [e1, e2, e3, e4, e5, e6, e7, e8]; ring
  have hbot_split : ∀ p ∈ f2Dom A, (f2Bot A 0 p.1 p.2.1 p.2.2 : ℚ) =
      B0 A p.1 p.2.1 p.2.2 +
      (if A ≤ p.1 + p.2.2 then (p3 ((p.1 : ℤ) + p.2.2 - A - 2) : ℚ) else 0) +
      (if p.2.1 + p.2.2 ≤ A then (p3 ((A : ℤ) - 2 - p.2.1 - p.2.2) : ℚ) else 0) +
      (if A ≤ p.2.1 + p.2.2 then (p3 ((p.2.1 : ℤ) + p.2.2 - A - 2) : ℚ) else 0) +
      (if p.1 + p.2.2 ≤ A then (p3 ((A : ℤ) - 2 - p.1 - p.2.2) : ℚ) else 0) := by
    intro p hp; rw [f2Bot_eq_exp A 0 p.1 p.2.1 p.2.2 hp]; simp only [Nat.cast_zero, add_zero, zero_add]; rfl
  rw [Finset.sum_congr rfl (fun p hp => by rw [hbot_split p hp])]
  simp only [mul_add, Finset.sum_add_distrib]
  -- Collapse the 4 bot-pair terms to 4 * (if A ≤ a+c ...)
  have hb_sym1 : (∑ p ∈ f2Dom A, (f2Top A p.1 p.2.1 p.2.2 : ℚ) *
        (if A ≤ p.2.1 + p.2.2 then (p3 ((p.2.1 : ℤ) + p.2.2 - A - 2) : ℚ) else 0)) =
      ∑ p ∈ f2Dom A, (f2Top A p.1 p.2.1 p.2.2 : ℚ) *
        (if A ≤ p.1 + p.2.2 then (p3 ((p.1 : ℤ) + p.2.2 - A - 2) : ℚ) else 0) := by
    rw [f2_swap_ab A (fun a b c => (f2Top A a b c : ℚ) * (if A ≤ a + c then (p3 ((a : ℤ) + c - A - 2) : ℚ) else 0))]
    apply Finset.sum_congr rfl; rintro ⟨a, b, c⟩ hp; rw [htop_ab a b c hp]
  have hb_sym2 : (∑ p ∈ f2Dom A, (f2Top A p.1 p.2.1 p.2.2 : ℚ) *
        (if p.2.1 + p.2.2 ≤ A then (p3 ((A : ℤ) - 2 - p.2.1 - p.2.2) : ℚ) else 0)) =
      ∑ p ∈ f2Dom A, (f2Top A p.1 p.2.1 p.2.2 : ℚ) *
        (if A ≤ p.1 + p.2.2 then (p3 ((p.1 : ℤ) + p.2.2 - A - 2) : ℚ) else 0) := by
    rw [f2_swap_cd A (fun a b c => (f2Top A a b c : ℚ) * (if A ≤ a + c then (p3 ((a : ℤ) + c - A - 2) : ℚ) else 0))]
    apply Finset.sum_congr rfl; rintro ⟨a, b, c⟩ hp; rw [htop_cd a b c hp]; rw [mem_f2Dom] at hp
    have hiff : A ≤ a + (2 * A - a - b - c) ↔ b + c ≤ A := by omega
    by_cases h : b + c ≤ A
    · dsimp only; rw [if_pos h, if_pos (hiff.mpr h)]; congr 1; exact congrArg (fun z => (p3 z : ℚ)) (by omega)
    · dsimp only; rw [if_neg h, if_neg (mt hiff.mp h)]
  have hb_sym3 : (∑ p ∈ f2Dom A, (f2Top A p.1 p.2.1 p.2.2 : ℚ) *
        (if p.1 + p.2.2 ≤ A then (p3 ((A : ℤ) - 2 - p.1 - p.2.2) : ℚ) else 0)) =
      ∑ p ∈ f2Dom A, (f2Top A p.1 p.2.1 p.2.2 : ℚ) *
        (if A ≤ p.1 + p.2.2 then (p3 ((p.1 : ℤ) + p.2.2 - A - 2) : ℚ) else 0) := by
    rw [← hb_sym2, f2_swap_ab A (fun a b c => (f2Top A a b c : ℚ) * (if b + c ≤ A then (p3 ((A : ℤ) - 2 - b - c) : ℚ) else 0))]
    apply Finset.sum_congr rfl; rintro ⟨a, b, c⟩ hp; rw [htop_ab a b c hp]
  rw [hb_sym1, hb_sym2, hb_sym3]
  -- Expand f2Top * [A ≤ a+c] p3(a+c-A-2) into the 7 filtered sums
  have hexp_ac : (∑ p ∈ f2Dom A, (f2Top A p.1 p.2.1 p.2.2 : ℚ) *
        (if A ≤ p.1 + p.2.2 then (p3 ((p.1 : ℤ) + p.2.2 - A - 2) : ℚ) else 0)) =
      (∑ p ∈ (f2Dom A).filter (fun p => A ≤ p.1 + p.2.2),
        (((p3 (A : ℤ) : ℚ) - (p3 ((A : ℤ) - 1 - p.1) : ℚ) - (p3 ((A : ℤ) - 1 - p.2.1) : ℚ)) -
          (p3 ((p.1 : ℤ) + p.2.1 + p.2.2 - A - 1) : ℚ) + (p3 ((p.1 : ℤ) + p.2.2 - A - 2) : ℚ)) *
          (p3 ((p.1 : ℤ) + p.2.2 - A - 2) : ℚ)) -
      (∑ p ∈ (f2Dom A).filter (fun p => p.2.2 ≤ A ∧ A ≤ p.1 + p.2.2),
        (p3 ((A : ℤ) - 1 - p.2.2) : ℚ) * (p3 ((p.1 : ℤ) + p.2.2 - A - 2) : ℚ)) +
      (∑ p ∈ (f2Dom A).filter (fun p => p.1 + p.2.1 ≤ A ∧ A ≤ p.1 + p.2.2),
        (p3 ((A : ℤ) - 2 - p.1 - p.2.1) : ℚ) * (p3 ((p.1 : ℤ) + p.2.2 - A - 2) : ℚ)) +
      (∑ p ∈ (f2Dom A).filter (fun p => A ≤ p.1 + p.2.1 ∧ A ≤ p.1 + p.2.2),
        (p3 ((p.1 : ℤ) + p.2.1 - A - 2) : ℚ) * (p3 ((p.1 : ℤ) + p.2.2 - A - 2) : ℚ)) +
      (∑ p ∈ (f2Dom A).filter (fun p => A ≤ p.1 + p.2.2 ∧ p.2.1 + p.2.2 ≤ A),
        (p3 ((A : ℤ) - 2 - p.2.1 - p.2.2) : ℚ) * (p3 ((p.1 : ℤ) + p.2.2 - A - 2) : ℚ)) +
      (∑ p ∈ (f2Dom A).filter (fun p => A ≤ p.1 + p.2.2 ∧ A ≤ p.2.1 + p.2.2),
        (p3 ((p.2.1 : ℤ) + p.2.2 - A - 2) : ℚ) * (p3 ((p.1 : ℤ) + p.2.2 - A - 2) : ℚ)) -
      (∑ p ∈ (f2Dom A).filter (fun p => A ≤ p.2.2),
        (p3 ((p.2.2 : ℤ) - A - 3) : ℚ) * (p3 ((p.1 : ℤ) + p.2.2 - A - 2) : ℚ)) := by
    simp_rw [Finset.sum_filter]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; rintro ⟨a, b, c⟩ hp
    rw [f2Top_eq_exp A a b c hp]
    by_cases hac : A ≤ a + c
    · have habc : A ≤ a + b + c := by omega
      rw [if_pos hac, if_pos habc]
      have hz1 : (if a + c ≤ A then (p3 ((A : ℤ) - 2 - a - c) : ℚ) else 0) = 0 := by
        by_cases h : a + c ≤ A
        · rw [if_pos h, show (A : ℤ) - 2 - a - c = -2 by omega]; norm_num [p3]
        · rw [if_neg h]
      have hz2 : (if a + b + c ≤ A then (p3 ((A : ℤ) - 3 - a - b - c) : ℚ) else 0) = 0 := by
        by_cases h : a + b + c ≤ A
        · rw [if_pos h, show (A : ℤ) - 3 - a - b - c = -3 by omega]; norm_num [p3]
        · rw [if_neg h]
      rw [hz1, hz2]
      by_cases h1 : c ≤ A <;> by_cases h2 : a + b ≤ A <;> by_cases h3 : A ≤ a + b <;>
        by_cases h4 : b + c ≤ A <;> by_cases h5 : A ≤ b + c <;> by_cases h6 : A ≤ c <;>
        simp only [hac, h1, h2, h3, h4, h5, h6, and_true, and_false, ↓reduceIte] <;> ring
    · have hnc : ¬ A ≤ c := by omega
      simp only [hac, hnc, and_false, false_and, ↓reduceIte]; ring
  rw [hexp_ac]; ring

def f2BasePolyInt (A : ℤ) : ℤ :=
  5040 + 24360 * A + 55320 * A ^ 2 + 76292 * A ^ 3 + 68838 * A ^ 4 +
    41384 * A ^ 5 + 16380 * A ^ 6 + 4088 * A ^ 7 + 582 * A ^ 8 + 36 * A ^ 9

def f2SlopePolyInt (A : ℤ) : ℤ :=
  5040 + 22656 * A + 44144 * A ^ 2 + 48552 * A ^ 3 + 32837 * A ^ 4 +
    13944 * A ^ 5 + 3626 * A ^ 6 + 528 * A ^ 7 + 33 * A ^ 8

private lemma f2BaseFast_eq_poly_small :
    ∀ A ∈ Finset.range 10, 5040 * f2BaseFast A = f2BasePolyInt A := by
  decide +kernel

private lemma f2SlopeFast_eq_poly_small :
    ∀ A ∈ Finset.range 10, 5040 * f2SlopeFast A = f2SlopePolyInt A := by
  decide +kernel

private lemma f2BaseFast_eq_poly (A : ℕ) :
    (f2BaseFast A : ℚ) = (f2BasePolyInt A : ℚ) / 5040 := by
  have hpoly : IsPoly 1 9 (fun x => (f2BasePolyInt (x 0) : ℚ) / 5040) := by
    have hv := IsPoly.var 1 0
    have h2 := hv.mul hv; have h3 := h2.mul hv; have h4 := h3.mul hv; have h5 := h4.mul hv
    have h6 := h5.mul hv; have h7 := h6.mul hv; have h8 := h7.mul hv; have h9 := h8.mul hv
    have hsum := (((((((((IsPoly.const 1 9 5040).add ((hv.smul 24360).mono (by omega))).add
      ((h2.smul 55320).mono (by omega))).add ((h3.smul 76292).mono (by omega))).add
      ((h4.smul 68838).mono (by omega))).add ((h5.smul 41384).mono (by omega))).add
      ((h6.smul 16380).mono (by omega))).add ((h7.smul 4088).mono (by omega))).add
      ((h8.smul 582).mono (by omega))).add (h9.smul 36)
    exact (hsum.smul (1 / 5040 : ℚ)).congr (fun x => by unfold f2BasePolyInt; push_cast; ring)
  apply IsPoly1_eq_of_eq_on_range (f := fun n => (f2BaseFast n : ℚ))
    (g := fun n => (f2BasePolyInt n : ℚ) / 5040) isPoly_f2BaseFast hpoly
  intro n hn
  have h := f2BaseFast_eq_poly_small n (Finset.mem_range.mpr (by omega))
  have hq : (5040 : ℚ) * (f2BaseFast n : ℚ) = (f2BasePolyInt n : ℚ) := by exact_mod_cast h
  linarith

private lemma f2SlopeFast_eq_poly (A : ℕ) :
    (f2SlopeFast A : ℚ) = (f2SlopePolyInt A : ℚ) / 5040 := by
  have hpoly : IsPoly 1 9 (fun x => (f2SlopePolyInt (x 0) : ℚ) / 5040) := by
    have hv := IsPoly.var 1 0
    have h2 := hv.mul hv; have h3 := h2.mul hv; have h4 := h3.mul hv; have h5 := h4.mul hv
    have h6 := h5.mul hv; have h7 := h6.mul hv; have h8 := h7.mul hv
    have hsum := ((((((((IsPoly.const 1 9 5040).add ((hv.smul 22656).mono (by omega))).add
      ((h2.smul 44144).mono (by omega))).add ((h3.smul 48552).mono (by omega))).add
      ((h4.smul 32837).mono (by omega))).add ((h5.smul 13944).mono (by omega))).add
      ((h6.smul 3626).mono (by omega))).add ((h7.smul 528).mono (by omega))).add
      ((h8.smul 33).mono (by omega))
    exact (hsum.smul (1 / 5040 : ℚ)).congr (fun x => by unfold f2SlopePolyInt; push_cast; ring)
  apply IsPoly1_eq_of_eq_on_range (f := fun n => (f2SlopeFast n : ℚ))
    (g := fun n => (f2SlopePolyInt n : ℚ) / 5040) isPoly_f2SlopeFast hpoly
  intro n hn
  have h := f2SlopeFast_eq_poly_small n (Finset.mem_range.mpr (by omega))
  have hq : (5040 : ℚ) * (f2SlopeFast n : ℚ) = (f2SlopePolyInt n : ℚ) := by exact_mod_cast h
  linarith

private lemma matCount_f2_eq_poly (A D : ℕ) :
    (matCount ![A, A, 2 * A + D, 2 * A + D] ![A, A, 2 * A + D, 2 * A + D] : ℚ) =
      ((f2BasePolyInt A : ℚ) + (D : ℚ) * (f2SlopePolyInt A : ℚ)) / 5040 := by
  rw [matCount_f2_eq_linear, f2BaseFast_eq_poly, f2SlopeFast_eq_poly]; ring

/-! ### Subsection 3.4: `f₁(A, 2A + D)` (`matCount ![A, 2A + D, 2A + D, 2A + D] ![A, 2A + D, 2A + D, 2A + D]`) -/

def f1Box1 (A D : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  box3Set 0 A (fun _ => 0) (fun a => A - a) (fun a b => A - a - b) (fun _ _ => 2 * A + D)

def f1Box2 (A D : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  box3Set 0 A (fun a => A - a + 1) (fun _ => 2 * A + D) (fun _ _ => 0) (fun a b => 3 * A + D - a - b)

def f1Dom (A D : ℕ) : Finset (ℕ × ℕ × ℕ) := f1Box1 A D ∪ f1Box2 A D

private lemma f1Box_disj (A D : ℕ) : Disjoint (f1Box1 A D) (f1Box2 A D) := by
  rw [Finset.disjoint_left]; rintro ⟨a, b, c⟩ h1 h2
  simp only [f1Box1, f1Box2, mem_box3Set] at h1 h2; omega

private lemma mem_f1Dom {A D a b c : ℕ} :
    (a, b, c) ∈ f1Dom A D ↔
      a ≤ A ∧ b ≤ 2 * A + D ∧ c ≤ 2 * A + D ∧ A ≤ a + b + c ∧ a + b + c ≤ 3 * A + D := by
  simp only [f1Dom, f1Box1, f1Box2, Finset.mem_union, mem_box3Set]; omega

/-- Fast exact top factor for `f₁` (zero triple/quad terms). -/
def f1TopFast (A D a b c : ℕ) : ℤ :=
  let d : ℤ := 3 * (A : ℤ) + D - a - b - c
  let ai : ℤ := A
  p3 ai - p3 (ai - 1 - a)
  - (if b ≤ A then p3 (ai - 1 - b) else 0)
  - (if c ≤ A then p3 (ai - 1 - c) else 0)
  - (if 2 * A + D ≤ a + b + c then p3 (ai - 1 - d) else 0)
  + (if a + b ≤ A then p3 (ai - 2 - a - b) else 0)
  + (if a + c ≤ A then p3 (ai - 2 - a - c) else 0)
  + (if 2 * A + D ≤ b + c then p3 (ai - 2 - a - d) else 0)
  + (if b + c ≤ A then p3 (ai - 2 - b - c) else 0)
  + (if 2 * A + D ≤ a + c then p3 (ai - 2 - b - d) else 0)
  + (if 2 * A + D ≤ a + b then p3 (ai - 2 - c - d) else 0)

/-- Fast exact bottom factor for `f₁` (zero triple/quad terms). -/
def f1BotFast (A D a b c : ℕ) : ℤ :=
  let d : ℤ := 3 * (A : ℤ) + D - a - b - c
  let ai : ℤ := A
  p3 (2 * ai + D) - p3 (ai + D + a - 1) - p3 ((b : ℤ) - 1) - p3 ((c : ℤ) - 1) - p3 (d - 1)
  + (if A ≤ a + b then p3 ((a : ℤ) + b - ai - 2) else 0)
  + (if A ≤ a + c then p3 ((a : ℤ) + c - ai - 2) else 0)
  + (if b + c ≤ 2 * A + D then p3 ((a : ℤ) + d - ai - 2) else 0)
  + (if a + b ≤ A then p3 (ai - 2 - a - b) else 0)
  + (if a + c ≤ A then p3 (ai - 2 - a - c) else 0)
  + (if 2 * A + D ≤ b + c then p3 (ai - 2 - a - d) else 0)

def f1Fast (A D : ℕ) : ℤ :=
  sumIccInt 0 A (fun a => sumIccInt 0 (A - a) (fun b =>
    sumIccInt (A - a - b) (2 * A + D) (fun c => f1TopFast A D a b c * f1BotFast A D a b c))) +
  sumIccInt 0 A (fun a => sumIccInt (A - a + 1) (2 * A + D) (fun b =>
    sumIccInt 0 (3 * A + D - a - b) (fun c => f1TopFast A D a b c * f1BotFast A D a b c)))

private lemma f1Fast_eq_sum (A D : ℕ) :
    f1Fast A D = ∑ p ∈ f1Dom A D, f1TopFast A D p.1 p.2.1 p.2.2 * f1BotFast A D p.1 p.2.1 p.2.2 := by
  rw [f1Dom, Finset.sum_union (f1Box_disj A D), f1Box1, f1Box2,
    sum_box3Set (g := fun a b c => f1TopFast A D a b c * f1BotFast A D a b c),
    sum_box3Set (g := fun a b c => f1TopFast A D a b c * f1BotFast A D a b c)]
  simp only [f1Fast, sumIccInt_eq]

private lemma f1Top_eq_N24Fast (A D a b c : ℕ) (hp : (a, b, c) ∈ f1Dom A D) :
    N24Fast A a b c (3 * (A : ℤ) + D - a - b - c) = f1TopFast A D a b c := by
  rw [mem_f1Dom] at hp
  have hb_if_ge : ∀ x : ℤ, (-3 : ℤ) ≤ x → b3 x = p3 x := fun x hx => b3_eq_p3_of_ge_neg3 hx
  have hb_zero : ∀ x : ℤ, x ≤ -1 → b3 x = 0 := fun x hx => by unfold b3; rw [if_neg (by omega)]
  have hb_cond : ∀ (P : Prop) [Decidable P] (x : ℤ), (P → (-3 : ℤ) ≤ x) → (¬ P → x ≤ -1) →
      b3 x = if P then p3 x else 0 := by
    intro P _ x h1 h2; by_cases hP : P
    · rw [if_pos hP, hb_if_ge x (h1 hP)]
    · rw [if_neg hP, hb_zero x (h2 hP)]
  unfold N24Fast f1TopFast
  dsimp only
  have h0 : b3 A = p3 A := hb_if_ge _ (by omega)
  have ha : b3 ((A : ℤ) - (a + 1)) = p3 ((A : ℤ) - 1 - a) := by rw [hb_if_ge _ (by omega)]; exact congrArg p3 (by ring)
  have hb : b3 ((A : ℤ) - (b + 1)) = if b ≤ A then p3 ((A : ℤ) - 1 - b) else 0 := by
    rw [hb_cond (b ≤ A) _ (by omega) (by omega)]
    by_cases h : b ≤ A
    · rw [if_pos h, if_pos h]; exact congrArg p3 (by ring)
    · rw [if_neg h, if_neg h]
  have hc : b3 ((A : ℤ) - (c + 1)) = if c ≤ A then p3 ((A : ℤ) - 1 - c) else 0 := by
    rw [hb_cond (c ≤ A) _ (by omega) (by omega)]
    by_cases h : c ≤ A
    · rw [if_pos h, if_pos h]; exact congrArg p3 (by ring)
    · rw [if_neg h, if_neg h]
  have hd : b3 ((A : ℤ) - (3 * (A : ℤ) + D - a - b - c + 1)) =
      if 2 * A + D ≤ a + b + c then p3 ((A : ℤ) - 1 - (3 * (A : ℤ) + D - a - b - c)) else 0 := by
    rw [hb_cond (2 * A + D ≤ a + b + c) _ (by omega) (by omega)]
    by_cases h : 2 * A + D ≤ a + b + c
    · rw [if_pos h, if_pos h]; exact congrArg p3 (by ring)
    · rw [if_neg h, if_neg h]
  have hab : b3 ((A : ℤ) - (a + b + 2)) = if a + b ≤ A then p3 ((A : ℤ) - 2 - a - b) else 0 := by
    rw [hb_cond (a + b ≤ A) _ (by omega) (by omega)]
    by_cases h : a + b ≤ A
    · rw [if_pos h, if_pos h]; exact congrArg p3 (by ring)
    · rw [if_neg h, if_neg h]
  have hac : b3 ((A : ℤ) - (a + c + 2)) = if a + c ≤ A then p3 ((A : ℤ) - 2 - a - c) else 0 := by
    rw [hb_cond (a + c ≤ A) _ (by omega) (by omega)]
    by_cases h : a + c ≤ A
    · rw [if_pos h, if_pos h]; exact congrArg p3 (by ring)
    · rw [if_neg h, if_neg h]
  have had : b3 ((A : ℤ) - (a + (3 * (A : ℤ) + D - a - b - c) + 2)) =
      if 2 * A + D ≤ b + c then p3 ((A : ℤ) - 2 - a - (3 * (A : ℤ) + D - a - b - c)) else 0 := by
    rw [hb_cond (2 * A + D ≤ b + c) _ (by omega) (by omega)]
    by_cases h : 2 * A + D ≤ b + c
    · rw [if_pos h, if_pos h]; exact congrArg p3 (by ring)
    · rw [if_neg h, if_neg h]
  have hbc : b3 ((A : ℤ) - (b + c + 2)) = if b + c ≤ A then p3 ((A : ℤ) - 2 - b - c) else 0 := by
    rw [hb_cond (b + c ≤ A) _ (by omega) (by omega)]
    by_cases h : b + c ≤ A
    · rw [if_pos h, if_pos h]; exact congrArg p3 (by ring)
    · rw [if_neg h, if_neg h]
  have hbd : b3 ((A : ℤ) - (b + (3 * (A : ℤ) + D - a - b - c) + 2)) =
      if 2 * A + D ≤ a + c then p3 ((A : ℤ) - 2 - b - (3 * (A : ℤ) + D - a - b - c)) else 0 := by
    rw [hb_cond (2 * A + D ≤ a + c) _ (by omega) (by omega)]
    by_cases h : 2 * A + D ≤ a + c
    · rw [if_pos h, if_pos h]; exact congrArg p3 (by ring)
    · rw [if_neg h, if_neg h]
  have hcd : b3 ((A : ℤ) - (c + (3 * (A : ℤ) + D - a - b - c) + 2)) =
      if 2 * A + D ≤ a + b then p3 ((A : ℤ) - 2 - c - (3 * (A : ℤ) + D - a - b - c)) else 0 := by
    rw [hb_cond (2 * A + D ≤ a + b) _ (by omega) (by omega)]
    by_cases h : 2 * A + D ≤ a + b
    · rw [if_pos h, if_pos h]; exact congrArg p3 (by ring)
    · rw [if_neg h, if_neg h]
  have habc : b3 ((A : ℤ) - (a + b + c + 3)) = 0 := hb_zero _ (by omega)
  have habd : b3 ((A : ℤ) - (a + b + (3 * (A : ℤ) + D - a - b - c) + 3)) = 0 := hb_zero _ (by omega)
  have hacd : b3 ((A : ℤ) - (a + c + (3 * (A : ℤ) + D - a - b - c) + 3)) = 0 := hb_zero _ (by omega)
  have hbcd : b3 ((A : ℤ) - (b + c + (3 * (A : ℤ) + D - a - b - c) + 3)) = 0 := hb_zero _ (by omega)
  have hquad : b3 ((A : ℤ) - (a + b + c + (3 * (A : ℤ) + D - a - b - c) + 4)) = 0 := hb_zero _ (by omega)
  rw [h0, ha, hb, hc, hd, hab, hac, had, hbc, hbd, hcd, habc, habd, hacd, hbcd, hquad]
  ring

private lemma f1Bot_eq_N24Fast (A D a b c : ℕ) (hp : (a, b, c) ∈ f1Dom A D) :
    N24Fast (2 * (A : ℤ) + D) ((A : ℤ) - a) (2 * (A : ℤ) + D - b) (2 * (A : ℤ) + D - c)
      ((a : ℤ) + b + c - A) = f1BotFast A D a b c := by
  rw [mem_f1Dom] at hp
  have hb_if_ge : ∀ x : ℤ, (-3 : ℤ) ≤ x → b3 x = p3 x := fun x hx => b3_eq_p3_of_ge_neg3 hx
  have hb_zero : ∀ x : ℤ, x ≤ -1 → b3 x = 0 := fun x hx => by unfold b3; rw [if_neg (by omega)]
  have hb_cond : ∀ (P : Prop) [Decidable P] (x : ℤ), (P → (-3 : ℤ) ≤ x) → (¬ P → x ≤ -1) →
      b3 x = if P then p3 x else 0 := by
    intro P _ x h1 h2; by_cases hP : P
    · rw [if_pos hP, hb_if_ge x (h1 hP)]
    · rw [if_neg hP, hb_zero x (h2 hP)]
  unfold N24Fast f1BotFast
  dsimp only
  have h0 : b3 (2 * (A : ℤ) + D) = p3 (2 * (A : ℤ) + D) := hb_if_ge _ (by omega)
  have ha : b3 (2 * (A : ℤ) + D - ((A : ℤ) - a + 1)) = p3 ((A : ℤ) + D + a - 1) := by
    rw [hb_if_ge _ (by omega)]; exact congrArg p3 (by ring)
  have hb : b3 (2 * (A : ℤ) + D - (2 * (A : ℤ) + D - b + 1)) = p3 ((b : ℤ) - 1) := by
    rw [hb_if_ge _ (by omega)]; exact congrArg p3 (by ring)
  have hc : b3 (2 * (A : ℤ) + D - (2 * (A : ℤ) + D - c + 1)) = p3 ((c : ℤ) - 1) := by
    rw [hb_if_ge _ (by omega)]; exact congrArg p3 (by ring)
  have hd : b3 (2 * (A : ℤ) + D - ((a : ℤ) + b + c - A + 1)) = p3 (3 * (A : ℤ) + D - a - b - c - 1) := by
    rw [hb_if_ge _ (by omega)]; exact congrArg p3 (by ring)
  have hab : b3 (2 * (A : ℤ) + D - (((A : ℤ) - a) + (2 * (A : ℤ) + D - b) + 2)) =
      if A ≤ a + b then p3 ((a : ℤ) + b - A - 2) else 0 := by
    rw [hb_cond (A ≤ a + b) _ (by omega) (by omega)]
    by_cases h : A ≤ a + b
    · rw [if_pos h, if_pos h]; exact congrArg p3 (by ring)
    · rw [if_neg h, if_neg h]
  have hac : b3 (2 * (A : ℤ) + D - (((A : ℤ) - a) + (2 * (A : ℤ) + D - c) + 2)) =
      if A ≤ a + c then p3 ((a : ℤ) + c - A - 2) else 0 := by
    rw [hb_cond (A ≤ a + c) _ (by omega) (by omega)]
    by_cases h : A ≤ a + c
    · rw [if_pos h, if_pos h]; exact congrArg p3 (by ring)
    · rw [if_neg h, if_neg h]
  have had : b3 (2 * (A : ℤ) + D - (((A : ℤ) - a) + ((a : ℤ) + b + c - A) + 2)) =
      if b + c ≤ 2 * A + D then p3 ((a : ℤ) + (3 * (A : ℤ) + D - a - b - c) - A - 2) else 0 := by
    rw [hb_cond (b + c ≤ 2 * A + D) _ (by omega) (by omega)]
    by_cases h : b + c ≤ 2 * A + D
    · rw [if_pos h, if_pos h]; exact congrArg p3 (by ring)
    · rw [if_neg h, if_neg h]
  have hbc : b3 (2 * (A : ℤ) + D - ((2 * (A : ℤ) + D - b) + (2 * (A : ℤ) + D - c) + 2)) =
      if 2 * A + D ≤ b + c then p3 ((A : ℤ) - 2 - a - (3 * (A : ℤ) + D - a - b - c)) else 0 := by
    rw [hb_cond (2 * A + D ≤ b + c) _ (by omega) (by omega)]
    by_cases h : 2 * A + D ≤ b + c
    · rw [if_pos h, if_pos h]; exact congrArg p3 (by ring)
    · rw [if_neg h, if_neg h]
  have hbd : b3 (2 * (A : ℤ) + D - ((2 * (A : ℤ) + D - b) + ((a : ℤ) + b + c - A) + 2)) =
      if a + c ≤ A then p3 ((A : ℤ) - 2 - a - c) else 0 := by
    rw [hb_cond (a + c ≤ A) _ (by omega) (by omega)]
    by_cases h : a + c ≤ A
    · rw [if_pos h, if_pos h]; exact congrArg p3 (by ring)
    · rw [if_neg h, if_neg h]
  have hcd : b3 (2 * (A : ℤ) + D - ((2 * (A : ℤ) + D - c) + ((a : ℤ) + b + c - A) + 2)) =
      if a + b ≤ A then p3 ((A : ℤ) - 2 - a - b) else 0 := by
    rw [hb_cond (a + b ≤ A) _ (by omega) (by omega)]
    by_cases h : a + b ≤ A
    · rw [if_pos h, if_pos h]; exact congrArg p3 (by ring)
    · rw [if_neg h, if_neg h]
  have habc : b3 (2 * (A : ℤ) + D - (((A : ℤ) - a) + (2 * (A : ℤ) + D - b) + (2 * (A : ℤ) + D - c) + 3)) = 0 :=
    hb_zero _ (by omega)
  have habd : b3 (2 * (A : ℤ) + D - (((A : ℤ) - a) + (2 * (A : ℤ) + D - b) + ((a : ℤ) + b + c - A) + 3)) = 0 :=
    hb_zero _ (by omega)
  have hacd : b3 (2 * (A : ℤ) + D - (((A : ℤ) - a) + (2 * (A : ℤ) + D - c) + ((a : ℤ) + b + c - A) + 3)) = 0 :=
    hb_zero _ (by omega)
  have hbcd : b3 (2 * (A : ℤ) + D - ((2 * (A : ℤ) + D - b) + (2 * (A : ℤ) + D - c) + ((a : ℤ) + b + c - A) + 3)) = 0 :=
    hb_zero _ (by omega)
  have hquad : b3 (2 * (A : ℤ) + D - (((A : ℤ) - a) + (2 * (A : ℤ) + D - b) + (2 * (A : ℤ) + D - c) + ((a : ℤ) + b + c - A) + 4)) = 0 :=
    hb_zero _ (by omega)
  rw [h0, ha, hb, hc, hd, hab, hac, had, hbc, hbd, hcd, habc, habd, hacd, hbcd, hquad]
  ring

private lemma matCount_f1_eq_f1Fast (A D : ℕ) :
    (matCount ![A, 2 * A + D, 2 * A + D, 2 * A + D] ![A, 2 * A + D, 2 * A + D, 2 * A + D] : ℤ) = f1Fast A D := by
  rw [matCount_eq_sum_N24 _ _ rfl, f1Fast_eq_sum]
  refine Finset.sum_bij (fun d _ => (d 0, d 1, d 2)) ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hd
    have h0 := hd.1 0; have h1 := hd.1 1; have h2 := hd.1 2; have h3 := hd.1 3
    have hc0 : (![A, 2 * A + D, 2 * A + D, 2 * A + D] : Fin 4 → ℕ) 0 = A := rfl
    have hc1 : (![A, 2 * A + D, 2 * A + D, 2 * A + D] : Fin 4 → ℕ) 1 = 2 * A + D := rfl
    have hc2 : (![A, 2 * A + D, 2 * A + D, 2 * A + D] : Fin 4 → ℕ) 2 = 2 * A + D := rfl
    have hc3 : (![A, 2 * A + D, 2 * A + D, 2 * A + D] : Fin 4 → ℕ) 3 = 2 * A + D := rfl
    rw [hc0] at h0; rw [hc1] at h1; rw [hc2] at h2; rw [hc3] at h3
    rw [mem_f1Dom]; omega
  · intro d1 hd1 d2 hd2 hEq
    simp only [Finset.mem_filter, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one] at hd1 hd2
    have h0 : d1 0 = d2 0 := congrArg Prod.fst hEq
    have h1 : d1 1 = d2 1 := congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) hEq
    have h2 : d1 2 = d2 2 := congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) hEq
    funext i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · change d1 3 = d2 3; omega
  · rintro ⟨a, b, c⟩ hp
    rw [mem_f1Dom] at hp
    refine ⟨![a, b, c, 3 * A + D - a - b - c], ?_, rfl⟩
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨fun j => ?_, by change a + b + c + (3 * A + D - a - b - c) = A + (2 * A + D); omega⟩
    fin_cases j
    · change a < A + 1; omega
    · change b < 2 * A + D + 1; omega
    · change c < 2 * A + D + 1; omega
    · change 3 * A + D - a - b - c < 2 * A + D + 1; omega
  · intro d hd
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hd
    have h0 := hd.1 0; have h1 := hd.1 1; have h2 := hd.1 2; have h3 := hd.1 3
    have hc0 : (![A, 2 * A + D, 2 * A + D, 2 * A + D] : Fin 4 → ℕ) 0 = A := rfl
    have hc1 : (![A, 2 * A + D, 2 * A + D, 2 * A + D] : Fin 4 → ℕ) 1 = 2 * A + D := rfl
    have hc2 : (![A, 2 * A + D, 2 * A + D, 2 * A + D] : Fin 4 → ℕ) 2 = 2 * A + D := rfl
    have hc3 : (![A, 2 * A + D, 2 * A + D, 2 * A + D] : Fin 4 → ℕ) 3 = 2 * A + D := rfl
    rw [hc0] at h0; rw [hc1] at h1; rw [hc2] at h2; rw [hc3] at h3
    have hp : (d 0, d 1, d 2) ∈ f1Dom A D := mem_f1Dom.mpr (by omega)
    rw [N24_eq_N24Fast, N24_eq_N24Fast]
    have hd3 : (d 3 : ℤ) = 3 * (A : ℤ) + D - d 0 - d 1 - d 2 := by omega
    have hs0 : ((A - d 0 : ℕ) : ℤ) = (A : ℤ) - d 0 := by omega
    have hs1 : ((2 * A + D - d 1 : ℕ) : ℤ) = 2 * (A : ℤ) + D - d 1 := by omega
    have hs2 : ((2 * A + D - d 2 : ℕ) : ℤ) = 2 * (A : ℤ) + D - d 2 := by omega
    have hs3 : ((2 * A + D - d 3 : ℕ) : ℤ) = (d 0 : ℤ) + d 1 + d 2 - A := by omega
    have hBcast : ((2 * A + D : ℕ) : ℤ) = 2 * (A : ℤ) + D := by omega
    rw [hc0, hc1, hc2, hc3, hBcast, hd3, hs0, hs1, hs2, hs3,
      f1Top_eq_N24Fast A D (d 0) (d 1) (d 2) hp, f1Bot_eq_N24Fast A D (d 0) (d 1) (d 2) hp]

-- S3 symmetries on f1Dom A D (generated by swap b↔c and swap c↔d)
private lemma f1_swap_bc (A D : ℕ) (g : ℕ → ℕ → ℕ → ℚ) :
    (∑ p ∈ f1Dom A D, g p.1 p.2.1 p.2.2) = ∑ p ∈ f1Dom A D, g p.1 p.2.2 p.2.1 := by
  refine Finset.sum_bij (fun p _ => (p.1, p.2.2, p.2.1)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b, c⟩ hp; rw [mem_f1Dom] at hp ⊢; dsimp only; omega
  · rintro ⟨a1, b1, c1⟩ _ ⟨a2, b2, c2⟩ _ h; dsimp only at h
    rcases Prod.mk.inj h with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; rfl
  · rintro ⟨a, b, c⟩ hq; rw [mem_f1Dom] at hq; exact ⟨(a, c, b), mem_f1Dom.mpr (by omega), rfl⟩
  · intro _ _; rfl

private lemma f1_swap_cd (A D : ℕ) (g : ℕ → ℕ → ℕ → ℚ) :
    (∑ p ∈ f1Dom A D, g p.1 p.2.1 p.2.2) = ∑ p ∈ f1Dom A D, g p.1 p.2.1 (3 * A + D - p.1 - p.2.1 - p.2.2) := by
  refine Finset.sum_bij (fun p _ => (p.1, p.2.1, 3 * A + D - p.1 - p.2.1 - p.2.2)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b, c⟩ hp; rw [mem_f1Dom] at hp ⊢; dsimp only; omega
  · rintro ⟨a1, b1, c1⟩ h1 ⟨a2, b2, c2⟩ h2 h
    rw [mem_f1Dom] at h1 h2; dsimp only at h
    rcases Prod.mk.inj h with ⟨rfl, h'⟩; rcases Prod.mk.inj h' with ⟨rfl, hc⟩
    exact Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))
  · rintro ⟨a, b, c⟩ hq; rw [mem_f1Dom] at hq
    refine ⟨(a, b, 3 * A + D - a - b - c), mem_f1Dom.mpr (by omega), ?_⟩
    exact Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))
  · rintro ⟨a, b, c⟩ hp; rw [mem_f1Dom] at hp; dsimp only; congr 1; omega

-- 12 domain polynomiality lemmas for f1 (all 2-param box3Set!)
private lemma isPoly_f1_ab_le {g : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ}
    (hg : IsPoly 5 6 (fun x => g (x 0) (x 1) (x 2) (x 3) (x 4))) :
    IsPoly 2 9 (fun x => ∑ p ∈ (f1Dom (x 0) (x 1)).filter (fun p => p.1 + p.2.1 ≤ x 0),
      g (x 0) (x 1) p.1 p.2.1 p.2.2) := by
  have hdom : ∀ A D, (f1Dom A D).filter (fun p => p.1 + p.2.1 ≤ A) = f1Box1 A D := by
    intro A D; ext ⟨a, b, c⟩; simp only [Finset.mem_filter, mem_f1Dom, f1Box1, mem_box3Set]; omega
  simp_rw [hdom]
  exact isPoly_box3_2 (fun _ _ => 0) (fun A _ => A) (fun _ _ _ => 0) (fun A _ a => A - a)
    (fun A _ a b => A - a - b) (fun A D _ _ => 2 * A + D)
    (isPolyOn_lin _ _ (isPoly_lin2 0 0 0) (fun _ _ => by simp))
    (isPolyOn_lin _ _ (isPoly_lin2 0 1 0) (fun _ _ => by simp)) (fun _ _ => by omega)
    (isPolyOn_lin _ _ (isPoly_lin3 0 0 0 0) (fun _ _ => by simp))
    (isPolyOn_lin _ _ (isPoly_lin3 0 (-1) 1 0) (fun y hy => by rw [Nat.cast_sub hy.2]; ring)) (fun _ _ _ _ _ => by omega)
    (isPolyOn_lin _ _ (isPoly_lin4 0 (-1) (-1) 1 0) (fun y hy => by
      have h1 : y 1 ≤ y 2 := hy.2.1; have h2 : y 0 ≤ y 2 - y 1 := hy.2.2.2
      rw [Nat.cast_sub h2, Nat.cast_sub h1]; ring))
    (isPolyOn_lin _ _ (isPoly_lin4 0 0 0 2 1) (fun _ _ => by push_cast; ring))
    (fun _ _ _ _ _ _ _ _ => by omega) hg

private lemma isPoly_f1_ab_ge {g : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ}
    (hg : IsPoly 5 6 (fun x => g (x 0) (x 1) (x 2) (x 3) (x 4))) :
    IsPoly 2 9 (fun x => ∑ p ∈ (f1Dom (x 0) (x 1)).filter (fun p => x 0 ≤ p.1 + p.2.1),
      g (x 0) (x 1) p.1 p.2.1 p.2.2) := by
  have hdom : ∀ A D, (f1Dom A D).filter (fun p => A ≤ p.1 + p.2.1) =
      box3Set 0 A (fun a => A - a) (fun _ => 2 * A + D) (fun _ _ => 0) (fun a b => 3 * A + D - a - b) := by
    intro A D; ext ⟨a, b, c⟩; simp only [Finset.mem_filter, mem_f1Dom, mem_box3Set]; omega
  simp_rw [hdom]
  exact isPoly_box3_2 (fun _ _ => 0) (fun A _ => A) (fun A _ a => A - a) (fun A D _ => 2 * A + D)
    (fun _ _ _ _ => 0) (fun A D a b => 3 * A + D - a - b)
    (isPolyOn_lin _ _ (isPoly_lin2 0 0 0) (fun _ _ => by simp))
    (isPolyOn_lin _ _ (isPoly_lin2 0 1 0) (fun _ _ => by simp)) (fun _ _ => by omega)
    (isPolyOn_lin _ _ (isPoly_lin3 0 (-1) 1 0) (fun y hy => by rw [Nat.cast_sub hy.2]; ring))
    (isPolyOn_lin _ _ (isPoly_lin3 0 0 2 1) (fun _ _ => by push_cast; ring)) (fun _ _ _ _ _ => by omega)
    (isPolyOn_lin _ _ (isPoly_lin4 0 0 0 0 0) (fun _ _ => by simp))
    (isPolyOn_lin _ _ (isPoly_lin4 0 (-1) (-1) 3 1) (fun y hy => by
      have h1 : y 1 ≤ 3 * y 2 + y 3 := by omega
      have h2 : y 0 ≤ 3 * y 2 + y 3 - y 1 := by omega
      rw [Nat.cast_sub h2, Nat.cast_sub h1]; push_cast; ring))
    (fun _ _ _ _ _ _ _ _ => by omega) hg

private lemma isPoly_f1_base {g : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ}
    (hg : IsPoly 5 6 (fun x => g (x 0) (x 1) (x 2) (x 3) (x 4))) :
    IsPoly 2 9 (fun x => ∑ p ∈ f1Dom (x 0) (x 1), g (x 0) (x 1) p.1 p.2.1 p.2.2) := by
  have h1 : IsPoly 2 9 (fun x => ∑ p ∈ f1Box1 (x 0) (x 1), g (x 0) (x 1) p.1 p.2.1 p.2.2) := by
    have h := isPoly_f1_ab_le hg
    have hdom : ∀ A D, (f1Dom A D).filter (fun p => p.1 + p.2.1 ≤ A) = f1Box1 A D := by
      intro A D; ext ⟨a, b, c⟩; simp only [Finset.mem_filter, mem_f1Dom, f1Box1, mem_box3Set]; omega
    exact h.congr (fun x => by rw [hdom])
  have h2 : IsPoly 2 9 (fun x => ∑ p ∈ f1Box2 (x 0) (x 1), g (x 0) (x 1) p.1 p.2.1 p.2.2) :=
    isPoly_box3_2 (fun _ _ => 0) (fun A _ => A) (fun A _ a => A - a + 1) (fun A D _ => 2 * A + D)
      (fun _ _ _ _ => 0) (fun A D a b => 3 * A + D - a - b)
      (isPolyOn_lin _ _ (isPoly_lin2 0 0 0) (fun _ _ => by simp))
      (isPolyOn_lin _ _ (isPoly_lin2 0 1 0) (fun _ _ => by simp)) (fun _ _ => by omega)
      (isPolyOn_lin _ _ (isPoly_lin3 1 (-1) 1 0) (fun y hy => by rw [Nat.cast_add, Nat.cast_sub hy.2]; push_cast; ring))
      (isPolyOn_lin _ _ (isPoly_lin3 0 0 2 1) (fun _ _ => by push_cast; ring)) (fun _ _ _ _ _ => by omega)
      (isPolyOn_lin _ _ (isPoly_lin4 0 0 0 0 0) (fun _ _ => by simp))
      (isPolyOn_lin _ _ (isPoly_lin4 0 (-1) (-1) 3 1) (fun y hy => by
        have h1 : y 1 ≤ 3 * y 2 + y 3 := by omega
        have h2 : y 0 ≤ 3 * y 2 + y 3 - y 1 := by omega
        rw [Nat.cast_sub h2, Nat.cast_sub h1]; push_cast; ring))
      (fun _ _ _ _ _ _ _ _ => by omega) hg
  exact (h1.add h2).congr (fun x => (Finset.sum_union (f1Box_disj (x 0) (x 1))).symm)

private lemma isPoly_f1_b_le {g : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ}
    (hg : IsPoly 5 6 (fun x => g (x 0) (x 1) (x 2) (x 3) (x 4))) :
    IsPoly 2 9 (fun x => ∑ p ∈ (f1Dom (x 0) (x 1)).filter (fun p => p.2.1 ≤ x 0),
      g (x 0) (x 1) p.1 p.2.1 p.2.2) := by
  let B2 (A D : ℕ) := box3Set 0 A (fun a => A - a + 1) (fun _ => A) (fun _ _ => 0) (fun a b => 3 * A + D - a - b)
  have hdisj : ∀ A D, Disjoint (f1Box1 A D) (B2 A D) := fun A D => by
    rw [Finset.disjoint_left]; rintro ⟨a, b, c⟩ h1 h2; simp only [f1Box1, B2, mem_box3Set] at h1 h2; omega
  have hdom : ∀ A D, (f1Dom A D).filter (fun p => p.2.1 ≤ A) = f1Box1 A D ∪ B2 A D := by
    intro A D; ext ⟨a, b, c⟩; simp only [Finset.mem_filter, Finset.mem_union, mem_f1Dom, f1Box1, B2, mem_box3Set]; omega
  have h1 : IsPoly 2 9 (fun x => ∑ p ∈ f1Box1 (x 0) (x 1), g (x 0) (x 1) p.1 p.2.1 p.2.2) := by
    have h := isPoly_f1_ab_le hg
    have hd : ∀ A D, (f1Dom A D).filter (fun p => p.1 + p.2.1 ≤ A) = f1Box1 A D := by
      intro A D; ext ⟨a, b, c⟩; simp only [Finset.mem_filter, mem_f1Dom, f1Box1, mem_box3Set]; omega
    exact h.congr (fun x => by rw [hd])
  have h2 : IsPoly 2 9 (fun x => ∑ p ∈ B2 (x 0) (x 1), g (x 0) (x 1) p.1 p.2.1 p.2.2) :=
    isPoly_box3_2 (fun _ _ => 0) (fun A _ => A) (fun A _ a => A - a + 1) (fun A _ _ => A)
      (fun _ _ _ _ => 0) (fun A D a b => 3 * A + D - a - b)
      (isPolyOn_lin _ _ (isPoly_lin2 0 0 0) (fun _ _ => by simp))
      (isPolyOn_lin _ _ (isPoly_lin2 0 1 0) (fun _ _ => by simp)) (fun _ _ => by omega)
      (isPolyOn_lin _ _ (isPoly_lin3 1 (-1) 1 0) (fun y hy => by rw [Nat.cast_add, Nat.cast_sub hy.2]; push_cast; ring))
      (isPolyOn_lin _ _ (isPoly_lin3 0 0 1 0) (fun _ _ => by simp)) (fun _ _ _ _ _ => by omega)
      (isPolyOn_lin _ _ (isPoly_lin4 0 0 0 0 0) (fun _ _ => by simp))
      (isPolyOn_lin _ _ (isPoly_lin4 0 (-1) (-1) 3 1) (fun y hy => by
        have h1 : y 1 ≤ 3 * y 2 + y 3 := by omega
        have h2 : y 0 ≤ 3 * y 2 + y 3 - y 1 := by omega
        rw [Nat.cast_sub h2, Nat.cast_sub h1]; push_cast; ring))
      (fun _ _ _ _ _ _ _ _ => by omega) hg
  exact (h1.add h2).congr (fun x => by rw [hdom, Finset.sum_union (hdisj _ _)])

private lemma isPoly_f1_bc_le_ab_le {g : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ}
    (hg : IsPoly 5 6 (fun x => g (x 0) (x 1) (x 2) (x 3) (x 4))) :
    IsPoly 2 9 (fun x => ∑ p ∈ (f1Dom (x 0) (x 1)).filter (fun p => p.2.1 + p.2.2 ≤ x 0 ∧ p.1 + p.2.1 ≤ x 0),
      g (x 0) (x 1) p.1 p.2.1 p.2.2) := by
  have hdom : ∀ A D, (f1Dom A D).filter (fun p => p.2.1 + p.2.2 ≤ A ∧ p.1 + p.2.1 ≤ A) =
      box3Set 0 A (fun _ => 0) (fun a => A - a) (fun a b => A - a - b) (fun _ b => A - b) := by
    intro A D; ext ⟨a, b, c⟩; simp only [Finset.mem_filter, mem_f1Dom, mem_box3Set]; omega
  simp_rw [hdom]
  exact isPoly_box3_2 (fun _ _ => 0) (fun A _ => A) (fun _ _ _ => 0) (fun A _ a => A - a)
    (fun A _ a b => A - a - b) (fun A _ _ b => A - b)
    (isPolyOn_lin _ _ (isPoly_lin2 0 0 0) (fun _ _ => by simp))
    (isPolyOn_lin _ _ (isPoly_lin2 0 1 0) (fun _ _ => by simp)) (fun _ _ => by omega)
    (isPolyOn_lin _ _ (isPoly_lin3 0 0 0 0) (fun _ _ => by simp))
    (isPolyOn_lin _ _ (isPoly_lin3 0 (-1) 1 0) (fun y hy => by rw [Nat.cast_sub hy.2]; ring)) (fun _ _ _ _ _ => by omega)
    (isPolyOn_lin _ _ (isPoly_lin4 0 (-1) (-1) 1 0) (fun y hy => by
      have h1 : y 1 ≤ y 2 := hy.2.1; have h2 : y 0 ≤ y 2 - y 1 := hy.2.2.2
      rw [Nat.cast_sub h2, Nat.cast_sub h1]; ring))
    (isPolyOn_lin _ _ (isPoly_lin4 0 (-1) 0 1 0) (fun y hy => by
      have h : y 0 ≤ y 2 := by omega
      rw [Nat.cast_sub h]; ring))
    (fun _ _ _ _ _ _ _ _ => by omega) hg

private lemma isPoly_f1_bc_le {g : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ}
    (hg : IsPoly 5 6 (fun x => g (x 0) (x 1) (x 2) (x 3) (x 4))) :
    IsPoly 2 9 (fun x => ∑ p ∈ (f1Dom (x 0) (x 1)).filter (fun p => p.2.1 + p.2.2 ≤ x 0),
      g (x 0) (x 1) p.1 p.2.1 p.2.2) := by
  let B1 (A : ℕ) := box3Set 0 A (fun _ => 0) (fun a => A - a) (fun a b => A - a - b) (fun _ b => A - b)
  let B2 (A : ℕ) := box3Set 0 A (fun a => A - a + 1) (fun _ => A) (fun _ _ => 0) (fun _ b => A - b)
  have hdisj : ∀ A, Disjoint (B1 A) (B2 A) := fun A => by
    rw [Finset.disjoint_left]; rintro ⟨a, b, c⟩ h1 h2; simp only [B1, B2, mem_box3Set] at h1 h2; omega
  have hdom : ∀ A D, (f1Dom A D).filter (fun p => p.2.1 + p.2.2 ≤ A) = B1 A ∪ B2 A := by
    intro A D; ext ⟨a, b, c⟩; simp only [Finset.mem_filter, Finset.mem_union, mem_f1Dom, B1, B2, mem_box3Set]; omega
  have h1 : IsPoly 2 9 (fun x => ∑ p ∈ B1 (x 0), g (x 0) (x 1) p.1 p.2.1 p.2.2) := by
    have h := isPoly_f1_bc_le_ab_le hg
    have hd : ∀ A D, (f1Dom A D).filter (fun p => p.2.1 + p.2.2 ≤ A ∧ p.1 + p.2.1 ≤ A) = B1 A := by
      intro A D; ext ⟨a, b, c⟩; simp only [Finset.mem_filter, mem_f1Dom, B1, mem_box3Set]; omega
    exact h.congr (fun x => by rw [hd])
  have h2 : IsPoly 2 9 (fun x => ∑ p ∈ B2 (x 0), g (x 0) (x 1) p.1 p.2.1 p.2.2) :=
    isPoly_box3_2 (fun _ _ => 0) (fun A _ => A) (fun A _ a => A - a + 1) (fun A _ _ => A)
      (fun _ _ _ _ => 0) (fun A _ _ b => A - b)
      (isPolyOn_lin _ _ (isPoly_lin2 0 0 0) (fun _ _ => by simp))
      (isPolyOn_lin _ _ (isPoly_lin2 0 1 0) (fun _ _ => by simp)) (fun _ _ => by omega)
      (isPolyOn_lin _ _ (isPoly_lin3 1 (-1) 1 0) (fun y hy => by rw [Nat.cast_add, Nat.cast_sub hy.2]; push_cast; ring))
      (isPolyOn_lin _ _ (isPoly_lin3 0 0 1 0) (fun _ _ => by simp)) (fun _ _ _ _ _ => by omega)
      (isPolyOn_lin _ _ (isPoly_lin4 0 0 0 0 0) (fun _ _ => by simp))
      (isPolyOn_lin _ _ (isPoly_lin4 0 (-1) 0 1 0) (fun y hy => by
        have h : y 0 ≤ y 2 := by omega
        rw [Nat.cast_sub h]; ring))
      (fun _ _ _ _ _ _ _ _ => by omega) hg
  exact (h1.add h2).congr (fun x => by rw [hdom, Finset.sum_union (hdisj _)])

private lemma isPoly_f1_b_le_ab_ge {g : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ}
    (hg : IsPoly 5 6 (fun x => g (x 0) (x 1) (x 2) (x 3) (x 4))) :
    IsPoly 2 9 (fun x => ∑ p ∈ (f1Dom (x 0) (x 1)).filter (fun p => p.2.1 ≤ x 0 ∧ x 0 ≤ p.1 + p.2.1),
      g (x 0) (x 1) p.1 p.2.1 p.2.2) := by
  have hdom : ∀ A D, (f1Dom A D).filter (fun p => p.2.1 ≤ A ∧ A ≤ p.1 + p.2.1) =
      box3Set 0 A (fun a => A - a) (fun _ => A) (fun _ _ => 0) (fun a b => 3 * A + D - a - b) := by
    intro A D; ext ⟨a, b, c⟩; simp only [Finset.mem_filter, mem_f1Dom, mem_box3Set]; omega
  simp_rw [hdom]
  exact isPoly_box3_2 (fun _ _ => 0) (fun A _ => A) (fun A _ a => A - a) (fun A _ _ => A)
    (fun _ _ _ _ => 0) (fun A D a b => 3 * A + D - a - b)
    (isPolyOn_lin _ _ (isPoly_lin2 0 0 0) (fun _ _ => by simp))
    (isPolyOn_lin _ _ (isPoly_lin2 0 1 0) (fun _ _ => by simp)) (fun _ _ => by omega)
    (isPolyOn_lin _ _ (isPoly_lin3 0 (-1) 1 0) (fun y hy => by rw [Nat.cast_sub hy.2]; ring))
    (isPolyOn_lin _ _ (isPoly_lin3 0 0 1 0) (fun _ _ => by simp)) (fun _ _ _ _ _ => by omega)
    (isPolyOn_lin _ _ (isPoly_lin4 0 0 0 0 0) (fun _ _ => by simp))
    (isPolyOn_lin _ _ (isPoly_lin4 0 (-1) (-1) 3 1) (fun y hy => by
      have h1 : y 1 ≤ 3 * y 2 + y 3 := by omega
      have h2 : y 0 ≤ 3 * y 2 + y 3 - y 1 := by omega
      rw [Nat.cast_sub h2, Nat.cast_sub h1]; push_cast; ring))
    (fun _ _ _ _ _ _ _ _ => by omega) hg

private lemma isPoly_f1_ab_le_ac_ge {g : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ}
    (hg : IsPoly 5 6 (fun x => g (x 0) (x 1) (x 2) (x 3) (x 4))) :
    IsPoly 2 9 (fun x => ∑ p ∈ (f1Dom (x 0) (x 1)).filter (fun p => p.1 + p.2.1 ≤ x 0 ∧ x 0 ≤ p.1 + p.2.2),
      g (x 0) (x 1) p.1 p.2.1 p.2.2) := by
  have hdom : ∀ A D, (f1Dom A D).filter (fun p => p.1 + p.2.1 ≤ A ∧ A ≤ p.1 + p.2.2) =
      box3Set 0 A (fun _ => 0) (fun a => A - a) (fun a _ => A - a) (fun _ _ => 2 * A + D) := by
    intro A D; ext ⟨a, b, c⟩; simp only [Finset.mem_filter, mem_f1Dom, mem_box3Set]; omega
  simp_rw [hdom]
  exact isPoly_box3_2 (fun _ _ => 0) (fun A _ => A) (fun _ _ _ => 0) (fun A _ a => A - a)
    (fun A _ a _ => A - a) (fun A D _ _ => 2 * A + D)
    (isPolyOn_lin _ _ (isPoly_lin2 0 0 0) (fun _ _ => by simp))
    (isPolyOn_lin _ _ (isPoly_lin2 0 1 0) (fun _ _ => by simp)) (fun _ _ => by omega)
    (isPolyOn_lin _ _ (isPoly_lin3 0 0 0 0) (fun _ _ => by simp))
    (isPolyOn_lin _ _ (isPoly_lin3 0 (-1) 1 0) (fun y hy => by rw [Nat.cast_sub hy.2]; ring)) (fun _ _ _ _ _ => by omega)
    (isPolyOn_lin _ _ (isPoly_lin4 0 0 (-1) 1 0) (fun y hy => by rw [Nat.cast_sub hy.2.1]; ring))
    (isPolyOn_lin _ _ (isPoly_lin4 0 0 0 2 1) (fun _ _ => by push_cast; ring))
    (fun _ _ _ _ _ _ _ _ => by omega) hg

private lemma isPoly_f1_b_le_ac_ge {g : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ}
    (hg : IsPoly 5 6 (fun x => g (x 0) (x 1) (x 2) (x 3) (x 4))) :
    IsPoly 2 9 (fun x => ∑ p ∈ (f1Dom (x 0) (x 1)).filter (fun p => p.2.1 ≤ x 0 ∧ x 0 ≤ p.1 + p.2.2),
      g (x 0) (x 1) p.1 p.2.1 p.2.2) := by
  let B1 (A D : ℕ) := box3Set 0 A (fun _ => 0) (fun a => A - a) (fun a _ => A - a) (fun _ _ => 2 * A + D)
  let B2 (A D : ℕ) := box3Set 0 A (fun a => A - a + 1) (fun _ => A) (fun a _ => A - a) (fun a b => 3 * A + D - a - b)
  have hdisj : ∀ A D, Disjoint (B1 A D) (B2 A D) := fun A D => by
    rw [Finset.disjoint_left]; rintro ⟨a, b, c⟩ h1 h2; simp only [B1, B2, mem_box3Set] at h1 h2; omega
  have hdom : ∀ A D, (f1Dom A D).filter (fun p => p.2.1 ≤ A ∧ A ≤ p.1 + p.2.2) = B1 A D ∪ B2 A D := by
    intro A D; ext ⟨a, b, c⟩; simp only [Finset.mem_filter, Finset.mem_union, mem_f1Dom, B1, B2, mem_box3Set]; omega
  have h1 : IsPoly 2 9 (fun x => ∑ p ∈ B1 (x 0) (x 1), g (x 0) (x 1) p.1 p.2.1 p.2.2) := by
    have h := isPoly_f1_ab_le_ac_ge hg
    have hd : ∀ A D, (f1Dom A D).filter (fun p => p.1 + p.2.1 ≤ A ∧ A ≤ p.1 + p.2.2) = B1 A D := by
      intro A D; ext ⟨a, b, c⟩; simp only [Finset.mem_filter, mem_f1Dom, B1, mem_box3Set]; omega
    exact h.congr (fun x => by rw [hd])
  have h2 : IsPoly 2 9 (fun x => ∑ p ∈ B2 (x 0) (x 1), g (x 0) (x 1) p.1 p.2.1 p.2.2) :=
    isPoly_box3_2 (fun _ _ => 0) (fun A _ => A) (fun A _ a => A - a + 1) (fun A _ _ => A)
      (fun A _ a _ => A - a) (fun A D a b => 3 * A + D - a - b)
      (isPolyOn_lin _ _ (isPoly_lin2 0 0 0) (fun _ _ => by simp))
      (isPolyOn_lin _ _ (isPoly_lin2 0 1 0) (fun _ _ => by simp)) (fun _ _ => by omega)
      (isPolyOn_lin _ _ (isPoly_lin3 1 (-1) 1 0) (fun y hy => by rw [Nat.cast_add, Nat.cast_sub hy.2]; push_cast; ring))
      (isPolyOn_lin _ _ (isPoly_lin3 0 0 1 0) (fun _ _ => by simp)) (fun _ _ _ _ _ => by omega)
      (isPolyOn_lin _ _ (isPoly_lin4 0 0 (-1) 1 0) (fun y hy => by rw [Nat.cast_sub hy.2.1]; ring))
      (isPolyOn_lin _ _ (isPoly_lin4 0 (-1) (-1) 3 1) (fun y hy => by
        have h1 : y 1 ≤ 3 * y 2 + y 3 := by omega
        have h2 : y 0 ≤ 3 * y 2 + y 3 - y 1 := by omega
        rw [Nat.cast_sub h2, Nat.cast_sub h1]; push_cast; ring))
      (fun _ _ _ _ _ _ _ _ => by omega) hg
  exact (h1.add h2).congr (fun x => by rw [hdom, Finset.sum_union (hdisj _ _)])

private lemma isPoly_f1_bc_le_ab_ge {g : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ}
    (hg : IsPoly 5 6 (fun x => g (x 0) (x 1) (x 2) (x 3) (x 4))) :
    IsPoly 2 9 (fun x => ∑ p ∈ (f1Dom (x 0) (x 1)).filter (fun p => p.2.1 + p.2.2 ≤ x 0 ∧ x 0 ≤ p.1 + p.2.1),
      g (x 0) (x 1) p.1 p.2.1 p.2.2) := by
  have hdom : ∀ A D, (f1Dom A D).filter (fun p => p.2.1 + p.2.2 ≤ A ∧ A ≤ p.1 + p.2.1) =
      box3Set 0 A (fun a => A - a) (fun _ => A) (fun _ _ => 0) (fun _ b => A - b) := by
    intro A D; ext ⟨a, b, c⟩; simp only [Finset.mem_filter, mem_f1Dom, mem_box3Set]; omega
  simp_rw [hdom]
  exact isPoly_box3_2 (fun _ _ => 0) (fun A _ => A) (fun A _ a => A - a) (fun A _ _ => A)
    (fun _ _ _ _ => 0) (fun A _ _ b => A - b)
    (isPolyOn_lin _ _ (isPoly_lin2 0 0 0) (fun _ _ => by simp))
    (isPolyOn_lin _ _ (isPoly_lin2 0 1 0) (fun _ _ => by simp)) (fun _ _ => by omega)
    (isPolyOn_lin _ _ (isPoly_lin3 0 (-1) 1 0) (fun y hy => by rw [Nat.cast_sub hy.2]; ring))
    (isPolyOn_lin _ _ (isPoly_lin3 0 0 1 0) (fun _ _ => by simp)) (fun _ _ _ _ _ => by omega)
    (isPolyOn_lin _ _ (isPoly_lin4 0 0 0 0 0) (fun _ _ => by simp))
    (isPolyOn_lin _ _ (isPoly_lin4 0 (-1) 0 1 0) (fun y hy => by
      have h : y 0 ≤ y 2 := by omega
      rw [Nat.cast_sub h]; ring))
    (fun _ _ _ _ _ _ _ _ => by omega) hg

private lemma isPoly_f1_ab_le_ac_le {g : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ}
    (hg : IsPoly 5 6 (fun x => g (x 0) (x 1) (x 2) (x 3) (x 4))) :
    IsPoly 2 9 (fun x => ∑ p ∈ (f1Dom (x 0) (x 1)).filter (fun p => p.1 + p.2.1 ≤ x 0 ∧ p.1 + p.2.2 ≤ x 0),
      g (x 0) (x 1) p.1 p.2.1 p.2.2) := by
  have hdom : ∀ A D, (f1Dom A D).filter (fun p => p.1 + p.2.1 ≤ A ∧ p.1 + p.2.2 ≤ A) =
      box3Set 0 A (fun _ => 0) (fun a => A - a) (fun a b => A - a - b) (fun a _ => A - a) := by
    intro A D; ext ⟨a, b, c⟩; simp only [Finset.mem_filter, mem_f1Dom, mem_box3Set]; omega
  simp_rw [hdom]
  exact isPoly_box3_2 (fun _ _ => 0) (fun A _ => A) (fun _ _ _ => 0) (fun A _ a => A - a)
    (fun A _ a b => A - a - b) (fun A _ a _ => A - a)
    (isPolyOn_lin _ _ (isPoly_lin2 0 0 0) (fun _ _ => by simp))
    (isPolyOn_lin _ _ (isPoly_lin2 0 1 0) (fun _ _ => by simp)) (fun _ _ => by omega)
    (isPolyOn_lin _ _ (isPoly_lin3 0 0 0 0) (fun _ _ => by simp))
    (isPolyOn_lin _ _ (isPoly_lin3 0 (-1) 1 0) (fun y hy => by rw [Nat.cast_sub hy.2]; ring)) (fun _ _ _ _ _ => by omega)
    (isPolyOn_lin _ _ (isPoly_lin4 0 (-1) (-1) 1 0) (fun y hy => by
      have h1 : y 1 ≤ y 2 := hy.2.1; have h2 : y 0 ≤ y 2 - y 1 := hy.2.2.2
      rw [Nat.cast_sub h2, Nat.cast_sub h1]; ring))
    (isPolyOn_lin _ _ (isPoly_lin4 0 0 (-1) 1 0) (fun y hy => by rw [Nat.cast_sub hy.2.1]; ring))
    (fun _ _ _ _ _ _ _ _ => by omega) hg

private lemma isPoly_f1_b_le_ac_le {g : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ}
    (hg : IsPoly 5 6 (fun x => g (x 0) (x 1) (x 2) (x 3) (x 4))) :
    IsPoly 2 9 (fun x => ∑ p ∈ (f1Dom (x 0) (x 1)).filter (fun p => p.2.1 ≤ x 0 ∧ p.1 + p.2.2 ≤ x 0),
      g (x 0) (x 1) p.1 p.2.1 p.2.2) := by
  let B1 (A : ℕ) := box3Set 0 A (fun _ => 0) (fun a => A - a) (fun a b => A - a - b) (fun a _ => A - a)
  let B2 (A : ℕ) := box3Set 0 A (fun a => A - a + 1) (fun _ => A) (fun _ _ => 0) (fun a _ => A - a)
  have hdisj : ∀ A, Disjoint (B1 A) (B2 A) := fun A => by
    rw [Finset.disjoint_left]; rintro ⟨a, b, c⟩ h1 h2; simp only [B1, B2, mem_box3Set] at h1 h2; omega
  have hdom : ∀ A D, (f1Dom A D).filter (fun p => p.2.1 ≤ A ∧ p.1 + p.2.2 ≤ A) = B1 A ∪ B2 A := by
    intro A D; ext ⟨a, b, c⟩; simp only [Finset.mem_filter, Finset.mem_union, mem_f1Dom, B1, B2, mem_box3Set]; omega
  have h1 : IsPoly 2 9 (fun x => ∑ p ∈ B1 (x 0), g (x 0) (x 1) p.1 p.2.1 p.2.2) := by
    have h := isPoly_f1_ab_le_ac_le hg
    have hd : ∀ A D, (f1Dom A D).filter (fun p => p.1 + p.2.1 ≤ A ∧ p.1 + p.2.2 ≤ A) = B1 A := by
      intro A D; ext ⟨a, b, c⟩; simp only [Finset.mem_filter, mem_f1Dom, B1, mem_box3Set]; omega
    exact h.congr (fun x => by rw [hd])
  have h2 : IsPoly 2 9 (fun x => ∑ p ∈ B2 (x 0), g (x 0) (x 1) p.1 p.2.1 p.2.2) :=
    isPoly_box3_2 (fun _ _ => 0) (fun A _ => A) (fun A _ a => A - a + 1) (fun A _ _ => A)
      (fun _ _ _ _ => 0) (fun A _ a _ => A - a)
      (isPolyOn_lin _ _ (isPoly_lin2 0 0 0) (fun _ _ => by simp))
      (isPolyOn_lin _ _ (isPoly_lin2 0 1 0) (fun _ _ => by simp)) (fun _ _ => by omega)
      (isPolyOn_lin _ _ (isPoly_lin3 1 (-1) 1 0) (fun y hy => by rw [Nat.cast_add, Nat.cast_sub hy.2]; push_cast; ring))
      (isPolyOn_lin _ _ (isPoly_lin3 0 0 1 0) (fun _ _ => by simp)) (fun _ _ _ _ _ => by omega)
      (isPolyOn_lin _ _ (isPoly_lin4 0 0 0 0 0) (fun _ _ => by simp))
      (isPolyOn_lin _ _ (isPoly_lin4 0 0 (-1) 1 0) (fun y hy => by rw [Nat.cast_sub hy.2.1]; ring))
      (fun _ _ _ _ _ _ _ _ => by omega) hg
  exact (h1.add h2).congr (fun x => by rw [hdom, Finset.sum_union (hdisj _)])

/-- `f1TopFast` is `S₃`-invariant under `swap_bc` and `swap_cd`. -/
private lemma f1TopFast_swap_bc (A D a b c : ℕ) :
    (f1TopFast A D a c b : ℚ) = (f1TopFast A D a b c : ℚ) := by
  unfold f1TopFast; dsimp only; push_cast
  have hbc : c + b = b + c := Nat.add_comm c b
  have habc : a + c + b = a + b + c := by omega
  rw [hbc, habc]
  have e1 : (p3 ((A : ℤ) - 1 - (3 * (A : ℤ) + D - a - c - b)) : ℚ) =
      p3 ((A : ℤ) - 1 - (3 * (A : ℤ) + D - a - b - c)) := congrArg (fun z => (p3 z : ℚ)) (by ring)
  have e2 : (p3 ((A : ℤ) - 2 - a - (3 * (A : ℤ) + D - a - c - b)) : ℚ) =
      p3 ((A : ℤ) - 2 - a - (3 * (A : ℤ) + D - a - b - c)) := congrArg (fun z => (p3 z : ℚ)) (by ring)
  have e3 : (p3 ((A : ℤ) - 2 - c - b) : ℚ) = p3 ((A : ℤ) - 2 - b - c) := congrArg (fun z => (p3 z : ℚ)) (by ring)
  have e4 : (p3 ((A : ℤ) - 2 - c - (3 * (A : ℤ) + D - a - c - b)) : ℚ) =
      p3 ((A : ℤ) - 2 - c - (3 * (A : ℤ) + D - a - b - c)) := congrArg (fun z => (p3 z : ℚ)) (by ring)
  have e5 : (p3 ((A : ℤ) - 2 - b - (3 * (A : ℤ) + D - a - c - b)) : ℚ) =
      p3 ((A : ℤ) - 2 - b - (3 * (A : ℤ) + D - a - b - c)) := congrArg (fun z => (p3 z : ℚ)) (by ring)
  rw [e1, e2, e3, e4, e5]; ring

private lemma f1TopFast_swap_cd (A D a b c : ℕ) (hp : (a, b, c) ∈ f1Dom A D) :
    (f1TopFast A D a b (3 * A + D - a - b - c) : ℚ) = (f1TopFast A D a b c : ℚ) := by
  rw [mem_f1Dom] at hp
  unfold f1TopFast; dsimp only; push_cast
  have hd : ((3 * A + D - a - b - c : ℕ) : ℤ) = 3 * (A : ℤ) + D - a - b - c := by omega
  have h1 : (3 * A + D - a - b - c ≤ A) ↔ (2 * A + D ≤ a + b + c) := by omega
  have h2 : (2 * A + D ≤ a + b + (3 * A + D - a - b - c)) ↔ (c ≤ A) := by omega
  have h3 : (a + (3 * A + D - a - b - c) ≤ A) ↔ (2 * A + D ≤ b + c) := by omega
  have h4 : (2 * A + D ≤ b + (3 * A + D - a - b - c)) ↔ (a + c ≤ A) := by omega
  have h5 : (b + (3 * A + D - a - b - c) ≤ A) ↔ (2 * A + D ≤ a + c) := by omega
  have h6 : (2 * A + D ≤ a + (3 * A + D - a - b - c)) ↔ (b + c ≤ A) := by omega
  simp only [h1, h2, h3, h4, h5, h6, hd]
  have e1 : (p3 ((A : ℤ) - 1 - (3 * (A : ℤ) + D - a - b - (3 * (A : ℤ) + D - a - b - c))) : ℚ) =
      p3 ((A : ℤ) - 1 - c) := congrArg (fun z => (p3 z : ℚ)) (by ring)
  have e2 : (p3 ((A : ℤ) - 2 - a - (3 * (A : ℤ) + D - a - b - (3 * (A : ℤ) + D - a - b - c))) : ℚ) =
      p3 ((A : ℤ) - 2 - a - c) := congrArg (fun z => (p3 z : ℚ)) (by ring)
  have e3 : (p3 ((A : ℤ) - 2 - b - (3 * (A : ℤ) + D - a - b - (3 * (A : ℤ) + D - a - b - c))) : ℚ) =
      p3 ((A : ℤ) - 2 - b - c) := congrArg (fun z => (p3 z : ℚ)) (by ring)
  have e4 : (p3 ((A : ℤ) - 2 - (3 * (A : ℤ) + D - a - b - c) - (3 * (A : ℤ) + D - a - b - (3 * (A : ℤ) + D - a - b - c))) : ℚ) =
      p3 ((A : ℤ) - 2 - c - (3 * (A : ℤ) + D - a - b - c)) := congrArg (fun z => (p3 z : ℚ)) (by ring)
  rw [e1, e2, e3, e4]; ring

/-- `f1Fast A D` is a 2-variable polynomial of total degree `≤ 9` in `(A, D)`. -/
private lemma isPoly_f1Fast : IsPoly 2 9 (fun x => (f1Fast (x 0) (x 1) : ℚ)) := by
  let T0 (A a : ℕ) : ℚ := (p3 A : ℚ) - (p3 ((A : ℤ) - 1 - a) : ℚ)
  let B0 (A D a b c : ℕ) : ℚ :=
    (p3 (2 * (A : ℤ) + D) : ℚ) - (p3 ((A : ℤ) + D + a - 1) : ℚ) - (p3 ((b : ℤ) - 1) : ℚ) -
      (p3 ((c : ℤ) - 1) : ℚ) - (p3 (3 * (A : ℤ) + D - a - b - c - 1) : ℚ)
  have hT0p : IsPoly 5 3 (fun x => T0 (x 0) (x 2)) :=
    ((isPoly_p3_5 0 1 0 0 0 0).congr (fun x => by exact congrArg (fun z => (p3 z : ℚ)) (by ring))).sub
      ((isPoly_p3_5 (-1) 1 0 (-1) 0 0).congr (fun x => by exact congrArg (fun z => (p3 z : ℚ)) (by ring)))
  have hB0p : IsPoly 5 3 (fun x => B0 (x 0) (x 1) (x 2) (x 3) (x 4)) :=
    ((((isPoly_p3_5 0 2 1 0 0 0).congr (fun x => by exact congrArg (fun z => (p3 z : ℚ)) (by ring))).sub
      ((isPoly_p3_5 (-1) 1 1 1 0 0).congr (fun x => by exact congrArg (fun z => (p3 z : ℚ)) (by ring)))).sub
      ((isPoly_p3_5 (-1) 0 0 0 1 0).congr (fun x => by exact congrArg (fun z => (p3 z : ℚ)) (by ring)))).sub
      ((isPoly_p3_5 (-1) 0 0 0 0 1).congr (fun x => by exact congrArg (fun z => (p3 z : ℚ)) (by ring))) |>.sub
      ((isPoly_p3_5 (-1) 3 1 (-1) (-1) (-1)).congr (fun x => by exact congrArg (fun z => (p3 z : ℚ)) (by ring)))
  have hsb : IsPoly 5 3 (fun x => (p3 ((x 0 : ℤ) - 1 - x 3) : ℚ)) :=
    (isPoly_p3_5 (-1) 1 0 0 (-1) 0).congr (fun x => by exact congrArg (fun z => (p3 z : ℚ)) (by ring))
  have hpab_le : IsPoly 5 3 (fun x => (p3 ((x 0 : ℤ) - 2 - x 2 - x 3) : ℚ)) :=
    (isPoly_p3_5 (-2) 1 0 (-1) (-1) 0).congr (fun x => by exact congrArg (fun z => (p3 z : ℚ)) (by ring))
  have hpac_le : IsPoly 5 3 (fun x => (p3 ((x 0 : ℤ) - 2 - x 2 - x 4) : ℚ)) :=
    (isPoly_p3_5 (-2) 1 0 (-1) 0 (-1)).congr (fun x => by exact congrArg (fun z => (p3 z : ℚ)) (by ring))
  have hpbc_le : IsPoly 5 3 (fun x => (p3 ((x 0 : ℤ) - 2 - x 3 - x 4) : ℚ)) :=
    (isPoly_p3_5 (-2) 1 0 0 (-1) (-1)).congr (fun x => by exact congrArg (fun z => (p3 z : ℚ)) (by ring))
  have hpab_ge : IsPoly 5 3 (fun x => (p3 ((x 2 : ℤ) + x 3 - x 0 - 2) : ℚ)) :=
    (isPoly_p3_5 (-2) (-1) 0 1 1 0).congr (fun x => by exact congrArg (fun z => (p3 z : ℚ)) (by ring))
  have hpac_ge : IsPoly 5 3 (fun x => (p3 ((x 2 : ℤ) + x 4 - x 0 - 2) : ℚ)) :=
    (isPoly_p3_5 (-2) (-1) 0 1 0 1).congr (fun x => by exact congrArg (fun z => (p3 z : ℚ)) (by ring))
  have hpad_ge : IsPoly 5 3 (fun x => (p3 (2 * (x 0 : ℤ) + x 1 - x 3 - x 4 - 2) : ℚ)) :=
    (isPoly_p3_5 (-2) 2 1 0 (-1) (-1)).congr (fun x => by exact congrArg (fun z => (p3 z : ℚ)) (by ring))
  -- Build the 12 IsPoly 2 9 sums
  have hS1 := isPoly_f1_base (g := fun A D a b c => T0 A a * B0 A D a b c) (hT0p.mul hB0p)
  have hS2 := (isPoly_f1_b_le (g := fun A D a b c => (p3 ((A : ℤ) - 1 - b) : ℚ) * B0 A D a b c) (hsb.mul hB0p)).smul (-3)
  have hS3 := (isPoly_f1_ab_le (g := fun A D a b c =>
      (B0 A D a b c + T0 A a - (p3 ((A : ℤ) - 1 - b) : ℚ) + (p3 ((A : ℤ) - 2 - a - b) : ℚ)) *
        (p3 ((A : ℤ) - 2 - a - b) : ℚ))
    ((((hB0p.add hT0p).sub hsb).add hpab_le).mul hpab_le)).smul 3
  have hS4 := (isPoly_f1_bc_le (g := fun A D a b c =>
      (p3 ((A : ℤ) - 2 - b - c) : ℚ) * (B0 A D a b c + (p3 (2 * (A : ℤ) + D - b - c - 2) : ℚ)))
    (hpbc_le.mul (hB0p.add hpad_ge))).smul 3
  have hS5 := (isPoly_f1_ab_ge (g := fun A _ a b _ => T0 A a * (p3 ((a : ℤ) + b - A - 2) : ℚ))
    (hT0p.mul hpab_ge)).smul 3
  have hS6 := (isPoly_f1_b_le_ab_ge (g := fun A _ a b _ =>
      (p3 ((A : ℤ) - 1 - b) : ℚ) * (p3 ((a : ℤ) + b - A - 2) : ℚ)) (hsb.mul hpab_ge)).smul (-3)
  have hS7 := (isPoly_f1_b_le_ac_ge (g := fun A _ a b c =>
      (p3 ((A : ℤ) - 1 - b) : ℚ) * (p3 ((a : ℤ) + c - A - 2) : ℚ)) (hsb.mul hpac_ge)).smul (-6)
  have hS8 := (isPoly_f1_ab_le_ac_ge (g := fun A _ a b c =>
      (p3 ((A : ℤ) - 2 - a - b) : ℚ) * (p3 ((a : ℤ) + c - A - 2) : ℚ)) (hpab_le.mul hpac_ge)).smul 6
  have hS9 := (isPoly_f1_bc_le_ab_ge (g := fun A _ a b c =>
      (p3 ((A : ℤ) - 2 - b - c) : ℚ) * (p3 ((a : ℤ) + b - A - 2) : ℚ)) (hpbc_le.mul hpab_ge)).smul 6
  have hS10 := (isPoly_f1_b_le_ac_le (g := fun A _ a b c =>
      (p3 ((A : ℤ) - 1 - b) : ℚ) * (p3 ((A : ℤ) - 2 - a - c) : ℚ)) (hsb.mul hpac_le)).smul (-6)
  have hS11 := (isPoly_f1_ab_le_ac_le (g := fun A _ a b c =>
      (p3 ((A : ℤ) - 2 - a - c) : ℚ) * (p3 ((A : ℤ) - 2 - a - b) : ℚ)) (hpac_le.mul hpab_le)).smul 6
  have hS12 := (isPoly_f1_bc_le_ab_le (g := fun A _ a b c =>
      (p3 ((A : ℤ) - 2 - b - c) : ℚ) * (p3 ((A : ℤ) - 2 - a - b) : ℚ)) (hpbc_le.mul hpab_le)).smul 6
  refine (((((((((((hS1.add hS2).add hS3).add hS4).add hS5).add hS6).add hS7).add hS8).add hS9).add hS10).add hS11).add hS12).congr (fun x => ?_)
  set A := x 0; set D := x 1
  symm
  rw [f1Fast_eq_sum]; push_cast
  have hbot_split : ∀ p ∈ f1Dom A D, (f1BotFast A D p.1 p.2.1 p.2.2 : ℚ) =
      B0 A D p.1 p.2.1 p.2.2 +
      (if A ≤ p.1 + p.2.1 then (p3 ((p.1 : ℤ) + p.2.1 - A - 2) : ℚ) else 0) +
      (if A ≤ p.1 + p.2.2 then (p3 ((p.1 : ℤ) + p.2.2 - A - 2) : ℚ) else 0) +
      (if p.2.1 + p.2.2 ≤ 2 * A + D then (p3 ((p.1 : ℤ) + (3 * (A : ℤ) + D - p.1 - p.2.1 - p.2.2) - A - 2) : ℚ) else 0) +
      (if p.1 + p.2.1 ≤ A then (p3 ((A : ℤ) - 2 - p.1 - p.2.1) : ℚ) else 0) +
      (if p.1 + p.2.2 ≤ A then (p3 ((A : ℤ) - 2 - p.1 - p.2.2) : ℚ) else 0) +
      (if 2 * A + D ≤ p.2.1 + p.2.2 then (p3 ((A : ℤ) - 2 - p.1 - (3 * (A : ℤ) + D - p.1 - p.2.1 - p.2.2)) : ℚ) else 0) := by
    intro p _; unfold f1BotFast; dsimp only [B0]; push_cast; ring
  rw [Finset.sum_congr rfl (fun p hp => by rw [hbot_split p hp])]
  simp only [mul_add, Finset.sum_add_distrib]
  -- S3 collapse of f1Bot's pair terms to 3 * [A ≤ a+b] and 3 * [a+b ≤ A]
  have hb_ge1 : (∑ p ∈ f1Dom A D, (f1TopFast A D p.1 p.2.1 p.2.2 : ℚ) *
        (if A ≤ p.1 + p.2.2 then (p3 ((p.1 : ℤ) + p.2.2 - A - 2) : ℚ) else 0)) =
      ∑ p ∈ f1Dom A D, (f1TopFast A D p.1 p.2.1 p.2.2 : ℚ) *
        (if A ≤ p.1 + p.2.1 then (p3 ((p.1 : ℤ) + p.2.1 - A - 2) : ℚ) else 0) := by
    rw [f1_swap_bc A D (fun a b c => (f1TopFast A D a b c : ℚ) * (if A ≤ a + b then (p3 ((a : ℤ) + b - A - 2) : ℚ) else 0))]
    apply Finset.sum_congr rfl; rintro ⟨a, b, c⟩ _; rw [f1TopFast_swap_bc]
  have hb_ge2 : (∑ p ∈ f1Dom A D, (f1TopFast A D p.1 p.2.1 p.2.2 : ℚ) *
        (if p.2.1 + p.2.2 ≤ 2 * A + D then (p3 ((p.1 : ℤ) + (3 * (A : ℤ) + D - p.1 - p.2.1 - p.2.2) - A - 2) : ℚ) else 0)) =
      ∑ p ∈ f1Dom A D, (f1TopFast A D p.1 p.2.1 p.2.2 : ℚ) *
        (if A ≤ p.1 + p.2.1 then (p3 ((p.1 : ℤ) + p.2.1 - A - 2) : ℚ) else 0) := by
    rw [← hb_ge1, f1_swap_cd A D (fun a b c => (f1TopFast A D a b c : ℚ) * (if A ≤ a + c then (p3 ((a : ℤ) + c - A - 2) : ℚ) else 0))]
    apply Finset.sum_congr rfl; rintro ⟨a, b, c⟩ hp; rw [f1TopFast_swap_cd A D a b c hp]; rw [mem_f1Dom] at hp
    have hiff : A ≤ a + (3 * A + D - a - b - c) ↔ b + c ≤ 2 * A + D := by omega
    by_cases h : b + c ≤ 2 * A + D
    · dsimp only; rw [if_pos h, if_pos (hiff.mpr h)]; congr 1; exact congrArg (fun z => (p3 z : ℚ)) (by omega)
    · dsimp only; rw [if_neg h, if_neg (mt hiff.mp h)]
  have hb_le1 : (∑ p ∈ f1Dom A D, (f1TopFast A D p.1 p.2.1 p.2.2 : ℚ) *
        (if p.1 + p.2.2 ≤ A then (p3 ((A : ℤ) - 2 - p.1 - p.2.2) : ℚ) else 0)) =
      ∑ p ∈ f1Dom A D, (f1TopFast A D p.1 p.2.1 p.2.2 : ℚ) *
        (if p.1 + p.2.1 ≤ A then (p3 ((A : ℤ) - 2 - p.1 - p.2.1) : ℚ) else 0) := by
    rw [f1_swap_bc A D (fun a b c => (f1TopFast A D a b c : ℚ) * (if a + b ≤ A then (p3 ((A : ℤ) - 2 - a - b) : ℚ) else 0))]
    apply Finset.sum_congr rfl; rintro ⟨a, b, c⟩ _; rw [f1TopFast_swap_bc]
  have hb_le2 : (∑ p ∈ f1Dom A D, (f1TopFast A D p.1 p.2.1 p.2.2 : ℚ) *
        (if 2 * A + D ≤ p.2.1 + p.2.2 then (p3 ((A : ℤ) - 2 - p.1 - (3 * (A : ℤ) + D - p.1 - p.2.1 - p.2.2)) : ℚ) else 0)) =
      ∑ p ∈ f1Dom A D, (f1TopFast A D p.1 p.2.1 p.2.2 : ℚ) *
        (if p.1 + p.2.1 ≤ A then (p3 ((A : ℤ) - 2 - p.1 - p.2.1) : ℚ) else 0) := by
    rw [← hb_le1, f1_swap_cd A D (fun a b c => (f1TopFast A D a b c : ℚ) * (if a + c ≤ A then (p3 ((A : ℤ) - 2 - a - c) : ℚ) else 0))]
    apply Finset.sum_congr rfl; rintro ⟨a, b, c⟩ hp; rw [f1TopFast_swap_cd A D a b c hp]; rw [mem_f1Dom] at hp
    have hiff : a + (3 * A + D - a - b - c) ≤ A ↔ 2 * A + D ≤ b + c := by omega
    by_cases h : 2 * A + D ≤ b + c
    · dsimp only; rw [if_pos h, if_pos (hiff.mpr h)]; congr 1; exact congrArg (fun z => (p3 z : ℚ)) (by omega)
    · dsimp only; rw [if_neg h, if_neg (mt hiff.mp h)]
  rw [hb_ge1, hb_ge2, hb_le1, hb_le2]
  -- Part 1: Expand f1TopFast * B0 using S3 invariance of B0
  have hB0_bc : ∀ a b c, B0 A D a c b = B0 A D a b c := fun a b c => by
    dsimp only [B0]
    have e : (p3 (3 * (A : ℤ) + D - a - c - b - 1) : ℚ) = p3 (3 * (A : ℤ) + D - a - b - c - 1) :=
      congrArg (fun z => (p3 z : ℚ)) (by ring)
    rw [e]; ring
  have hB0_cd : ∀ a b c, (a, b, c) ∈ f1Dom A D → B0 A D a b (3 * A + D - a - b - c) = B0 A D a b c := by
    intro a b c hp; rw [mem_f1Dom] at hp; dsimp only [B0]
    have e1 : (p3 (((3 * A + D - a - b - c : ℕ) : ℤ) - 1) : ℚ) = p3 (3 * (A : ℤ) + D - a - b - c - 1) :=
      congrArg (fun z => (p3 z : ℚ)) (by omega)
    have e2 : (p3 (3 * (A : ℤ) + D - a - b - ((3 * A + D - a - b - c : ℕ) : ℤ) - 1) : ℚ) = p3 ((c : ℤ) - 1) :=
      congrArg (fun z => (p3 z : ℚ)) (by omega)
    rw [e1, e2]; ring
  have hPart1 : (∑ p ∈ f1Dom A D, (f1TopFast A D p.1 p.2.1 p.2.2 : ℚ) * B0 A D p.1 p.2.1 p.2.2) =
      (∑ p ∈ f1Dom A D, T0 A p.1 * B0 A D p.1 p.2.1 p.2.2) -
      3 * (∑ p ∈ (f1Dom A D).filter (fun p => p.2.1 ≤ A), (p3 ((A : ℤ) - 1 - p.2.1) : ℚ) * B0 A D p.1 p.2.1 p.2.2) +
      3 * (∑ p ∈ (f1Dom A D).filter (fun p => p.1 + p.2.1 ≤ A), (p3 ((A : ℤ) - 2 - p.1 - p.2.1) : ℚ) * B0 A D p.1 p.2.1 p.2.2) +
      3 * (∑ p ∈ (f1Dom A D).filter (fun p => p.2.1 + p.2.2 ≤ A), (p3 ((A : ℤ) - 2 - p.2.1 - p.2.2) : ℚ) * B0 A D p.1 p.2.1 p.2.2) := by
    have ht : ∀ p ∈ f1Dom A D, (f1TopFast A D p.1 p.2.1 p.2.2 : ℚ) =
        T0 A p.1 -
        (if p.2.1 ≤ A then (p3 ((A : ℤ) - 1 - p.2.1) : ℚ) else 0) -
        (if p.2.2 ≤ A then (p3 ((A : ℤ) - 1 - p.2.2) : ℚ) else 0) -
        (if 2 * A + D ≤ p.1 + p.2.1 + p.2.2 then (p3 ((A : ℤ) - 1 - (3 * (A : ℤ) + D - p.1 - p.2.1 - p.2.2)) : ℚ) else 0) +
        (if p.1 + p.2.1 ≤ A then (p3 ((A : ℤ) - 2 - p.1 - p.2.1) : ℚ) else 0) +
        (if p.1 + p.2.2 ≤ A then (p3 ((A : ℤ) - 2 - p.1 - p.2.2) : ℚ) else 0) +
        (if 2 * A + D ≤ p.2.1 + p.2.2 then (p3 ((A : ℤ) - 2 - p.1 - (3 * (A : ℤ) + D - p.1 - p.2.1 - p.2.2)) : ℚ) else 0) +
        (if p.2.1 + p.2.2 ≤ A then (p3 ((A : ℤ) - 2 - p.2.1 - p.2.2) : ℚ) else 0) +
        (if 2 * A + D ≤ p.1 + p.2.2 then (p3 ((A : ℤ) - 2 - p.2.1 - (3 * (A : ℤ) + D - p.1 - p.2.1 - p.2.2)) : ℚ) else 0) +
        (if 2 * A + D ≤ p.1 + p.2.1 then (p3 ((A : ℤ) - 2 - p.2.2 - (3 * (A : ℤ) + D - p.1 - p.2.1 - p.2.2)) : ℚ) else 0) := by
      intro p _; unfold f1TopFast; dsimp only [T0]; push_cast; ring
    rw [Finset.sum_congr rfl (fun p hp => by rw [ht p hp])]
    simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have s_c : (∑ p ∈ f1Dom A D, (if p.2.2 ≤ A then (p3 ((A : ℤ) - 1 - p.2.2) : ℚ) else 0) * B0 A D p.1 p.2.1 p.2.2) =
        ∑ p ∈ f1Dom A D, (if p.2.1 ≤ A then (p3 ((A : ℤ) - 1 - p.2.1) : ℚ) else 0) * B0 A D p.1 p.2.1 p.2.2 := by
      rw [f1_swap_bc A D (fun a b c => (if b ≤ A then (p3 ((A : ℤ) - 1 - b) : ℚ) else 0) * B0 A D a b c)]
      apply Finset.sum_congr rfl; rintro ⟨a, b, c⟩ _; rw [hB0_bc]
    have s_d : (∑ p ∈ f1Dom A D, (if 2 * A + D ≤ p.1 + p.2.1 + p.2.2 then (p3 ((A : ℤ) - 1 - (3 * (A : ℤ) + D - p.1 - p.2.1 - p.2.2)) : ℚ) else 0) * B0 A D p.1 p.2.1 p.2.2) =
        ∑ p ∈ f1Dom A D, (if p.2.1 ≤ A then (p3 ((A : ℤ) - 1 - p.2.1) : ℚ) else 0) * B0 A D p.1 p.2.1 p.2.2 := by
      rw [← s_c, f1_swap_cd A D (fun a b c => (if c ≤ A then (p3 ((A : ℤ) - 1 - c) : ℚ) else 0) * B0 A D a b c)]
      apply Finset.sum_congr rfl; rintro ⟨a, b, c⟩ hp; rw [hB0_cd a b c hp]; rw [mem_f1Dom] at hp
      have hiff : 3 * A + D - a - b - c ≤ A ↔ 2 * A + D ≤ a + b + c := by omega
      by_cases h : 2 * A + D ≤ a + b + c
      · dsimp only; rw [if_pos h, if_pos (hiff.mpr h)]; congr 1; exact congrArg (fun z => (p3 z : ℚ)) (by omega)
      · dsimp only; rw [if_neg h, if_neg (mt hiff.mp h)]
    have p_ac : (∑ p ∈ f1Dom A D, (if p.1 + p.2.2 ≤ A then (p3 ((A : ℤ) - 2 - p.1 - p.2.2) : ℚ) else 0) * B0 A D p.1 p.2.1 p.2.2) =
        ∑ p ∈ f1Dom A D, (if p.1 + p.2.1 ≤ A then (p3 ((A : ℤ) - 2 - p.1 - p.2.1) : ℚ) else 0) * B0 A D p.1 p.2.1 p.2.2 := by
      rw [f1_swap_bc A D (fun a b c => (if a + b ≤ A then (p3 ((A : ℤ) - 2 - a - b) : ℚ) else 0) * B0 A D a b c)]
      apply Finset.sum_congr rfl; rintro ⟨a, b, c⟩ _; rw [hB0_bc]
    have p_ad : (∑ p ∈ f1Dom A D, (if 2 * A + D ≤ p.2.1 + p.2.2 then (p3 ((A : ℤ) - 2 - p.1 - (3 * (A : ℤ) + D - p.1 - p.2.1 - p.2.2)) : ℚ) else 0) * B0 A D p.1 p.2.1 p.2.2) =
        ∑ p ∈ f1Dom A D, (if p.1 + p.2.1 ≤ A then (p3 ((A : ℤ) - 2 - p.1 - p.2.1) : ℚ) else 0) * B0 A D p.1 p.2.1 p.2.2 := by
      rw [← p_ac, f1_swap_cd A D (fun a b c => (if a + c ≤ A then (p3 ((A : ℤ) - 2 - a - c) : ℚ) else 0) * B0 A D a b c)]
      apply Finset.sum_congr rfl; rintro ⟨a, b, c⟩ hp; rw [hB0_cd a b c hp]; rw [mem_f1Dom] at hp
      have hiff : a + (3 * A + D - a - b - c) ≤ A ↔ 2 * A + D ≤ b + c := by omega
      by_cases h : 2 * A + D ≤ b + c
      · dsimp only; rw [if_pos h, if_pos (hiff.mpr h)]; congr 1; exact congrArg (fun z => (p3 z : ℚ)) (by omega)
      · dsimp only; rw [if_neg h, if_neg (mt hiff.mp h)]
    have p_bd : (∑ p ∈ f1Dom A D, (if 2 * A + D ≤ p.1 + p.2.2 then (p3 ((A : ℤ) - 2 - p.2.1 - (3 * (A : ℤ) + D - p.1 - p.2.1 - p.2.2)) : ℚ) else 0) * B0 A D p.1 p.2.1 p.2.2) =
        ∑ p ∈ f1Dom A D, (if p.2.1 + p.2.2 ≤ A then (p3 ((A : ℤ) - 2 - p.2.1 - p.2.2) : ℚ) else 0) * B0 A D p.1 p.2.1 p.2.2 := by
      rw [f1_swap_cd A D (fun a b c => (if b + c ≤ A then (p3 ((A : ℤ) - 2 - b - c) : ℚ) else 0) * B0 A D a b c)]
      apply Finset.sum_congr rfl; rintro ⟨a, b, c⟩ hp; rw [hB0_cd a b c hp]; rw [mem_f1Dom] at hp
      have hiff : b + (3 * A + D - a - b - c) ≤ A ↔ 2 * A + D ≤ a + c := by omega
      by_cases h : 2 * A + D ≤ a + c
      · dsimp only; rw [if_pos h, if_pos (hiff.mpr h)]; congr 1; exact congrArg (fun z => (p3 z : ℚ)) (by omega)
      · dsimp only; rw [if_neg h, if_neg (mt hiff.mp h)]
    have p_cd : (∑ p ∈ f1Dom A D, (if 2 * A + D ≤ p.1 + p.2.1 then (p3 ((A : ℤ) - 2 - p.2.2 - (3 * (A : ℤ) + D - p.1 - p.2.1 - p.2.2)) : ℚ) else 0) * B0 A D p.1 p.2.1 p.2.2) =
        ∑ p ∈ f1Dom A D, (if p.2.1 + p.2.2 ≤ A then (p3 ((A : ℤ) - 2 - p.2.1 - p.2.2) : ℚ) else 0) * B0 A D p.1 p.2.1 p.2.2 := by
      rw [← p_bd, f1_swap_bc A D (fun a b c => (if 2 * A + D ≤ a + c then (p3 ((A : ℤ) - 2 - b - (3 * (A : ℤ) + D - a - b - c)) : ℚ) else 0) * B0 A D a b c)]
      apply Finset.sum_congr rfl; rintro ⟨a, b, c⟩ _; rw [hB0_bc]
      by_cases h : 2 * A + D ≤ a + b
      · dsimp only; rw [if_pos h, if_pos h]; congr 1; exact congrArg (fun z => (p3 z : ℚ)) (by ring)
      · dsimp only; rw [if_neg h, if_neg h]
    rw [s_c, s_d, p_ac, p_ad, p_bd, p_cd]
    have hf : ∀ (P : ℕ × ℕ × ℕ → Prop) [DecidablePred P] (h : ℕ × ℕ × ℕ → ℚ),
        (∑ p ∈ f1Dom A D, (if P p then h p else 0) * B0 A D p.1 p.2.1 p.2.2) =
        ∑ p ∈ (f1Dom A D).filter P, h p * B0 A D p.1 p.2.1 p.2.2 := fun P _ h => by
      rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro p _; by_cases hp : P p <;> simp [hp]
    rw [hf (fun p => p.2.1 ≤ A), hf (fun p => p.1 + p.2.1 ≤ A), hf (fun p => p.2.1 + p.2.2 ≤ A)]; ring
  -- Part 2: Expand f1TopFast * [A ≤ a+b] p3(a+b-A-2) using swap_cd (fixes a, b!) and swap_bc!
  have hPart2 : (∑ p ∈ f1Dom A D, (f1TopFast A D p.1 p.2.1 p.2.2 : ℚ) *
        (if A ≤ p.1 + p.2.1 then (p3 ((p.1 : ℤ) + p.2.1 - A - 2) : ℚ) else 0)) =
      (∑ p ∈ (f1Dom A D).filter (fun p => A ≤ p.1 + p.2.1), T0 A p.1 * (p3 ((p.1 : ℤ) + p.2.1 - A - 2) : ℚ)) -
      (∑ p ∈ (f1Dom A D).filter (fun p => p.2.1 ≤ A ∧ A ≤ p.1 + p.2.1),
        (p3 ((A : ℤ) - 1 - p.2.1) : ℚ) * (p3 ((p.1 : ℤ) + p.2.1 - A - 2) : ℚ)) -
      2 * (∑ p ∈ (f1Dom A D).filter (fun p => p.2.1 ≤ A ∧ A ≤ p.1 + p.2.2),
        (p3 ((A : ℤ) - 1 - p.2.1) : ℚ) * (p3 ((p.1 : ℤ) + p.2.2 - A - 2) : ℚ)) +
      2 * (∑ p ∈ (f1Dom A D).filter (fun p => p.1 + p.2.1 ≤ A ∧ A ≤ p.1 + p.2.2),
        (p3 ((A : ℤ) - 2 - p.1 - p.2.1) : ℚ) * (p3 ((p.1 : ℤ) + p.2.2 - A - 2) : ℚ)) +
      2 * (∑ p ∈ (f1Dom A D).filter (fun p => p.2.1 + p.2.2 ≤ A ∧ A ≤ p.1 + p.2.1),
        (p3 ((A : ℤ) - 2 - p.2.1 - p.2.2) : ℚ) * (p3 ((p.1 : ℤ) + p.2.1 - A - 2) : ℚ)) +
      (∑ p ∈ (f1Dom A D).filter (fun p => p.2.1 + p.2.2 ≤ A),
        (p3 ((A : ℤ) - 2 - p.2.1 - p.2.2) : ℚ) * (p3 (2 * (A : ℤ) + D - p.2.1 - p.2.2 - 2) : ℚ)) := by
    let W (p : ℕ × ℕ × ℕ) : ℚ := if A ≤ p.1 + p.2.1 then (p3 ((p.1 : ℤ) + p.2.1 - A - 2) : ℚ) else 0
    have ht : ∀ p ∈ f1Dom A D, (f1TopFast A D p.1 p.2.1 p.2.2 : ℚ) * W p =
        T0 A p.1 * W p -
        (if p.2.1 ≤ A then (p3 ((A : ℤ) - 1 - p.2.1) : ℚ) else 0) * W p -
        (if p.2.2 ≤ A then (p3 ((A : ℤ) - 1 - p.2.2) : ℚ) else 0) * W p -
        (if 2 * A + D ≤ p.1 + p.2.1 + p.2.2 then (p3 ((A : ℤ) - 1 - (3 * (A : ℤ) + D - p.1 - p.2.1 - p.2.2)) : ℚ) else 0) * W p +
        (if p.1 + p.2.2 ≤ A then (p3 ((A : ℤ) - 2 - p.1 - p.2.2) : ℚ) else 0) * W p +
        (if 2 * A + D ≤ p.2.1 + p.2.2 then (p3 ((A : ℤ) - 2 - p.1 - (3 * (A : ℤ) + D - p.1 - p.2.1 - p.2.2)) : ℚ) else 0) * W p +
        (if p.2.1 + p.2.2 ≤ A then (p3 ((A : ℤ) - 2 - p.2.1 - p.2.2) : ℚ) else 0) * W p +
        (if 2 * A + D ≤ p.1 + p.2.2 then (p3 ((A : ℤ) - 2 - p.2.1 - (3 * (A : ℤ) + D - p.1 - p.2.1 - p.2.2)) : ℚ) else 0) * W p +
        (if 2 * A + D ≤ p.1 + p.2.1 then (p3 ((A : ℤ) - 2 - p.2.2 - (3 * (A : ℤ) + D - p.1 - p.2.1 - p.2.2)) : ℚ) else 0) * W p := by
      rintro ⟨a, b, c⟩ _; unfold f1TopFast; dsimp only [T0, W]; push_cast
      by_cases hab : A ≤ a + b
      · rw [if_pos hab]
        have hz : (if a + b ≤ A then (p3 ((A : ℤ) - 2 - a - b) : ℚ) else 0) = 0 := by
          by_cases h : a + b ≤ A
          · rw [if_pos h, show (A : ℤ) - 2 - a - b = -2 by omega]; norm_num [p3]
          · rw [if_neg h]
        rw [hz]; ring
      · rw [if_neg hab]; ring
    rw [Finset.sum_congr rfl (fun p hp => ht p hp)]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have sd : (∑ p ∈ f1Dom A D, (if 2 * A + D ≤ p.1 + p.2.1 + p.2.2 then (p3 ((A : ℤ) - 1 - (3 * (A : ℤ) + D - p.1 - p.2.1 - p.2.2)) : ℚ) else 0) * W p) =
        ∑ p ∈ f1Dom A D, (if p.2.2 ≤ A then (p3 ((A : ℤ) - 1 - p.2.2) : ℚ) else 0) * W p := by
      rw [f1_swap_cd A D (fun a b c => (if c ≤ A then (p3 ((A : ℤ) - 1 - c) : ℚ) else 0) * W (a, b, c))]
      apply Finset.sum_congr rfl; rintro ⟨a, b, c⟩ hp; rw [mem_f1Dom] at hp
      have hiff : 3 * A + D - a - b - c ≤ A ↔ 2 * A + D ≤ a + b + c := by omega
      dsimp only [W]
      by_cases h : 2 * A + D ≤ a + b + c
      · rw [if_pos h, if_pos (hiff.mpr h)]; congr 1; exact congrArg (fun z => (p3 z : ℚ)) (by omega)
      · rw [if_neg h, if_neg (mt hiff.mp h)]
    have pad : (∑ p ∈ f1Dom A D, (if 2 * A + D ≤ p.2.1 + p.2.2 then (p3 ((A : ℤ) - 2 - p.1 - (3 * (A : ℤ) + D - p.1 - p.2.1 - p.2.2)) : ℚ) else 0) * W p) =
        ∑ p ∈ f1Dom A D, (if p.1 + p.2.2 ≤ A then (p3 ((A : ℤ) - 2 - p.1 - p.2.2) : ℚ) else 0) * W p := by
      rw [f1_swap_cd A D (fun a b c => (if a + c ≤ A then (p3 ((A : ℤ) - 2 - a - c) : ℚ) else 0) * W (a, b, c))]
      apply Finset.sum_congr rfl; rintro ⟨a, b, c⟩ hp; rw [mem_f1Dom] at hp
      have hiff : a + (3 * A + D - a - b - c) ≤ A ↔ 2 * A + D ≤ b + c := by omega
      dsimp only [W]
      by_cases h : 2 * A + D ≤ b + c
      · rw [if_pos h, if_pos (hiff.mpr h)]; congr 1; exact congrArg (fun z => (p3 z : ℚ)) (by omega)
      · rw [if_neg h, if_neg (mt hiff.mp h)]
    have pbd : (∑ p ∈ f1Dom A D, (if 2 * A + D ≤ p.1 + p.2.2 then (p3 ((A : ℤ) - 2 - p.2.1 - (3 * (A : ℤ) + D - p.1 - p.2.1 - p.2.2)) : ℚ) else 0) * W p) =
        ∑ p ∈ f1Dom A D, (if p.2.1 + p.2.2 ≤ A then (p3 ((A : ℤ) - 2 - p.2.1 - p.2.2) : ℚ) else 0) * W p := by
      rw [f1_swap_cd A D (fun a b c => (if b + c ≤ A then (p3 ((A : ℤ) - 2 - b - c) : ℚ) else 0) * W (a, b, c))]
      apply Finset.sum_congr rfl; rintro ⟨a, b, c⟩ hp; rw [mem_f1Dom] at hp
      have hiff : b + (3 * A + D - a - b - c) ≤ A ↔ 2 * A + D ≤ a + c := by omega
      dsimp only [W]
      by_cases h : 2 * A + D ≤ a + c
      · rw [if_pos h, if_pos (hiff.mpr h)]; congr 1; exact congrArg (fun z => (p3 z : ℚ)) (by omega)
      · rw [if_neg h, if_neg (mt hiff.mp h)]
    -- Swap b↔c on c≤A and a+c≤A, and swap b↔d on c+d≤A
    have sc_swap : (∑ p ∈ f1Dom A D, (if p.2.2 ≤ A then (p3 ((A : ℤ) - 1 - p.2.2) : ℚ) else 0) * W p) =
        ∑ p ∈ (f1Dom A D).filter (fun p => p.2.1 ≤ A ∧ A ≤ p.1 + p.2.2),
          (p3 ((A : ℤ) - 1 - p.2.1) : ℚ) * (p3 ((p.1 : ℤ) + p.2.2 - A - 2) : ℚ) := by
      rw [f1_swap_bc A D (fun a b c => (if c ≤ A then (p3 ((A : ℤ) - 1 - c) : ℚ) else 0) * W (a, b, c)), Finset.sum_filter]
      apply Finset.sum_congr rfl; rintro ⟨a, b, c⟩ _; dsimp only [W]
      by_cases h1 : b ≤ A <;> by_cases h2 : A ≤ a + c <;> simp [h1, h2]
    have pac_swap : (∑ p ∈ f1Dom A D, (if p.1 + p.2.2 ≤ A then (p3 ((A : ℤ) - 2 - p.1 - p.2.2) : ℚ) else 0) * W p) =
        ∑ p ∈ (f1Dom A D).filter (fun p => p.1 + p.2.1 ≤ A ∧ A ≤ p.1 + p.2.2),
          (p3 ((A : ℤ) - 2 - p.1 - p.2.1) : ℚ) * (p3 ((p.1 : ℤ) + p.2.2 - A - 2) : ℚ) := by
      rw [f1_swap_bc A D (fun a b c => (if a + c ≤ A then (p3 ((A : ℤ) - 2 - a - c) : ℚ) else 0) * W (a, b, c)), Finset.sum_filter]
      apply Finset.sum_congr rfl; rintro ⟨a, b, c⟩ _; dsimp only [W]
      by_cases h1 : a + b ≤ A <;> by_cases h2 : A ≤ a + c <;> simp [h1, h2]
    have pcd_swap : (∑ p ∈ f1Dom A D, (if 2 * A + D ≤ p.1 + p.2.1 then (p3 ((A : ℤ) - 2 - p.2.2 - (3 * (A : ℤ) + D - p.1 - p.2.1 - p.2.2)) : ℚ) else 0) * W p) =
        ∑ p ∈ (f1Dom A D).filter (fun p => p.2.1 + p.2.2 ≤ A),
          (p3 ((A : ℤ) - 2 - p.2.1 - p.2.2) : ℚ) * (p3 (2 * (A : ℤ) + D - p.2.1 - p.2.2 - 2) : ℚ) := by
      -- First swap b↔c (turns c+d≤A ∧ a+b≥A into b+d≤A ∧ a+c≥A), then swap c↔d (turns into b+c≤A ∧ a+d≥A = b+c≤A!)
      rw [f1_swap_bc A D (fun a b c => (if 2 * A + D ≤ a + b then (p3 ((A : ℤ) - 2 - c - (3 * (A : ℤ) + D - a - b - c)) : ℚ) else 0) * W (a, b, c))]
      rw [f1_swap_cd A D (fun a b c => (if 2 * A + D ≤ a + c then (p3 ((A : ℤ) - 2 - b - (3 * (A : ℤ) + D - a - c - b)) : ℚ) else 0) * W (a, c, b))]
      rw [Finset.sum_filter]; apply Finset.sum_congr rfl; rintro ⟨a, b, c⟩ hp; rw [mem_f1Dom] at hp; dsimp only [W]
      have hiff1 : 2 * A + D ≤ a + (3 * A + D - a - b - c) ↔ b + c ≤ A := by omega
      by_cases h : b + c ≤ A
      · have h2 : A ≤ a + (3 * A + D - a - b - c) := by omega
        rw [if_pos (hiff1.mpr h), if_pos h2, if_pos h]
        congr 1
        · exact congrArg (fun z => (p3 z : ℚ)) (by omega)
        · exact congrArg (fun z => (p3 z : ℚ)) (by omega)
      · rw [if_neg (mt hiff1.mp h), if_neg h, zero_mul]
    rw [sd, pad, pbd, sc_swap, pac_swap, pcd_swap]
    have hf1 : (∑ p ∈ f1Dom A D, T0 A p.1 * W p) =
        ∑ p ∈ (f1Dom A D).filter (fun p => A ≤ p.1 + p.2.1), T0 A p.1 * (p3 ((p.1 : ℤ) + p.2.1 - A - 2) : ℚ) := by
      rw [Finset.sum_filter]; apply Finset.sum_congr rfl; rintro ⟨a, b, c⟩ _; dsimp only [W]
      by_cases h : A ≤ a + b <;> simp [h]
    have hf2 : (∑ p ∈ f1Dom A D, (if p.2.1 ≤ A then (p3 ((A : ℤ) - 1 - p.2.1) : ℚ) else 0) * W p) =
        ∑ p ∈ (f1Dom A D).filter (fun p => p.2.1 ≤ A ∧ A ≤ p.1 + p.2.1),
          (p3 ((A : ℤ) - 1 - p.2.1) : ℚ) * (p3 ((p.1 : ℤ) + p.2.1 - A - 2) : ℚ) := by
      rw [Finset.sum_filter]; apply Finset.sum_congr rfl; rintro ⟨a, b, c⟩ _; dsimp only [W]
      by_cases h1 : b ≤ A <;> by_cases h2 : A ≤ a + b <;> simp [h1, h2]
    have hf3 : (∑ p ∈ f1Dom A D, (if p.2.1 + p.2.2 ≤ A then (p3 ((A : ℤ) - 2 - p.2.1 - p.2.2) : ℚ) else 0) * W p) =
        ∑ p ∈ (f1Dom A D).filter (fun p => p.2.1 + p.2.2 ≤ A ∧ A ≤ p.1 + p.2.1),
          (p3 ((A : ℤ) - 2 - p.2.1 - p.2.2) : ℚ) * (p3 ((p.1 : ℤ) + p.2.1 - A - 2) : ℚ) := by
      rw [Finset.sum_filter]; apply Finset.sum_congr rfl; rintro ⟨a, b, c⟩ _; dsimp only [W]
      by_cases h1 : b + c ≤ A <;> by_cases h2 : A ≤ a + b <;> simp [h1, h2]
    rw [hf1, hf2, hf3]; ring
  -- Part 3: Expand f1TopFast * [a+b ≤ A] p3(A-2-a-b) using swap_cd and swap_bc!
  have hPart3 : (∑ p ∈ f1Dom A D, (f1TopFast A D p.1 p.2.1 p.2.2 : ℚ) *
        (if p.1 + p.2.1 ≤ A then (p3 ((A : ℤ) - 2 - p.1 - p.2.1) : ℚ) else 0)) =
      (∑ p ∈ (f1Dom A D).filter (fun p => p.1 + p.2.1 ≤ A),
        (T0 A p.1 - (p3 ((A : ℤ) - 1 - p.2.1) : ℚ) + (p3 ((A : ℤ) - 2 - p.1 - p.2.1) : ℚ)) *
          (p3 ((A : ℤ) - 2 - p.1 - p.2.1) : ℚ)) -
      2 * (∑ p ∈ (f1Dom A D).filter (fun p => p.2.1 ≤ A ∧ p.1 + p.2.2 ≤ A),
        (p3 ((A : ℤ) - 1 - p.2.1) : ℚ) * (p3 ((A : ℤ) - 2 - p.1 - p.2.2) : ℚ)) +
      2 * (∑ p ∈ (f1Dom A D).filter (fun p => p.1 + p.2.1 ≤ A ∧ p.1 + p.2.2 ≤ A),
        (p3 ((A : ℤ) - 2 - p.1 - p.2.2) : ℚ) * (p3 ((A : ℤ) - 2 - p.1 - p.2.1) : ℚ)) +
      2 * (∑ p ∈ (f1Dom A D).filter (fun p => p.2.1 + p.2.2 ≤ A ∧ p.1 + p.2.1 ≤ A),
        (p3 ((A : ℤ) - 2 - p.2.1 - p.2.2) : ℚ) * (p3 ((A : ℤ) - 2 - p.1 - p.2.1) : ℚ)) := by
    let W (p : ℕ × ℕ × ℕ) : ℚ := if p.1 + p.2.1 ≤ A then (p3 ((A : ℤ) - 2 - p.1 - p.2.1) : ℚ) else 0
    have ht : ∀ p ∈ f1Dom A D, (f1TopFast A D p.1 p.2.1 p.2.2 : ℚ) * W p =
        (T0 A p.1 - (p3 ((A : ℤ) - 1 - p.2.1) : ℚ) + (p3 ((A : ℤ) - 2 - p.1 - p.2.1) : ℚ)) * W p -
        (if p.2.2 ≤ A then (p3 ((A : ℤ) - 1 - p.2.2) : ℚ) else 0) * W p -
        (if 2 * A + D ≤ p.1 + p.2.1 + p.2.2 then (p3 ((A : ℤ) - 1 - (3 * (A : ℤ) + D - p.1 - p.2.1 - p.2.2)) : ℚ) else 0) * W p +
        (if p.1 + p.2.2 ≤ A then (p3 ((A : ℤ) - 2 - p.1 - p.2.2) : ℚ) else 0) * W p +
        (if 2 * A + D ≤ p.2.1 + p.2.2 then (p3 ((A : ℤ) - 2 - p.1 - (3 * (A : ℤ) + D - p.1 - p.2.1 - p.2.2)) : ℚ) else 0) * W p +
        (if p.2.1 + p.2.2 ≤ A then (p3 ((A : ℤ) - 2 - p.2.1 - p.2.2) : ℚ) else 0) * W p +
        (if 2 * A + D ≤ p.1 + p.2.2 then (p3 ((A : ℤ) - 2 - p.2.1 - (3 * (A : ℤ) + D - p.1 - p.2.1 - p.2.2)) : ℚ) else 0) * W p := by
      rintro ⟨a, b, c⟩ _; unfold f1TopFast; dsimp only [T0, W]; push_cast
      by_cases hab : a + b ≤ A
      · have hb : b ≤ A := by omega
        rw [if_pos hab, if_pos hb]
        have hz : (if 2 * A + D ≤ a + b then (p3 ((A : ℤ) - 2 - c - (3 * (A : ℤ) + D - a - b - c)) : ℚ) else 0) = 0 := by
          by_cases h : 2 * A + D ≤ a + b
          · rw [if_pos h, show (A : ℤ) - 2 - c - (3 * (A : ℤ) + D - a - b - c) = -2 by omega]; norm_num [p3]
          · rw [if_neg h]
        rw [hz]; ring
      · rw [if_neg hab]; ring
    rw [Finset.sum_congr rfl (fun p hp => ht p hp)]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have sd : (∑ p ∈ f1Dom A D, (if 2 * A + D ≤ p.1 + p.2.1 + p.2.2 then (p3 ((A : ℤ) - 1 - (3 * (A : ℤ) + D - p.1 - p.2.1 - p.2.2)) : ℚ) else 0) * W p) =
        ∑ p ∈ f1Dom A D, (if p.2.2 ≤ A then (p3 ((A : ℤ) - 1 - p.2.2) : ℚ) else 0) * W p := by
      rw [f1_swap_cd A D (fun a b c => (if c ≤ A then (p3 ((A : ℤ) - 1 - c) : ℚ) else 0) * W (a, b, c))]
      apply Finset.sum_congr rfl; rintro ⟨a, b, c⟩ hp; rw [mem_f1Dom] at hp; dsimp only [W]
      have hiff : 3 * A + D - a - b - c ≤ A ↔ 2 * A + D ≤ a + b + c := by omega
      by_cases h : 2 * A + D ≤ a + b + c
      · rw [if_pos h, if_pos (hiff.mpr h)]; congr 1; exact congrArg (fun z => (p3 z : ℚ)) (by omega)
      · rw [if_neg h, if_neg (mt hiff.mp h)]
    have pad : (∑ p ∈ f1Dom A D, (if 2 * A + D ≤ p.2.1 + p.2.2 then (p3 ((A : ℤ) - 2 - p.1 - (3 * (A : ℤ) + D - p.1 - p.2.1 - p.2.2)) : ℚ) else 0) * W p) =
        ∑ p ∈ f1Dom A D, (if p.1 + p.2.2 ≤ A then (p3 ((A : ℤ) - 2 - p.1 - p.2.2) : ℚ) else 0) * W p := by
      rw [f1_swap_cd A D (fun a b c => (if a + c ≤ A then (p3 ((A : ℤ) - 2 - a - c) : ℚ) else 0) * W (a, b, c))]
      apply Finset.sum_congr rfl; rintro ⟨a, b, c⟩ hp; rw [mem_f1Dom] at hp; dsimp only [W]
      have hiff : a + (3 * A + D - a - b - c) ≤ A ↔ 2 * A + D ≤ b + c := by omega
      by_cases h : 2 * A + D ≤ b + c
      · rw [if_pos h, if_pos (hiff.mpr h)]; congr 1; exact congrArg (fun z => (p3 z : ℚ)) (by omega)
      · rw [if_neg h, if_neg (mt hiff.mp h)]
    have pbd : (∑ p ∈ f1Dom A D, (if 2 * A + D ≤ p.1 + p.2.2 then (p3 ((A : ℤ) - 2 - p.2.1 - (3 * (A : ℤ) + D - p.1 - p.2.1 - p.2.2)) : ℚ) else 0) * W p) =
        ∑ p ∈ f1Dom A D, (if p.2.1 + p.2.2 ≤ A then (p3 ((A : ℤ) - 2 - p.2.1 - p.2.2) : ℚ) else 0) * W p := by
      rw [f1_swap_cd A D (fun a b c => (if b + c ≤ A then (p3 ((A : ℤ) - 2 - b - c) : ℚ) else 0) * W (a, b, c))]
      apply Finset.sum_congr rfl; rintro ⟨a, b, c⟩ hp; rw [mem_f1Dom] at hp; dsimp only [W]
      have hiff : b + (3 * A + D - a - b - c) ≤ A ↔ 2 * A + D ≤ a + c := by omega
      by_cases h : 2 * A + D ≤ a + c
      · rw [if_pos h, if_pos (hiff.mpr h)]; congr 1; exact congrArg (fun z => (p3 z : ℚ)) (by omega)
      · rw [if_neg h, if_neg (mt hiff.mp h)]
    have sc_swap : (∑ p ∈ f1Dom A D, (if p.2.2 ≤ A then (p3 ((A : ℤ) - 1 - p.2.2) : ℚ) else 0) * W p) =
        ∑ p ∈ (f1Dom A D).filter (fun p => p.2.1 ≤ A ∧ p.1 + p.2.2 ≤ A),
          (p3 ((A : ℤ) - 1 - p.2.1) : ℚ) * (p3 ((A : ℤ) - 2 - p.1 - p.2.2) : ℚ) := by
      rw [f1_swap_bc A D (fun a b c => (if c ≤ A then (p3 ((A : ℤ) - 1 - c) : ℚ) else 0) * W (a, b, c)), Finset.sum_filter]
      apply Finset.sum_congr rfl; rintro ⟨a, b, c⟩ _; dsimp only [W]
      by_cases h1 : b ≤ A <;> by_cases h2 : a + c ≤ A <;> simp [h1, h2]
    rw [sd, pad, pbd, sc_swap]
    have hf1 : (∑ p ∈ f1Dom A D, (T0 A p.1 - (p3 ((A : ℤ) - 1 - p.2.1) : ℚ) + (p3 ((A : ℤ) - 2 - p.1 - p.2.1) : ℚ)) * W p) =
        ∑ p ∈ (f1Dom A D).filter (fun p => p.1 + p.2.1 ≤ A),
          (T0 A p.1 - (p3 ((A : ℤ) - 1 - p.2.1) : ℚ) + (p3 ((A : ℤ) - 2 - p.1 - p.2.1) : ℚ)) * (p3 ((A : ℤ) - 2 - p.1 - p.2.1) : ℚ) := by
      rw [Finset.sum_filter]; apply Finset.sum_congr rfl; rintro ⟨a, b, c⟩ _; dsimp only [W]
      by_cases h : a + b ≤ A <;> simp [h]
    have hf2 : (∑ p ∈ f1Dom A D, (if p.1 + p.2.2 ≤ A then (p3 ((A : ℤ) - 2 - p.1 - p.2.2) : ℚ) else 0) * W p) =
        ∑ p ∈ (f1Dom A D).filter (fun p => p.1 + p.2.1 ≤ A ∧ p.1 + p.2.2 ≤ A),
          (p3 ((A : ℤ) - 2 - p.1 - p.2.2) : ℚ) * (p3 ((A : ℤ) - 2 - p.1 - p.2.1) : ℚ) := by
      rw [Finset.sum_filter]; apply Finset.sum_congr rfl; rintro ⟨a, b, c⟩ _; dsimp only [W]
      by_cases h1 : a + b ≤ A <;> by_cases h2 : a + c ≤ A <;> simp [h1, h2]
    have hf3 : (∑ p ∈ f1Dom A D, (if p.2.1 + p.2.2 ≤ A then (p3 ((A : ℤ) - 2 - p.2.1 - p.2.2) : ℚ) else 0) * W p) =
        ∑ p ∈ (f1Dom A D).filter (fun p => p.2.1 + p.2.2 ≤ A ∧ p.1 + p.2.1 ≤ A),
          (p3 ((A : ℤ) - 2 - p.2.1 - p.2.2) : ℚ) * (p3 ((A : ℤ) - 2 - p.1 - p.2.1) : ℚ) := by
      rw [Finset.sum_filter]; apply Finset.sum_congr rfl; rintro ⟨a, b, c⟩ _; dsimp only [W]
      by_cases h1 : b + c ≤ A <;> by_cases h2 : a + b ≤ A <;> simp [h1, h2]
    rw [hf1, hf2, hf3]; ring
  rw [hPart1, hPart2, hPart3]
  have hcomb1 : (∑ p ∈ (f1Dom A D).filter (fun p => p.1 + p.2.1 ≤ A),
        (B0 A D p.1 p.2.1 p.2.2 + T0 A p.1 - (p3 ((A : ℤ) - 1 - p.2.1) : ℚ) + (p3 ((A : ℤ) - 2 - p.1 - p.2.1) : ℚ)) *
          (p3 ((A : ℤ) - 2 - p.1 - p.2.1) : ℚ)) =
      (∑ p ∈ (f1Dom A D).filter (fun p => p.1 + p.2.1 ≤ A),
        (p3 ((A : ℤ) - 2 - p.1 - p.2.1) : ℚ) * B0 A D p.1 p.2.1 p.2.2) +
      (∑ p ∈ (f1Dom A D).filter (fun p => p.1 + p.2.1 ≤ A),
        (T0 A p.1 - (p3 ((A : ℤ) - 1 - p.2.1) : ℚ) + (p3 ((A : ℤ) - 2 - p.1 - p.2.1) : ℚ)) *
          (p3 ((A : ℤ) - 2 - p.1 - p.2.1) : ℚ)) := by
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro p _; ring
  rw [hcomb1]; ring

def f1PolyInt (A D : ℤ) : ℤ :=
  (90720 + 531720 * A + 1472940 * A ^ 2 + 2494496 * A ^ 3 + 2786238 * A ^ 4 +
    2088471 * A ^ 5 + 1035720 * A ^ 6 + 324114 * A ^ 7 + 57582 * A ^ 8 + 4399 * A ^ 9) +
  D * (204120 + 1097280 * A + 2702610 * A ^ 2 + 3891132 * A ^ 3 + 3509100 * A ^ 4 +
    1999620 * A ^ 5 + 694890 * A ^ 6 + 133488 * A ^ 7 + 10800 * A ^ 8) +
  D ^ 2 * (170100 + 838026 * A + 1766394 * A ^ 2 + 2043657 * A ^ 3 + 1385370 * A ^ 4 +
    544509 * A ^ 5 + 114156 * A ^ 6 + 9828 * A ^ 7) +
  D ^ 3 * (68040 + 282744 * A + 471114 * A ^ 2 + 400680 * A ^ 3 + 182700 * A ^ 4 +
    42336 * A ^ 5 + 3906 * A ^ 6) +
  D ^ 4 * (11340 + 34398 * A + 39690 * A ^ 2 + 21735 * A ^ 3 + 5670 * A ^ 4 + 567 * A ^ 5)

private lemma f1Fast_eq_poly_small :
    ∀ A ∈ Finset.range 10, ∀ D ∈ Finset.range (10 - A),
      90720 * f1Fast A D = f1PolyInt A D := by
  decide +kernel

private lemma matCount_f1_eq_poly (A D : ℕ) :
    (matCount ![A, 2 * A + D, 2 * A + D, 2 * A + D] ![A, 2 * A + D, 2 * A + D, 2 * A + D] : ℚ) =
      (f1PolyInt A D : ℚ) / 90720 := by
  have hpoly : IsPoly 2 9 (fun x => (f1PolyInt (x 0) (x 1) : ℚ) / 90720) := by
    have hA := IsPoly.var 2 0; have hD := IsPoly.var 2 1
    have hA2 := hA.mul hA; have hA3 := hA2.mul hA; have hA4 := hA3.mul hA; have hA5 := hA4.mul hA
    have hA6 := hA5.mul hA; have hA7 := hA6.mul hA; have hA8 := hA7.mul hA; have hA9 := hA8.mul hA
    have hD2 := hD.mul hD; have hD3 := hD2.mul hD; have hD4 := hD3.mul hD
    have hP0 : IsPoly 2 9 (fun x =>
        (90720 : ℚ) + 531720 * x 0 + 1472940 * (x 0 : ℚ) ^ 2 + 2494496 * (x 0 : ℚ) ^ 3 + 2786238 * (x 0 : ℚ) ^ 4 +
        2088471 * (x 0 : ℚ) ^ 5 + 1035720 * (x 0 : ℚ) ^ 6 + 324114 * (x 0 : ℚ) ^ 7 + 57582 * (x 0 : ℚ) ^ 8 +
        4399 * (x 0 : ℚ) ^ 9) :=
      ((((((((((IsPoly.const 2 9 90720).add ((hA.smul 531720).mono (by omega))).add
        ((hA2.smul 1472940).mono (by omega))).add ((hA3.smul 2494496).mono (by omega))).add
        ((hA4.smul 2786238).mono (by omega))).add ((hA5.smul 2088471).mono (by omega))).add
        ((hA6.smul 1035720).mono (by omega))).add ((hA7.smul 324114).mono (by omega))).add
        ((hA8.smul 57582).mono (by omega))).add (hA9.smul 4399)).congr (fun x => by ring)
    have hP1 : IsPoly 2 8 (fun x =>
        (204120 : ℚ) + 1097280 * x 0 + 2702610 * (x 0 : ℚ) ^ 2 + 3891132 * (x 0 : ℚ) ^ 3 + 3509100 * (x 0 : ℚ) ^ 4 +
        1999620 * (x 0 : ℚ) ^ 5 + 694890 * (x 0 : ℚ) ^ 6 + 133488 * (x 0 : ℚ) ^ 7 + 10800 * (x 0 : ℚ) ^ 8) :=
      (((((((((IsPoly.const 2 8 204120).add ((hA.smul 1097280).mono (by omega))).add
        ((hA2.smul 2702610).mono (by omega))).add ((hA3.smul 3891132).mono (by omega))).add
        ((hA4.smul 3509100).mono (by omega))).add ((hA5.smul 1999620).mono (by omega))).add
        ((hA6.smul 694890).mono (by omega))).add ((hA7.smul 133488).mono (by omega))).add
        (hA8.smul 10800)).congr (fun x => by ring)
    have hP2 : IsPoly 2 7 (fun x =>
        (170100 : ℚ) + 838026 * x 0 + 1766394 * (x 0 : ℚ) ^ 2 + 2043657 * (x 0 : ℚ) ^ 3 + 1385370 * (x 0 : ℚ) ^ 4 +
        544509 * (x 0 : ℚ) ^ 5 + 114156 * (x 0 : ℚ) ^ 6 + 9828 * (x 0 : ℚ) ^ 7) :=
      ((((((((IsPoly.const 2 7 170100).add ((hA.smul 838026).mono (by omega))).add
        ((hA2.smul 1766394).mono (by omega))).add ((hA3.smul 2043657).mono (by omega))).add
        ((hA4.smul 1385370).mono (by omega))).add ((hA5.smul 544509).mono (by omega))).add
        ((hA6.smul 114156).mono (by omega))).add (hA7.smul 9828)).congr (fun x => by ring)
    have hP3 : IsPoly 2 6 (fun x =>
        (68040 : ℚ) + 282744 * x 0 + 471114 * (x 0 : ℚ) ^ 2 + 400680 * (x 0 : ℚ) ^ 3 + 182700 * (x 0 : ℚ) ^ 4 +
        42336 * (x 0 : ℚ) ^ 5 + 3906 * (x 0 : ℚ) ^ 6) :=
      (((((((IsPoly.const 2 6 68040).add ((hA.smul 282744).mono (by omega))).add
        ((hA2.smul 471114).mono (by omega))).add ((hA3.smul 400680).mono (by omega))).add
        ((hA4.smul 182700).mono (by omega))).add ((hA5.smul 42336).mono (by omega))).add
        (hA6.smul 3906)).congr (fun x => by ring)
    have hP4 : IsPoly 2 5 (fun x =>
        (11340 : ℚ) + 34398 * x 0 + 39690 * (x 0 : ℚ) ^ 2 + 21735 * (x 0 : ℚ) ^ 3 + 5670 * (x 0 : ℚ) ^ 4 +
        567 * (x 0 : ℚ) ^ 5) :=
      ((((((IsPoly.const 2 5 11340).add ((hA.smul 34398).mono (by omega))).add
        ((hA2.smul 39690).mono (by omega))).add ((hA3.smul 21735).mono (by omega))).add
        ((hA4.smul 5670).mono (by omega))).add (hA5.smul 567)).congr (fun x => by ring)
    have htot := (((hP0.add (hD.mul hP1)).add (hD2.mul hP2)).add (hD3.mul hP3)).add (hD4.mul hP4)
    exact (htot.smul (1 / 90720 : ℚ)).congr (fun x => by unfold f1PolyInt; push_cast; ring)
  have hf := matCount_f1_eq_f1Fast A D
  have hfq : (matCount ![A, 2 * A + D, 2 * A + D, 2 * A + D] ![A, 2 * A + D, 2 * A + D, 2 * A + D] : ℚ) =
      (f1Fast A D : ℚ) := by exact_mod_cast hf
  rw [hfq]
  apply IsPoly2_eq_of_eq_on_tri (f := fun A D => (f1Fast A D : ℚ))
    (g := fun A D => (f1PolyInt A D : ℚ) / 90720) isPoly_f1Fast hpoly
  intro a b hab
  have h := f1Fast_eq_poly_small a (Finset.mem_range.mpr (by omega)) b (Finset.mem_range.mpr (by omega))
  have hq : (90720 : ℚ) * (f1Fast a b : ℚ) = (f1PolyInt a b : ℚ) := by exact_mod_cast h
  linarith

/-! ## Section 4: Complement Symmetry and 5-Rook-Class Inclusion-Exclusion -/

/-- Number of `4 × 4` matrices over `0..n` with every row sum and column sum equal to `S`. -/
noncomputable def c_count (n S : ℕ) : ℕ :=
  Nat.card { M : Fin 4 → Fin 4 → ℕ //
    (∀ i j, M i j ≤ n) ∧ (∀ i, ∑ j, M i j = S) ∧ (∀ j, ∑ i, M i j = S) }

private lemma finite_c_count (n S : ℕ) :
    Finite { M : Fin 4 → Fin 4 → ℕ //
      (∀ i j, M i j ≤ n) ∧ (∀ i, ∑ j, M i j = S) ∧ (∀ j, ∑ i, M i j = S) } :=
  Finite.of_injective
    (fun M => fun i j : Fin 4 => (⟨M.val i j, Nat.lt_succ_of_le (M.prop.1 i j)⟩ : Fin (n + 1)))
    (fun a b h => Subtype.ext (funext fun i => funext fun j => congrArg Fin.val (congrFun (congrFun h i) j)))

/-- Partition `a(n)` by common line sum `S ∈ 0..4n`. -/
private lemma a_eq_sum_c_count (n : ℕ) :
    OMA.S_oeis_a202786.a n = ∑ S ∈ Finset.range (4 * n + 1), c_count n S := by
  unfold OMA.S_oeis_a202786.a c_count
  rw [← Nat.card_coe_set_eq]
  let Aset := { M : Fin 4 → Fin 4 → ℕ |
    (∀ i j, M i j ≤ n) ∧ (∀ i, ∑ j, M i j = ∑ j, M 0 j) ∧ (∀ j, ∑ i, M i j = ∑ k, M 0 k) }
  change Nat.card { M : Fin 4 → Fin 4 → ℕ // M ∈ Aset } = _
  have hfin_sig : ∀ S : Finset.range (4 * n + 1),
      Finite { M : Fin 4 → Fin 4 → ℕ // (∀ i j, M i j ≤ n) ∧ (∀ i, ∑ j, M i j = S.val) ∧ (∀ j, ∑ i, M i j = S.val) } :=
    fun S => finite_c_count n S.val
  have heq : { M : Fin 4 → Fin 4 → ℕ // M ∈ Aset } ≃
      Σ S : Finset.range (4 * n + 1),
        { M : Fin 4 → Fin 4 → ℕ // (∀ i j, M i j ≤ n) ∧ (∀ i, ∑ j, M i j = S.val) ∧ (∀ j, ∑ i, M i j = S.val) } :=
    { toFun := fun M =>
        ⟨⟨∑ j : Fin 4, M.val 0 j, by
          rw [Finset.mem_range, Fin.sum_univ_four]
          have h0 := M.prop.1 0 0; have h1 := M.prop.1 0 1; have h2 := M.prop.1 0 2; have h3 := M.prop.1 0 3
          omega⟩,
         ⟨M.val, M.prop.1, M.prop.2.1, M.prop.2.2⟩⟩
      invFun := fun ⟨S, M⟩ =>
        ⟨M.val, M.prop.1,
          fun i => (M.prop.2.1 i).trans (M.prop.2.1 0).symm,
          fun j => (M.prop.2.2 j).trans (M.prop.2.1 0).symm⟩
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨s, hs⟩, M⟩ => by
        have hS : (∑ j : Fin 4, M.val 0 j) = s := M.prop.2.1 0
        refine Sigma.ext (Subtype.ext hS) ?_
        exact (Subtype.heq_iff_coe_eq (fun _ => by dsimp only; rw [hS])).mpr rfl }
  rw [Nat.card_congr heq, Nat.card_sigma, Finset.univ_eq_attach, Finset.sum_attach (Finset.range (4 * n + 1))
    (fun S => Nat.card { M : Fin 4 → Fin 4 → ℕ // (∀ i j, M i j ≤ n) ∧ (∀ i, ∑ j, M i j = S) ∧ (∀ j, ∑ i, M i j = S) })]

/-- Complement involution `M ↦ n - M`: `c_count n (4 * n - S) = c_count n S`. -/
private lemma c_count_symm (n S : ℕ) (hS : S ≤ 4 * n) :
    c_count n (4 * n - S) = c_count n S := by
  unfold c_count
  refine Nat.card_congr
    { toFun := fun M =>
        ⟨fun i j => n - M.val i j, fun _ _ => Nat.sub_le n _,
          fun i => by
            have h := M.prop.2.1 i
            have h0 := M.prop.1 i 0; have h1 := M.prop.1 i 1; have h2 := M.prop.1 i 2; have h3 := M.prop.1 i 3
            rw [Fin.sum_univ_four] at h ⊢; dsimp only; omega,
          fun j => by
            have h := M.prop.2.2 j
            have h0 := M.prop.1 0 j; have h1 := M.prop.1 1 j; have h2 := M.prop.1 2 j; have h3 := M.prop.1 3 j
            rw [Fin.sum_univ_four] at h ⊢; dsimp only; omega⟩
      invFun := fun M =>
        ⟨fun i j => n - M.val i j, fun _ _ => Nat.sub_le n _,
          fun i => by
            have h := M.prop.2.1 i
            have h0 := M.prop.1 i 0; have h1 := M.prop.1 i 1; have h2 := M.prop.1 i 2; have h3 := M.prop.1 i 3
            rw [Fin.sum_univ_four] at h ⊢; dsimp only; omega,
          fun j => by
            have h := M.prop.2.2 j
            have h0 := M.prop.1 0 j; have h1 := M.prop.1 1 j; have h2 := M.prop.1 2 j; have h3 := M.prop.1 3 j
            rw [Fin.sum_univ_four] at h ⊢; dsimp only; omega⟩
      left_inv := fun M => Subtype.ext (funext fun i => funext fun j => Nat.sub_sub_self (M.prop.1 i j))
      right_inv := fun M => Subtype.ext (funext fun i => funext fun j => Nat.sub_sub_self (M.prop.1 i j)) }

/-- Fold `a(n)` in half: `(a n : ℚ) = 2 * ∑_{S=0}^{2n} c(n, S) - c(n, 2n)`. -/
private lemma a_eq_two_sum_sub_mid (n : ℕ) :
    (OMA.S_oeis_a202786.a n : ℚ) =
      2 * (∑ S ∈ Finset.range (2 * n + 1), (c_count n S : ℚ)) - (c_count n (2 * n) : ℚ) := by
  have hnat : OMA.S_oeis_a202786.a n + c_count n (2 * n) = 2 * ∑ S ∈ Finset.range (2 * n + 1), c_count n S := by
    rw [a_eq_sum_c_count]
    have hsplit : Finset.range (4 * n + 1) = Finset.range (2 * n + 1) ∪ Finset.Icc (2 * n + 1) (4 * n) := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.range (2 * n + 1)) (Finset.Icc (2 * n + 1) (4 * n)) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Finset.mem_range, Finset.mem_Icc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hhi : (∑ S ∈ Finset.Icc (2 * n + 1) (4 * n), c_count n S) =
        ∑ S ∈ Finset.range (2 * n), c_count n S := by
      refine Finset.sum_bij (fun S _ => 4 * n - S) ?_ ?_ ?_ ?_
      · intro S hS; simp only [Finset.mem_Icc] at hS; simp only [Finset.mem_range]; omega
      · intro S1 h1 S2 h2 h; simp only [Finset.mem_Icc] at h1 h2; omega
      · intro T hT; simp only [Finset.mem_range] at hT
        exact ⟨4 * n - T, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro S hS; simp only [Finset.mem_Icc] at hS
        exact (c_count_symm n S (by omega)).symm
    rw [hhi, Finset.sum_range_succ (f := fun S => c_count n S) (2 * n)]
    omega
  have hq : (OMA.S_oeis_a202786.a n : ℚ) + (c_count n (2 * n) : ℚ) =
      2 * ∑ S ∈ Finset.range (2 * n + 1), (c_count n S : ℚ) := by exact_mod_cast hnat
  linarith

/-- Row and column permutation invariance of `matCount`. -/
private lemma matCount_perm (r c : Fin 4 → ℕ) (σ τ : Equiv.Perm (Fin 4)) :
    matCount (fun i => r (σ i)) (fun j => c (τ j)) = matCount r c := by
  unfold matCount
  refine Nat.card_congr
    { toFun := fun M =>
        ⟨fun i j => M.val (σ.symm i) (τ.symm j),
          fun i => by rw [Equiv.sum_comp τ.symm (fun j => M.val (σ.symm i) j), M.prop.1]; dsimp only; rw [Equiv.apply_symm_apply],
          fun j => by rw [Equiv.sum_comp σ.symm (fun i => M.val i (τ.symm j)), M.prop.2]; dsimp only; rw [Equiv.apply_symm_apply]⟩
      invFun := fun M =>
        ⟨fun i j => M.val (σ i) (τ j),
          fun i => by rw [Equiv.sum_comp τ (fun j => M.val (σ i) j), M.prop.1],
          fun j => by rw [Equiv.sum_comp σ (fun i => M.val i (τ j)), M.prop.2]⟩
      left_inv := fun M => Subtype.ext (funext fun i => funext fun j => by simp)
      right_inv := fun M => Subtype.ext (funext fun i => funext fun j => by simp) }

/-- For `S ≤ n`, the entry bound `≤ n` is vacuous, so `c_count n S = f₀(S)`. -/
private lemma c_count_le (n S : ℕ) (hS : S ≤ n) :
    (c_count n S : ℚ) = (f0PolyInt S : ℚ) / 11340 := by
  have heq : c_count n S = matCount ![S, S, S, S] ![S, S, S, S] := by
    unfold c_count matCount
    have hconst : ∀ i : Fin 4, (![S, S, S, S] : Fin 4 → ℕ) i = S := fun i => by fin_cases i <;> rfl
    refine Nat.card_congr
      { toFun := fun M => ⟨M.val, fun i => by rw [hconst]; exact M.prop.2.1 i,
                                  fun j => by rw [hconst]; exact M.prop.2.2 j⟩
        invFun := fun M => ⟨M.val,
          fun i j => by
            have hle : M.val i j ≤ ∑ j' : Fin 4, M.val i j' :=
              Finset.single_le_sum (f := fun j' => M.val i j') (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
            have hr := M.prop.1 i; rw [hconst] at hr; omega,
          fun i => by have hr := M.prop.1 i; rwa [hconst] at hr,
          fun j => by have hc := M.prop.2 j; rwa [hconst] at hc⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [heq]
  have hf := matCount_f0_eq_f0Fast S
  have hfq : (matCount ![S, S, S, S] ![S, S, S, S] : ℚ) = (f0Fast S : ℚ) := by exact_mod_cast hf
  rw [hfq, f0Fast_eq_poly]

/-- A subset of `Fin 4 × Fin 4` is a rook placement if distinct cells share neither row nor column. -/
def isRook (T : Finset (Fin 4 × Fin 4)) : Prop :=
  ∀ e1 ∈ T, ∀ e2 ∈ T, e1 ≠ e2 → e1.1 ≠ e2.1 ∧ e1.2 ≠ e2.2

instance : DecidablePred isRook := fun T => by unfold isRook; infer_instance

/-- Every subset of `Fin 4` of cardinality `k` can be permuted to `{0, ..., k - 1}`. -/
private lemma exists_perm_of_card (R : Finset (Fin 4)) :
    ∃ σ : Equiv.Perm (Fin 4), ∀ i : Fin 4, σ i ∈ R ↔ i.val < R.card := by
  revert R; decide

/-- Canonical `k`-rook row/column sum vector (`k` entries `A`, `4 - k` entries `S`). -/
def rkVec (k A S : ℕ) : Fin 4 → ℕ :=
  fun i => if i.val < k then A else S

private lemma rkVec_eq_0 (A S : ℕ) : rkVec 0 A S = ![S, S, S, S] := by funext i; fin_cases i <;> rfl
private lemma rkVec_eq_1 (A S : ℕ) : rkVec 1 A S = ![A, S, S, S] := by funext i; fin_cases i <;> rfl
private lemma rkVec_eq_2 (A S : ℕ) : rkVec 2 A S = ![A, A, S, S] := by funext i; fin_cases i <;> rfl
private lemma rkVec_eq_3 (A S : ℕ) : rkVec 3 A S = ![A, A, A, S] := by funext i; fin_cases i <;> rfl
private lemma rkVec_eq_4 (A S : ℕ) : rkVec 4 A S = ![A, A, A, A] := by funext i; fin_cases i <;> rfl

/-- Cardinality of rook placements of size `k ∈ {0, 1, 2, 3, 4}` on `4 × 4`. -/
private lemma card_rooks_0 :
    ((Finset.univ : Finset (Finset (Fin 4 × Fin 4))).filter (fun T => isRook T ∧ T.card = 0)).card = 1 := by
  have h : (Finset.univ : Finset (Finset (Fin 4 × Fin 4))).filter (fun T => isRook T ∧ T.card = 0) = {∅} := by
    ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Finset.card_eq_zero]
    exact ⟨fun h => h.2, fun h => ⟨by rw [h]; intro _ hx; simp at hx, h⟩⟩
  rw [h, Finset.card_singleton]

private lemma card_rooks_1 :
    ((Finset.univ : Finset (Finset (Fin 4 × Fin 4))).filter (fun T => isRook T ∧ T.card = 1)).card = 16 := by
  have h2 : ((Finset.univ : Finset (Finset (Fin 4 × Fin 4))).filter (fun T => isRook T ∧ T.card = 1)).card =
      (Finset.univ : Finset (Fin 4 × Fin 4)).card := by
    symm
    refine Finset.card_bij (fun e _ => ({e} : Finset (Fin 4 × Fin 4))) ?_ ?_ ?_
    · intro e _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_singleton, and_true]
      intro e1 h1 e2 h2 hne
      rw [Finset.mem_singleton] at h1 h2; exact absurd (h1.trans h2.symm) hne
    · intro e1 _ e2 _ hEq; exact Finset.singleton_injective hEq
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_eq_one] at hT
      rcases hT.2 with ⟨e, rfl⟩
      exact ⟨e, Finset.mem_univ _, rfl⟩
  rw [h2]; decide

private lemma card_rooks_2 :
    ((Finset.univ : Finset (Finset (Fin 4 × Fin 4))).filter (fun T => isRook T ∧ T.card = 2)).card = 72 := by
  let P := (Finset.univ : Finset ((Fin 4 × Fin 4) × (Fin 4 × Fin 4))).filter
    (fun p => p.1.1 < p.2.1 ∧ p.1.2 ≠ p.2.2)
  have hcard : P.card = 72 := by decide
  rw [← hcard]
  symm
  refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset (Fin 4 × Fin 4))) ?_ ?_ ?_
  · intro p hp
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hne : p.1 ≠ p.2 := fun h => ne_of_lt hp.1 (congrArg Prod.fst h)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_pair hne, and_true]
    intro e1 h1 e2 h2 h12
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact absurd rfl h12
    · exact ⟨ne_of_lt hp.1, hp.2⟩
    · exact ⟨ne_of_gt hp.1, hp.2.symm⟩
    · exact absurd rfl h12
  · intro p1 hp1 p2 hp2 hEq
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    have h1 : p1.1 ∈ ({p2.1, p2.2} : Finset _) := by rw [← hEq]; simp
    have h2 : p1.2 ∈ ({p2.1, p2.2} : Finset _) := by rw [← hEq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (h1.trans h2.symm) (fun h => ne_of_lt hp1.1 (congrArg Prod.fst h))
    · exact Prod.ext h1 h2
    · have : p2.2.1 < p2.1.1 := by rw [← h1, ← h2]; exact hp1.1
      exact absurd (lt_trans hp2.1 this) (lt_irrefl _)
    · exact absurd (h1.trans h2.symm) (fun h => ne_of_lt hp1.1 (congrArg Prod.fst h))
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_eq_two] at hT
    rcases hT.2 with ⟨e1, e2, hne, rfl⟩
    have hr := hT.1 e1 (by simp) e2 (by simp) hne
    rcases lt_or_gt_of_ne hr.1 with hlt | hgt
    · exact ⟨(e1, e2), by simp [P, hlt, hr.2], rfl⟩
    · exact ⟨(e2, e1), by simp [P, hgt, hr.2.symm], Finset.pair_comm e2 e1⟩

private lemma card_rooks_4 :
    ((Finset.univ : Finset (Finset (Fin 4 × Fin 4))).filter (fun T => isRook T ∧ T.card = 4)).card = 24 := by
  have hcard : (Finset.univ : Finset (Equiv.Perm (Fin 4))).card = 24 := by decide
  rw [← hcard]
  symm
  refine Finset.card_bij (fun σ _ => Finset.univ.image (fun i : Fin 4 => (i, σ i))) ?_ ?_ ?_
  · intro σ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · intro e1 h1 e2 h2 hne
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
      rcases h1 with ⟨i1, rfl⟩; rcases h2 with ⟨i2, rfl⟩
      have hi : i1 ≠ i2 := fun h => hne (by rw [h])
      exact ⟨hi, fun h => hi (σ.injective h)⟩
    · rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]; decide
  · intro σ1 _ σ2 _ hEq
    refine Equiv.ext fun i => ?_
    have hmem : (i, σ1 i) ∈ Finset.univ.image (fun k : Fin 4 => (k, σ2 k)) := by
      rw [← hEq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hmem
    rcases hmem with ⟨k, hk⟩
    rcases Prod.mk.inj hk with ⟨rfl, hval⟩
    exact hval.symm
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    have hinj1 : Set.InjOn Prod.fst (T : Set (Fin 4 × Fin 4)) := by
      intro e1 h1 e2 h2 hEq
      by_contra hne; exact (hT.1 e1 h1 e2 h2 hne).1 hEq
    have hinj2 : Set.InjOn Prod.snd (T : Set (Fin 4 × Fin 4)) := by
      intro e1 h1 e2 h2 hEq
      by_contra hne; exact (hT.1 e1 h1 e2 h2 hne).2 hEq
    have hR : T.image Prod.fst = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injOn hinj1, hT.2]; decide)
    have hC : T.image Prod.snd = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injOn hinj2, hT.2]; decide)
    have hex : ∀ i : Fin 4, ∃! j : Fin 4, (i, j) ∈ T := by
      intro i
      have hi : i ∈ T.image Prod.fst := by rw [hR]; exact Finset.mem_univ i
      rw [Finset.mem_image] at hi
      rcases hi with ⟨⟨i', j⟩, hmem, rfl⟩
      refine ⟨j, hmem, fun j' hj' => ?_⟩
      by_contra hne
      exact (hT.1 (i', j') hj' (i', j) hmem (fun h => hne (Prod.mk.inj h).2)).1 rfl
    let f : Fin 4 → Fin 4 := fun i => (hex i).choose
    have hfmem : ∀ i, (i, f i) ∈ T := fun i => (hex i).choose_spec.1
    have hfinj : Function.Injective f := by
      intro i1 i2 hEq
      by_contra hne
      exact (hT.1 (i1, f i1) (hfmem i1) (i2, f i2) (hfmem i2) (fun h => hne (Prod.mk.inj h).1)).2 hEq
    let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
    refine ⟨σ, Finset.mem_univ _, ?_⟩
    ext ⟨i, j⟩
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hk⟩
      rcases Prod.mk.inj hk with ⟨rfl, rfl⟩
      exact hfmem k
    · intro hij
      exact ⟨i, Prod.ext rfl ((hex i).choose_spec.2 j hij).symm⟩

private lemma card_rooks_3 :
    ((Finset.univ : Finset (Finset (Fin 4 × Fin 4))).filter (fun T => isRook T ∧ T.card = 3)).card = 96 := by
  have hcard : (Finset.univ : Finset (Equiv.Perm (Fin 4) × Fin 4)).card = 96 := by decide
  rw [← hcard]
  symm
  refine Finset.card_bij (fun p _ => (Finset.univ.erase p.2).image (fun i : Fin 4 => (i, p.1 i))) ?_ ?_ ?_
  · rintro ⟨σ, i0⟩ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · intro e1 h1 e2 h2 hne
      simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at h1 h2
      rcases h1 with ⟨i1, _, rfl⟩; rcases h2 with ⟨i2, _, rfl⟩
      have hi : i1 ≠ i2 := fun h => hne (by rw [h])
      exact ⟨hi, fun h => hi (σ.injective h)⟩
    · rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
          Finset.card_erase_of_mem (Finset.mem_univ i0)]
      decide
  · rintro ⟨σ1, i1⟩ _ ⟨σ2, i2⟩ _ hEq
    have hR1 : ((Finset.univ.erase i1).image (fun i : Fin 4 => (i, σ1 i))).image Prod.fst = Finset.univ.erase i1 := by
      ext x; simp [Finset.mem_image]
    have hR2 : ((Finset.univ.erase i2).image (fun i : Fin 4 => (i, σ2 i))).image Prod.fst = Finset.univ.erase i2 := by
      ext x; simp [Finset.mem_image]
    have hi : i1 = i2 := by
      have h : Finset.univ.erase i1 = Finset.univ.erase i2 := by rw [← hR1, ← hR2, hEq]
      by_contra hne
      have hmem : i1 ∈ Finset.univ.erase i2 := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i1⟩
      rw [← h] at hmem; exact (Finset.mem_erase.mp hmem).1 rfl
    subst hi
    have hσ_ne : ∀ i : Fin 4, i ≠ i1 → σ1 i = σ2 i := by
      intro i hi
      have hmem : (i, σ1 i) ∈ (Finset.univ.erase i1).image (fun k : Fin 4 => (k, σ2 k)) := by
        rw [← hEq]; exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
      simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hmem
      rcases hmem with ⟨k, _, hk⟩
      rcases Prod.mk.inj hk with ⟨rfl, hv⟩; exact hv.symm
    have hσ : σ1 = σ2 := by
      refine Equiv.ext fun i => ?_
      by_cases hi : i = i1
      · subst i
        have hsum1 : ∑ k : Fin 4, (σ1 k).val = ∑ k : Fin 4, k.val := Equiv.sum_comp σ1 (fun k : Fin 4 => k.val)
        have hsum2 : ∑ k : Fin 4, (σ2 k).val = ∑ k : Fin 4, k.val := Equiv.sum_comp σ2 (fun k : Fin 4 => k.val)
        have h1 := Finset.add_sum_erase Finset.univ (fun k : Fin 4 => (σ1 k).val) (Finset.mem_univ i1)
        have h2 := Finset.add_sum_erase Finset.univ (fun k : Fin 4 => (σ2 k).val) (Finset.mem_univ i1)
        have her : ∑ k ∈ Finset.univ.erase i1, (σ1 k).val = ∑ k ∈ Finset.univ.erase i1, (σ2 k).val :=
          Finset.sum_congr rfl (fun k hk => by rw [hσ_ne k (Finset.mem_erase.mp hk).1])
        exact Fin.ext (by omega)
      · exact hσ_ne i hi
    exact Prod.ext hσ rfl
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    have hinj1 : Set.InjOn Prod.fst (T : Set (Fin 4 × Fin 4)) := fun e1 h1 e2 h2 hEq => by
      by_contra hne; exact (hT.1 e1 h1 e2 h2 hne).1 hEq
    have hinj2 : Set.InjOn Prod.snd (T : Set (Fin 4 × Fin 4)) := fun e1 h1 e2 h2 hEq => by
      by_contra hne; exact (hT.1 e1 h1 e2 h2 hne).2 hEq
    have hRc : (Finset.univ \ T.image Prod.fst).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_image_of_injOn hinj1, hT.2]; decide
    have hCc : (Finset.univ \ T.image Prod.snd).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_image_of_injOn hinj2, hT.2]; decide
    rcases Finset.card_eq_one.mp hRc with ⟨i0, hi0⟩
    rcases Finset.card_eq_one.mp hCc with ⟨j0, hj0⟩
    have hi0_not : i0 ∉ T.image Prod.fst := by
      have : i0 ∈ Finset.univ \ T.image Prod.fst := by rw [hi0]; simp
      exact (Finset.mem_sdiff.mp this).2
    have hj0_not : j0 ∉ T.image Prod.snd := by
      have : j0 ∈ Finset.univ \ T.image Prod.snd := by rw [hj0]; simp
      exact (Finset.mem_sdiff.mp this).2
    have hex : ∀ i : Fin 4, i ≠ i0 → ∃! j : Fin 4, (i, j) ∈ T := by
      intro i hi
      have hmem : i ∈ T.image Prod.fst := by
        by_contra hn
        have : i ∈ Finset.univ \ T.image Prod.fst := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hn⟩
        rw [hi0, Finset.mem_singleton] at this; exact hi this
      rw [Finset.mem_image] at hmem
      rcases hmem with ⟨⟨i', j⟩, hTmem, rfl⟩
      refine ⟨j, hTmem, fun j' hj' => ?_⟩
      by_contra hne
      exact (hT.1 (i', j') hj' (i', j) hTmem (fun h => hne (Prod.mk.inj h).2)).1 rfl
    let f : Fin 4 → Fin 4 := fun i => if h : i = i0 then j0 else (hex i h).choose
    have hfinj : Function.Injective f := by
      intro a b hEq
      by_cases ha : a = i0 <;> by_cases hb : b = i0
      · exact ha.trans hb.symm
      · simp only [f, dif_pos ha, dif_neg hb] at hEq
        have hmem : (b, j0) ∈ T := by rw [hEq]; exact (hex b hb).choose_spec.1
        exact absurd (Finset.mem_image.mpr ⟨(b, j0), hmem, rfl⟩) hj0_not
      · simp only [f, dif_neg ha, dif_pos hb] at hEq
        have hmem : (a, j0) ∈ T := by rw [← hEq]; exact (hex a ha).choose_spec.1
        exact absurd (Finset.mem_image.mpr ⟨(a, j0), hmem, rfl⟩) hj0_not
      · simp only [f, dif_neg ha, dif_neg hb] at hEq
        by_contra hne
        exact (hT.1 (a, (hex a ha).choose) (hex a ha).choose_spec.1
          (b, (hex b hb).choose) (hex b hb).choose_spec.1 (fun h => hne (Prod.mk.inj h).1)).2 hEq
    let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
    refine ⟨(σ, i0), Finset.mem_univ _, ?_⟩
    ext ⟨i, j⟩
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨k, hk, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      change (k, f k) ∈ T; simp only [f, dif_neg hk]; exact (hex k hk).choose_spec.1
    · intro hij
      have hne : i ≠ i0 := fun h => hi0_not (Finset.mem_image.mpr ⟨(i, j), hij, h⟩)
      refine ⟨i, hne, Prod.ext rfl ?_⟩
      change f i = j; simp only [f, dif_neg hne]
      exact ((hex i hne).choose_spec.2 j hij).symm

/-- 5-rook-class inclusion-exclusion formula for `c_count n S` when `n + 1 ≤ S ≤ 2 * n`. -/
private lemma c_count_mid_ie (n S : ℕ) (hlo : n + 1 ≤ S) (hhi : S ≤ 2 * n) :
    (c_count n S : ℚ) =
      (matCount ![S, S, S, S] ![S, S, S, S] : ℚ)
      - 16 * (matCount ![S - n - 1, S, S, S] ![S - n - 1, S, S, S] : ℚ)
      + 72 * (matCount ![S - n - 1, S - n - 1, S, S] ![S - n - 1, S - n - 1, S, S] : ℚ)
      - 96 * (matCount ![S - n - 1, S - n - 1, S - n - 1, S] ![S - n - 1, S - n - 1, S - n - 1, S] : ℚ)
      + 24 * (matCount ![S - n - 1, S - n - 1, S - n - 1, S - n - 1]
          ![S - n - 1, S - n - 1, S - n - 1, S - n - 1] : ℚ) := by
  let U := { M : Fin 4 → Fin 4 → ℕ // (∀ i, ∑ j, M i j = S) ∧ (∀ j, ∑ i, M i j = S) }
  have hfinU : Finite U := by
    haveI := finite_matCount ![S, S, S, S] ![S, S, S, S]
    have hconst : ∀ i : Fin 4, (![S, S, S, S] : Fin 4 → ℕ) i = S := fun i => by fin_cases i <;> rfl
    refine Finite.of_injective (fun M : U => (⟨M.val,
      fun i => by rw [hconst]; exact M.prop.1 i,
      fun j => by rw [hconst]; exact M.prop.2 j⟩ :
      { M : Fin 4 → Fin 4 → ℕ // (∀ i, ∑ j, M i j = ![S, S, S, S] i) ∧ (∀ j, ∑ i, M i j = ![S, S, S, S] j) }))
      (fun _ _ h => Subtype.ext (congrArg Subtype.val h : _))
  let _ : Fintype U := Fintype.ofFinite U
  -- Inclusion-exclusion via product over Fin 4 × Fin 4
  have hIE : (c_count n S : ℚ) =
      ∑ T : Finset (Fin 4 × Fin 4), (-1 : ℚ) ^ T.card *
        (Nat.card { M : U // ∀ e ∈ T, n + 1 ≤ M.val e.1 e.2 } : ℚ) := by
    have hprod : ∀ M : U,
        (∏ e : Fin 4 × Fin 4, ((if n + 1 ≤ M.val e.1 e.2 then (-1 : ℚ) else 0) + 1)) =
        if ∀ i j, M.val i j ≤ n then 1 else 0 := by
      intro M
      by_cases hall : ∀ i j, M.val i j ≤ n
      · rw [if_pos hall]
        refine Finset.prod_eq_one (fun e _ => ?_)
        rw [if_neg (by have := hall e.1 e.2; omega), zero_add]
      · rw [if_neg hall]
        push Not at hall
        rcases hall with ⟨i, j, hij⟩
        exact Finset.prod_eq_zero (Finset.mem_univ (i, j)) (by dsimp only; rw [if_pos (by omega)]; ring)
    have hLHS : (∑ M : U, ∏ e : Fin 4 × Fin 4, ((if n + 1 ≤ M.val e.1 e.2 then (-1 : ℚ) else 0) + 1)) =
        (c_count n S : ℚ) := by
      simp_rw [hprod]
      have heq : { M : Fin 4 → Fin 4 → ℕ // (∀ i j, M i j ≤ n) ∧ (∀ i, ∑ j, M i j = S) ∧ (∀ j, ∑ i, M i j = S) } ≃
          { M : U // ∀ i j, M.val i j ≤ n } :=
        { toFun := fun M => ⟨⟨M.val, M.prop.2.1, M.prop.2.2⟩, M.prop.1⟩
          invFun := fun M => ⟨M.val.val, M.prop, M.val.prop.1, M.val.prop.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      unfold c_count
      rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_filter,
        Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [← hLHS]
    simp_rw [Finset.prod_add, Finset.prod_const_one, mul_one]
    rw [Finset.sum_comm]
    -- Wait: Finset.prod_add sums over `T ∈ powerset univ`, which equals `Finset.univ : Finset (Finset _)`!
    have hpow : (Finset.univ : Finset (Fin 4 × Fin 4)).powerset = Finset.univ := by
      ext T; simp
    rw [hpow]
    apply Finset.sum_congr rfl; intro T _
    have hinner : ∀ M : U, (∏ e ∈ T, if n + 1 ≤ M.val e.1 e.2 then (-1 : ℚ) else 0) =
        if ∀ e ∈ T, n + 1 ≤ M.val e.1 e.2 then (-1 : ℚ) ^ T.card else 0 := by
      intro M
      by_cases hT : ∀ e ∈ T, n + 1 ≤ M.val e.1 e.2
      · rw [if_pos hT, Finset.prod_congr rfl (fun e he => if_pos (hT e he)), Finset.prod_const]
      · rw [if_neg hT]
        push Not at hT; rcases hT with ⟨e, he, hlt⟩
        exact Finset.prod_eq_zero he (if_neg (by omega))
    simp_rw [hinner]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  -- Evaluate each term T: 0 if ¬isRook T, and matCount (rkVec T.card (S-n-1) S) otherwise!
  have hnonrook : ∀ T : Finset (Fin 4 × Fin 4), ¬ isRook T →
      Nat.card { M : U // ∀ e ∈ T, n + 1 ≤ M.val e.1 e.2 } = 0 := by
    intro T hnr
    have hempty : IsEmpty { M : U // ∀ e ∈ T, n + 1 ≤ M.val e.1 e.2 } := by
      refine ⟨fun ⟨M, hM⟩ => ?_⟩
      unfold isRook at hnr; push Not at hnr
      rcases hnr with ⟨e1, h1, e2, h2, hne, hrc⟩
      by_cases hr : e1.1 = e2.1
      · have hc : e1.2 ≠ e2.2 := fun hc => hne (Prod.ext hr hc)
        have hsum := M.prop.1 e1.1
        have hle : M.val e1.1 e1.2 + M.val e1.1 e2.2 ≤ ∑ j : Fin 4, M.val e1.1 j := by
          have := Finset.sum_le_sum_of_subset_of_nonneg (s := ({e1.2, e2.2} : Finset (Fin 4))) (t := Finset.univ)
            (f := fun j => M.val e1.1 j) (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
          rwa [Finset.sum_pair hc] at this
        have h1' := hM e1 h1; have h2' := hM e2 h2; rw [← hr] at h2'
        omega
      · have hc : e1.2 = e2.2 := hrc hr
        have hsum := M.prop.2 e1.2
        have hle : M.val e1.1 e1.2 + M.val e2.1 e1.2 ≤ ∑ i : Fin 4, M.val i e1.2 := by
          have := Finset.sum_le_sum_of_subset_of_nonneg (s := ({e1.1, e2.1} : Finset (Fin 4))) (t := Finset.univ)
            (f := fun i => M.val i e1.2) (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
          rwa [Finset.sum_pair hr] at this
        have h1' := hM e1 h1; have h2' := hM e2 h2; rw [← hc] at h2'
        omega
    let _ : Fintype { M : U // ∀ e ∈ T, n + 1 ≤ M.val e.1 e.2 } := Fintype.ofIsEmpty
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
  have hrook_card : ∀ T : Finset (Fin 4 × Fin 4), isRook T →
      Nat.card { M : U // ∀ e ∈ T, n + 1 ≤ M.val e.1 e.2 } =
        matCount (rkVec T.card (S - n - 1) S) (rkVec T.card (S - n - 1) S) := by
    intro T hT
    let rT : Fin 4 → ℕ := fun i => if i ∈ T.image Prod.fst then S - n - 1 else S
    let cT : Fin 4 → ℕ := fun j => if j ∈ T.image Prod.snd then S - n - 1 else S
    have hsub : Nat.card { M : U // ∀ e ∈ T, n + 1 ≤ M.val e.1 e.2 } = matCount rT cT := by
      unfold matCount
      have hrow_uniq : ∀ i : Fin 4, i ∈ T.image Prod.fst → ∃! j : Fin 4, (i, j) ∈ T := by
        intro i hi; rw [Finset.mem_image] at hi; rcases hi with ⟨⟨i', j⟩, hmem, rfl⟩
        refine ⟨j, hmem, fun j' hj' => ?_⟩
        by_contra hne; exact (hT (i', j') hj' (i', j) hmem (fun h => hne (Prod.mk.inj h).2)).1 rfl
      have hcol_uniq : ∀ j : Fin 4, j ∈ T.image Prod.snd → ∃! i : Fin 4, (i, j) ∈ T := by
        intro j hj; rw [Finset.mem_image] at hj; rcases hj with ⟨⟨i, j'⟩, hmem, rfl⟩
        refine ⟨i, hmem, fun i' hi' => ?_⟩
        by_contra hne; exact (hT (i', j') hi' (i, j') hmem (fun h => hne (Prod.mk.inj h).1)).2 rfl
      refine Nat.card_congr
        { toFun := fun M =>
            ⟨fun i j => if (i, j) ∈ T then M.val.val i j - (n + 1) else M.val.val i j,
              fun i => by
                dsimp only [rT]
                by_cases hi : i ∈ T.image Prod.fst
                · rw [if_pos hi]
                  rcases hrow_uniq i hi with ⟨j0, hj0, huniq⟩
                  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0), if_pos hj0]
                  have hrest : ∑ j ∈ Finset.univ.erase j0, (if (i, j) ∈ T then M.val.val i j - (n + 1) else M.val.val i j) =
                      ∑ j ∈ Finset.univ.erase j0, M.val.val i j :=
                    Finset.sum_congr rfl (fun j hj => if_neg (fun h => (Finset.mem_erase.mp hj).1 (huniq j h)))
                  rw [hrest]
                  have hsum := M.val.prop.1 i
                  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)] at hsum
                  have hge := M.prop (i, j0) hj0; dsimp only at hge; omega
                · rw [if_neg hi]
                  have hall : ∀ j : Fin 4, (i, j) ∉ T := fun j h => hi (Finset.mem_image.mpr ⟨(i, j), h, rfl⟩)
                  simp_rw [if_neg (hall _)]; exact M.val.prop.1 i,
              fun j => by
                dsimp only [cT]
                by_cases hj : j ∈ T.image Prod.snd
                · rw [if_pos hj]
                  rcases hcol_uniq j hj with ⟨i0, hi0, huniq⟩
                  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), if_pos hi0]
                  have hrest : ∑ i ∈ Finset.univ.erase i0, (if (i, j) ∈ T then M.val.val i j - (n + 1) else M.val.val i j) =
                      ∑ i ∈ Finset.univ.erase i0, M.val.val i j :=
                    Finset.sum_congr rfl (fun i hi => if_neg (fun h => (Finset.mem_erase.mp hi).1 (huniq i h)))
                  rw [hrest]
                  have hsum := M.val.prop.2 j
                  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)] at hsum
                  have hge := M.prop (i0, j) hi0; dsimp only at hge; omega
                · rw [if_neg hj]
                  have hall : ∀ i : Fin 4, (i, j) ∉ T := fun i h => hj (Finset.mem_image.mpr ⟨(i, j), h, rfl⟩)
                  simp_rw [if_neg (hall _)]; exact M.val.prop.2 j⟩
          invFun := fun M =>
            ⟨⟨fun i j => if (i, j) ∈ T then M.val i j + (n + 1) else M.val i j,
              fun i => by
                have hr := M.prop.1 i; dsimp only [rT] at hr
                by_cases hi : i ∈ T.image Prod.fst
                · rw [if_pos hi] at hr
                  rcases hrow_uniq i hi with ⟨j0, hj0, huniq⟩
                  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]; dsimp only; rw [if_pos hj0]
                  have hrest : ∑ j ∈ Finset.univ.erase j0, (if (i, j) ∈ T then M.val i j + (n + 1) else M.val i j) =
                      ∑ j ∈ Finset.univ.erase j0, M.val i j :=
                    Finset.sum_congr rfl (fun j hj => if_neg (fun h => (Finset.mem_erase.mp hj).1 (huniq j h)))
                  rw [hrest]
                  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)] at hr; omega
                · rw [if_neg hi] at hr
                  have hall : ∀ j : Fin 4, (i, j) ∉ T := fun j h => hi (Finset.mem_image.mpr ⟨(i, j), h, rfl⟩)
                  dsimp only; simp_rw [if_neg (hall _)]; exact hr,
              fun j => by
                have hc := M.prop.2 j; dsimp only [cT] at hc
                by_cases hj : j ∈ T.image Prod.snd
                · rw [if_pos hj] at hc
                  rcases hcol_uniq j hj with ⟨i0, hi0, huniq⟩
                  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]; dsimp only; rw [if_pos hi0]
                  have hrest : ∑ i ∈ Finset.univ.erase i0, (if (i, j) ∈ T then M.val i j + (n + 1) else M.val i j) =
                      ∑ i ∈ Finset.univ.erase i0, M.val i j :=
                    Finset.sum_congr rfl (fun i hi => if_neg (fun h => (Finset.mem_erase.mp hi).1 (huniq i h)))
                  rw [hrest]
                  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)] at hc; omega
                · rw [if_neg hj] at hc
                  have hall : ∀ i : Fin 4, (i, j) ∉ T := fun i h => hj (Finset.mem_image.mpr ⟨(i, j), h, rfl⟩)
                  dsimp only; simp_rw [if_neg (hall _)]; exact hc⟩,
              fun e he => by dsimp only; rw [if_pos he]; omega⟩
          left_inv := fun M => by
            apply Subtype.ext; apply Subtype.ext; funext i j; dsimp only
            by_cases h : (i, j) ∈ T
            · rw [if_pos h, if_pos h]; exact Nat.sub_add_cancel (M.prop (i, j) h)
            · rw [if_neg h, if_neg h]
          right_inv := fun M => by
            apply Subtype.ext; funext i j; dsimp only
            by_cases h : (i, j) ∈ T
            · rw [if_pos h, if_pos h]; omega
            · rw [if_neg h, if_neg h] }
    rw [hsub]
    have hinj1 : Set.InjOn Prod.fst (T : Set (Fin 4 × Fin 4)) := fun e1 h1 e2 h2 hEq => by
      by_contra hne; exact (hT e1 h1 e2 h2 hne).1 hEq
    have hinj2 : Set.InjOn Prod.snd (T : Set (Fin 4 × Fin 4)) := fun e1 h1 e2 h2 hEq => by
      by_contra hne; exact (hT e1 h1 e2 h2 hne).2 hEq
    have hc1 : (T.image Prod.fst).card = T.card := Finset.card_image_of_injOn hinj1
    have hc2 : (T.image Prod.snd).card = T.card := Finset.card_image_of_injOn hinj2
    rcases exists_perm_of_card (T.image Prod.fst) with ⟨σ, hσ⟩
    rcases exists_perm_of_card (T.image Prod.snd) with ⟨τ, hτ⟩
    rw [← matCount_perm rT cT σ τ]
    congr 1
    · funext i; dsimp only [rT, rkVec]; rw [hc1] at hσ
      by_cases h : i.val < T.card
      · rw [if_pos (hσ i |>.mpr h), if_pos h]
      · rw [if_neg (mt (hσ i).mp h), if_neg h]
    · funext j; dsimp only [cT, rkVec]; rw [hc2] at hτ
      by_cases h : j.val < T.card
      · rw [if_pos (hτ j |>.mpr h), if_pos h]
      · rw [if_neg (mt (hτ j).mp h), if_neg h]
  rw [hIE]
  -- Filter to rook subsets and partition by card k ∈ {0, 1, 2, 3, 4}
  have hfilt : (∑ T : Finset (Fin 4 × Fin 4), (-1 : ℚ) ^ T.card *
        (Nat.card { M : U // ∀ e ∈ T, n + 1 ≤ M.val e.1 e.2 } : ℚ)) =
      ∑ T ∈ (Finset.univ : Finset (Finset (Fin 4 × Fin 4))).filter isRook,
        (-1 : ℚ) ^ T.card * (matCount (rkVec T.card (S - n - 1) S) (rkVec T.card (S - n - 1) S) : ℚ) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro T _
    by_cases h : isRook T
    · rw [if_pos h, hrook_card T h]
    · rw [if_neg h, hnonrook T h]; simp
  rw [hfilt]
  have hle4 : ∀ T ∈ (Finset.univ : Finset (Finset (Fin 4 × Fin 4))).filter isRook, T.card < 5 := by
    intro T hT
    have hR := (Finset.mem_filter.mp hT).2
    have hinj : Set.InjOn Prod.fst (T : Set (Fin 4 × Fin 4)) := fun e1 h1 e2 h2 hEq => by
      by_contra hne; exact (hR e1 h1 e2 h2 hne).1 hEq
    have hle : (T.image Prod.fst).card ≤ 4 := le_trans (Finset.card_le_univ _) (by decide)
    rw [Finset.card_image_of_injOn hinj] at hle; omega
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range 5) (fun T hT => Finset.mem_range.mpr (hle4 T hT))]
  have hfib : ∀ k : ℕ,
      (∑ T ∈ ((Finset.univ : Finset (Finset (Fin 4 × Fin 4))).filter isRook).filter (fun T => T.card = k),
        (-1 : ℚ) ^ T.card * (matCount (rkVec T.card (S - n - 1) S) (rkVec T.card (S - n - 1) S) : ℚ)) =
      (((Finset.univ : Finset (Finset (Fin 4 × Fin 4))).filter (fun T => isRook T ∧ T.card = k)).card : ℚ) *
        ((-1 : ℚ) ^ k * (matCount (rkVec k (S - n - 1) S) (rkVec k (S - n - 1) S) : ℚ)) := by
    intro k
    rw [Finset.filter_filter]
    rw [Finset.sum_congr rfl (fun T hT => by rw [(Finset.mem_filter.mp hT).2.2])]
    rw [Finset.sum_const, nsmul_eq_mul]
  simp_rw [hfib]
  rw [show Finset.range 5 = {0, 1, 2, 3, 4} by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true, card_rooks_0, card_rooks_1, card_rooks_2,
    card_rooks_3, card_rooks_4, rkVec_eq_0, rkVec_eq_1, rkVec_eq_2, rkVec_eq_3, rkVec_eq_4]
  norm_num; ring

/-! ## Section 5: Final Summation and Proof of `OMA.S_oeis_a202786.main` -/

/-- Exact integer-cleared numerator (`× 1814400`) of the smooth polynomial part of `c(n, S)` for `S > n`. -/
def cSmoothNum (n S : ℤ) : ℤ :=
  let A : ℤ := S - n - 1
  let D : ℤ := 2 * n + 2 - S
  160 * f0PolyInt S - 320 * f1PolyInt A D + 25920 * (f2BasePolyInt A + D * f2SlopePolyInt A)
    - 2880 * f3PolyInt A + 3840 * f0PolyInt A

/-- Exact degree-9 polynomial `480 * t * (t + 1) * ... * (t + 8) = 1814400 * 96 * choose(t + 8, 9)`. -/
def choose9Num (t : ℤ) : ℤ :=
  480 * t * (t + 1) * (t + 2) * (t + 3) * (t + 4) * (t + 5) * (t + 6) * (t + 7) * (t + 8)

private lemma choose9Num_eq (t : ℕ) :
    (choose9Num t : ℚ) = 1814400 * 96 * (Nat.choose (t + 8) 9 : ℚ) := by
  have h9 : (Nat.descFactorial (t + 8) 9 : ℚ) = (Nat.factorial 9 : ℚ) * (Nat.choose (t + 8) 9 : ℚ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (t + 8) 9
  have hdesc : (Nat.descFactorial (t + 8) 9 : ℚ) =
      (t : ℚ) * (t + 1) * (t + 2) * (t + 3) * (t + 4) * (t + 5) * (t + 6) * (t + 7) * (t + 8) := by
    have hnat : Nat.descFactorial (t + 8) 9 =
        t * (t + 1) * (t + 2) * (t + 3) * (t + 4) * (t + 5) * (t + 6) * (t + 7) * (t + 8) := by
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero,
        show t + 8 - 8 = t by omega, show t + 8 - 7 = t + 1 by omega, show t + 8 - 6 = t + 2 by omega,
        show t + 8 - 5 = t + 3 by omega, show t + 8 - 4 = t + 4 by omega, show t + 8 - 3 = t + 5 by omega,
        show t + 8 - 2 = t + 6 by omega, show t + 8 - 1 = t + 7 by omega, show t + 8 - 0 = t + 8 by omega]
      ring
    have hq : (Nat.descFactorial (t + 8) 9 : ℚ) =
        (t : ℚ) * (t + 1 : ℕ) * (t + 2 : ℕ) * (t + 3 : ℕ) * (t + 4 : ℕ) *
        (t + 5 : ℕ) * (t + 6 : ℕ) * (t + 7 : ℕ) * (t + 8 : ℕ) := by exact_mod_cast hnat
    rw [hq]; push_cast; ring
  have hfac : (Nat.factorial 9 : ℚ) = 362880 := by norm_num [Nat.factorial]
  unfold choose9Num; push_cast
  linear_combination 480 * hdesc.symm + 480 * h9 + 480 * (Nat.choose (t + 8) 9 : ℚ) * hfac

/-- Integer-cleared (`× 1814400`) exact value of `c(n, S)` for `0 ≤ S ≤ 2n`. -/
def cExactNum (n S : ℕ) : ℤ :=
  if S ≤ n then 160 * f0PolyInt S
  else cSmoothNum n S + if 2 * S > 3 * n + 3 then choose9Num (2 * (S : ℤ) - 3 * n - 3) else 0

private lemma c_count_eq_cExactNum (n S : ℕ) (hS : S ≤ 2 * n) :
    (c_count n S : ℚ) = (cExactNum n S : ℚ) / 1814400 := by
  unfold cExactNum
  by_cases hle : S ≤ n
  · rw [if_pos hle, c_count_le n S hle]; push_cast; ring
  · rw [if_neg hle, c_count_mid_ie n S (by omega) hS]
    set A := S - n - 1
    set D := 2 * n + 2 - S
    have h2AD : 2 * A + D = S := by omega
    have hAcast : (A : ℤ) = (S : ℤ) - n - 1 := by omega
    have hDcast : (D : ℤ) = 2 * (n : ℤ) + 2 - S := by omega
    have hf0S : (matCount ![S, S, S, S] ![S, S, S, S] : ℚ) = (f0PolyInt S : ℚ) / 11340 := by
      have h : (matCount ![S, S, S, S] ![S, S, S, S] : ℚ) = (f0Fast S : ℚ) := by exact_mod_cast matCount_f0_eq_f0Fast S
      rw [h, f0Fast_eq_poly]
    have hf0A : (matCount ![A, A, A, A] ![A, A, A, A] : ℚ) = (f0PolyInt A : ℚ) / 11340 := by
      have h : (matCount ![A, A, A, A] ![A, A, A, A] : ℚ) = (f0Fast A : ℚ) := by exact_mod_cast matCount_f0_eq_f0Fast A
      rw [h, f0Fast_eq_poly]
    have hf1 : (matCount ![A, S, S, S] ![A, S, S, S] : ℚ) = (f1PolyInt A D : ℚ) / 90720 := by
      rw [← h2AD]; exact matCount_f1_eq_poly A D
    have hf2 : (matCount ![A, A, S, S] ![A, A, S, S] : ℚ) = ((f2BasePolyInt A : ℚ) + (D : ℚ) * (f2SlopePolyInt A : ℚ)) / 5040 := by
      rw [← h2AD]; exact matCount_f2_eq_poly A D
    rw [hf0S, hf0A, hf1, hf2]
    by_cases hsp : 2 * S > 3 * n + 3
    · rw [if_pos hsp]
      have hmid := matCount_f3_mid A S (by omega) (by omega)
      rw [hmid]
      have ht : 2 * (S : ℤ) - 3 * (n : ℤ) - 3 = ((3 * A - S : ℕ) : ℤ) := by omega
      rw [ht]; push_cast; rw [choose9Num_eq (3 * A - S)]
      unfold cSmoothNum; dsimp only; rw [← hAcast, ← hDcast]; push_cast; ring
    · rw [if_neg hsp]
      have hge := matCount_f3_ge A S (by omega)
      rw [hge]
      unfold cSmoothNum; dsimp only; rw [← hAcast, ← hDcast]; push_cast; ring

/-- Integer-cleared (`× 1814400`) exact value of `a(n)`. -/
def aExactNum (n : ℕ) : ℤ :=
  2 * sumRangeInt (2 * n + 1) (fun S => cExactNum n S) - cExactNum n (2 * n)

private lemma a_eq_aExactNum (n : ℕ) :
    (OMA.S_oeis_a202786.a n : ℚ) = (aExactNum n : ℚ) / 1814400 := by
  rw [a_eq_two_sum_sub_mid]
  unfold aExactNum; rw [sumRangeInt_eq]
  rw [Finset.sum_congr rfl (fun S hS => c_count_eq_cExactNum n S (by rw [Finset.mem_range] at hS; omega)),
      c_count_eq_cExactNum n (2 * n) (le_refl _)]
  push_cast; rw [← Finset.sum_div]; ring

/-- Integer-cleared (`× 1814400`) conjectured RHS for `a(n)`. -/
def rhsNum (n : ℕ) : ℤ :=
  let c0 : ℤ := if n % 2 = 0 then 1814400 else 1474200
  let x : ℤ := n
  c0 + 8812800 * x + 24890112 * x ^ 2 + 44716800 * x ^ 3 + 57059040 * x ^ 4 +
    53635680 * x ^ 5 + 37121616 * x ^ 6 + 18504000 * x ^ 7 + 6329160 * x ^ 8 +
    1338720 * x ^ 9 + 133872 * x ^ 10

private lemma rhsNum_eq_rhs (n : ℕ) :
    (rhsNum n : ℚ) / 1814400 =
      (29 + 3 * (-1 : ℚ) ^ n) / 32 + 34 / 7 * n + 7202 / 525 * n ^ 2 + 4658 / 189 * n ^ 3
        + 118873 / 3780 * n ^ 4 + 5321 / 180 * n ^ 5 + 36827 / 1800 * n ^ 6
        + 1285 / 126 * n ^ 7 + 17581 / 5040 * n ^ 8 + 2789 / 3780 * n ^ 9
        + 2789 / 37800 * n ^ 10 := by
  unfold rhsNum; dsimp only
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hmod : (k + k) % 2 = 0 := by omega
    have hpow : (-1 : ℚ) ^ (k + k) = 1 := by
      rw [show k + k = 2 * k by omega, pow_mul]; norm_num
    rw [if_pos hmod, hpow]; push_cast; ring
  · have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
    have hpow : (-1 : ℚ) ^ (2 * k + 1) = -1 := by
      rw [pow_succ, pow_mul]; norm_num
    rw [if_neg hmod, hpow]; push_cast; ring

/-- Check `aExactNum n = rhsNum n` for all `n = 0..24` in the kernel! -/
private lemma aExactNum_eq_rhsNum_small :
    ∀ n ∈ Finset.range 25, aExactNum n = rhsNum n := by
  decide +kernel

-- Polynomiality of `f0PolyInt`, `cSmoothNum`, and `choose9Num` in `(n, S)`
private lemma isPoly2_f0 (c0 c1 c2 : ℤ) :
    IsPoly 2 9 (fun x => (f0PolyInt (c0 + c1 * (x 0 : ℤ) + c2 * (x 1 : ℤ)) : ℚ)) := by
  have hL : IsPoly 2 1 (fun x => ((c0 + c1 * (x 0 : ℤ) + c2 * (x 1 : ℤ) : ℤ) : ℚ)) :=
    (isPoly_lin2 c0 c1 c2).congr (fun x => by push_cast; ring)
  have h2 := hL.mul hL; have h3 := h2.mul hL; have h4 := h3.mul hL; have h5 := h4.mul hL
  have h6 := h5.mul hL; have h7 := h6.mul hL; have h8 := h7.mul hL; have h9 := h8.mul hL
  exact ((((((((((IsPoly.const 2 9 11340).add ((hL.smul 40950).mono (by omega))).add
    ((h2.smul 68220).mono (by omega))).add ((h3.smul 70234).mono (by omega))).add
    ((h4.smul 48762).mono (by omega))).add ((h5.smul 23289).mono (by omega))).add
    ((h6.smul 7560).mono (by omega))).add ((h7.smul 1596).mono (by omega))).add
    ((h8.smul 198).mono (by omega))).add (h9.smul 11)).congr (fun x => by unfold f0PolyInt; push_cast; ring)

private lemma isPoly2_f1PolyInt_of_lin (fA fD : (Fin 2 → ℕ) → ℤ)
    (hA : IsPoly 2 1 (fun x => (fA x : ℚ))) (hD : IsPoly 2 1 (fun x => (fD x : ℚ))) :
    IsPoly 2 9 (fun x => (f1PolyInt (fA x) (fD x) : ℚ)) := by
  have hA2 := hA.mul hA; have hA3 := hA2.mul hA; have hA4 := hA3.mul hA; have hA5 := hA4.mul hA
  have hA6 := hA5.mul hA; have hA7 := hA6.mul hA; have hA8 := hA7.mul hA; have hA9 := hA8.mul hA
  have hD2 := hD.mul hD; have hD3 := hD2.mul hD; have hD4 := hD3.mul hD
  have hf1_0 : IsPoly 2 9 (fun x =>
      (90720 : ℚ) + 531720 * (fA x : ℚ) + 1472940 * (fA x : ℚ) ^ 2 +
      2494496 * (fA x : ℚ) ^ 3 + 2786238 * (fA x : ℚ) ^ 4 +
      2088471 * (fA x : ℚ) ^ 5 + 1035720 * (fA x : ℚ) ^ 6 +
      324114 * (fA x : ℚ) ^ 7 + 57582 * (fA x : ℚ) ^ 8 +
      4399 * (fA x : ℚ) ^ 9) :=
    ((((((((((IsPoly.const 2 9 90720).add ((hA.smul 531720).mono (by omega))).add
      ((hA2.smul 1472940).mono (by omega))).add ((hA3.smul 2494496).mono (by omega))).add
      ((hA4.smul 2786238).mono (by omega))).add ((hA5.smul 2088471).mono (by omega))).add
      ((hA6.smul 1035720).mono (by omega))).add ((hA7.smul 324114).mono (by omega))).add
      ((hA8.smul 57582).mono (by omega))).add (hA9.smul 4399)).congr (fun x => by ring)
  have hf1_1 : IsPoly 2 8 (fun x =>
      (204120 : ℚ) + 1097280 * (fA x : ℚ) + 2702610 * (fA x : ℚ) ^ 2 +
      3891132 * (fA x : ℚ) ^ 3 + 3509100 * (fA x : ℚ) ^ 4 +
      1999620 * (fA x : ℚ) ^ 5 + 694890 * (fA x : ℚ) ^ 6 +
      133488 * (fA x : ℚ) ^ 7 + 10800 * (fA x : ℚ) ^ 8) :=
    (((((((((IsPoly.const 2 8 204120).add ((hA.smul 1097280).mono (by omega))).add
      ((hA2.smul 2702610).mono (by omega))).add ((hA3.smul 3891132).mono (by omega))).add
      ((hA4.smul 3509100).mono (by omega))).add ((hA5.smul 1999620).mono (by omega))).add
      ((hA6.smul 694890).mono (by omega))).add ((hA7.smul 133488).mono (by omega))).add
      (hA8.smul 10800)).congr (fun x => by ring)
  have hf1_2 : IsPoly 2 7 (fun x =>
      (170100 : ℚ) + 838026 * (fA x : ℚ) + 1766394 * (fA x : ℚ) ^ 2 +
      2043657 * (fA x : ℚ) ^ 3 + 1385370 * (fA x : ℚ) ^ 4 +
      544509 * (fA x : ℚ) ^ 5 + 114156 * (fA x : ℚ) ^ 6 +
      9828 * (fA x : ℚ) ^ 7) :=
    ((((((((IsPoly.const 2 7 170100).add ((hA.smul 838026).mono (by omega))).add
      ((hA2.smul 1766394).mono (by omega))).add ((hA3.smul 2043657).mono (by omega))).add
      ((hA4.smul 1385370).mono (by omega))).add ((hA5.smul 544509).mono (by omega))).add
      ((hA6.smul 114156).mono (by omega))).add (hA7.smul 9828)).congr (fun x => by ring)
  have hf1_3 : IsPoly 2 6 (fun x =>
      (68040 : ℚ) + 282744 * (fA x : ℚ) + 471114 * (fA x : ℚ) ^ 2 +
      400680 * (fA x : ℚ) ^ 3 + 182700 * (fA x : ℚ) ^ 4 +
      42336 * (fA x : ℚ) ^ 5 + 3906 * (fA x : ℚ) ^ 6) :=
    (((((((IsPoly.const 2 6 68040).add ((hA.smul 282744).mono (by omega))).add
      ((hA2.smul 471114).mono (by omega))).add ((hA3.smul 400680).mono (by omega))).add
      ((hA4.smul 182700).mono (by omega))).add ((hA5.smul 42336).mono (by omega))).add
      (hA6.smul 3906)).congr (fun x => by ring)
  have hf1_4 : IsPoly 2 5 (fun x =>
      (11340 : ℚ) + 34398 * (fA x : ℚ) + 39690 * (fA x : ℚ) ^ 2 +
      21735 * (fA x : ℚ) ^ 3 + 5670 * (fA x : ℚ) ^ 4 +
      567 * (fA x : ℚ) ^ 5) :=
    ((((((IsPoly.const 2 5 11340).add ((hA.smul 34398).mono (by omega))).add
      ((hA2.smul 39690).mono (by omega))).add ((hA3.smul 21735).mono (by omega))).add
      ((hA4.smul 5670).mono (by omega))).add (hA5.smul 567)).congr (fun x => by ring)
  exact ((((hf1_0.add (hD.mul hf1_1)).add (hD2.mul hf1_2)).add (hD3.mul hf1_3)).add (hD4.mul hf1_4)).congr
    (fun x => by unfold f1PolyInt; push_cast; ring)

private lemma isPoly2_cSmoothNum :
    IsPoly 2 9 (fun x => (cSmoothNum (x 0) (x 1) : ℚ)) := by
  have hA : IsPoly 2 1 (fun x => (((x 1 : ℤ) - x 0 - 1 : ℤ) : ℚ)) :=
    (isPoly_lin2 (-1) (-1) 1).congr (fun x => by push_cast; ring)
  have hD : IsPoly 2 1 (fun x => ((2 * (x 0 : ℤ) + 2 - x 1 : ℤ) : ℚ)) :=
    (isPoly_lin2 2 2 (-1)).congr (fun x => by push_cast; ring)
  have hA2 := hA.mul hA; have hA3 := hA2.mul hA; have hA4 := hA3.mul hA; have hA5 := hA4.mul hA
  have hA6 := hA5.mul hA; have hA7 := hA6.mul hA; have hA8 := hA7.mul hA; have hA9 := hA8.mul hA
  have hf0S : IsPoly 2 9 (fun x => (f0PolyInt (x 1) : ℚ)) :=
    (isPoly2_f0 0 0 1).congr (fun x => by congr 2; ring)
  have hf0A : IsPoly 2 9 (fun x => (f0PolyInt ((x 1 : ℤ) - x 0 - 1) : ℚ)) :=
    (isPoly2_f0 (-1) (-1) 1).congr (fun x => by congr 2; ring)
  have hf3A : IsPoly 2 9 (fun x => (f3PolyInt ((x 1 : ℤ) - x 0 - 1) : ℚ)) :=
    ((((((((((IsPoly.const 2 9 60480).add ((hA.smul 252000).mono (by omega))).add
      ((hA2.smul 480528).mono (by omega))).add ((hA3.smul 551080).mono (by omega))).add
      ((hA4.smul 414414).mono (by omega))).add ((hA5.smul 209643).mono (by omega))).add
      ((hA6.smul 70812).mono (by omega))).add ((hA7.smul 15330).mono (by omega))).add
      ((hA8.smul 1926).mono (by omega))).add (hA9.smul 107)).congr (fun x => by unfold f3PolyInt; push_cast; ring)
  have hf2B : IsPoly 2 9 (fun x => (f2BasePolyInt ((x 1 : ℤ) - x 0 - 1) : ℚ)) :=
    ((((((((((IsPoly.const 2 9 5040).add ((hA.smul 24360).mono (by omega))).add
      ((hA2.smul 55320).mono (by omega))).add ((hA3.smul 76292).mono (by omega))).add
      ((hA4.smul 68838).mono (by omega))).add ((hA5.smul 41384).mono (by omega))).add
      ((hA6.smul 16380).mono (by omega))).add ((hA7.smul 4088).mono (by omega))).add
      ((hA8.smul 582).mono (by omega))).add (hA9.smul 36)).congr (fun x => by unfold f2BasePolyInt; push_cast; ring)
  have hf2S : IsPoly 2 8 (fun x => (f2SlopePolyInt ((x 1 : ℤ) - x 0 - 1) : ℚ)) :=
    (((((((((IsPoly.const 2 8 5040).add ((hA.smul 22656).mono (by omega))).add
      ((hA2.smul 44144).mono (by omega))).add ((hA3.smul 48552).mono (by omega))).add
      ((hA4.smul 32837).mono (by omega))).add ((hA5.smul 13944).mono (by omega))).add
      ((hA6.smul 3626).mono (by omega))).add ((hA7.smul 528).mono (by omega))).add
      (hA8.smul 33)).congr (fun x => by unfold f2SlopePolyInt; push_cast; ring)
  have hf1 : IsPoly 2 9 (fun x => (f1PolyInt ((x 1 : ℤ) - x 0 - 1) (2 * (x 0 : ℤ) + 2 - x 1) : ℚ)) :=
    isPoly2_f1PolyInt_of_lin (fun x => (x 1 : ℤ) - x 0 - 1) (fun x => 2 * (x 0 : ℤ) + 2 - x 1) hA hD
  exact (((((hf0S.smul 160).sub (hf1.smul 320)).add ((hf2B.add (hD.mul hf2S)).smul 25920)).sub
    (hf3A.smul 2880)).add (hf0A.smul 3840)).congr (fun x => by unfold cSmoothNum; dsimp only; push_cast; ring)

private lemma isPoly2_choose9Num :
    IsPoly 2 9 (fun x => (choose9Num (2 * (x 1 : ℤ) - 3 * x 0 - 3) : ℚ)) := by
  have ht : IsPoly 2 1 (fun x => ((2 * (x 1 : ℤ) - 3 * x 0 - 3 : ℤ) : ℚ)) :=
    (isPoly_lin2 (-3) (-3) 2).congr (fun x => by push_cast; ring)
  have h0 := ht.smul 480
  have h1 := h0.mul (ht.add (IsPoly.const 2 1 1))
  have h2 := h1.mul (ht.add (IsPoly.const 2 1 2))
  have h3 := h2.mul (ht.add (IsPoly.const 2 1 3))
  have h4 := h3.mul (ht.add (IsPoly.const 2 1 4))
  have h5 := h4.mul (ht.add (IsPoly.const 2 1 5))
  have h6 := h5.mul (ht.add (IsPoly.const 2 1 6))
  have h7 := h6.mul (ht.add (IsPoly.const 2 1 7))
  have h8 := h7.mul (ht.add (IsPoly.const 2 1 8))
  exact h8.congr (fun x => by unfold choose9Num; push_cast; ring)

/-- Universal polynomiality of `m ↦ aExactNum (2 * m + r)` for `r = 3` (odd `≥ 3`) and `r = 4` (even `≥ 4`). -/
private lemma isPoly_aExactNum_linear (r sp_c : ℕ) (hr : r = 3 ∧ sp_c = 7 ∨ r = 4 ∧ sp_c = 8) :
    IsPoly 1 10 (fun x => (aExactNum (2 * x 0 + r) : ℚ)) := by
  have hn_lin : IsPoly 1 1 (fun x => ((2 * x 0 + r : ℕ) : ℚ)) :=
    (isPoly_lin1 r 2).congr (fun x => by push_cast; ring)
  -- Sum 1: ∑_{S=0}^{n} 160 * f0PolyInt S
  have hf0_2 : IsPoly 2 9 (fun y => 160 * (f0PolyInt (y 0) : ℚ)) :=
    ((isPoly2_f0 0 1 0).smul 160).congr (fun y => by congr 3; ring)
  have hS1 : IsPoly 1 10 (fun x => ∑ S ∈ Finset.Icc 0 (2 * x 0 + r), 160 * (f0PolyInt S : ℚ)) := by
    rcases hf0_2 with ⟨p, hp, hpe⟩
    have h := IsPolyOn.sum_Icc (P := fun _ : Fin 1 → ℕ => True)
      (f := fun y : Fin 2 → ℕ => 160 * (f0PolyInt (y 0) : ℚ))
      (fun _ => 0) (fun x => 2 * x 0 + r)
      ⟨p, hp, fun y _ => hpe y⟩
      (isPolyOn_lin _ _ (isPoly_lin1 0 0) (fun _ _ => by simp))
      (isPolyOn_lin _ _ (isPoly_lin1 r 2) (fun _ _ => by push_cast; ring))
      (fun _ _ => by omega)
    rcases h with ⟨q, hq, hqe⟩
    exact ⟨q, hq, fun x => hqe x trivial⟩
  -- Sum 2: ∑_{S=n+1}^{2n} cSmoothNum n S
  have hcs_2 : IsPoly 2 9 (fun y => (cSmoothNum ((2 * y 1 + r : ℕ) : ℤ) (y 0) : ℚ)) :=
    isPoly2_cSmoothNum.comp_linear (fun i y => ![2 * y 1 + r, y 0] i) (fun i => by
      fin_cases i
      · exact (isPoly_lin2 r 0 2).congr (fun y => by dsimp only; push_cast; ring)
      · exact (isPoly_lin2 0 1 0).congr (fun y => by
          change 0 + 1 * (y 0 : ℚ) + 0 * (y 1 : ℚ) = (y 0 : ℚ); ring))
  have hS2 : IsPoly 1 10 (fun x => ∑ S ∈ Finset.Icc (2 * x 0 + r + 1) (2 * (2 * x 0 + r)),
      (cSmoothNum ((2 * x 0 + r : ℕ) : ℤ) S : ℚ)) := by
    rcases hcs_2 with ⟨p, hp, hpe⟩
    have h := IsPolyOn.sum_Icc (P := fun _ : Fin 1 → ℕ => True)
      (f := fun y : Fin 2 → ℕ => (cSmoothNum ((2 * y 1 + r : ℕ) : ℤ) (y 0) : ℚ))
      (fun x => 2 * x 0 + r + 1) (fun x => 2 * (2 * x 0 + r))
      ⟨p, hp, fun y _ => hpe y⟩
      (isPolyOn_lin _ _ (isPoly_lin1 (r + 1) 2) (fun _ _ => by push_cast; ring))
      (isPolyOn_lin _ _ (isPoly_lin1 (2 * r) 4) (fun _ _ => by push_cast; ring))
      (fun _ _ => by rcases hr with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega)
    rcases h with ⟨q, hq, hqe⟩
    exact ⟨q, hq, fun x => hqe x trivial⟩
  -- Sum 3: ∑_{S=3*m+sp_c}^{2n} choose9Num (2*S - 3*n - 3)
  have hch_2 : IsPoly 2 9 (fun y => (choose9Num (2 * (y 0 : ℤ) - 3 * ((2 * y 1 + r : ℕ) : ℤ) - 3) : ℚ)) :=
    isPoly2_choose9Num.comp_linear (fun i y => ![2 * y 1 + r, y 0] i) (fun i => by
      fin_cases i
      · exact (isPoly_lin2 r 0 2).congr (fun y => by dsimp only; push_cast; ring)
      · exact (isPoly_lin2 0 1 0).congr (fun y => by
          change 0 + 1 * (y 0 : ℚ) + 0 * (y 1 : ℚ) = (y 0 : ℚ); ring))
  have hS3 : IsPoly 1 10 (fun x => ∑ S ∈ Finset.Icc (3 * x 0 + sp_c) (2 * (2 * x 0 + r)),
      (choose9Num (2 * (S : ℤ) - 3 * ((2 * x 0 + r : ℕ) : ℤ) - 3) : ℚ)) := by
    rcases hch_2 with ⟨p, hp, hpe⟩
    have h := IsPolyOn.sum_Icc (P := fun _ : Fin 1 → ℕ => True)
      (f := fun y : Fin 2 → ℕ => (choose9Num (2 * (y 0 : ℤ) - 3 * ((2 * y 1 + r : ℕ) : ℤ) - 3) : ℚ))
      (fun x => 3 * x 0 + sp_c) (fun x => 2 * (2 * x 0 + r))
      ⟨p, hp, fun y _ => hpe y⟩
      (isPolyOn_lin _ _ (isPoly_lin1 sp_c 3) (fun _ _ => by push_cast; ring))
      (isPolyOn_lin _ _ (isPoly_lin1 (2 * r) 4) (fun _ _ => by push_cast; ring))
      (fun _ _ => by rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
    rcases h with ⟨q, hq, hqe⟩
    exact ⟨q, hq, fun x => hqe x trivial⟩
  -- Mid term: cSmoothNum n (2*n) + choose9Num (2*(2*n) - 3*n - 3)
  have hMid1 : IsPoly 1 10 (fun x => (cSmoothNum ((2 * x 0 + r : ℕ) : ℤ) ((2 * (2 * x 0 + r) : ℕ) : ℤ) : ℚ)) :=
    (isPoly2_cSmoothNum.comp_linear (fun i x => ![2 * x 0 + r, 2 * (2 * x 0 + r)] i) (fun i => by
      fin_cases i
      · exact (isPoly_lin1 r 2).congr (fun x => by dsimp only; push_cast; ring)
      · exact (isPoly_lin1 (2 * r) 4).congr (fun x => by dsimp only; push_cast; ring))).mono (by omega)
  have hMid2 : IsPoly 1 10 (fun x => (choose9Num (2 * ((2 * (2 * x 0 + r) : ℕ) : ℤ) - 3 * ((2 * x 0 + r : ℕ) : ℤ) - 3) : ℚ)) :=
    (isPoly2_choose9Num.comp_linear (fun i x => ![2 * x 0 + r, 2 * (2 * x 0 + r)] i) (fun i => by
      fin_cases i
      · exact (isPoly_lin1 r 2).congr (fun x => by dsimp only; push_cast; ring)
      · exact (isPoly_lin1 (2 * r) 4).congr (fun x => by dsimp only; push_cast; ring))).mono (by omega)
  refine ((((hS1.add hS2).add hS3).smul 2).sub (hMid1.add hMid2)).congr (fun x => ?_)
  set m := x 0; set n := 2 * m + r
  unfold aExactNum; rw [sumRangeInt_eq]
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_sum]
  have hrng : Finset.range (2 * n + 1) = Finset.Icc 0 n ∪ Finset.Icc (n + 1) (2 * n) := by
    ext S; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 0 n) (Finset.Icc (n + 1) (2 * n)) := by
    rw [Finset.disjoint_left]; intro S h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hrng, Finset.sum_union hdisj]
  have h1 : (∑ S ∈ Finset.Icc 0 n, (cExactNum n S : ℚ)) = ∑ S ∈ Finset.Icc 0 n, 160 * (f0PolyInt S : ℚ) := by
    apply Finset.sum_congr rfl; intro S hS; simp only [Finset.mem_Icc] at hS
    unfold cExactNum; rw [if_pos hS.2]; push_cast; ring
  have h2 : (∑ S ∈ Finset.Icc (n + 1) (2 * n), (cExactNum n S : ℚ)) =
      (∑ S ∈ Finset.Icc (n + 1) (2 * n), (cSmoothNum n S : ℚ)) +
      (∑ S ∈ Finset.Icc (3 * m + sp_c) (2 * n), (choose9Num (2 * (S : ℤ) - 3 * n - 3) : ℚ)) := by
    have hsplit : ∀ S ∈ Finset.Icc (n + 1) (2 * n), (cExactNum n S : ℚ) =
        (cSmoothNum n S : ℚ) + (if 3 * m + sp_c ≤ S then (choose9Num (2 * (S : ℤ) - 3 * n - 3) : ℚ) else 0) := by
      intro S hS; simp only [Finset.mem_Icc] at hS
      unfold cExactNum; rw [if_neg (by omega)]
      have hiff : 2 * S > 3 * n + 3 ↔ 3 * m + sp_c ≤ S := by rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      by_cases h : 3 * m + sp_c ≤ S
      · rw [if_pos (hiff.mpr h), if_pos h]; push_cast; rfl
      · rw [if_neg (mt hiff.mp h), if_neg h]; push_cast; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.sum_filter]
    congr 1
    have hf : (Finset.Icc (n + 1) (2 * n)).filter (fun S => 3 * m + sp_c ≤ S) = Finset.Icc (3 * m + sp_c) (2 * n) := by
      ext S; simp only [Finset.mem_filter, Finset.mem_Icc]; rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    rw [hf]
  have hmid : (cExactNum n (2 * n) : ℚ) =
      (cSmoothNum (n : ℤ) ((2 * n : ℕ) : ℤ) : ℚ) + (choose9Num (2 * ((2 * n : ℕ) : ℤ) - 3 * (n : ℤ) - 3) : ℚ) := by
    unfold cExactNum
    rw [if_neg (by rcases hr with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega)]
    by_cases h : 2 * (2 * n) > 3 * n + 3
    · rw [if_pos h]; push_cast; rfl
    · rw [if_neg h]
      have hn3 : n = 3 := by rcases hr with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
      have h0 : (2 * ((2 * n : ℕ) : ℤ) - 3 * (n : ℤ) - 3) = 0 := by omega
      rw [h0]; norm_num [choose9Num]
  rw [h1, h2, hmid]; ring

private lemma isPoly_rhsNum_linear (r : ℕ) :
    IsPoly 1 10 (fun x => (rhsNum (2 * x 0 + r) : ℚ)) := by
  have hL : IsPoly 1 1 (fun x => ((2 * x 0 + r : ℕ) : ℚ)) :=
    (isPoly_lin1 r 2).congr (fun x => by push_cast; ring)
  have h2 := hL.mul hL; have h3 := h2.mul hL; have h4 := h3.mul hL; have h5 := h4.mul hL
  have h6 := h5.mul hL; have h7 := h6.mul hL; have h8 := h7.mul hL; have h9 := h8.mul hL; have h10 := h9.mul hL
  let c0 : ℚ := if r % 2 = 0 then 1814400 else 1474200
  have hsum := ((((((((((IsPoly.const 1 10 c0).add ((hL.smul 8812800).mono (by omega))).add
    ((h2.smul 24890112).mono (by omega))).add ((h3.smul 44716800).mono (by omega))).add
    ((h4.smul 57059040).mono (by omega))).add ((h5.smul 53635680).mono (by omega))).add
    ((h6.smul 37121616).mono (by omega))).add ((h7.smul 18504000).mono (by omega))).add
    ((h8.smul 6329160).mono (by omega))).add ((h9.smul 1338720).mono (by omega))).add (h10.smul 133872)
  exact hsum.congr (fun x => by
    unfold rhsNum; dsimp only [c0]
    have hmod : (2 * x 0 + r) % 2 = r % 2 := by omega
    rw [hmod]
    by_cases h : r % 2 = 0
    · rw [if_pos h, if_pos h]; push_cast; ring
    · rw [if_neg h, if_neg h]; push_cast; ring)

/-- Main theorem proving `OMA.S_oeis_a202786.main` for all `n : ℕ`. -/
theorem main_proof :
    ∀ n : ℕ, (OMA.S_oeis_a202786.a n : ℚ) =
      (29 + 3 * (-1 : ℚ) ^ n) / 32 + 34 / 7 * n + 7202 / 525 * n ^ 2 + 4658 / 189 * n ^ 3
        + 118873 / 3780 * n ^ 4 + 5321 / 180 * n ^ 5 + 36827 / 1800 * n ^ 6
        + 1285 / 126 * n ^ 7 + 17581 / 5040 * n ^ 8 + 2789 / 3780 * n ^ 9
        + 2789 / 37800 * n ^ 10 := by
  intro n
  rw [a_eq_aExactNum, ← rhsNum_eq_rhs]
  congr 1
  have hodd : ∀ m : ℕ, (aExactNum (2 * m + 3) : ℚ) = (rhsNum (2 * m + 3) : ℚ) :=
    IsPoly1_eq_of_eq_on_range (f := fun m => (aExactNum (2 * m + 3) : ℚ))
      (g := fun m => (rhsNum (2 * m + 3) : ℚ))
      (isPoly_aExactNum_linear 3 7 (Or.inl ⟨rfl, rfl⟩)) (isPoly_rhsNum_linear 3)
      (fun m hm => by exact_mod_cast aExactNum_eq_rhsNum_small (2 * m + 3) (Finset.mem_range.mpr (by omega)))
  have heven : ∀ m : ℕ, (aExactNum (2 * m + 4) : ℚ) = (rhsNum (2 * m + 4) : ℚ) :=
    IsPoly1_eq_of_eq_on_range (f := fun m => (aExactNum (2 * m + 4) : ℚ))
      (g := fun m => (rhsNum (2 * m + 4) : ℚ))
      (isPoly_aExactNum_linear 4 8 (Or.inr ⟨rfl, rfl⟩)) (isPoly_rhsNum_linear 4)
      (fun m hm => by exact_mod_cast aExactNum_eq_rhsNum_small (2 * m + 4) (Finset.mem_range.mpr (by omega)))
  by_cases hlt : n < 3
  · exact_mod_cast aExactNum_eq_rhsNum_small n (Finset.mem_range.mpr (by omega))
  · rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hk2 : n = 2 * (k - 2) + 4 := by omega
      rw [hk2]; exact heven (k - 2)
    · have hk1 : n = 2 * (k - 1) + 3 := by omega
      rw [hk1]; exact hodd (k - 1)

end OMA.P_oeis_a202786

theorem OMA.solution : type_of% @OMA.S_oeis_a202786.main :=
  OMA.P_oeis_a202786.main_proof
