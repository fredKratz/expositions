import OMAStatements.S_arxiv_2411_10276

namespace OMA.S_arxiv_2411_10276

def sW : List ℕ := [2, 1, 0, 1, 2, 3, 2, 1]
def uW : List Step := [(0, 2), (1, 3), (2, 4), (3, 5)]
def vW : List Step := [(2, 0), (1, 1), (0, 2), (3, 5), (2, 6), (1, 7)]

theorem red : reducedWord 5 (flagLongest 5 1 3) sW = true := by decide

theorem fa : fundamentalSubwords 5 1 sW = [uW] := by decide

theorem fb : fundamentalSubwords 5 3 sW = [vW] := by decide

def g : ℕ → ℤ := fun j => [-1, -2, -2, 2, -2, 2, 1, -2].getD j 0

theorem wa : ∀ re ∈ wedgeTerms uW (List.range 1), (re.2.map g).sum ≤ 0 := by decide
theorem wb : ∀ re ∈ wedgeTerms vW (List.range 3), (re.2.map g).sum ≤ 1 := by decide

theorem t1 : (wedgeTerms sW.zipIdx (List.range 1)).filter (fun re => re.1 = [1]) = [([1],[2])] := by decide
theorem t2 : (wedgeTerms sW.zipIdx (List.range 1)).filter (fun re => re.1 = [0]) = [([0],[])] := by decide
theorem t3 : (wedgeTerms sW.zipIdx (List.range 3)).filter (fun re => re.1 = [0,3,4]) =
    [([0,3,4],[0,3,5,6]), ([0,3,4],[0,1,5,6])] := by decide
theorem t4 : (wedgeTerms sW.zipIdx (List.range 3)).filter (fun re => re.1 = [1,3,4]) =
    [([1,3,4],[0,1,2,5,6])] := by decide

theorem g_ge (a : ℕ) (h : 8 ≤ a) : g a = 0 := by
  unfold g
  rw [List.getD_eq_default]
  simpa using h

noncomputable def φ (y : ℕ → ℝ) : ℝ := ∑ j ∈ Finset.range 8, (g j : ℝ) * y j

theorem φ_lin : IsLinearMap ℝ φ :=
  ⟨fun x y => by simp [φ, mul_add, Finset.sum_add_distrib],
   fun c x => by simp [φ, Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring⟩

theorem exponent_cons (a : ℕ) (l : List ℕ) :
    exponent (a :: l) = Finsupp.single a 1 + exponent l := by
  simp [exponent]

theorem exponent_append (l1 l2 : List ℕ) :
    exponent (l1 ++ l2) = exponent l1 + exponent l2 := by
  simp [exponent, List.sum_append]

theorem exponent_perm {l1 l2 : List ℕ} (h : l1.Perm l2) : exponent l1 = exponent l2 := by
  unfold exponent
  exact (h.map _).sum_eq

theorem φ_exponent (l : List ℕ) :
    φ (fun j => (exponent l j : ℝ)) = (((l.map g).sum : ℤ) : ℝ) := by
  induction l with
  | nil => simp [φ, exponent]
  | cons a l ih =>
    have hs : (fun j => ((exponent (a :: l) j : ℕ) : ℝ)) =
        (fun j => (((Finsupp.single a 1 : Monomial) j : ℕ) : ℝ)) + (fun j => ((exponent l j : ℕ) : ℝ)) := by
      funext j; simp [exponent_cons]
    have : φ (fun j => ((exponent (a :: l) j : ℕ) : ℝ)) =
        φ (fun j => (((Finsupp.single a 1 : Monomial) j : ℕ) : ℝ)) + φ (fun j => ((exponent l j : ℕ) : ℝ)) := by
      rw [hs, φ_lin.map_add]
    rw [this, ih]
    simp only [List.map_cons, List.sum_cons, Int.cast_add]
    congr 1
    simp only [φ, Finsupp.single_apply]
    by_cases ha : a < 8
    · rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact absurd (Finset.mem_range.2 ha) h
    · rw [g_ge a (by omega), Int.cast_zero]
      apply Finset.sum_eq_zero
      intro b hb
      have : a ≠ b := by intro h; subst h; exact ha (Finset.mem_range.1 hb)
      simp [this]

theorem coeff_list (e : Monomial) (L : List (List ℕ × List ℕ))
    (h : MvPolynomial.coeff e ((L.map fun re => MvPolynomial.monomial (exponent re.2) (1 : ℂ)).sum) ≠ 0) :
    ∃ re ∈ L, exponent re.2 = e := by
  induction L with
  | nil => simp at h
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial] at h
    by_cases ha : exponent a.2 = e
    · exact ⟨a, by simp, ha⟩
    · rw [if_neg ha, zero_add] at h
      obtain ⟨re, hre, h2⟩ := ih h
      exact ⟨re, by simp [hre], h2⟩

theorem coeff_plucker (k : ℕ) (w : List Step) (r : List ℕ) (e : Monomial)
    (h : MvPolynomial.coeff e (plucker k w r) ≠ 0) :
    ∃ re ∈ wedgeTerms w (List.range k), exponent re.2 = e := by
  obtain ⟨re, hre, h2⟩ := coeff_list e _ h
  exact ⟨re, (List.mem_filter.1 hre).1, h2⟩

theorem span_supp {S : Set ChartPolynomial} {e : Monomial}
    (h : ∀ q ∈ S, MvPolynomial.coeff e q = 0) :
    ∀ p ∈ Submodule.span ℂ S, MvPolynomial.coeff e p = 0 := by
  intro p hp
  induction hp using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx => simp [hx]

theorem fund_le (k : ℕ) (w : List Step) (c : ℝ)
    (hw : ∀ re ∈ wedgeTerms w (List.range k), (((re.2.map g).sum : ℤ) : ℝ) ≤ c) :
    fundamentalPolytope k w ⊆ {y | φ y ≤ c} := by
  apply convexHull_min _ (convex_halfSpace_le φ_lin c)
  rintro y ⟨p, hp, e, ⟨hne, _⟩, rfl⟩
  by_contra hc
  apply hne
  refine span_supp ?_ p hp
  rintro q ⟨r, rfl⟩
  by_contra hq
  obtain ⟨re, hre, h2⟩ := coeff_plucker k w r e hq
  apply hc
  show φ _ ≤ c
  rw [← h2, φ_exponent]
  exact hw re hre

theorem h1 : plucker 1 sW.zipIdx [1] = MvPolynomial.monomial (exponent [2]) 1 := by
  unfold plucker; rw [t1]; simp
theorem h2 : plucker 1 sW.zipIdx [0] = MvPolynomial.monomial (exponent []) 1 := by
  unfold plucker; rw [t2]; simp
theorem h3 : plucker 3 sW.zipIdx [0,3,4] = MvPolynomial.monomial (exponent [0,3,5,6]) 1 +
    MvPolynomial.monomial (exponent [0,1,5,6]) 1 := by
  unfold plucker; rw [t3]; simp
theorem h4 : plucker 3 sW.zipIdx [1,3,4] = MvPolynomial.monomial (exponent [0,1,2,5,6]) 1 := by
  unfold plucker; rw [t4]; simp

theorem pEq : plucker 1 sW.zipIdx [1] * plucker 3 sW.zipIdx [0,3,4] -
    plucker 1 sW.zipIdx [0] * plucker 3 sW.zipIdx [1,3,4] =
    MvPolynomial.monomial (exponent ([2] ++ [0,3,5,6])) 1 := by
  rw [h1, h2, h3, h4, mul_add, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul,
    MvPolynomial.monomial_mul, ← exponent_append, ← exponent_append, ← exponent_append]
  have : exponent ([2] ++ [0,1,5,6]) = exponent ([] ++ [0,1,2,5,6]) :=
    exponent_perm (by decide)
  rw [this]
  simp

theorem x_mem : (fun j => (exponent ([2] ++ [0,3,5,6]) j : ℝ)) ∈ flagPolytope 1 3 sW.zipIdx := by
  apply subset_convexHull
  refine ⟨MvPolynomial.monomial (exponent ([2] ++ [0,3,5,6])) 1, ?_, exponent ([2] ++ [0,3,5,6]), ⟨?_, ?_⟩, rfl⟩
  · rw [← pEq]
    apply Submodule.sub_mem <;> apply Submodule.subset_span
    · exact ⟨_, _, rfl⟩
    · exact ⟨_, _, rfl⟩
  · simp [MvPolynomial.coeff_monomial]
  · intro f hf
    left
    rw [MvPolynomial.coeff_monomial] at hf
    by_contra h
    exact hf (if_neg (Ne.symm h))

end OMA.S_arxiv_2411_10276

open OMA.S_arxiv_2411_10276 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2411_10276.main := by
  refine ⟨5, 1, 3, sW, by norm_num, by norm_num, by norm_num, red, ⟨uW, by rw [fa]; simp⟩,
    ⟨vW, by rw [fb]; simp⟩, ?_⟩
  intro u hu v hv heq
  rw [fa] at hu; rw [fb] at hv
  simp only [List.mem_singleton] at hu hv
  subst hu; subst hv
  have hx := x_mem
  rw [heq] at hx
  obtain ⟨y1, hy1, y2, hy2, hy⟩ := Set.mem_add.1 hx
  have b1 := fund_le 1 uW 0 (fun re hre => by exact_mod_cast wa re hre) hy1
  have b2 := fund_le 3 vW 1 (fun re hre => by exact_mod_cast wb re hre) hy2
  simp only [Set.mem_ofPred_eq] at b1 b2
  have e1 : φ (y1 + y2) = φ y1 + φ y2 := φ_lin.map_add y1 y2
  rw [hy, φ_exponent] at e1
  have : (([2] ++ [0,3,5,6]).map g).sum = 2 := by decide
  rw [this] at e1
  norm_num at e1
  linarith
