import OMAStatements.S_arxiv_1904_12797

open OMA.S_arxiv_1904_12797
open Set Matrix Polynomial
open scoped BigOperators

private abbrev K := ZMod 1009

private instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

private def projectionCenter : Vec K 5 := Pi.single 2 1
private def curve (t : K) : Vec K 5 := fun j => t ^ j.val
private def Xs (i : Fin 13) : Vec K 5 :=
  if i = 0 then projectionCenter else curve (i.val : K)

private lemma cast_ne {a b : ℕ} (ha : a < 1009) (hb : b < 1009) (h : a ≠ b) :
    (a : K) ≠ (b : K) := by
  intro he
  apply h
  simpa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] using congrArg ZMod.val he

private lemma cast_index_inj : Function.Injective (fun i : Fin 13 => (i.val : K)) := by
  intro i j h
  exact Fin.ext (not_ne_iff.mp (fun hv =>
    cast_ne (by omega) (by omega) hv h))

private lemma genVand (a b c d : K) :
    (!![1,a,a^3,a^4; 1,b,b^3,b^4; 1,c,c^3,c^4; 1,d,d^3,d^4] :
      Matrix (Fin 4) (Fin 4) K).det =
      (b-a)*(c-a)*(d-a)*(c-b)*(d-b)*(d-c)*(a*b+a*c+a*d+b*c+b*d+c*d) := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three,
    Fin.succAbove]
  ring

private lemma crossSum_ne (a b c d : Fin 13)
    (ha : 0 < a.val) (hb : 0 < b.val) (hc : 0 < c.val) (hd : 0 < d.val) :
    (a.val : K)*b.val + (a.val : K)*c.val + (a.val : K)*d.val +
      (b.val : K)*c.val + (b.val : K)*d.val + (c.val : K)*d.val ≠ 0 := by
  let s := a.val*b.val + a.val*c.val + a.val*d.val + b.val*c.val + b.val*d.val + c.val*d.val
  have bound (x y : Fin 13) : x.val * y.val ≤ 144 :=
    Nat.mul_le_mul (show x.val ≤ 12 by omega) (show y.val ≤ 12 by omega)
  have hlt : s < 1009 := by
    dsimp [s]
    have h₁ := bound a b
    have h₂ := bound a c
    have h₃ := bound a d
    have h₄ := bound b c
    have h₅ := bound b d
    have h₆ := bound c d
    omega
  have h0 : s ≠ 0 := by dsimp [s]; positivity
  simpa [s] using cast_ne hlt (by decide : 0 < 1009) h0

private lemma cases5 (i : Fin 5) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 :=
  by decide +revert
private lemma cases4 (i : Fin 4) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 :=
  by decide +revert

private lemma point_nonzero (i : Fin 13) : Xs i ≠ 0 := by
  intro h
  by_cases hi : i=0
  · have h' := congrFun h 2
    simp [Xs, hi, projectionCenter, Pi.single_apply] at h'
  · have h' := congrFun h 0
    simp [Xs, hi, curve] at h'

private lemma arc : IsArc Xs := by
  refine ⟨point_nonzero, ?_⟩
  intro f hf
  by_cases h : f 0 = 0
  · let a := f 1
    let b := f 2
    let c := f 3
    let d := f 4
    have h0 (i : Fin 4) : f i.succ ≠ 0 := by
      have hh := hf (Fin.succ_pos i)
      rw [h] at hh
      exact ne_of_gt hh
    let A : Matrix (Fin 5) (Fin 5) K := Matrix.of fun i j => Xs (f i) j
    have firstRow (j : Fin 5) : A 0 j = if j = 2 then 1 else 0 := by
      simp [A, h, Xs, projectionCenter, Pi.single_apply, eq_comm]
    have trunc :
        A.submatrix Fin.succ (Fin.succAbove (2 : Fin 5)) =
          !![1,(a.val : K),(a.val : K)^3,(a.val : K)^4;
             1,(b.val : K),(b.val : K)^3,(b.val : K)^4;
             1,(c.val : K),(c.val : K)^3,(c.val : K)^4;
             1,(d.val : K),(d.val : K)^3,(d.val : K)^4] := by
      apply Matrix.ext
      intro i j
      rw [submatrix_apply]
      change Xs (f i.succ) ((2 : Fin 5).succAbove j) = _
      simp only [Xs, if_neg (h0 i), curve]
      rcases cases4 i with rfl|rfl|rfl|rfl <;>
        rcases cases4 j with rfl|rfl|rfl|rfl <;>
        first
        | rfl
        | rw [show ((2 : Fin 5).succAbove (1 : Fin 4)).val = 1 by decide, pow_one]
          rfl
    change A.det ≠ 0
    rw [Matrix.det_succ_row_zero]
    simp only [firstRow, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [trunc, genVand]
    have hcast {i j : Fin 5} (hij : i < j) : ((f j).val : K) - (f i).val ≠ 0 :=
      sub_ne_zero.mpr (fun he => (ne_of_gt (hf hij)) (cast_index_inj he))
    have hp (i : Fin 4) : 0 < (f i.succ).val := by
      exact Fin.val_pos_iff.mpr (Fin.pos_iff_ne_zero.mpr (h0 i))
    have h2 : (a.val : K)*b.val + (a.val : K)*c.val + (a.val : K)*d.val +
      (b.val : K)*c.val + (b.val : K)*d.val + (c.val : K)*d.val ≠ 0 :=
      crossSum_ne a b c d (hp 0) (hp 1) (hp 2) (hp 3)
    exact mul_ne_zero (by norm_num) (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (hcast (by decide : (1 : Fin 5) < 2)) (hcast (by decide : (1 : Fin 5) < 3)))
        (hcast (by decide : (1 : Fin 5) < 4))) (hcast (by decide : (2 : Fin 5) < 3)))
        (hcast (by decide : (2 : Fin 5) < 4))) (hcast (by decide : (3 : Fin 5) < 4))) h2)
  · have hne (i : Fin 5) : f i ≠ 0 := by
      have hh := hf.monotone (show (0 : Fin 5) ≤ i from Fin.zero_le _)
      intro hi
      exact h (le_antisymm (hi ▸ hh) (Fin.zero_le _))
    change (Matrix.of fun i j : Fin 5 => Xs (f i) j).det ≠ 0
    have he : (Matrix.of fun i j : Fin 5 => Xs (f i) j) =
        Matrix.vandermonde (fun i => ((f i).val : K)) := by
      ext i j
      simp [Xs, hne, curve, Matrix.vandermonde]
    rw [he, Matrix.det_vandermonde_ne_zero_iff]
    exact cast_index_inj.comp hf.injective

private def pair {n : ℕ} (i j : Fin n) (h : i ≤ j := by decide) : Monomial n :=
  ⟨(i,j),h⟩

private def lead : Fin 5 → Monomial 5 :=
  ![pair 0 2, pair 0 3, pair 0 4, pair 1 4, pair 2 4]
private def tailPair : Fin 5 → Monomial 5 :=
  ![pair 1 1, pair 1 2, pair 1 3, pair 2 3, pair 3 3]

private def forms (i : Fin 5) : Quadric K 5 :=
  Pi.single (lead i) 1 - Pi.single (tailPair i) 1

private lemma pivot : Function.Injective lead := by decide
private lemma disjointPairs (i j : Fin 5) : lead i ≠ tailPair j := by decide +revert

private lemma eval_single {n : ℕ} (v : Vec K n) (p : Monomial n) :
    evalQuad v (Pi.single p 1) = v p.val.1 * v p.val.2 := by
  classical
  change ∑ j : Monomial n, (Pi.single p (1 : K) : Quadric K n) j * (v j.val.1 * v j.val.2) = _
  simp [Pi.single_apply, ite_mul, Finset.sum_ite_eq', eq_comm]

private lemma form_center (i : Fin 5) : evalQuad projectionCenter (forms i) = 0 := by
  simp only [forms, map_sub, eval_single]
  rcases cases5 i with rfl|rfl|rfl|rfl|rfl <;>
    simp [lead, tailPair, pair, projectionCenter, Pi.single_apply, Matrix.cons_val]

private lemma form_curve (i : Fin 5) (t : K) : evalQuad (curve t) (forms i) = 0 := by
  simp only [forms, map_sub, eval_single, curve, ← pow_add]
  rcases cases5 i with rfl|rfl|rfl|rfl|rfl <;> exact sub_self _

private lemma forms_mem (i : Fin 5) : forms i ∈ quadricsThrough Xs := by
  simp only [quadricsThrough, Submodule.mem_iInf, LinearMap.mem_ker]
  intro j
  by_cases hj : j = 0
  · simpa [Xs,hj] using form_center i
  · simpa [Xs,hj] using form_curve i (j.val : K)

private lemma dimension_bound : 5 ≤ Module.finrank K (quadricsThrough Xs) := by
  let F : Fin 5 → quadricsThrough Xs := fun i => ⟨forms i, forms_mem i⟩
  have hF : LinearIndependent K F := by
    apply LinearIndependent.of_comp (quadricsThrough Xs).subtype
    change LinearIndependent K forms
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have he := congrFun hg (lead i)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, forms, Pi.sub_apply] at he
    have hw (j : Fin 5) : (Pi.single (tailPair j) (1 : K) : Quadric K 5) (lead i) = 0 :=
      Pi.single_eq_of_ne (disjointPairs i j) _
    simp only [hw, sub_zero] at he
    rw [Finset.sum_eq_single i] at he
    · simpa using he
    · intro j _ hj
      rw [Pi.single_eq_of_ne (fun h => hj (pivot h).symm), mul_zero]
    · simp
  simpa using hF.fintype_card_le_finrank

private def dropIndex : Fin 4 → Fin 5 := ![0,1,3,4]

private def project : Vec K 5 →ₗ[K] Vec K 4 :=
  LinearMap.pi fun i => LinearMap.proj (dropIndex i)

private lemma project_apply (v : Vec K 5) (i : Fin 4) :
    project v i = v (dropIndex i) := rfl

private lemma project_onto : Function.Surjective project := by
  intro v
  refine ⟨![v 0, v 1, 0, v 2, v 3], ?_⟩
  funext i
  rcases cases4 i with rfl|rfl|rfl|rfl <;> rfl

private lemma project_ker : LinearMap.ker project =
    Submodule.span K (range (fun _ : Fin 1 => projectionCenter)) := by
  have hs : range (fun _ : Fin 1 => projectionCenter) = {projectionCenter} := by simp
  rw [hs]
  ext v
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro h
    have he (i : Fin 4) : v (dropIndex i) = 0 := congrFun h i
    refine ⟨v 2, ?_⟩
    funext j
    rcases cases5 j with rfl|rfl|rfl|rfl|rfl
    · simpa [projectionCenter, dropIndex, Matrix.cons_val] using (he 0).symm
    · simpa [projectionCenter, dropIndex, Matrix.cons_val] using (he 1).symm
    · simp [projectionCenter]
    · simpa [projectionCenter, dropIndex, Matrix.cons_val] using (he 2).symm
    · simpa [projectionCenter, dropIndex, Matrix.cons_val] using (he 3).symm
  · rintro ⟨a, rfl⟩
    funext i
    rcases cases4 i with rfl|rfl|rfl|rfl <;> simp [project_apply, dropIndex, projectionCenter, Pi.single_apply, Matrix.cons_val]

private noncomputable def pull (q : Quadric K 4) : K[X] :=
  ∑ j : Monomial 4, monomial ((dropIndex j.val.1).val + (dropIndex j.val.2).val) (q j)

private lemma pull_eval (q : Quadric K 4) (t : K) :
    (pull q).eval t = evalQuad (project (curve t)) q := by
  simp only [pull, eval_finsetSum, eval_monomial]
  change (∑ j : Monomial 4, q j * t ^ ((dropIndex j.val.1).val + (dropIndex j.val.2).val)) =
    ∑ j : Monomial 4, q j * (t ^ (dropIndex j.val.1).val * t ^ (dropIndex j.val.2).val)
  simp only [pow_add]

private lemma pull_deg (q : Quadric K 4) : (pull q).natDegree ≤ 8 := by
  apply natDegree_sum_le_of_forall_le
  intro j _
  apply (natDegree_monomial_le _).trans
  have h₁ := (dropIndex j.val.1).isLt
  have h₂ := (dropIndex j.val.2).isLt
  omega

private def ts : Finset K :=
  (Finset.univ.erase (0 : Fin 13)).image fun i => (i.val : K)

private lemma ts_card : ts.card = 12 := by
  rw [ts, Finset.card_image_of_injective _ cast_index_inj, Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp

private lemma pull_eq_zero (q : Quadric K 4)
    (hq : ∀ t ∈ ts, evalQuad (project (curve t)) q = 0) : pull q = 0 := by
  by_contra h
  have hr := roots_eq_of_natDegree_le_card_of_ne_zero
    (p := pull q) (S := ts) (fun t ht => (pull_eval q t).trans (hq t ht))
    ((pull_deg q).trans (by rw [ts_card]; decide)) h
  have hc := card_roots' (pull q)
  rw [hr] at hc
  change ts.card ≤ (pull q).natDegree at hc
  rw [ts_card] at hc
  exact (by decide : ¬ 12 ≤ 8) (hc.trans (pull_deg q))

private lemma allMonomials : (Finset.univ : Finset (Monomial 4)) =
    {pair 0 0, pair 0 1, pair 0 2, pair 0 3, pair 1 1,
      pair 1 2, pair 1 3, pair 2 2, pair 2 3, pair 3 3} := by decide

private lemma monomialSupport (q : Quadric K 4) (h : pull q = 0) :
    q = q (pair 0 3) •
      (Pi.single (pair 0 3) (1 : K) - Pi.single (pair 1 2) 1) := by
  have hc (n : ℕ) := congrArg (fun f : K[X] => f.coeff n) h
  simp only [pull, finsetSum_coeff, coeff_monomial, coeff_zero, allMonomials] at hc
  have h₀ := hc 0
  have h₁ := hc 1
  have h₂ := hc 2
  have h₃ := hc 3
  have h₄ := hc 4
  have h₅ := hc 5
  have h₆ := hc 6
  have h₇ := hc 7
  have h₈ := hc 8
  simp [Finset.sum_insert, pair, dropIndex, Matrix.cons_val] at h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  funext j
  have hj := Finset.mem_univ j
  rw [allMonomials] at hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Pi.smul_apply, Pi.single_apply, pair, h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]
  exact eq_neg_of_add_eq_zero_left (by simpa [add_comm] using h₄)

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1904_12797.main) := by
  intro hall
  let c : Fin (5 - 4) → Vec K 5 := fun _ => projectionCenter
  have hc (i : Fin (5 - 4)) :
      c i ≠ 0 ∧ ∀ q : quadricsThrough Xs, evalQuad (c i) q.1 = 0 := by
    have hz : Xs 0 = c i := by simp [Xs,c]
    rw [← hz]
    exact ⟨point_nonzero 0, fun q =>
      (show ∀ j, evalQuad (Xs j) q.1 = 0 by
        simpa only [quadricsThrough, Submodule.mem_iInf, LinearMap.mem_ker] using q.2) 0⟩
  obtain ⟨q,hind,hq⟩ := hall K 5 (by decide) Xs arc dimension_bound c hc project project_onto project_ker
  have hzero (i : Fin 2) : pull (q i) = 0 := by
    apply pull_eq_zero
    intro t ht
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ht
    have hj₀ := (Finset.mem_erase.mp hj).1
    have hcurve : Xs j = curve (j.val : K) := by simp [Xs,hj₀]
    rw [← hcurve]
    apply hq
    · intro f
      exact (show ∀ l, evalQuad (Xs l) f.1 = 0 by
        simpa only [quadricsThrough, Submodule.mem_iInf, LinearMap.mem_ker] using f.2) j
    · intro hz
      have hh := congrFun hz 0
      rw [hcurve] at hh
      simpa [project_apply, dropIndex, curve] using hh
  let V : Quadric K 4 := Pi.single (pair 0 3) 1 - Pi.single (pair 1 2) 1
  have hV (i : Fin 2) : q i ∈ K ∙ V :=
    Submodule.mem_span_singleton.mpr ⟨q i (pair 0 3), (monomialSupport _ (hzero i)).symm⟩
  let q' : Fin 2 → K ∙ V := fun i => ⟨q i, hV i⟩
  have h' : LinearIndependent K q' :=
    LinearIndependent.of_comp (K ∙ V).subtype (by exact hind)
  have hdim := h'.fintype_card_le_finrank
  have hmax : Module.finrank K (K ∙ V) ≤ 1 := by
    simpa using (finrank_span_le_card (R := K) ({V} : Set (Quadric K 4)))
  simp at hdim
  omega
