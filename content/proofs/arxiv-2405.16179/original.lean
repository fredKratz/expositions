import OMAStatements.S_arxiv_2405_16179

-- Adapted from the Apache-2.0 open batch PR #192098 by xor2k.

namespace OMA.P_arxiv_2405_16179

open OMA.S_arxiv_2405_16179 Polynomial

/-!
Use species \(A,B,S\) with intermediate \(S\). The reactions are
\(A+B\rightleftarrows S\to B\), \(A+3B\to 3B\), \(B\to 0\), and \(0\to 2A+B\).
-/

private def zeroComplex : Cpx 3 := ![0, 0, 0]
private def substrate : Cpx 3 := ![1, 1, 0]
private def product : Cpx 3 := ![0, 1, 0]
private def bound : Cpx 3 := intermediate 2

private def reverseBinding : Edge 3 := (bound, substrate)
private def binding : Edge 3 := (substrate, bound)
private def release : Edge 3 := (bound, product)
private def consumeA : Edge 3 := (![1, 3, 0], ![0, 3, 0])
private def consumeB : Edge 3 := (product, zeroComplex)
private def supply : Edge 3 := (zeroComplex, ![2, 1, 0])

private def reduced : List (Edge 3) := [binding, release, consumeA, consumeB, supply]
private def full : List (Edge 3) := reverseBinding :: reduced

private def flux (e : Edge 3) : ℝ :=
  if e.1 2 = 1 then
    if e.2 0 = 1 then 16 else 1
  else if e.1 1 = 3 then 5
  else if e.1 0 = 1 then 17 else 3

private noncomputable def invConcentration (i : Fin 3) : ℝ :=
  if i = 2 then 12 / 17 else 1

private noncomputable def invConcentrationTangent (i : Fin 3) : ℝ :=
  if i = 2 then 1460 / 17 else 0

private def crossingVelocity : ℂ := -118 + 99 * Complex.I

private def pencil {K : Type*} [CommRing K] (g : List (Edge 3))
    (v : Edge 3 → K) (h : Fin 3 → K) (z : K) : Matrix (Fin 3) (Fin 3) K :=
  fun i j => (if i = j then z else 0) -
    (g.map fun e => ((e.2 i : K) - e.1 i) * v e * (e.1 j : K)).sum * h j

private lemma index_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 :=
  (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i

private lemma full_char {K : Type*} [CommRing K] (v : Edge 3 → K) (h : Fin 3 → K)
    (z : K) (hback : v reverseBinding = 16) (hbind : v binding = 17)
    (hrelease : v release = 1) (hA : v consumeA = 5) (hB : v consumeB = 3)
    (h0 : h 0 = 1) (h1 : h 1 = 1) :
    charValue full v h z =
      z ^ 3 + (42 + 17 * h 2) * z ^ 2 + (-104 + 153 * h 2) * z + 306 * h 2 := by
  have hm : pencil full v h z =
      !![z + 22, 32, -16 * h 2; 17, z + 20, -17 * h 2; -17, -17, z + 17 * h 2] := by
    apply Matrix.ext
    intro i j
    rcases index_cases i with rfl | rfl | rfl <;>
      rcases index_cases j with rfl | rfl | rfl <;>
      simp only [pencil, full, reduced, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        hback, hbind, hrelease, hA, hB] <;>
      norm_num [reverseBinding, binding, release, consumeA, consumeB, supply, bound,
        intermediate, substrate, product, zeroComplex, h0, h1, Fin.ext_iff,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.vecHead, Matrix.vecTail]
  change (pencil full v h z).det = _
  rw [hm, Matrix.det_fin_three]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail]
  ring

private lemma reduced_char {K : Type*} [CommRing K] (v : Edge 3 → K) (h : Fin 3 → K)
    (z : K) (hr : v release = v binding) :
    let f := v binding
    let u := v consumeA
    let w := v consumeB
    let a := (f + u) * h 0
    let b := w * h 1
    let c := f * h 1
    let d := f * h 2
    z ^ 3 + (a + b + c + d) * z ^ 2 +
      (((f + u) * w - 2 * f * u) * h 0 * h 1 + d * (a + b)) * z + d * a * b =
      charValue reduced v h z := by
  let f := v binding
  let u := v consumeA
  let w := v consumeB
  have hm : pencil reduced v h z =
      !![z + (f + u) * h 0, (f + 3 * u) * h 1, 0;
        f * h 0, z + (f + w) * h 1, -f * h 2;
        -f * h 0, -f * h 1, z + f * h 2] := by
    apply Matrix.ext
    intro i j
    rcases index_cases i with rfl | rfl | rfl <;>
      rcases index_cases j with rfl | rfl | rfl <;>
      simp only [pencil, reduced, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        hr, f, u, w] <;>
      norm_num [binding, release, consumeA, consumeB, supply, bound, intermediate,
        substrate, product, zeroComplex, Fin.ext_iff,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.vecHead, Matrix.vecTail] <;> ring
  dsimp only
  change _ = (pencil reduced v h z).det
  rw [hm, Matrix.det_fin_three]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, f, u, w]
  ring

private lemma no_cubic_imaginary (A B D ω : ℝ) (hw : 0 < ω) (h : D < A * B) :
    (↑ω * Complex.I) ^ 3 + (A : ℂ) * (↑ω * Complex.I) ^ 2 +
      (B : ℂ) * (↑ω * Complex.I) + (D : ℂ) ≠ 0 := by
  intro hz
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  norm_num [pow_succ, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
    at hre him
  have hb : B = ω ^ 2 := by
    apply mul_right_cancel₀ (ne_of_gt hw)
    linear_combination him
  have hd : D = A * ω ^ 2 := by linear_combination hre
  rw [hb, ← hd] at h
  exact (lt_irrefl D) h

private lemma reduced_no_hopf : ¬ simpleHopf reduced := by
  rintro ⟨v, _, h, _, ω, _, q, hv, hh, hbal, _, hω, _, hchar, _, _, _⟩
  let f := v binding
  let u := v consumeA
  let w := v consumeB
  have hf : 0 < f := hv binding (by simp [reduced])
  have hu : 0 < u := hv consumeA (by simp [reduced])
  have hw : 0 < w := hv consumeB (by simp [reduced])
  have hx := hbal 0
  have hy := hbal 1
  have hs := hbal 2
  simp only [balance, reduced, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    at hx hy hs
  have hr : v release = f := by
    norm_num [binding, release, consumeA, consumeB, supply, bound, intermediate,
      substrate, product, zeroComplex, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hs
    change v binding - v release = 0 at hs
    exact (sub_eq_zero.mp hs).symm
  have hflux : (f + u) = 2 * w := by
    norm_num [binding, release, consumeA, consumeB, supply, bound, intermediate,
      substrate, product, zeroComplex, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hx hy
    change -v binding + (-v consumeA + 2 * v supply) = 0 at hx
    change -v binding + (v release + (-v consumeB + v supply)) = 0 at hy
    change v release = v binding at hr
    dsimp [f, u, w]
    linarith
  let a := (f + u) * h 0
  let b := w * h 1
  let c := f * h 1
  let d := f * h 2
  let k := ((f + u) * w - 2 * f * u) * h 0 * h 1
  have ha : 0 < a := mul_pos (add_pos hf hu) (hh 0)
  have hb : 0 < b := mul_pos hw (hh 1)
  have hc : 0 < c := mul_pos hf (hh 1)
  have hd : 0 < d := mul_pos hf (hh 2)
  have hk : 0 ≤ k := by
    have heq : (f + u) * w - 2 * f * u = (f - u)^2 / 2 := by
      linear_combination -(f + u) / 2 * hflux
    dsimp [k]
    rw [heq]
    exact mul_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) (hh 0).le)
      (hh 1).le
  -- A nonzero imaginary root of the cubic would force its constant term to
  -- equal the product of its quadratic and linear coefficients.
  have hgap : d * a * b < (a + b + c + d) * (k + d * (a + b)) := by
    have heq : (a + b + c + d) * (k + d * (a + b)) - d * a * b =
        (a + b + c + d) * k + d * (a ^ 2 + a * b + b ^ 2 + (c + d) * (a + b)) := by ring
    have hpos : 0 < (a + b + c + d) * k +
        d * (a ^ 2 + a * b + b ^ 2 + (c + d) * (a + b)) := by positivity
    rwa [← sub_pos, heq]
  have hdet := reduced_char (fun e => (v e : ℂ)) (fun i => (h i : ℂ))
    ((ω : ℂ) * Complex.I) (congrArg (fun r : ℝ => (r : ℂ)) hr)
  have hroot := hchar ((ω : ℂ) * Complex.I)
  rw [mul_pow, Complex.I_sq] at hroot
  have hz : (ω : ℂ) ^ 2 * (-1) + (ω : ℂ) ^ 2 = 0 := by ring
  rw [hz, zero_mul, ← hdet] at hroot
  exact no_cubic_imaginary (a + b + c + d) (k + d * (a + b)) (d * a * b) ω hω hgap
    (by simpa only [a, b, c, d, k, f, u, w, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_sub, Complex.ofReal_ofNat] using hroot)

private lemma full_hopf : simpleHopf full := by
  have hflux : flux reverseBinding = 16 ∧ flux binding = 17 ∧ flux release = 1 ∧
      flux consumeA = 5 ∧ flux consumeB = 3 ∧ flux supply = 3 := by
    norm_num [flux, reverseBinding, binding, release, consumeA, consumeB, supply, bound,
      intermediate, substrate, product, zeroComplex, Fin.ext_iff, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  obtain ⟨hback, hbind, hrelease, hA, hB, hsupply⟩ := hflux
  refine ⟨flux, fun _ => 0, invConcentration, invConcentrationTangent, 2, crossingVelocity,
    X + C 54, ?_, ?_, ?_, ?_, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    simp only [full, reduced, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [hback, hbind, hrelease, hA, hB, hsupply]
  · intro i
    rcases index_cases i with rfl | rfl | rfl <;> norm_num [invConcentration, Fin.ext_iff]
  · intro i
    rcases index_cases i with rfl | rfl | rfl <;>
      simp only [balance, full, reduced, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        hback, hbind, hrelease, hA, hB, hsupply] <;>
      norm_num [reverseBinding, binding, release, consumeA, consumeB, supply, bound,
        intermediate, substrate, product, zeroComplex, Fin.ext_iff, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  · intro i
    simp [balance]
  · norm_num [crossingVelocity, Complex.add_re, Complex.mul_re]
  · intro z
    rw [full_char] <;>
      norm_num [hback, hbind, hrelease, hA, hB, invConcentration, Fin.ext_iff]
    ring
  · intro b hb
    have h := congrArg Complex.re hb
    norm_num [Complex.add_re, Complex.mul_re] at h
  · left
    norm_num
  · rw [full_char] <;>
      norm_num [hback, hbind, hrelease, hA, hB, invConcentration, invConcentrationTangent,
        Fin.ext_iff, C_ofNat]
    apply Complex.ext <;>
      norm_num [crossingVelocity, pow_succ, mul_coeff_one, coeff_X_mul,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im]

private lemma disproof_core : ¬ (type_of% @OMA.S_arxiv_2405_16179.main) := by
  intro h
  have hh := h 3 full 2 substrate product
    (by decide)
    (by
      intro e he
      simp only [full, reduced, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (by decide) (by decide) (by decide)
    (by simp [full, reduced, binding, bound])
    (by simp [full, reverseBinding, bound])
    (by simp [full, reduced, release, bound])
    (by
      intro e he
      simp only [full, reduced, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  apply reduced_no_hopf
  simpa only [full, reverseBinding, bound, List.erase_cons_head] using hh.mp full_hopf

end OMA.P_arxiv_2405_16179

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2405_16179.main) :=
  OMA.P_arxiv_2405_16179.disproof_core
