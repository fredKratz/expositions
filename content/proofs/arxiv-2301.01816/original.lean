import OMAStatements.S_arxiv_2301_01816
import Mathlib

namespace OMA.S_arxiv_2301_01816

private def stepZ (f : Bool) (v : ℤ × ℤ) : ℤ × ℤ :=
  if f then (v.2, v.1 + v.2) else (v.2, v.1)

private def dotZ (u v : ℤ × ℤ) : ℤ := u.1 * v.1 + u.2 * v.2

private def applyWord : List (Letter 1) → ℤ × ℤ → ℤ × ℤ
  | [], v => v
  | l :: w, v => stepZ l.1 (applyWord w v)

private def momZ (w : List (Letter 1)) : ℤ := (applyWord w (1, 0)).1

private def momC : Bool → List (Letter 1) → ℂ := fun _ w => (momZ w : ℂ)

private lemma stepZ_symm (f : Bool) (u v : ℤ × ℤ) :
    dotZ (stepZ f u) v = dotZ u (stepZ f v) := by
  cases f <;> simp [stepZ, dotZ] <;> ring

private lemma applyWord_append (u w : List (Letter 1)) (v : ℤ × ℤ) :
    applyWord (u ++ w) v = applyWord u (applyWord w v) := by
  induction u with
  | nil => rfl
  | cons l u ih => simp [applyWord, ih]

private lemma dotZ_applyWord_reverse (u : List (Letter 1)) (v₁ v₂ : ℤ × ℤ) :
    dotZ v₁ (applyWord u.reverse v₂) = dotZ (applyWord u v₁) v₂ := by
  induction u generalizing v₁ v₂ with
  | nil => rfl
  | cons l u ih =>
    rw [List.reverse_cons, applyWord_append, ih, applyWord, applyWord, ← stepZ_symm]
    rfl

private lemma momZ_rev_append (u w : List (Letter 1)) :
    momZ (u.reverse ++ w) = dotZ (applyWord u (1, 0)) (applyWord w (1, 0)) := by
  have h1 : momZ (u.reverse ++ w) = dotZ (1, 0) (applyWord (u.reverse ++ w) (1, 0)) := by
    simp [momZ, dotZ]
  rw [h1, applyWord_append, dotZ_applyWord_reverse]

private lemma positive_momC (b : Bool) : Positive (momC b) := by
  refine ⟨by simp [momC, momZ, applyWord], fun n w c => ?_⟩
  set z₁ : ℂ := ∑ j : Fin n, c j * ((applyWord (w j) (1, 0)).1 : ℂ)
  set z₂ : ℂ := ∑ j : Fin n, c j * ((applyWord (w j) (1, 0)).2 : ℂ)
  have hstar : ∀ (r : Fin n → ℤ),
      star (∑ j : Fin n, c j * (r j : ℂ)) * (∑ j : Fin n, c j * (r j : ℂ)) =
      ∑ i : Fin n, ∑ j : Fin n, star (c i) * c j * ((r i : ℂ) * (r j : ℂ)) := by
    intro r
    rw [Complex.star_def, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_intCast, ← Complex.star_def]
    ring
  have hq : quadratic (momC b) w c = star z₁ * z₁ + star z₂ * z₂ := by
    unfold quadratic
    rw [hstar (fun j => (applyWord (w j) (1, 0)).1),
        hstar (fun j => (applyWord (w j) (1, 0)).2),
        ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [momC, momZ_rev_append, dotZ, Int.cast_add, Int.cast_mul]
    ring
  rw [hq]
  constructor
  · simp only [Complex.add_re, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    nlinarith [mul_self_nonneg z₁.re, mul_self_nonneg z₁.im,
      mul_self_nonneg z₂.re, mul_self_nonneg z₂.im]
  · simp only [Complex.add_im, Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring

private lemma cumulant_intCast (kind : Kind) (m : List (Letter 1) → ℤ) :
    ∀ n w, cumulant kind (fun u => (m u : ℂ)) n w =
      (Int.castRingHom ℂ) (cumulant kind m n w) := by
  intro n
  induction n with
  | zero => intro w; rfl
  | succ n ih =>
    intro w
    simp only [cumulant, map_sub, map_list_sum, List.map_map]
    congr 1
    congr 1
    apply List.map_congr_left
    intro p _
    simp only [Function.comp_apply, map_list_prod, List.map_map]
    congr 1
    apply List.map_congr_left
    intro b _
    exact ih (subword w b)

private lemma mixedMoment_intCast (kind : Kind) (m : Bool → List (Letter 1) → ℤ)
    (w : List (ProductLetter 1)) :
    mixedMoment kind (fun b u => (m b u : ℂ)) w =
      (Int.castRingHom ℂ) (mixedMoment kind m w) := by
  simp only [mixedMoment, map_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p _
  simp only [Function.comp_apply, map_list_prod, List.map_map]
  congr 1
  apply List.map_congr_left
  intro b _
  exact cumulant_intCast kind _ _ _

private abbrev a₁ : ProductLetter 1 := (false, (false, 0))
private abbrev b₁ : ProductLetter 1 := (false, (true, 0))
private abbrev a₂ : ProductLetter 1 := (true, (false, 0))
private abbrev b₂ : ProductLetter 1 := (true, (true, 0))

private def wVec : Fin 3 → List (ProductLetter 1) :=
  ![[a₂], [a₁, a₂, a₁], [b₁, b₂, a₁]]

private def cVec : Fin 3 → ℂ := ![2, -2, -1]

private lemma g00 : mixedMoment .pureCrossing (fun _ => momZ) ((wVec 0).reverse ++ wVec 0) = 1 := by decide
private lemma g01 : mixedMoment .pureCrossing (fun _ => momZ) ((wVec 0).reverse ++ wVec 1) = 1 := by decide
private lemma g02 : mixedMoment .pureCrossing (fun _ => momZ) ((wVec 0).reverse ++ wVec 2) = 1 := by decide
private lemma g10 : mixedMoment .pureCrossing (fun _ => momZ) ((wVec 1).reverse ++ wVec 0) = 1 := by decide
private lemma g11 : mixedMoment .pureCrossing (fun _ => momZ) ((wVec 1).reverse ++ wVec 1) = 1 := by decide
private lemma g12 : mixedMoment .pureCrossing (fun _ => momZ) ((wVec 1).reverse ++ wVec 2) = 0 := by decide
private lemma g20 : mixedMoment .pureCrossing (fun _ => momZ) ((wVec 2).reverse ++ wVec 0) = 1 := by decide
private lemma g21 : mixedMoment .pureCrossing (fun _ => momZ) ((wVec 2).reverse ++ wVec 1) = 0 := by decide
private lemma g22 : mixedMoment .pureCrossing (fun _ => momZ) ((wVec 2).reverse ++ wVec 2) = 2 := by decide

private lemma quad_neg :
    (quadratic (mixedMoment .pureCrossing momC) wVec cVec).re = -2 := by
  have hm : ∀ i j : Fin 3,
      mixedMoment .pureCrossing momC ((wVec i).reverse ++ wVec j) =
        ((mixedMoment .pureCrossing (fun _ => momZ) ((wVec i).reverse ++ wVec j) : ℤ) : ℂ) :=
    fun i j => mixedMoment_intCast .pureCrossing (fun _ => momZ) _
  unfold quadratic
  simp only [Fin.sum_univ_three, hm, g00, g01, g02, g10, g11, g12, g20, g21, g22, cVec,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  norm_num

end OMA.S_arxiv_2301_01816

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2301_01816.main) := by
  intro H
  have hpos := H .pureCrossing 1 OMA.S_arxiv_2301_01816.momC OMA.S_arxiv_2301_01816.positive_momC
  have hge := (hpos.2 3 OMA.S_arxiv_2301_01816.wVec OMA.S_arxiv_2301_01816.cVec).1
  rw [OMA.S_arxiv_2301_01816.quad_neg] at hge
  norm_num at hge
