import OMAStatements.S_arxiv_2506_22672
import Mathlib

namespace OMA.H250622672
open OMA.S_arxiv_2506_22672
open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

lemma lsq (a b : V) (m n : ℝ) :
    lengthSquared (m • a + n • b) = m ^ 2 * ⟪a, a⟫_ℝ + n ^ 2 * ⟪b, b⟫_ℝ + 2 * m * n * ⟪a, b⟫_ℝ := by
  unfold lengthSquared
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm a b]
  ring

lemma ls_of (a b : V) (m n : ℝ) {v : V} (h : v = m • a + n • b) :
    lengthSquared v = m ^ 2 * ⟪a, a⟫_ℝ + n ^ 2 * ⟪b, b⟫_ℝ + 2 * m * n * ⟪a, b⟫_ℝ := by
  rw [h, lsq]

lemma good (F : Flag (V := V)) (hQ : QuasiKahler F) (hG : GriffithsSemipositive F)
    {x y : V} (hx : x ∈ F.positive) (hy : y ∈ F.positive) (hxy : x + y ∈ F.roots)
    (hw : F.centralWeight (x + y) ≠ 0) : x - y ∈ F.roots := by
  classical
  by_contra hd
  have hc := F.curvature_eq x hx y hy hxy hw hd
  have hG' := hG (fun v => if v = x then 1 else 0) (fun v => if v = y then 1 else 0)
  have hsum : (∑ a ∈ F.positive, ∑ b ∈ F.positive, ∑ c ∈ F.positive, ∑ d ∈ F.positive,
      F.curvature a b c d * (fun v => if v = x then (1 : ℂ) else 0) a
        * star ((fun v => if v = x then (1 : ℂ) else 0) b)
        * (fun v => if v = y then (1 : ℂ) else 0) c * star ((fun v => if v = y then (1 : ℂ) else 0) d))
      = F.curvature x x y y := by
    simp only [apply_ite star, star_one, star_zero, mul_ite, mul_one, mul_zero]
    simp [Finset.sum_ite_eq', hx, hy]
  rw [hsum] at hG'
  have hmy : 0 < F.metric y := F.metric_pos y (F.positive_roots y hy).1 (F.positive_roots y hy).2
  have hmx : 0 < F.metric x := F.metric_pos x (F.positive_roots x hx).1 (F.positive_roots x hx).2
  have hbr : 0 < F.bracketSquare x y := F.bracket_pos x hx y hy hxy hw
  have hdf : diagonalFactor F.positive F.metric x y < 1 := by
    unfold diagonalFactor
    split_ifs with h
    · rw [hQ x hx y hy h, div_lt_one (by linarith)]; linarith
    · norm_num
  have : (diagonalFactor F.positive F.metric x y - 1) * F.bracketSquare x y * F.metric y < 0 := by
    have h1 : diagonalFactor F.positive F.metric x y - 1 < 0 := by linarith
    have h2 := mul_pos hbr hmy
    nlinarith
  linarith

lemma key (F : Flag (V := V)) (hQ : QuasiKahler F) (hG : GriffithsSemipositive F)
    {a b : V} (ha : a ∈ F.positive) (hb : b ∈ F.positive) (hab : a + b ∈ F.roots)
    (hw : F.centralWeight (a + b) ≠ 0) (hnot : a + b ∉ F.positive) : False := by
  have hR : ∀ v ∈ F.positive, v ∈ F.roots := fun v hv => (F.positive_roots v hv).1
  have hW : ∀ v ∈ F.positive, F.centralWeight v ≠ 0 := fun v hv => (F.positive_roots v hv).2
  have hs := F.short_pos
  have hc : -(a + b) ∈ F.positive := (F.orientation _ hab hw).resolve_left hnot
  have g := fun {x y : V} => good F hQ hG (x := x) (y := y)
  have h1 : a - b ∈ F.roots := g ha hb hab hw
  have h2 : a - -(a + b) ∈ F.roots := by
    refine g ha hc ?_ ?_
    · rw [show a + -(a + b) = -b by abel]; exact F.roots_neg b (hR b hb)
    · rw [show a + -(a + b) = -b by abel, map_neg]; exact neg_ne_zero.2 (hW b hb)
  have h3 : b - -(a + b) ∈ F.roots := by
    refine g hb hc ?_ ?_
    · rw [show b + -(a + b) = -a by abel]; exact F.roots_neg a (hR a ha)
    · rw [show b + -(a + b) = -a by abel, map_neg]; exact neg_ne_zero.2 (hW a ha)
  have e1 := F.root_bounds _ (hR a ha)
  rw [ls_of a b 1 0 (by module)] at e1
  have e2 := F.root_bounds _ (hR b hb)
  rw [ls_of a b 0 1 (by module)] at e2
  have e3 := F.root_bounds _ hab
  rw [ls_of a b 1 1 (by module)] at e3
  have e4 := F.root_bounds _ h1
  rw [ls_of a b 1 (-1) (by module)] at e4
  have e5 := F.root_bounds _ h2
  rw [ls_of a b 2 1 (by module)] at e5
  have e6 := F.root_bounds _ h3
  rw [ls_of a b 1 2 (by module)] at e6
  have hw1 : F.centralWeight (a - b) = 0 := by
    by_contra hne
    rcases F.orientation _ h1 hne with hp | hp
    · have h := g hb hp (by rw [show b + (a - b) = a by abel]; exact hR a ha)
        (by rw [show b + (a - b) = a by abel]; exact hW a ha)
      have e := F.root_bounds _ h
      rw [ls_of a b (-1) 2 (by module)] at e
      nlinarith
    · have h := g ha hp (by rw [show a + -(a - b) = b by abel]; exact hR b hb)
        (by rw [show a + -(a - b) = b by abel]; exact hW b hb)
      have e := F.root_bounds _ h
      rw [ls_of a b 2 (-1) (by module)] at e
      nlinarith
  have hw2 : F.centralWeight (a - -(a + b)) = 0 := by
    by_contra hne
    rcases F.orientation _ h2 hne with hp | hp
    · have h := g hc hp (by rw [show -(a + b) + (a - -(a + b)) = a by abel]; exact hR a ha)
        (by rw [show -(a + b) + (a - -(a + b)) = a by abel]; exact hW a ha)
      have e := F.root_bounds _ h
      rw [ls_of a b (-3) (-2) (by module)] at e
      nlinarith
    · have h := g ha hp (by rw [show a + -(a - -(a + b)) = -(a + b) by abel]; exact hR _ hc)
        (by rw [show a + -(a - -(a + b)) = -(a + b) by abel]; exact hW _ hc)
      have e := F.root_bounds _ h
      rw [ls_of a b 3 1 (by module)] at e
      nlinarith
  have hwa := hW a ha
  rw [map_sub, map_neg, map_add] at hw2
  rw [map_sub] at hw1
  apply hwa
  linarith

end OMA.H250622672

open OMA.H250622672 OMA.S_arxiv_2506_22672 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2506_22672.main := by
  intro V _ _ F hQ hG
  intro a ha b hb hab hw
  by_contra hnot
  exact key F hQ hG ha hb hab hw hnot
