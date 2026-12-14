import Mathlib

/-!
# Uniqueness for the fully coupled regularized ADSC discretization

Source: https://arxiv.org/abs/2605.29186, the fixed-mesh uniqueness question
following Proposition 5.7, for equations (2.1), (5.2)–(5.4), and (5.7)–(5.9).
Credit: @marcusbuffett
-/

noncomputable section

namespace OMA.S_arxiv_2605_29186

/-- Interior values on the unit square with mesh width `1 / m`. -/
abbrev Grid (m : ℕ) := Fin (m - 1) → Fin (m - 1) → ℝ

/-- Interior indices are zero-based. The exterior and boundary values are zero. -/
def value {m : ℕ} (u : Grid m) (i j : ℤ) : ℝ :=
  if hi : 0 ≤ i ∧ i < (m - 1 : ℕ) then
    if hj : 0 ≤ j ∧ j < (m - 1 : ℕ) then
      u ⟨i.toNat, by omega⟩ ⟨j.toNat, by omega⟩
    else 0
  else 0

structure Parameters where
  diffusion : ℝ
  betaX : ℝ
  betaY : ℝ
  delta : ℝ
  gammaMin : ℝ
  gammaMax : ℝ
  kappa : ℝ

def peclet (p : Parameters) (h : ℝ) : ℝ :=
  Real.sqrt (p.betaX ^ 2 + p.betaY ^ 2) * h / (2 * p.diffusion)

def baseline (p : Parameters) (pe : ℝ) : ℝ :=
  if pe ≤ 1 then 0 else
    p.gammaMin + (p.gammaMax - p.gammaMin) * ((pe - 1) / (pe + 1))

/-- Directional increments in (5.2), using zero Dirichlet values. -/
def score {m : ℕ} (p : Parameters) (u : Grid m) (i j : ℤ) : ℝ :=
  let h : ℝ := 1 / m
  let center := value u i j
  let dxMinus := (center - value u (i - 1) j) / h
  let dxPlus := (value u (i + 1) j - center) / h
  let dyMinus := (center - value u i (j - 1)) / h
  let dyPlus := (value u i (j + 1) - center) / h
  let backward := max p.betaX 0 * dxMinus + min p.betaX 0 * dxPlus
                 + max p.betaY 0 * dyMinus + min p.betaY 0 * dyPlus
  let forward := max p.betaX 0 * dxPlus + min p.betaX 0 * dxMinus
                + max p.betaY 0 * dyPlus + min p.betaY 0 * dyMinus
  2 * max 0 (-(backward * forward)) / (backward ^ 2 + forward ^ 2 + p.delta)

def activation {m : ℕ} (p : Parameters) (s : ℝ → ℝ) (u : Grid m) (i j : ℤ) : ℝ :=
  if 0 ≤ i ∧ i < (m - 1 : ℕ) ∧ 0 ≤ j ∧ j < (m - 1 : ℕ)
  then s (score p u i j) else 0

/-- The centered stencil plus averaged directional edge diffusion, with activation from `u`. -/
def applied {m : ℕ} (p : Parameters) (s : ℝ → ℝ) (u : Grid m) : Grid m := fun a b =>
  let i : ℤ := a.val
  let j : ℤ := b.val
  let h : ℝ := 1 / m
  let center := value u i j
  let left := value u (i - 1) j
  let right := value u (i + 1) j
  let below := value u i (j - 1)
  let above := value u i (j + 1)
  let pe := peclet p h
  let base := baseline p pe
  let reinforcement := p.kappa * base * max 0 (1 - 1 / pe)
  let chi := activation p s u
  let weight := fun (beta neighbor : ℝ) =>
    |beta| * h * (base + reinforcement * ((chi i j + neighbor) / 2))
  p.diffusion / h ^ 2 * (4 * center - left - right - below - above) +
    p.betaX / (2 * h) * (right - left) + p.betaY / (2 * h) * (above - below) +
    (weight p.betaX (chi (i - 1) j) * (center - left) +
     weight p.betaX (chi (i + 1) j) * (center - right) +
     weight p.betaY (chi i (j - 1)) * (center - below) +
     weight p.betaY (chi i (j + 1)) * (center - above)) / h ^ 2

/-- The open uniqueness question for the regularized problem at a fixed mesh. -/
theorem main : ∀ (m : ℕ), 2 ≤ m → ∀ (p : Parameters),
    0 < p.diffusion → 0 < p.delta → 0 ≤ p.gammaMin →
    p.gammaMin ≤ p.gammaMax → 1 ≤ p.kappa →
    ∀ (s : ℝ → ℝ), MonotoneOn s (Set.Ici 0) → (∃ L, LipschitzOnWith L s (Set.Ici 0)) → s 0 = 0 →
    (∀ t ≥ 0, s t ∈ Set.Icc 0 1) →
    ∀ (f u v : Grid m), applied p s u = f → applied p s v = f → u = v := by sorry

end OMA.S_arxiv_2605_29186
