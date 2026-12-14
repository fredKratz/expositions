import Mathlib

/-!
# Connectivity of the quasiregular Mandelbrot sets

Source: Alastair N. Fletcher, *Equipotentials and folds for quasiregular
Mandelbrot sets*, Introduction and §2.2, https://arxiv.org/abs/2609.36377.
-/

namespace OMA.S_arxiv_2609_36377

open Filter

/-- Stretch by factor `K` in direction `exp (θ * I)`, fixing the
perpendicular direction. -/
noncomputable def stretch (K θ : ℝ) (z : ℂ) : ℂ :=
  (((K + 1) / 2 : ℝ) : ℂ) * z +
    Complex.exp (2 * (θ : ℂ) * Complex.I) * (((K - 1) / 2 : ℝ) : ℂ) * star z

noncomputable def iterateMap (K θ : ℝ) (c z : ℂ) : ℂ :=
  (stretch K θ z) ^ 2 + c

/-- The parameter set in equation (1.1), where the orbit of zero does
not escape to infinity. -/
def mandelbrot (K θ : ℝ) : Set ℂ :=
  {c | ¬ Tendsto (fun n : ℕ => ‖(iterateMap K θ c)^[n] 0‖) atTop atTop}

/-- Is the generalized Mandelbrot set connected for every stretch
and direction in the parameter range of the paper? -/
theorem main :
    ∀ (K θ : ℝ), 1 < K → θ ∈ Set.Ioc (-Real.pi / 2) (Real.pi / 2) →
      IsConnected (mandelbrot K θ) := by
  sorry

end OMA.S_arxiv_2609_36377
