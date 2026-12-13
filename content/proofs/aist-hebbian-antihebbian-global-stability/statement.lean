import Mathlib

/-!
# Global stability of the Hebbian/anti-Hebbian subspace network for every τ ≤ 1/2

Source: https://doi.org/10.1162/neco.a.1524 (Lipshutz and Lipshutz, Neural Computation 2026;
arXiv:2601.13170); question collected by Marcello Pichini's AI Science Tracker.

The problem, as stated in the catalogue: let `A` be a real symmetric positive definite `n×n`
matrix with eigenvalues `λ₁ ≥ … ≥ λₙ > 0` and `λ_k > λ_{k+1}` for some `1 ≤ k < n`. For
`W(t) ∈ ℝ^{k×n}` and symmetric positive definite `M(t) ∈ ℝ^{k×k}` consider
`(1/2)·dW/dt = M⁻¹WA − W` and `τ·dM/dt = M⁻¹WAWᵀM⁻¹ − M`, with `τ > 0` (the continuum limit of
the Hebbian/anti-Hebbian network of Pehlevan et al. for principal subspace learning; the rows
of `F = M⁻¹W` are the neural filters). Solutions exist for all `t ≥ 0`. Lipshutz and Lipshutz
proved that for `τ = 1/2` there is a Lebesgue-null set `Z` of initial conditions such that
every solution starting outside `Z` converges to an equilibrium `(W*, M*)` at which the rows of
`F* = M*⁻¹W*` are orthonormal and span the subspace spanned by the top `k` eigenvectors of `A`;
for `0 < τ ≤ 1/2` these equilibria are known to be linearly stable. Conjecture (Lipshutz and
Lipshutz): the same global convergence holds for every `0 < τ ≤ 1/2`.

Modelling choices:
* `main` states the conjecture for every `0 < τ ≤ 1/2` (the case `τ = 1/2` is the proved one;
  the conjecture is the claim for the whole range). The null set `Z` may depend on `n`, `k`,
  `A` and `τ`, as in the catalogue.
* The eigengap. Rather than indexing sorted eigenvalues, the hypothesis is a threshold `c`
  such that the eigenvectors of `A` with eigenvalue above `c` span a subspace of dimension
  exactly `k`: `topSpace A c` is the sum of the eigenspaces of `A` for eigenvalues `μ > c`.
  Such a `c` exists exactly when `λ_k > λ_{k+1}` (take `λ_{k+1} ≤ c < λ_k`), and then
  `topSpace A c` is the subspace spanned by the top `k` eigenvectors, the same for every such
  `c`.
* Initial conditions. `M` is symmetric, so the space of initial conditions `(W(0), M(0))` is
  `ℝ^{k×n} × Sym_k`. `Sym_k` is identified with `ℝ^{k(k+1)/2}` through the upper-triangular
  entries (`symOf`), and "Lebesgue-null" is volume zero in `(Fin k → Fin n → ℝ) × (UT k → ℝ)`.
  Any linear identification of `Sym_k` with `ℝ^{k(k+1)/2}` has the same null sets. The
  statement concerns starting points with `M(0)` positive definite (the others are not in the
  model).
* Solutions. `W` and `M` are functions of time with values in `Fin k → Fin n → ℝ` and
  `Fin k → Fin k → ℝ` (so that derivatives are taken in a normed space), converted to matrices
  with `Matrix.of`. `IsSolution τ A W M` says that for every `t ≥ 0`, `M(t)` is symmetric
  positive definite and `W`, `M` have the derivatives given by the two equations (one-sided
  at `t = 0`); the equations are solved for the derivatives:
  `dW/dt = 2(M⁻¹WA − W)` and `dM/dt = τ⁻¹(M⁻¹WAWᵀM⁻¹ − M)`. `main` quantifies over all such
  solutions with the given initial condition (the catalogue's solutions exist for all
  `t ≥ 0`).
* The limit. Every solution starting outside `Z` converges, as `t → ∞`, to a pair `(W*, M*)`
  that is an equilibrium of both equations with `M*` positive definite, at which the rows of
  `F* = M*⁻¹W*` are orthonormal (`F* F*ᵀ = 1`) and span `topSpace A c`.
-/

namespace OMA.S_aist_hebbian_antihebbian_global_stability

open Matrix Filter Topology MeasureTheory

/-- Upper-triangular positions `(i, j)` with `i ≤ j`, which parametrize symmetric `k×k`
matrices. -/
abbrev UT (k : ℕ) : Type := {p : Fin k × Fin k // p.1 ≤ p.2}

/-- The symmetric matrix whose upper-triangular entries are `u`. -/
def symOf {k : ℕ} (u : UT k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j =>
    if h : i ≤ j then u ⟨(i, j), h⟩ else u ⟨(j, i), (le_total i j).resolve_left h⟩

/-- The sum of the eigenspaces of `A` for eigenvalues above `c`; when it has dimension `k`, it
is the subspace spanned by the top `k` eigenvectors of `A`. -/
noncomputable def topSpace {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    Submodule ℝ (Fin n → ℝ) :=
  ⨆ (μ : ℝ) (_ : c < μ), Module.End.eigenspace (Matrix.toLin' A) μ

/-- `dW/dt`, from `(1/2)·dW/dt = M⁻¹WA − W`. -/
noncomputable def rhsW {k n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (W : Matrix (Fin k) (Fin n) ℝ) (M : Matrix (Fin k) (Fin k) ℝ) : Matrix (Fin k) (Fin n) ℝ :=
  (2 : ℝ) • (M⁻¹ * W * A - W)

/-- `dM/dt`, from `τ·dM/dt = M⁻¹WAWᵀM⁻¹ − M`. -/
noncomputable def rhsM {k n : ℕ} (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (W : Matrix (Fin k) (Fin n) ℝ) (M : Matrix (Fin k) (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  τ⁻¹ • (M⁻¹ * W * A * Wᵀ * M⁻¹ - M)

/-- `(W, M)` solves the network dynamics on `[0, ∞)` with time constant `τ`: `M(t)` is symmetric
positive definite for `t ≥ 0`, and `W`, `M` have the derivatives the two equations prescribe
(within `[0, ∞)`, so one-sided at `t = 0`). -/
def IsSolution {k n : ℕ} (τ : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (W : ℝ → Fin k → Fin n → ℝ) (M : ℝ → Fin k → Fin k → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    (Matrix.of (M t)).PosDef ∧
    HasDerivWithinAt W (Matrix.of.symm (rhsW A (Matrix.of (W t)) (Matrix.of (M t))))
      (Set.Ici 0) t ∧
    HasDerivWithinAt M (Matrix.of.symm (rhsM τ A (Matrix.of (W t)) (Matrix.of (M t))))
      (Set.Ici 0) t

/-- The conjecture of Lipshutz and Lipshutz: for every `0 < τ ≤ 1/2`, outside a Lebesgue-null set
of initial conditions, every solution converges to an equilibrium `(W*, M*)` at which the rows
of `F* = M*⁻¹W*` are orthonormal and span the top-`k` eigenspace of `A`. -/
theorem main :
    ∀ n k : ℕ, 1 ≤ k → k < n →
    ∀ A : Matrix (Fin n) (Fin n) ℝ, A.PosDef →
    ∀ c : ℝ, Module.finrank ℝ (topSpace A c) = k →
    ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 →
    ∃ Z : Set ((Fin k → Fin n → ℝ) × (UT k → ℝ)), volume Z = 0 ∧
      ∀ W₀ : Fin k → Fin n → ℝ, ∀ u : UT k → ℝ, (W₀, u) ∉ Z → (symOf u).PosDef →
      ∀ W : ℝ → Fin k → Fin n → ℝ, ∀ M : ℝ → Fin k → Fin k → ℝ,
        IsSolution τ A W M → W 0 = W₀ → Matrix.of (M 0) = symOf u →
        ∃ Wst : Fin k → Fin n → ℝ, ∃ Mst : Fin k → Fin k → ℝ,
          Tendsto (fun t => (W t, M t)) atTop (𝓝 (Wst, Mst)) ∧
          (Matrix.of Mst).PosDef ∧
          rhsW A (Matrix.of Wst) (Matrix.of Mst) = 0 ∧
          rhsM τ A (Matrix.of Wst) (Matrix.of Mst) = 0 ∧
          ((Matrix.of Mst)⁻¹ * Matrix.of Wst) * ((Matrix.of Mst)⁻¹ * Matrix.of Wst)ᵀ = 1 ∧
          Submodule.span ℝ (Set.range fun i => ((Matrix.of Mst)⁻¹ * Matrix.of Wst) i) =
            topSpace A c := by
  sorry

end OMA.S_aist_hebbian_antihebbian_global_stability
