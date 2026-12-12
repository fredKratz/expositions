import Mathlib

/-!
# Constructive Bounds for the Topological Expressivity of Neural Networks

Source: Kosio Beshkov, *Constructive Bounds for the Topological Expressivity of Neural Networks*,
https://arxiv.org/abs/2610.13931 (Section 2.4, Conjecture; also quoted in the abstract).

## The problem (as the source states it)

Let $d \ge 1$. A one-hidden-layer ReLU neural network of architecture $(d, m, k)$ computes a map
$\Phi : \mathbb{R}^d \to \mathbb{R}^k$ via
$$h_j(x) = \max\Bigl(0, \sum_{\ell=1}^d W^{(1)}_{j\ell} x_\ell + b^{(1)}_j\Bigr) \quad (1 \le j \le m),$$
$$p_i(x) = \max\Bigl(0, \sum_{j=1}^m W^{(2)}_{ij} h_j(x) + b^{(2)}_i\Bigr) \quad (1 \le i \le k).$$
(In Section 2 of the paper, both the hidden and output layers use ReLU activations, as in
Proposition 2.2 and the equations of the Conjecture in Section 2.4. Note that for any bounded-image
network, a linear output layer is recovered up to translation by adding a large positive bias before
the output ReLU.)

**Conjecture (Section 2.4).** Denote hidden neurons by $\{h_1(x), \dots, h_{d+1}(x)\}$ and output
neurons by $\{p_1(x), \dots, p_{d+1}(x)\}$. The following $(d, d+1, d+1)$ network provides a tight
upper bound on architectures expressing the sphere $S^d$ (abstract: "a space homeomorphic to the
sphere"):
$$h_i(x) = \max(0, x_i) \quad (1 \le i \le d), \qquad
  h_{d+1}(x) = \max\Bigl(0, 1 - \sum_{i=1}^d x_i\Bigr),$$
$$p_i(x) = \max\Bigl(0, h_i(x) + 2\Bigl(1 - \sum_{j=1}^{d+1} h_j(x)\Bigr)\Bigr)
  \quad (1 \le i \le d+1),$$
and no architecture of shape $(d, d, d+1)$ can express such a sphere.

## Formalization notes

* **Typo in the source formula for $h_{d+1}$.** The preprint prints $1 - \sum_{i=1}^{d+1} x_i$ in
  the formula for $h_{d+1}(x)$, although the input is $x = (x_1, \dots, x_d) \in \mathbb{R}^d$;
  the intended upper index is $d$, giving the standard $d$-simplex facet $1 - \sum_{i=1}^d x_i$.
* **Domain convention (Section 2).** The paper treats the image of $f : \mathbb{R}^d \to \mathbb{R}^{d+1}$
  and the image $f(X)$ of a compact contractible input set $X \subseteq \mathbb{R}^d$
  interchangeably, noting that the constructions have compact support so $f(\mathbb{R}^d) = f(X)$
  for a compact contractible $X$. Accordingly:
  - Part 1 asserts that the explicit $(d, d+1, d+1)$ network `conjecturedNet d` maps both
    $\mathbb{R}^d$ and some compact contractible subset $X \subseteq \mathbb{R}^d$ onto a space
    homeomorphic to the Euclidean $d$-sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1`.
  - Part 2 asserts that for every $(d, d, d+1)$ ReLU network `net` and every contractible subset
    $X \subseteq \mathbb{R}^d$ (which covers both $X = \mathbb{R}^d$ and every compact contractible
    $X \subseteq \mathbb{R}^d$), the image `net.eval '' X` is not homeomorphic to $S^d$.
* **Range of $d$.** Throughout the paper $d \ge 1$; for $d = 0$, $S^0$ is disconnected while
  $\mathbb{R}^0$ is a single point, so no continuous map from $\mathbb{R}^0$ can surject onto $S^0$.
-/

namespace OMA.S_arxiv_2610_13931

/-- A one-hidden-layer ReLU neural network of architecture `(d, m, k)`. -/
structure ReLUNet (d m k : ℕ) where
  W₁ : Matrix (Fin m) (Fin d) ℝ
  b₁ : Fin m → ℝ
  W₂ : Matrix (Fin k) (Fin m) ℝ
  b₂ : Fin k → ℝ

/-- Evaluation of the hidden layer of a one-hidden-layer ReLU network. -/
def ReLUNet.hidden {d m k : ℕ} (net : ReLUNet d m k) (x : Fin d → ℝ) : Fin m → ℝ :=
  fun j => max 0 ((∑ l : Fin d, net.W₁ j l * x l) + net.b₁ j)

/-- Evaluation of a one-hidden-layer ReLU network (with ReLU activation on the output layer). -/
def ReLUNet.eval {d m k : ℕ} (net : ReLUNet d m k) (x : Fin d → ℝ) : Fin k → ℝ :=
  fun i => max 0 ((∑ j : Fin m, net.W₂ i j * net.hidden x j) + net.b₂ i)

/-- The unit `d`-sphere in `ℝ^(d+1)` with its standard subspace topology. -/
abbrev Sphere (d : ℕ) : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1

/-- The explicit `(d, d+1, d+1)` ReLU network from Section 2.4 of arXiv:2610.13931:
`h_i(x) = max(0, x_i)` for `i < d`, `h_d(x) = max(0, 1 - ∑ l, x_l)`,
`p_i(x) = max(0, h_i(x) + 2 * (1 - ∑ j, h_j(x)))`. -/
def conjecturedNet (d : ℕ) : ReLUNet d (d + 1) (d + 1) where
  W₁ := fun j l => if (j : ℕ) = (l : ℕ) then 1 else if (j : ℕ) = d then -1 else 0
  b₁ := fun j => if (j : ℕ) = d then 1 else 0
  W₂ := fun i j => (if i = j then (1 : ℝ) else 0) - 2
  b₂ := fun _ => 2

/-- Conjecture of Beshkov (arXiv:2610.13931, Section 2.4): for every `d ≥ 1`,
(1) the explicit `(d, d+1, d+1)` ReLU network `conjecturedNet d` maps both `ℝ^d` and some compact
    contractible subset `X ⊆ ℝ^d` onto a subspace of `ℝ^(d+1)` homeomorphic to `S^d`, and
(2) no `(d, d, d+1)` ReLU network maps any contractible subset `X ⊆ ℝ^d` (in particular neither
    `ℝ^d` nor any compact contractible `X ⊆ ℝ^d`) onto a subspace homeomorphic to `S^d`. -/
theorem main :
    ∀ d : ℕ, 1 ≤ d →
      (Nonempty (Set.range (conjecturedNet d).eval ≃ₜ Sphere d) ∧
       ∃ X : Set (Fin d → ℝ), IsCompact X ∧ ContractibleSpace X ∧
         Nonempty (((conjecturedNet d).eval '' X) ≃ₜ Sphere d)) ∧
      (∀ (net : ReLUNet d d (d + 1)) (X : Set (Fin d → ℝ)),
        ContractibleSpace X →
        IsEmpty ((net.eval '' X) ≃ₜ Sphere d)) := by
  sorry

end OMA.S_arxiv_2610_13931
