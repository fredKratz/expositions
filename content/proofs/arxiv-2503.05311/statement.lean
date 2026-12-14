import Mathlib

/-!
# Mean-field approximation of the upper tail for strictly balanced graphs

Conjecture 1.10 of Anirban Basak and Shaibal Karmakar, *Upper tail bounds for
irregular graphs*. Section 1.2 defines strict balance and fractional
independence. Section 1.4 defines the variational problem in (1.5).

Source: https://arxiv.org/html/2503.05311v4
Credit: @leyanpan
-/

namespace OMA.S_arxiv_2503_05311

open Filter
open scoped Topology

/-- Strict edge-density inequality for each proper nonempty subgraph. -/
def StrictlyBalanced {v : ℕ} (H : SimpleGraph (Fin v)) : Prop :=
  ∀ J : H.Subgraph, J < ⊤ → J.verts.Nonempty →
    J.edgeSet.ncard * v < H.edgeSet.ncard * J.verts.ncard

noncomputable def fractionalIndependence {v : ℕ} (H : SimpleGraph (Fin v)) : ℝ :=
  sSup {a : ℝ | ∃ x : Fin v → ℝ, (∀ i, x i ∈ Set.Icc 0 1) ∧
    (∀ i j, H.Adj i j → x i + x j ≤ 1) ∧ a = ∑ i, x i}

/-- Expected labelled copy count under independent edge probabilities. Each
injection contributes the product of the probabilities of the required edges. -/
noncomputable def weightedCopies {v n : ℕ} (H : SimpleGraph (Fin v))
    (q : Sym2 (Fin n) → ℝ) : ℝ := by
  classical
  exact ∑ f : Fin v ↪ Fin n, ∏ e ∈ H.edgeFinset, q (Sym2.map f e)

noncomputable def entropyCost (p x : ℝ) : ℝ :=
  x * Real.log (x / p) + (1-x) * Real.log ((1-x) / (1-p))

/-- The constraint uses the exact homogeneous expectation from (1.5). Only
unordered pairs of distinct vertices contribute to the entropy. -/
noncomputable def variationalCost {v : ℕ} (H : SimpleGraph (Fin v))
    (n : ℕ) (p δ : ℝ) : ℝ := by
  classical
  exact sInf {r : ℝ | ∃ q : Sym2 (Fin n) → ℝ,
    (∀ e, q e ∈ Set.Icc 0 1) ∧
    (1+δ) * weightedCopies H (fun _ : Sym2 (Fin n) => p) ≤ weightedCopies H q ∧
    r = ∑ e ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset, entropyCost p (q e)}

/-- Exact G(n,p) probability of the upper-tail event. Its threshold uses
n^v, as in the conjecture, whereas the variational problem uses (1.5). -/
noncomputable def upperTail {v : ℕ} (H : SimpleGraph (Fin v))
    (n : ℕ) (p δ : ℝ) : ℝ := by
  classical
  exact ∑ G : SimpleGraph (Fin n),
    if (1+δ) * (n : ℝ)^v * p^H.edgeSet.ncard ≤ (G.labelledCopyCount H : ℝ)
    then p^G.edgeSet.ncard * (1-p)^(n.choose 2 - G.edgeSet.ncard) else 0

/-- Conjecture 1.10. The source's exponents require a positive maximum degree
and fractional independence number greater than one. -/
theorem main : ∀ (v : ℕ) (H : SimpleGraph (Fin v)) [DecidableRel H.Adj],
    StrictlyBalanced H → 0 < H.maxDegree → 1 < fractionalIndependence H →
    ∀ (ε δ : ℝ), ε ∈ Set.Ioo 0 1 → 0 < δ →
    ∀ p : ℕ → ℝ, (∀ n, p n ∈ Set.Ioo 0 1) →
      Tendsto (fun n : ℕ => p n / (n : ℝ)^(-(1 : ℝ) / H.maxDegree)) atTop (𝓝 0) →
      Tendsto (fun n : ℕ =>
        (Real.log n)^(fractionalIndependence H / (fractionalIndependence H-1)) /
          ((n : ℝ)^v * p n ^ H.edgeSet.ncard)) atTop (𝓝 0) →
      ∀ᶠ n in atTop,
        (1-ε) * variationalCost H n (p n) (δ*(1-ε)) ≤ -Real.log (upperTail H n (p n) δ) ∧
        -Real.log (upperTail H n (p n) δ) ≤ (1+ε) * variationalCost H n (p n) (δ*(1+ε)) := by
  sorry

end OMA.S_arxiv_2503_05311
