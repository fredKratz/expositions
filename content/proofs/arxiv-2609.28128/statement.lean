import Mathlib

/-!
# Inverse knapsack hull pairs

Source: https://arxiv.org/abs/2609.28128
Authors: Prashant Chaudhary, Kapil Khandelwal
Credit: @marcusbuffett

Question 7.2 asks whether EC equals FWC for arbitrary terminal counts in the
uncapped model. The exchange conditions below are those of Definition 3.2.
For full witnesses we use the rational common sizes and capacities in
Definition 3.9 and express the two feasible families by their threshold tests.
-/

open scoped BigOperators

namespace OMA.S_arxiv_2609_28128

structure Hull where
  terminal : ℕ
  height : ℕ → ℚ

def Hull.bound (H : Hull) (k : ℕ) : ℚ := H.height (min k H.terminal)

def Hull.slope (H : Hull) (k : ℕ) : ℚ := H.height k - H.height (k - 1)

def Hull.Valid (H : Hull) : Prop :=
  H.height 0 = 0 ∧
  (∀ k < H.terminal, H.height k < H.height (k + 1)) ∧
  (∀ k, 0 < k → k < H.terminal → H.slope (k + 1) ≤ H.slope k)

abbrev Hull.Vertex (H : Hull) (k : ℕ) : Prop :=
  0 < k ∧ k ≤ H.terminal ∧ (k = H.terminal ∨ H.slope k ≠ H.slope (k + 1))

noncomputable def Hull.vertices (H : Hull) : Finset ℕ := by
  classical
  exact (Finset.range (H.terminal + 1)).filter H.Vertex

structure ExchangeWitness where
  largeValue : (n : ℕ) → Fin n → ℚ
  smallValue : (m : ℕ) → Fin m → ℚ
  short : (n : ℕ) → Fin n → Bool
  declaredFit : (n : ℕ) → Finset (Fin n) → Prop
  overlap : (n m : ℕ) → Finset (Fin n)
  identify : (n m : ℕ) → {i // i ∈ overlap n m} → Fin m

def ExchangeWitness.admissible (T : ExchangeWitness) (W R : Hull) : Prop :=
  (∀ n, W.Vertex n →
    (∀ i, 0 ≤ T.largeValue n i ∧ T.largeValue n i ≤ W.bound 1 ∧
      (T.short n i = true → T.largeValue n i ≤ R.bound 1)) ∧
    (∑ i, T.largeValue n i) = W.height n ∧
    (∀ A : Finset (Fin n), (∑ i ∈ A, T.largeValue n i) ≤ W.bound A.card) ∧
    T.declaredFit n ∅ ∧
    (∀ A B : Finset (Fin n), A ⊆ B → T.declaredFit n B → T.declaredFit n A) ∧
    (∀ i, T.declaredFit n {i} ↔ T.short n i = true) ∧
    (∀ A : Finset (Fin n), T.declaredFit n A →
      (∑ i ∈ A, T.largeValue n i) ≤ R.bound A.card)) ∧
  (∀ m, R.Vertex m →
    (∀ i, 0 ≤ T.smallValue m i ∧ T.smallValue m i ≤ R.bound 1) ∧
    (∑ i, T.smallValue m i) = R.height m ∧
    ∀ A : Finset (Fin m), (∑ i ∈ A, T.smallValue m i) ≤ R.bound A.card) ∧
  (∀ n m, W.Vertex n → R.Vertex m →
    T.declaredFit n (T.overlap n m) ∧ Function.Injective (T.identify n m) ∧
    (∀ i, T.short n i.val = true ∧
      T.largeValue n i.val = T.smallValue m (T.identify n m i)) ∧
    (∀ i, T.short n i = false →
      W.height n - T.largeValue n i + R.height m -
        (∑ j ∈ (T.overlap n m).attach, T.smallValue m (T.identify n m j)) ≤
      W.bound (n - 1 + m - (T.overlap n m).card)) ∧
    (∀ A : Finset (Fin n), A.card = 2 → ¬ T.declaredFit n A →
      ∀ y, y ∉ A → y ∉ T.overlap n m →
        T.largeValue n y + R.height m ≤ W.bound (m + 1)))

def EC (W R : Hull) : Prop :=
  (∀ k ≤ R.terminal, R.height k ≤ W.bound k) ∧
  ∃ T : ExchangeWitness, T.admissible W R

def FitsHull {N : ℕ} (H : Hull) (d : ℚ) (size value : Fin N → ℚ) : Prop :=
  (∀ A : Finset (Fin N), (∑ i ∈ A, size i) ≤ d →
    (∑ i ∈ A, value i) ≤ H.bound A.card) ∧
  (∀ k, H.Vertex k → ∃ A : Finset (Fin N),
    A.card = k ∧ (∑ i ∈ A, size i) ≤ d ∧ (∑ i ∈ A, value i) = H.height k)

def FWC (W R : Hull) : Prop :=
  ∃ (N : ℕ) (d r : ℚ) (size value : Fin N → ℚ),
    N ≤ (∑ n ∈ W.vertices, n) + (∑ m ∈ R.vertices, m) ∧
    0 ≤ r ∧ r < d ∧ (∀ i, 0 < size i ∧ 0 ≤ value i) ∧
    FitsHull W d size value ∧ FitsHull R r size value

theorem main : ∀ W R : Hull, W.Valid → R.Valid → (EC W R ↔ FWC W R) := by
  sorry

end OMA.S_arxiv_2609_28128
