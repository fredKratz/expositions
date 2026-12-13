import Mathlib

/-!
# Eventual linearity of projective dimension for invariant ideal chains

Source: https://arxiv.org/html/1809.06877
Credit: @romechenko

Conjecture 1.3 of Le, Nagel, Nguyen, and Römer. The finite increasing
column maps are the restrictions of the paper's `Inc^i` maps. We use
proper ideals, as in Proposition 4.3, so every quotient is nonzero.
A chain that reaches the unit ideal has zero quotients from then on.
-/

namespace OMA.S_arxiv_1809_06877

abbrev ChainRing (K : Type*) [Field K] (c n : ℕ) := MvPolynomial (Fin c × Fin n) K

/-- Invariance under increasing renamings that fix the first `i` columns. -/
def IsIncInvariant {K : Type*} [Field K] {c : ℕ} (i : ℕ)
    (I : ∀ n : ℕ, Ideal (ChainRing K c n)) : Prop :=
  ∀ (m n : ℕ), 0 < m → m ≤ n →
    ∀ (f : Fin m → Fin n), StrictMono f →
      (∀ j : Fin m, j.val < i → (f j).val = j.val) →
        Ideal.map
          (MvPolynomial.rename (fun j : Fin c × Fin m => (j.1, f j.2)) :
            ChainRing K c m →ₐ[K] ChainRing K c n).toRingHom (I m) ≤ I n

theorem main :
    ∀ (K : Type*) [Field K] (c i : ℕ), 0 < c →
      ∀ I : (n : ℕ) → Ideal (ChainRing K c n),
        IsIncInvariant i I → (∀ n : ℕ, 0 < n → I n ≠ ⊤) →
          ∃ (a b : ℤ) (N : ℕ), 0 < N ∧
            ∀ n : ℕ, N ≤ n → ∃ d : ℕ,
              CategoryTheory.projectiveDimension
                (ModuleCat.of (ChainRing K c n) (ChainRing K c n ⧸ I n)) =
                  ((d : ℕ∞) : WithBot ℕ∞) ∧
              (d : ℤ) = a * (n : ℤ) + b := by
  sorry

end OMA.S_arxiv_1809_06877
