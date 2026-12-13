import Mathlib

/-!
# Is x³ + a⁻¹Tr(a³x⁹) never CCZ-equivalent to a permutation in even dimension?

Source: E. Bellini, F. Göloğlu, J. Pavlů — question collected by Marcello Pichini's AI
Science Tracker; https://doi.org/10.21203/rs.3.rs-11410600/v1

Conjecture (Bellini, 2026): for every even n and every a ≠ 0 in 𝔽₂ⁿ, the APN function
F_a(x) = x³ + a⁻¹·Tr(a³·x⁹) (an APN family of Budaghyan, Carlet and Leander; Tr is the
absolute trace 𝔽₂ⁿ → 𝔽₂) is not CCZ-equivalent to any permutation of 𝔽₂ⁿ.

Known: true when 4 | n (Göloğlu and Pavlů, Cryptogr. Commun. 13 (2021) 377–391) and, by
computer, for every even n ≤ 24 (Bellini, arXiv:2611.10269; the case n = 18 needs a new
exact test), so the first open case is n = 26. This bears on the "big APN problem":
do APN permutations exist in an even dimension n ≥ 8?

Formalization notes.
* 𝔽₂ⁿ is Mathlib's `GaloisField 2 n` (the splitting field of X^(2^n) − X over ZMod 2).
* The absolute trace lands in 𝔽₂; it is embedded back into 𝔽₂ⁿ via
  `algebraMap (ZMod 2) (GaloisField 2 n)` (the canonical copy of 0 and 1) so that
  `a⁻¹ · Tr(a³ · x⁹)` multiplies inside the field.
* CCZ-equivalence of f and g: some affine bijection of the ZMod 2-module
  𝔽₂ⁿ × 𝔽₂ⁿ (viewed as 𝔽₂^(2n)) maps the graph of f onto the graph of g.
* "A permutation of 𝔽₂ⁿ" is a bijective map 𝔽₂ⁿ → 𝔽₂ⁿ (no computability requirement).
* "For every even n" is stated as `∀ n, 0 < n → Even n`; the smallest case is n = 2.
-/

namespace OMA.S_aist_apn_x3_trace_ccz_permutation

/-- The absolute trace 𝔽₂ⁿ → 𝔽₂, embedded into 𝔽₂ⁿ (as 0 or 1). -/
noncomputable def tr (n : ℕ) (x : GaloisField 2 n) : GaloisField 2 n :=
  algebraMap (ZMod 2) (GaloisField 2 n) (Algebra.trace (ZMod 2) (GaloisField 2 n) x)

/-- The Budaghyan–Carlet–Leander APN family `F_a(x) = x³ + a⁻¹·Tr(a³·x⁹)`. -/
noncomputable def F (n : ℕ) (a x : GaloisField 2 n) : GaloisField 2 n :=
  x ^ 3 + a⁻¹ * tr n (a ^ 3 * x ^ 9)

/-- The graph of a map `f : 𝔽₂ⁿ → 𝔽₂ⁿ`, a subset of `𝔽₂ⁿ × 𝔽₂ⁿ`. -/
def graph (n : ℕ) (f : GaloisField 2 n → GaloisField 2 n) :
    Set (GaloisField 2 n × GaloisField 2 n) :=
  {p | p.2 = f p.1}

/-- CCZ-equivalence: some affine bijection of `𝔽₂ⁿ × 𝔽₂ⁿ` (as an `𝔽₂`-vector space,
i.e. of `𝔽₂^(2n)`) maps the graph of `f` onto the graph of `g`. -/
def CCZEquiv (n : ℕ) (f g : GaloisField 2 n → GaloisField 2 n) : Prop :=
  ∃ A : AffineEquiv (ZMod 2) (GaloisField 2 n × GaloisField 2 n)
      (GaloisField 2 n × GaloisField 2 n),
    A '' graph n f = graph n g

/-- Bellini's conjecture: for every positive even n and every a ≠ 0 in 𝔽₂ⁿ, F_a is not
CCZ-equivalent to any permutation of 𝔽₂ⁿ. -/
theorem main :
    ∀ n : ℕ, 0 < n → Even n → ∀ a : GaloisField 2 n, a ≠ 0 →
      ¬ ∃ g : GaloisField 2 n → GaloisField 2 n,
        CCZEquiv n (F n a) g ∧ Function.Bijective g := by
  sorry

end OMA.S_aist_apn_x3_trace_ccz_permutation
