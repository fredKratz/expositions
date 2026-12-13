import Mathlib

/-!
# Weighted sum formula for multiple harmonic sums modulo primes

Source: https://arxiv.org/abs/1808.00844
Credit: @faddat

Section 3 of the paper (Hirose, Murahara, Saito) lists three conjectural weighted sum formulas
for finite multiple zeta values. With

  W_k(n_1, ..., n_d) = sum over k_1, ..., k_d >= 1 with k_1 + ... + k_d = k of
                       n_1^{k_1} ... n_d^{k_d} zeta_A(k_1, ..., k_d)

and W_k^star defined in the same way from zeta_A^star, they are:

* Conjecture 9. For k, r >= 1: W_k(1, 1, 2, 3, ..., r-1, r) = 0 and the same for W_k^star.
* Conjecture 10. For k >= 1 and r a positive odd integer:
  W_k(1, 1, 2, 3, ..., r-2, r-1, r, r) = 0 and the same for W_k^star.
* Conjecture 11. For k, r >= 1 and rational a, b:
  W_k(a, a+b, a+2b, ..., a+rb) = W_k(b, a+b, a+2b, ..., a+rb) and the same for W_k^star.

The statement below is the conjunction of the three (the paper remarks that Conjecture 9 is
the special case a = 0, b = 1 of Conjecture 11).

Definitions (Section 1 of the paper). For a prime p,
H_p(k_1, ..., k_d) = sum over 0 < n_1 < ... < n_d < p of n_1^{-k_1} ... n_d^{-k_d} in Z/pZ,
and H_p^star is the same sum over 0 < n_1 <= ... <= n_d < p. The finite multiple zeta value
zeta_A(k_1, ..., k_d) is the class of the family (H_p(k_1, ..., k_d))_p in the ring
A = (product over all primes p of Z/pZ) / (direct sum over all primes p of Z/pZ).
Two families define the same element of A iff they agree at all but finitely many primes,
so an identity in A between finite sums of such families is expressed as
`∃ P, ∀ p prime, P < p → ...` in Z/pZ. A rational number q is an element of A through its
reductions modulo the primes not dividing its denominator; `ratMod p q` is numerator times
inverse of denominator in Z/pZ, which is this reduction for all but finitely many p.

* `harm p ks` is H_p(ks) and `harmStar p ks` is H_p^star(ks); the indices n_i are elements
  of `Fin p` with positive value, and the chain condition is `StrictMono` resp. `Monotone`.
* `wsum p k w` and `wsumStar p k w` are the p-components of W_k(w) and W_k^star(w); the sum
  is over all `ks : Fin d → ℕ` with entries in [1, k] and total k.
* `seq9 r = (1, 1, 2, ..., r)` has r + 1 entries, `seq10 r = (1, 1, 2, ..., r, r)` has
  r + 2 entries (for r = 1 it is (1, 1, 1)), `seqA a b r = (a, a+b, ..., a+rb)` and
  `seqB a b r = (b, a+b, ..., a+rb)` have r + 1 entries.

Sanity check: all three statements were tested numerically (both versions) for r <= 4,
weights k <= 8, several rational pairs (a, b) and all primes 11 <= p <= 37, with no
exception, while nearby non-examples (e.g. the sequence of Conjecture 10 with r even, or
changing one weight) do not vanish.
-/

namespace OMA.S_arxiv_1808_00844

open Classical in
/-- The multiple harmonic sum H_p(k_1, ..., k_d) in Z/pZ. -/
noncomputable def harm (p : ℕ) {d : ℕ} (ks : Fin d → ℕ) : ZMod p :=
  ∑ n ∈ (Finset.univ : Finset (Fin d → Fin p)).filter
      (fun n : Fin d → Fin p => StrictMono n ∧ ∀ i, 0 < (n i).val),
    ∏ i, ((((n i).val : ℕ) : ZMod p)⁻¹) ^ ks i

open Classical in
/-- The multiple harmonic star sum H_p^star(k_1, ..., k_d) in Z/pZ. -/
noncomputable def harmStar (p : ℕ) {d : ℕ} (ks : Fin d → ℕ) : ZMod p :=
  ∑ n ∈ (Finset.univ : Finset (Fin d → Fin p)).filter
      (fun n : Fin d → Fin p => Monotone n ∧ ∀ i, 0 < (n i).val),
    ∏ i, ((((n i).val : ℕ) : ZMod p)⁻¹) ^ ks i

/-- Reduction of a rational number modulo p (meaningful when p does not divide the
denominator). -/
noncomputable def ratMod (p : ℕ) (q : ℚ) : ZMod p :=
  (q.num : ZMod p) * ((q.den : ZMod p))⁻¹

/-- The p-component of the weighted sum W_k(w_1, ..., w_d). -/
noncomputable def wsum (p k : ℕ) {d : ℕ} (w : Fin d → ℚ) : ZMod p :=
  ∑ ks ∈ (Fintype.piFinset (fun _ : Fin d => Finset.Icc 1 k)).filter
      (fun ks => ∑ i, ks i = k),
    (∏ i, ratMod p (w i) ^ ks i) * harm p ks

/-- The p-component of the weighted sum W_k^star(w_1, ..., w_d). -/
noncomputable def wsumStar (p k : ℕ) {d : ℕ} (w : Fin d → ℚ) : ZMod p :=
  ∑ ks ∈ (Fintype.piFinset (fun _ : Fin d => Finset.Icc 1 k)).filter
      (fun ks => ∑ i, ks i = k),
    (∏ i, ratMod p (w i) ^ ks i) * harmStar p ks

/-- The sequence (1, 1, 2, 3, ..., r). -/
def seq9 (r : ℕ) : Fin (r + 1) → ℚ :=
  fun i => if (i : ℕ) = 0 then 1 else ((i : ℕ) : ℚ)

/-- The sequence (1, 1, 2, 3, ..., r, r). -/
def seq10 (r : ℕ) : Fin (r + 2) → ℚ :=
  fun i => if (i : ℕ) = 0 then 1 else if (i : ℕ) = r + 1 then (r : ℚ) else ((i : ℕ) : ℚ)

/-- The sequence (a, a+b, a+2b, ..., a+rb). -/
def seqA (a b : ℚ) (r : ℕ) : Fin (r + 1) → ℚ :=
  fun i => a + ((i : ℕ) : ℚ) * b

/-- The sequence (b, a+b, a+2b, ..., a+rb). -/
def seqB (a b : ℚ) (r : ℕ) : Fin (r + 1) → ℚ :=
  fun i => if (i : ℕ) = 0 then b else a + ((i : ℕ) : ℚ) * b

/-- Conjectures 9, 10 and 11 of Hirose, Murahara and Saito on weighted sums of finite
multiple zeta(-star) values. -/
theorem main :
    ∀ (k r : ℕ) (hk : 1 ≤ k) (hr : 1 ≤ r),
   
    (∃ P : ℕ, ∀ p : ℕ, p.Prime → P < p →
        wsum p k (seq9 r) = 0 ∧ wsumStar p k (seq9 r) = 0) ∧
    (Odd r → ∃ P : ℕ, ∀ p : ℕ, p.Prime → P < p →
        wsum p k (seq10 r) = 0 ∧ wsumStar p k (seq10 r) = 0) ∧
    (∀ a b : ℚ, ∃ P : ℕ, ∀ p : ℕ, p.Prime → P < p →
        wsum p k (seqA a b r) = wsum p k (seqB a b r) ∧
        wsumStar p k (seqA a b r) = wsumStar p k (seqB a b r)) := by
  sorry

end OMA.S_arxiv_1808_00844
