import OMAStatements.S_oeis_a072849

/-!
# Counterexample to Song’s 2022 disjointness conjecture

The four consecutive primes beginning at Song.p have offsets 0, 18, 228 and 338.
The two-prime and four-prime partial sums are both squares. The endpoint
certificates use elliptic groups over residue fields and an elementary bound
of twice the field size plus one. Batch inversion supplies the replay hints.
Every modular division is checked inside the Lean kernel.

Adapted portions of the curve addition and replay proofs are from
leanprover/hex-ecpp (c3127662195cab3c24c729c4bd5f0e8324835c79) and
leanprover/hex-ecpp-theory (2911ff9bb39ce993181c03d4c035279744d700bf).
The license for that work is reproduced at the end.
-/

/-!
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Authors of Hex ECPP computational replay and its soundness theorem: Kim Morrison.
Adapted from the Apache-2.0 licensed leanprover/hex-ecpp and leanprover/hex-ecpp-theory.
This adaptation computes missing inverse witnesses and uses the elementary point count.
-/

namespace Hex.ECPP

def bitLength (n : ℕ) := n.log2 + 1
theorem lt_two_pow_bitLength (n : ℕ) : n < 2 ^ bitLength n := by
  simpa [bitLength, Nat.log2_eq_log_two] using (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n)


/-- Coordinates used when checking a primality certificate's scalar
multiplication: either the point at infinity or a finite pair of natural
numbers. Curve membership and reduced coordinates are checked separately. -/
inductive Point where
  | infinity
  | affine (x y : Nat)
deriving Repr, BEq, DecidableEq

/-- Natural subtraction interpreted modulo `n`, for canonical operands. -/
def modSub (n a b : Nat) : Nat := (a % n + n - b % n) % n

/-- The equation of the short Weierstrass curve. -/
def onCurve (n a b x y : Nat) : Bool :=
  (y * y) % n == (x * x * x + a * x + b) % n

/-- A canonical point has both coordinates below the modulus. -/
def Point.canonical (n : Nat) : Point → Bool
  | .infinity => true
  | .affine x y => x < n && y < n

/-- Infinity belongs to every short curve; finite points satisfy its equation. -/
def Point.onCurve (n a b : Nat) : Point → Bool
  | .infinity => true
  | .affine x y => Hex.ECPP.onCurve n a b x y

/-- Complete one division branch, consuming exactly one inverse witness. -/
def addWithInverse (n x₁ y₁ x₂ d v : Nat)
    (inverses : List Nat) : Option (Point × List Nat) := do
  let u := (inverses.head?).getD ((Nat.gcdA d n % (n : ℤ)).toNat)
  let rest := inverses.tail
  if !(u < n && d * u % n == 1) then none
  else
    let slope := v * u % n
    let x₃ := modSub n (modSub n (slope * slope % n) x₁) x₂
    let y₃ := modSub n (slope * (modSub n x₁ x₃) % n) y₁
    some (.affine x₃ y₃, rest)

/-- Partial affine addition with explicit inverse witnesses. -/
def add? (n a : Nat) (P Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) :=
  match P, Q with
  | .infinity, Q => some (Q, inverses)
  | P, .infinity => some (P, inverses)
  | .affine x₁ y₁, .affine x₂ y₂ =>
    if x₁ == x₂ then
      if (y₁ + y₂) % n == 0 then some (.infinity, inverses)
      else if y₁ == y₂ then
        addWithInverse n x₁ y₁ x₂ (2 * y₁ % n)
          ((3 * x₁ * x₁ + a) % n) inverses
      else none
    else
      addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
        (modSub n y₂ y₁) inverses

/-- Replay accepts only canonical points on the supplied curve after each
addition. This makes both arithmetic invariants local, executable checks. -/
def checkedAdd? (n a b : Nat) (P Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) := do
  let (R, rest) ← add? n a P Q inverses
  if R.canonical n && R.onCurve n a b then some (R, rest) else none

/-- Accepted checked additions satisfy the raw branch and both local arithmetic invariants. -/
theorem checkedAdd_facts {n a b : Nat} {P Q R : Point}
    {ws rest : List Nat}
    (h : checkedAdd? n a b P Q ws = some (R, rest)) :
    add? n a P Q ws = some (R, rest) ∧
      R.canonical n = true ∧ R.onCurve n a b = true := by
  unfold checkedAdd? at h
  cases hadd : add? n a P Q ws with
  | none => simp [hadd] at h
  | some pair =>
      rcases pair with ⟨S, tail⟩
      simp [hadd] at h
      rcases h with ⟨⟨hcan, hcurve⟩, rfl, rfl⟩
      exact ⟨rfl, hcan, hcurve⟩

/-- Modular subtraction returns a canonical residue for a positive modulus. -/
theorem modSub_lt {n a b : Nat} (hn : 0 < n) : modSub n a b < n := by
  exact Nat.mod_lt _ hn

theorem addWithInverse_spec {n x₁ y₁ x₂ d v : Nat}
    {ws rest : List Nat} {R : Point}
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    ∃ u, True ∧ u < n ∧ d * u % n = 1 ∧
      R = .affine
        (modSub n (modSub n ((v * u % n) * (v * u % n) % n) x₁) x₂)
        (modSub n ((v * u % n) *
          (modSub n x₁ (modSub n (modSub n ((v * u % n) * (v * u % n) % n) x₁) x₂)) % n) y₁) := by
  unfold addWithInverse at h
  dsimp only at h
  generalize _val : ws.head?.getD ((Nat.gcdA d n % (n : ℤ)).toNat) = u at h
  split at h
  · contradiction
  · rename_i hguard
    simp only [Bool.not_eq_true'] at hguard
    have hvalid : (u < n && d * u % n == 1) = true := by
      cases hb : (u < n && d * u % n == 1) <;> simp_all
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hvalid
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨u, trivial, hvalid.1, hvalid.2, h.1.symm⟩

/-- Replay the remaining `bits` of `q`, from high index to low index. -/
def replayBits (n a b q : Nat) (Q : Point) :
    (bits : Nat) → Point → List Nat → Option (Point × List Nat)
  | 0, R, inverses => some (R, inverses)
  | bits + 1, R, inverses => do
      let (D, inverses) ← checkedAdd? n a b R R inverses
      let (S, inverses) ←
        if q.testBit bits then checkedAdd? n a b D Q inverses
        else some (D, inverses)
      replayBits n a b q Q bits S inverses

/-- Calculate `q • Q` by binary doubling and addition modulo `n`, verifying
the supplied inverse for every division. Return the resulting point and any
unused inverses, or `none` if a required arithmetic check fails. -/
def replay (n a b q : Nat) (Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) :=
  replayBits n a b q Q (bitLength q) .infinity inverses

/-- Verify `q • Q = O` modulo `n`, with every supplied inverse used exactly
once. The certificate for `q` and the curve's nonsingularity are checked
separately by `check`. -/
def replayDone (n a b q : Nat) (Q : Point) (inverses : List Nat) : Bool :=
  match replay n a b q Q inverses with
  | some (.infinity, []) => true
  | _ => false

/-- Every point returned by an accepted replay prefix is a canonical point
on the supplied curve. The induction follows the actual bit schedule. -/
theorem replayBits_facts {n a b q : Nat} (Q : Point) :
    ∀ bits R S ws rest,
      R.canonical n = true → R.onCurve n a b = true →
      replayBits n a b q Q bits R ws = some (S, rest) →
      S.canonical n = true ∧ S.onCurve n a b = true
  | 0, R, S, ws, rest, hcan, hcurve, h => by
      simp only [replayBits, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨hcan, hcurve⟩
  | bits + 1, R, S, ws, rest, _, _, h => by
      cases hD : checkedAdd? n a b R R ws with
      | none => simp [replayBits, hD] at h
      | some pair =>
          rcases pair with ⟨D, ws₁⟩
          have hDf := checkedAdd_facts hD
          cases hbit : q.testBit bits with
          | false =>
              have hrec : replayBits n a b q Q bits D ws₁ =
                  some (S, rest) := by
                simpa [replayBits, hD, hbit] using h
              exact replayBits_facts Q bits D S ws₁ rest hDf.2.1 hDf.2.2 hrec
          | true =>
              cases hT : checkedAdd? n a b D Q ws₁ with
              | none => simp [replayBits, hD, hbit, hT] at h
              | some pair =>
                  rcases pair with ⟨T, ws₂⟩
                  have hTf := checkedAdd_facts hT
                  have hrec : replayBits n a b q Q bits T ws₂ =
                      some (S, rest) := by
                    simpa [replayBits, hD, hbit, hT] using h
                  exact replayBits_facts Q bits T S ws₂ rest
                    hTf.2.1 hTf.2.2 hrec

/-- A successful scalar replay returns canonical coordinates satisfying the curve equation. -/
theorem replay_facts {n a b q : Nat} {Q S : Point} {ws rest : List Nat}
    (h : replay n a b q Q ws = some (S, rest)) :
    S.canonical n = true ∧ S.onCurve n a b = true := by
  exact replayBits_facts Q (bitLength q) .infinity S ws rest
    (by rfl) (by rfl) h

/-- Scalar acceptance means infinity with no unused inverse witnesses. -/
theorem replayDone_eq_true_iff {n a b q : Nat} {Q : Point}
    {inverses : List Nat} :
    replayDone n a b q Q inverses = true ↔
      replay n a b q Q inverses = some (.infinity, []) := by
  unfold replayDone
  cases h : replay n a b q Q inverses with
  | none => simp
  | some pair =>
    rcases pair with ⟨P, ws⟩
    cases P <;> cases ws <;> simp

/-- The next binary digit extends the truncated scalar by its positional value. -/
theorem bit_mod_succ (q k : Nat) :
    q % 2 ^ (k + 1) =
      q % 2 ^ k + (q.testBit k).toNat * 2 ^ k := by
  rw [Nat.mod_pow_succ, Nat.toNat_testBit, Nat.mul_comm]


open WeierstrassCurve

/-- The short Weierstrass curve supplied by an ECPP step, reduced modulo `p`. -/
def shortCurve (p a b : ℕ) : WeierstrassCurve (ZMod p) :=
  ⟨0, 0, 0, a, b⟩

/-- The checker's short curve has zero coefficients `a₁`, `a₂` and `a₃`. -/
instance shortCurveIsShortNF (p a b : ℕ) : (shortCurve p a b).IsShortNF :=
  ⟨rfl, rfl, rfl⟩

/-- The checker coprimality guard excludes characteristics two and three. -/
theorem prime_divisor_gt_three {p n : ℕ} (prime : p.Prime) (hp : p ∣ n)
    (hmod : n % 6 = 1 ∨ n % 6 = 5) : 3 < p := by
  have hp2 := prime.two_le
  by_contra h
  have hsmall : p = 2 ∨ p = 3 := by omega
  rcases hsmall with rfl | rfl
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega

/-- Reduction modulo a multiple of `p` preserves the residue in `ZMod p`. -/
theorem cast_mod {p n : ℕ} (hp : p ∣ n) (t : ℕ) :
    ((t % n : ℕ) : ZMod p) = t := by
  exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr
    ((Nat.mod_modEq t n).of_dvd hp)

/-- The checker's natural modular subtraction is field subtraction after
reduction at any prime divisor. -/
theorem cast_modSub {p n : ℕ} (hp : p ∣ n) (hn : 0 < n) (a b : ℕ) :
    ((modSub n a b : ℕ) : ZMod p) = (a : ZMod p) - b := by
  have hle : b % n ≤ a % n + n := by
    have hb := Nat.mod_lt b hn
    omega
  simp only [modSub, cast_mod hp, Nat.cast_sub hle, Nat.cast_add]
  rw [(ZMod.natCast_eq_zero_iff n p).mpr hp]
  ring

/-- A consumed inverse witness is an actual inverse in every prime residue field. -/
theorem inverse_witness {p n d u : ℕ} [Fact p.Prime] (hp : p ∣ n)
    (h : d * u % n = 1) : (u : ZMod p) = (d : ZMod p)⁻¹ := by
  have hdu := congrArg (fun t : ℕ => (t : ZMod p)) h
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hdu
  exact eq_inv_of_mul_eq_one_left (by simpa only [mul_comm] using hdu)

/-- The coordinates produced by a checked division branch are the field
secant or tangent formulas over every prime divisor. -/
theorem addWithInverse_reduced {p n x₁ y₁ x₂ d v : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    ∃ X Y : ℕ, R = .affine X Y ∧
      (X : ZMod p) = ((v : ZMod p) / d) ^ 2 - x₁ - x₂ ∧
      (Y : ZMod p) = ((v : ZMod p) / d) * ((x₁ : ZMod p) - X) - y₁ := by
  obtain ⟨u, _, _, hdu, rfl⟩ := addWithInverse_spec h
  let s := v * u % n
  let X := modSub n (modSub n (s * s % n) x₁) x₂
  let Y := modSub n (s * (modSub n x₁ X) % n) y₁
  have hs : (s : ZMod p) = (v : ZMod p) / d := by
    dsimp [s]
    rw [cast_mod hp, Nat.cast_mul, inverse_witness hp hdu, div_eq_mul_inv]
  refine ⟨X, Y, rfl, ?_, ?_⟩
  · dsimp [X]
    rw [cast_modSub hp hn, cast_modSub hp hn, cast_mod hp, Nat.cast_mul, hs]
    ring
  · dsimp [Y]
    rw [cast_modSub hp hn, cast_mod hp, Nat.cast_mul, cast_modSub hp hn, hs]

/-- A checked raw point lies on the reduced short curve. -/
theorem onCurve_reduced {p n a b x y : ℕ} (hp : p ∣ n)
    (h : onCurve n a b x y = true) :
    (shortCurve p a b).toAffine.Equation (x : ZMod p) (y : ZMod p) := by
  have heq : (y * y) % n = (x * x * x + a * x + b) % n := by
    simpa only [onCurve, beq_iff_eq] using h
  have heq' := congrArg (fun t : ℕ => (t : ZMod p)) heq
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_add] at heq'
  rw [WeierstrassCurve.Affine.equation_iff]
  dsimp [shortCurve]
  simp only [zero_mul, add_zero]
  calc
    (y : ZMod p) ^ 2 = y * y := by ring
    _ = x * x * x + (a : ZMod p) * x + b := heq'
    _ = x ^ 3 + (a : ZMod p) * x + b := by ring

/-- The checked discriminant inverse makes the reduced short curve nonsingular. -/
theorem shortCurve_elliptic {p n a b inv : ℕ} (prime : p.Prime)
    (hp3 : 3 < p) (hp : p ∣ n)
    (h : ((4 * a * a * a + 27 * b * b) * inv) % n = 1) :
    (shortCurve p a b).toAffine.IsElliptic := by
  letI : Fact p.Prime := ⟨prime⟩
  have hcast := congrArg (fun t : ℕ => (t : ZMod p)) h
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast
  have hfactor : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) * inv = 1 := by
    calc
      _ = (4 * (a : ZMod p) * a * a + 27 * (b : ZMod p) * b) * inv := by ring
      _ = 1 := hcast
  have hD : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) ≠ 0 := by
    intro hz
    have hzero : (0 : ZMod p) = 1 := by simpa only [hz, zero_mul] using hfactor
    exact zero_ne_one hzero
  have h16 : (16 : ZMod p) ≠ 0 := by
    intro hz
    have hdiv : p ∣ 16 := (ZMod.natCast_eq_zero_iff 16 p).mp hz
    have hpow : p ∣ 2 ^ 4 := by simpa using hdiv
    have h2 : p ∣ 2 := prime.dvd_of_dvd_pow hpow
    have : p ≤ 2 := Nat.le_of_dvd (by omega) h2
    omega
  apply (WeierstrassCurve.isElliptic_iff (shortCurve p a b)).2
  rw [WeierstrassCurve.Δ_of_isShortNF]
  dsimp [shortCurve]
  have hne : (-16 * (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2)) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr h16) hD
  exact isUnit_iff_ne_zero.mpr hne

/-- A raw point represents an actual nonsingular affine point after reducing
its coordinates into a prime field. -/
def Point.Rep (p a b : ℕ) (raw : Point)
    (P : (shortCurve p a b).toAffine.Point) : Prop :=
  match raw with
  | .infinity => P = 0
  | .affine x y =>
      ∃ h : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p),
        P = .some _ _ h

/-- The checked starting point represents a nonidentity group element over
every prime divisor of the candidate. -/
theorem startingPoint_rep {p n a b x y inv : ℕ} (prime : p.Prime)
    (hp3 : 3 < p) (hp : p ∣ n)
    (hdisc : ((4 * a * a * a + 27 * b * b) * inv) % n = 1)
    (hcurve : onCurve n a b x y = true) :
    ∃ P : (shortCurve p a b).toAffine.Point,
      (Point.affine x y).Rep p a b P ∧ P ≠ 0 := by
  letI : Fact p.Prime := ⟨prime⟩
  letI : (shortCurve p a b).toAffine.IsElliptic :=
    shortCurve_elliptic prime hp3 hp hdisc
  have heq := onCurve_reduced hp hcurve
  have hnon : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p) :=
    (WeierstrassCurve.Affine.equation_iff_nonsingular).mp heq
  refine ⟨.some _ _ hnon, ⟨hnon, rfl⟩, ?_⟩
  exact WeierstrassCurve.Affine.Point.some_ne_zero hnon

/-- The witness quotient in the distinct-abscissa branch is Mathlib's
secant slope. -/
theorem secant_slope {p n a b x₁ y₁ x₂ y₂ : ℕ} [Fact p.Prime]
    (hp : p ∣ n) (hn : 0 < n) (hne : (x₁ : ZMod p) ≠ x₂) :
    (shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂ =
      ((modSub n y₂ y₁ : ℕ) : ZMod p) /
        ((modSub n x₂ x₁ : ℕ) : ZMod p) := by
  rw [WeierstrassCurve.Affine.slope, if_neg hne,
    cast_modSub hp hn, cast_modSub hp hn]
  have hy : (y₁ : ZMod p) - y₂ = -((y₂ : ZMod p) - y₁) := by ring
  have hx : (x₁ : ZMod p) - x₂ = -((x₂ : ZMod p) - x₁) := by ring
  rw [hy, hx]
  simp only [div_neg, neg_div, neg_neg]

/-- The witness quotient in the equal-point branch is Mathlib's tangent
slope. The inverse witness excludes a vertical tangent in every field. -/
theorem tangent_slope {p n a b x y u : ℕ} [Fact p.Prime]
    (hp : p ∣ n)
    (hu : (2 * y % n) * u % n = 1) :
    (shortCurve p a b).toAffine.slope x x y y =
      (((3 * x * x + a) % n : ℕ) : ZMod p) /
        (((2 * y) % n : ℕ) : ZMod p) := by
  have hdu := congrArg (fun t : ℕ => (t : ZMod p)) hu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hdu
  have h2y : (2 : ZMod p) * y ≠ 0 := by
    intro hz
    simp [hz] at hdu
  have hne : (y : ZMod p) ≠ (shortCurve p a b).toAffine.negY x y := by
    intro hy
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
      sub_zero] at hy
    apply h2y
    have hsum : (y : ZMod p) + y = 0 := by
      nth_rw 1 [hy]
      exact neg_add_cancel _
    simpa only [two_mul] using hsum
  rw [WeierstrassCurve.Affine.slope, if_pos rfl, if_neg hne,
    cast_mod hp, cast_mod hp]
  simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
    sub_zero, Nat.cast_add, Nat.cast_mul]
  congr 1 <;> ring

/-- If raw coordinates equal Mathlib's affine addition formulas, they
represent the actual group sum. -/
theorem formula_rep {p a b x₁ y₁ x₂ y₂ X Y : ℕ} [Fact p.Prime]
    (h₁ : (shortCurve p a b).toAffine.Nonsingular (x₁ : ZMod p) (y₁ : ZMod p))
    (h₂ : (shortCurve p a b).toAffine.Nonsingular (x₂ : ZMod p) (y₂ : ZMod p))
    (hxy : ¬((x₁ : ZMod p) = x₂ ∧
      (y₁ : ZMod p) = (shortCurve p a b).toAffine.negY x₂ y₂))
    (hx : (X : ZMod p) = (shortCurve p a b).toAffine.addX x₁ x₂
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂))
    (hy : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x₁ x₂ y₁
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂)) :
    (Point.affine X Y).Rep p a b
      (.some _ _ h₁ + .some _ _ h₂) := by
  have hsum := (shortCurve p a b).toAffine.nonsingular_add h₁ h₂ hxy
  have hXY : (shortCurve p a b).toAffine.Nonsingular (X : ZMod p) (Y : ZMod p) := by
    rw [hx, hy]
    exact hsum
  refine ⟨hXY, ?_⟩
  rw [WeierstrassCurve.Affine.Point.add_some hxy]
  simp only [← hx, ← hy]

/-- A checked secant branch is the actual affine group sum in every prime
residue field. -/
theorem secant_rep {p n a b x₁ y₁ x₂ y₂ : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (h₁ : (shortCurve p a b).toAffine.Nonsingular (x₁ : ZMod p) (y₁ : ZMod p))
    (h₂ : (shortCurve p a b).toAffine.Nonsingular (x₂ : ZMod p) (y₂ : ZMod p))
    (h : addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
      (modSub n y₂ y₁) ws = some (R, rest)) :
    R.Rep p a b (.some _ _ h₁ + .some _ _ h₂) := by
  obtain ⟨u, _, _, hdu, _⟩ := addWithInverse_spec h
  have hduF := congrArg (fun t : ℕ => (t : ZMod p)) hdu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one,
    cast_modSub hp hn] at hduF
  have hneq : (x₁ : ZMod p) ≠ x₂ := by
    intro heq
    have hz : (x₂ : ZMod p) - x₁ = 0 := sub_eq_zero.mpr heq.symm
    rw [hz] at hduF
    simp at hduF
  obtain ⟨X, Y, rfl, hx, hy⟩ := addWithInverse_reduced hp hn h
  have hslope := secant_slope (a := a) (b := b)
    (x₁ := x₁) (y₁ := y₁) (x₂ := x₂) (y₂ := y₂) hp hn hneq
  have hxF : (X : ZMod p) = (shortCurve p a b).toAffine.addX x₁ x₂
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂) := by
    rw [hslope]
    simpa only [WeierstrassCurve.Affine.addX, shortCurve,
      zero_mul, add_zero, zero_sub, sub_zero] using hx
  have hyF : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x₁ x₂ y₁
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂) := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
    have hxF' := hxF
    rw [hslope] at hxF'
    rw [← hxF']
    dsimp [shortCurve]
    simp only [zero_mul, sub_zero]
    ring_nf at hy ⊢
    exact hy
  exact formula_rep h₁ h₂ (fun hxy => hneq hxy.1) hxF hyF

/-- A checked tangent branch is the actual affine group sum in every prime
residue field. -/
theorem tangent_rep {p n a b x y : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (hpoint : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p))
    (h : addWithInverse n x y x (2 * y % n)
      ((3 * x * x + a) % n) ws = some (R, rest)) :
    R.Rep p a b (.some _ _ hpoint + .some _ _ hpoint) := by
  obtain ⟨u, _, _, hdu, _⟩ := addWithInverse_spec h
  have hduF := congrArg (fun t : ℕ => (t : ZMod p)) hdu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hduF
  have hne : (y : ZMod p) ≠ (shortCurve p a b).toAffine.negY x y := by
    intro heq
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
      sub_zero] at heq
    have hz : (2 : ZMod p) * y = 0 := by
      have hsum : (y : ZMod p) + y = 0 := by
        nth_rw 1 [heq]
        exact neg_add_cancel _
      simpa only [two_mul] using hsum
    norm_num only [Nat.cast_ofNat] at hduF
    rw [hz] at hduF
    simp at hduF
  obtain ⟨X, Y, rfl, hx, hy⟩ := addWithInverse_reduced hp hn h
  have hslope := tangent_slope (a := a) (b := b) (x := x) (y := y) hp hdu
  have hxF : (X : ZMod p) = (shortCurve p a b).toAffine.addX x x
      ((shortCurve p a b).toAffine.slope x x y y) := by
    rw [hslope]
    simpa only [WeierstrassCurve.Affine.addX, shortCurve,
      zero_mul, add_zero, zero_sub, sub_zero] using hx
  have hyF : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x x y
      ((shortCurve p a b).toAffine.slope x x y y) := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
    have hxF' := hxF
    rw [hslope] at hxF'
    rw [← hxF']
    dsimp [shortCurve]
    simp only [zero_mul, sub_zero]
    ring_nf at hy ⊢
    exact hy
  exact formula_rep hpoint hpoint (fun hxy => hne hxy.2) hxF hyF

/-- Every accepted raw addition agrees with Mathlib's group law after
reduction to a prime divisor. -/
theorem add_rep {p n a b : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    {P Q R : Point} {U V : (shortCurve p a b).toAffine.Point}
    {ws rest : List ℕ} (hP : P.Rep p a b U) (hQ : Q.Rep p a b V)
    (h : add? n a P Q ws = some (R, rest)) :
    R.Rep p a b (U + V) := by
  cases P with
  | infinity =>
    simp only [Point.Rep] at hP
    simp only [add?] at h
    cases h
    simpa [hP] using hQ
  | affine x₁ y₁ =>
    cases Q with
    | infinity =>
      simp only [Point.Rep] at hQ
      simp only [add?] at h
      cases h
      simpa [hQ] using hP
    | affine x₂ y₂ =>
      obtain ⟨h₁, rfl⟩ := hP
      obtain ⟨h₂, rfl⟩ := hQ
      by_cases hx : x₁ = x₂
      · subst x₂
        by_cases hzero : (y₁ + y₂) % n = 0
        · have hfield := congrArg (fun t : ℕ => (t : ZMod p)) hzero
          simp only [cast_mod hp, Nat.cast_add, Nat.cast_zero] at hfield
          have hy : (y₁ : ZMod p) =
              (shortCurve p a b).toAffine.negY x₁ y₂ := by
            simp only [WeierstrassCurve.Affine.negY, shortCurve,
              zero_mul, sub_zero]
            exact eq_neg_of_add_eq_zero_left hfield
          have hgroup := WeierstrassCurve.Affine.Point.add_of_Y_eq
            (h₁ := h₁) (h₂ := h₂) rfl hy
          simp [add?, hzero] at h
          rcases h with ⟨rfl, rfl⟩
          simp [Point.Rep, hgroup]
        · by_cases hy : y₁ = y₂
          · subst y₂
            have h' : addWithInverse n x₁ y₁ x₁ (2 * y₁ % n)
                ((3 * x₁ * x₁ + a) % n) ws = some (R, rest) := by
              simpa [add?, hzero] using h
            exact tangent_rep hp hn h₁ h'
          · simp [add?, hzero, hy] at h
      · have h' : addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
            (modSub n y₂ y₁) ws = some (R, rest) := by
          simpa [add?, hx] using h
        exact secant_rep hp hn h₁ h₂ h'


/-- A nonzero point annihilated by a prime has that order, which divides the
cardinality of its finite group. -/
theorem prime_order_dvd_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ∣ Fintype.card G := by
  letI : Fact q.Prime := ⟨hq⟩
  have hord : addOrderOf Q = q := addOrderOf_eq_prime hzero hne
  rw [← hord]
  exact addOrderOf_dvd_card

/-- A prime annihilating a nonzero point is at most the finite group order. -/
theorem prime_order_le_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ≤ Fintype.card G := by
  exact Nat.le_of_dvd Fintype.card_pos (prime_order_dvd_card hq hne hzero)


/-- The structurally recursive raw replay computes the canonical binary
prefix of the scalar in the actual elliptic-curve group. -/
theorem replayBits_rep {p n a b q : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    (Q : Point) (V : (shortCurve p a b).toAffine.Point)
    (hQ : Q.Rep p a b V) :
    ∀ (k : ℕ) {R S : Point} {ws rest : List ℕ}
      (U : (shortCurve p a b).toAffine.Point),
      R.Rep p a b U → replayBits n a b q Q k R ws = some (S, rest) →
      S.Rep p a b ((2 ^ k) • U + (q % 2 ^ k) • V)
  | 0, R, S, ws, rest, U, hR, h => by
      simp only [replayBits, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simpa [Nat.mod_one] using hR
  | k + 1, R, S, ws, rest, U, hR, h => by
      cases hD : checkedAdd? n a b R R ws with
      | none => simp [replayBits, hD] at h
      | some pair =>
        rcases pair with ⟨D, ws₁⟩
        have hDrep := add_rep hp hn hR hR (checkedAdd_facts hD).1
        cases hbit : q.testBit k with
        | false =>
          have hrec : replayBits n a b q Q k D ws₁ = some (S, rest) := by
            simpa [replayBits, hD, hbit] using h
          have hrecRep := replayBits_rep hp hn Q V hQ k (U + U) hDrep hrec
          have hscalar : (2 ^ k) • (U + U) + (q % 2 ^ k) • V =
              (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
            rw [bit_mod_succ]
            simp [hbit, pow_succ, mul_nsmul, nsmul_add, two_nsmul]
          rw [← hscalar]
          exact hrecRep
        | true =>
          cases hT : checkedAdd? n a b D Q ws₁ with
          | none => simp [replayBits, hD, hbit, hT] at h
          | some pair =>
            rcases pair with ⟨T, ws₂⟩
            have hrec : replayBits n a b q Q k T ws₂ = some (S, rest) := by
              simpa [replayBits, hD, hbit, hT] using h
            have hTrep := add_rep hp hn hDrep hQ (checkedAdd_facts hT).1
            have hrecRep := replayBits_rep hp hn Q V hQ k
              ((U + U) + V) hTrep hrec
            have hscalar : (2 ^ k) • ((U + U) + V) + (q % 2 ^ k) • V =
                (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
              rw [bit_mod_succ]
              simp [hbit, pow_succ, mul_nsmul, nsmul_add, add_nsmul, two_nsmul]
              abel
            rw [← hscalar]
            exact hrecRep

/-- If the complete replay returns infinity, its field point is annihilated
by the child subject. -/
theorem replay_zero {p n a b q : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    (Q : Point) (V : (shortCurve p a b).toAffine.Point)
    (hQ : Q.Rep p a b V) {ws rest : List ℕ}
    (h : replay n a b q Q ws = some (.infinity, rest)) : q • V = 0 := by
  have hrep := replayBits_rep hp hn Q V hQ (bitLength q)
    (R := .infinity) (S := .infinity) (ws := ws) (rest := rest)
    0 (by rfl) h
  change (2 ^ bitLength q) • (0 : (shortCurve p a b).toAffine.Point) +
    (q % 2 ^ bitLength q) • V = 0 at hrep
  simpa [Nat.mod_eq_of_lt (lt_two_pow_bitLength q)] using hrep


end Hex.ECPP

namespace Hex.ECPP.Hints
-- Fractions modulo n provide addition and multiplication without modular inverses.
structure Frac where
  num : Nat
  den : Nat

def Frac.lit (k : Nat) : Frac := ⟨k,1⟩
def Frac.plus (n : Nat) (a b : Frac) : Frac :=
  ⟨(a.num*b.den+b.num*a.den)%n, a.den*b.den%n⟩
def Frac.minus (n : Nat) (a b : Frac) : Frac :=
  ⟨modSub n (a.num*b.den) (b.num*a.den), a.den*b.den%n⟩
def Frac.times (n : Nat) (a b : Frac) : Frac :=
  ⟨a.num*b.num%n, a.den*b.den%n⟩
def Frac.recip (a : Frac) : Frac := ⟨a.den,a.num⟩

abbrev FPoint := Option (Frac × Frac)

-- Each division records its denominator and preceding product for one batch inversion.
structure Trail where
  prod : Nat
  steps : List (Nat × Nat)

def Trail.record (n : Nat) (t : Trail) (d : Frac) : Trail :=
  ⟨t.prod*d.num%n,(t.prod*d.den%n,d.num)::t.steps⟩

def add (n a : Nat) (left right : FPoint) (t : Trail) : FPoint × Trail :=
  match left,right with
  | none,Q => (Q,t)
  | P,none => (P,t)
  | some (x,y), some (u,v) =>
    let dx := u.minus n x
    if dx.num == 0 && (y.plus n v).num == 0 then (none,t)
    else
      let d := if dx.num == 0 then (Frac.lit 2).times n y else dx
      let top := if dx.num == 0 then
        (((Frac.lit 3).times n x).times n x).plus n (Frac.lit a)
        else v.minus n y
      let s := top.times n d.recip
      let X := ((s.times n s).minus n x).minus n u
      let Y := (s.times n (x.minus n X)).minus n y
      (some (X,Y), t.record n d)

def loop (n a q : Nat) (Q : FPoint) : Nat → FPoint → Trail → Trail
  | 0,_,t => t
  | k+1,R,t =>
    let (D,t) := add n a R R t
    let (S,t) := if q.testBit k then add n a D Q t else (D,t)
    loop n a q Q k S t

def denominators (n a q x y : Nat) : Trail :=
  loop n a q (some (.lit x,.lit y)) (bitLength q) none ⟨1,[]⟩

def recover (n inv : Nat) (steps : List (Nat × Nat)) : List Nat :=
  (steps.foldl (fun (acc : Nat × List Nat) (pair : Nat × Nat) =>
    ((acc.1 * pair.2)%n, ((acc.1 * pair.1)%n)::acc.2)) (inv,[])).2

def batch (n a q x y inv : Nat) : List Nat :=
  recover n inv (denominators n a q x y).steps

end Hex.ECPP.Hints
namespace Hex.ECPP

private def pointCode (p a b : ℕ) [Fact p.Prime] :
    (shortCurve p a b).toAffine.Point → Option (ZMod p × Bool)
  | .zero => none
  | .some x y _ => some (x, decide (y.val ≤ (-y).val))

private theorem pointCode_inj (p a b : ℕ) [Fact p.Prime] :
    Function.Injective (pointCode p a b) := by
  rintro ( _ | ⟨x,y,hy⟩) ( _ | ⟨X,Y,hY⟩) h
  · rfl
  · contradiction
  · contradiction
  · have hh : x = X ∧ (y.val ≤ (-y).val ↔ Y.val ≤ (-Y).val) := by
      simpa [pointCode] using h
    obtain ⟨rfl, hh⟩ := hh
    have ey := (WeierstrassCurve.Affine.equation_iff ..).mp hy.1
    have eY := (WeierstrassCurve.Affine.equation_iff ..).mp hY.1
    simp [shortCurve] at ey eY
    have e : y^2 = Y^2 := by rw [ey,eY]
    obtain h | h := sq_eq_sq_iff_eq_or_eq_neg.mp e
    · subst Y; rfl
    · have vv : y.val = Y.val := by
        have hh' := hh
        rw [h,neg_neg] at hh'
        rw [h]
        omega
      have he := ZMod.val_injective p vv
      subst Y; rfl

theorem elementary_prime_step {n a b x y dinv q : ℕ} (hint : ℕ)
    (hq : q.Prime) (h3 : 3 < n) (hmod : n % 6 = 1 ∨ n % 6 = 5)
    (hc : onCurve n a b x y = true)
    (hd : ((4*a*a*a + 27*b*b) * dinv) % n = 1)
    (hs : 2 * n.sqrt + 1 < q)
    (hr : replayDone n a b q (.affine x y) (Hints.batch n a q x y hint) = true) : n.Prime := by
  by_contra hnp
  let p := n.minFac
  have prime : p.Prime := Nat.minFac_prime (by omega : n ≠ 1)
  have dvd : p ∣ n := Nat.minFac_dvd n
  have small : p ≤ n.sqrt := (Nat.le_sqrt).mpr (by
    simpa only [pow_two] using Nat.minFac_sq_le_self (by omega : 0 < n) hnp)
  letI : Fact p.Prime := ⟨prime⟩
  have hp3 : 3 < p := prime_divisor_gt_three prime dvd hmod
  letI : (shortCurve p a b).toAffine.IsElliptic := shortCurve_elliptic prime hp3 dvd hd
  obtain ⟨P, hP, hP0⟩ := startingPoint_rep prime hp3 dvd hd hc
  have hz : q • P = 0 := replay_zero dvd (by omega) _ P hP (replayDone_eq_true_iff.mp hr)
  classical
  letI := Fintype.ofInjective (pointCode p a b) (pointCode_inj p a b)
  have ho := prime_order_le_card hq hP0 hz
  have hb := Fintype.card_le_of_injective (pointCode p a b) (pointCode_inj p a b)
  simp only [Fintype.card_option, Fintype.card_prod, ZMod.card, Fintype.card_bool] at hb
  omega

end Hex.ECPP
namespace Hex.ECPP
private def leafPow {n : ℕ} (a : ZMod n) : ℕ → ℕ → ZMod n
  | 0, _ => 1
  | f+1, e =>
    let b := leafPow a f (e/2)
    if e%2=0 then b*b else b*b*a

private theorem leafPow_eq {n : ℕ} (a : ZMod n) (f e : ℕ) (h : e < 2^f) :
    leafPow a f e = a^e := by
  induction f generalizing e with
  | zero =>
    have : e = 0 := by simpa using h
    simp [this, leafPow]
  | succ f ih =>
    rw [leafPow, ih _ (by rw [pow_succ] at h; omega), ←pow_add]
    split <;> rename_i he
    · congr 1
      omega
    · rw [←pow_succ]
      congr 1
      omega

private theorem leaf2 : Nat.Prime 2 := by norm_num1
private theorem leaf3 : Nat.Prime 3 := by norm_num1
private theorem leaf5 : Nat.Prime 5 := by norm_num1
private theorem leaf7 : Nat.Prime 7 := by norm_num1
private theorem leaf11 : Nat.Prime 11 := by norm_num1
private theorem leaf13 : Nat.Prime 13 := by norm_num1
private theorem leaf19 : Nat.Prime 19 := by norm_num1
private theorem leaf41 : Nat.Prime 41 := by norm_num1
private theorem leaf61 : Nat.Prime 61 := by norm_num1
private theorem leaf71 : Nat.Prime 71 := by norm_num1
private theorem leaf97 : Nat.Prime 97 := by norm_num1
private theorem leaf197 : Nat.Prime 197 := by norm_num1
private theorem leaf331 : Nat.Prime 331 := by norm_num1
private theorem leaf631 : Nat.Prime 631 := by norm_num1
private theorem leaf653 : Nat.Prime 653 := by norm_num1
private theorem leaf821 : Nat.Prime 821 := by norm_num1
private theorem leaf827 : Nat.Prime 827 := by norm_num1
private theorem leaf1087 : Nat.Prime 1087 := by norm_num1
private theorem leaf1567 : Nat.Prime 1567 := by norm_num1
theorem leaf21601 : Nat.Prime 21601 := by
  apply lucas_primality 21601 (7 : ZMod 21601)
  · rw [←leafPow_eq _ 15 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 21601 - 1 = (2 * 2 * 2 * 2 * 2 * 3 * 3 * 3 * 5 * 5 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf3, Nat.dvd_prime leaf5, hq.ne_one, false_or, or_assoc, or_self] at hd
    rcases hd with rfl | rfl | rfl <;> rw [←leafPow_eq _ 15 _ (by decide)] <;> decide +kernel
theorem leaf137131 : Nat.Prime 137131 := by
  apply lucas_primality 137131 (3 : ZMod 137131)
  · rw [←leafPow_eq _ 18 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 137131 - 1 = (2 * 3 * 5 * 7 * 653 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf3, Nat.dvd_prime leaf5, Nat.dvd_prime leaf7, Nat.dvd_prime leaf653, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> rw [←leafPow_eq _ 18 _ (by decide)] <;> decide +kernel
theorem leaf27337883 : Nat.Prime 27337883 := by
  apply lucas_primality 27337883 (5 : ZMod 27337883)
  · rw [←leafPow_eq _ 25 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 27337883 - 1 = (2 * 11 * 13 * 61 * 1567 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf11, Nat.dvd_prime leaf13, Nat.dvd_prime leaf61, Nat.dvd_prime leaf1567, hq.ne_one, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> rw [←leafPow_eq _ 25 _ (by decide)] <;> decide +kernel
theorem leaf54675767 : Nat.Prime 54675767 := by
  apply lucas_primality 54675767 (5 : ZMod 54675767)
  · rw [←leafPow_eq _ 26 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 54675767 - 1 = (2 * 27337883 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf27337883, hq.ne_one, false_or] at hd
    rcases hd with rfl | rfl <;> rw [←leafPow_eq _ 26 _ (by decide)] <;> decide +kernel
theorem leaf14476573633 : Nat.Prime 14476573633 := by
  apply lucas_primality 14476573633 (10 : ZMod 14476573633)
  · rw [←leafPow_eq _ 34 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 14476573633 - 1 = (2 * 2 * 2 * 2 * 2 * 2 * 3 * 19 * 19 * 331 * 631 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf3, Nat.dvd_prime leaf19, Nat.dvd_prime leaf331, Nat.dvd_prime leaf631, hq.ne_one, false_or, or_assoc, or_self] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> rw [←leafPow_eq _ 34 _ (by decide)] <;> decide +kernel
theorem leaf193880269783 : Nat.Prime 193880269783 := by
  apply lucas_primality 193880269783 (3 : ZMod 193880269783)
  · rw [←leafPow_eq _ 38 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 193880269783 - 1 = (2 * 3 * 3 * 197 * 54675767 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf3, Nat.dvd_prime leaf197, Nat.dvd_prime leaf54675767, hq.ne_one, false_or, or_assoc, or_self] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> rw [←leafPow_eq _ 38 _ (by decide)] <;> decide +kernel
theorem leaf66013175766481 : Nat.Prime 66013175766481 := by
  apply lucas_primality 66013175766481 (7 : ZMod 66013175766481)
  · rw [←leafPow_eq _ 46 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 66013175766481 - 1 = (2 * 2 * 2 * 2 * 3 * 5 * 19 * 14476573633 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf3, Nat.dvd_prime leaf5, Nat.dvd_prime leaf19, Nat.dvd_prime leaf14476573633, hq.ne_one, false_or, or_assoc, or_self] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> rw [←leafPow_eq _ 46 _ (by decide)] <;> decide +kernel
theorem leaf1086481286596567 : Nat.Prime 1086481286596567 := by
  apply lucas_primality 1086481286596567 (3 : ZMod 1086481286596567)
  · rw [←leafPow_eq _ 50 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 1086481286596567 - 1 = (2 * 3 * 3 * 7 * 41 * 71 * 21601 * 137131 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf3, Nat.dvd_prime leaf7, Nat.dvd_prime leaf41, Nat.dvd_prime leaf71, Nat.dvd_prime leaf21601, Nat.dvd_prime leaf137131, hq.ne_one, false_or, or_assoc, or_self] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [←leafPow_eq _ 50 _ (by decide)] <;> decide +kernel
theorem leaf2468552639371267 : Nat.Prime 2468552639371267 := by
  apply lucas_primality 2468552639371267 (2 : ZMod 2468552639371267)
  · rw [←leafPow_eq _ 52 _ (by decide)]
    decide +kernel
  · intro q hq hd
    have hf : 2468552639371267 - 1 = (2 * 3 * 7 * 97 * 821 * 821 * 827 * 1087 : ℕ) := by decide
    simp only [hf, hq.dvd_mul, Nat.dvd_prime leaf2, Nat.dvd_prime leaf3, Nat.dvd_prime leaf7, Nat.dvd_prime leaf97, Nat.dvd_prime leaf821, Nat.dvd_prime leaf827, Nat.dvd_prime leaf1087, hq.ne_one, false_or, or_assoc, or_self] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [←leafPow_eq _ 52 _ (by decide)] <;> decide +kernel
end Hex.ECPP

namespace Hex.ECPP
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row0_23 : Nat.Prime 18457950149420559529903 := by
  apply elementary_prime_step 7101296890437196315688 (a := 0) (b := 1)
    (x := 1687718160318577391732) (y := 9445191265325020773923) (dinv := 3418138916559362875908) leaf66013175766481
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row0_22 : Nat.Prime 65239087824441232185096745025767 := by
  apply elementary_prime_step 26764957950782394839735492336315 (a := 0) (b := 65239087824441232185096745025766)
    (x := 38035176456858666847504777270029) (y := 64428114129476744520093219081579) (dinv := 55574037776375864453971301318246) row0_23
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row0_21 : Nat.Prime 164495938892063968045044229480244264377531 := by
  apply elementary_prime_step 6876587775646497068328732145629710953829 (a := 0) (b := 59588489363874830729492761313256760070281)
    (x := 3864188224361202370864989830531354982035) (y := 90172607325646635211727441275287501912831) (dinv := 132536820243531262849852747735848104606672) row0_22
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row0_20 : Nat.Prime 2861735848905236852079660153640670628145956877 := by
  apply elementary_prime_step 2649794761385220625192981289924119327518215816 (a := 0) (b := 1757653592573262611998952071473389251098925321)
    (x := 176156862525981692700498416182753670518651956) (y := 2422812154938170606291991021059017159452049103) (dinv := 266724350582974128433092818887116864124292144) row0_21
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row0_19 : Nat.Prime 15899804376517495950154586057477002551329563150513 := by
  apply elementary_prime_step 10463065842600957333025650224209240517821061283629 (a := 0) (b := 1)
    (x := 9476057718957657180846858215359017482931411799331) (y := 10283220047384260596508575481582732143615307214808) (dinv := 1177763287149444144455895263516815003802189863001) row0_20
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row0_18 : Nat.Prime 1780778090169959546417313554108294911334927049549791 := by
  apply elementary_prime_step 645526848375818069468674116108287400714406341267314 (a := 1780778090169959546417313554108294911334926997881916) (b := 1780778090169959546417313554108294911334751275439041)
    (x := 546066017175645929164035133430363791789350508241447) (y := 1705866751177867462115154499593706918685589456833461) (dinv := 653818986259347805536413164674004015462209223068545) row0_19
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row0_17 : Nat.Prime 17120906299871599347767235026108055508486009362046304225743 := by
  apply elementary_prime_step 13954565936049354834311328282656110607831877079609969966725 (a := 17120906299871599347767028248428947180457309168027090913743) (b := 17120870108620356038576901209244597414670231305576824801743)
    (x := 14042256930635646154917609001312013941185180597669064162808) (y := 13848877913651948614030348354314673614348849760174671743743) (dinv := 284643819270259121030704278719171332232019725758840293402) row0_18
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row0_16 : Nat.Prime 14099682690571057440462837664461155986469881097915190805149334921 := by
  apply elementary_prime_step 1233283748618023497477429488891051086672963355182711909039301847 (a := 0) (b := 1)
    (x := 6783809719293776885568433884237561968289044076794758578732708496) (y := 1749286164781760463103396616762922618960157951668239951009567539) (dinv := 7310946580296103858017767677868747548539938347067135973040395885) row0_17
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row0_15 : Nat.Prime 12205875655054830335930582380984395962272529912560597225675622899272592667189 := by
  apply elementary_prime_step 10580143752248576166610551914217480070970081095572997314707669801042497500116 (a := 1989598030309579108579210365794243761705403618355510404228160772325280899580) (b := 10546672467707177613841365108808457746849776701078727659317046345191490947110)
    (x := 10881543960879467236857459631913242812928388189212799837392653138575362152618) (y := 6956604329807748821121691943273687424518963670336266144540087732441503702318) (dinv := 10892377958394366128664807743803962808451416648493326088398058400099867154890) row0_16
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row0_14 : Nat.Prime 260259393066885658083309093039903591404884264508019451559360747765174032941272940061 := by
  apply elementary_prime_step 195512642331325596928835757070729318913997358968162048211229218568584238018461513100 (a := 1) (b := 0)
    (x := 230441466728803236320056287789184920479952631067886830606411315353396746326061510293) (y := 235573100839080272459691950278965072346773838576966749905426653996519502628842511608) (dinv := 195194544800164243562481819779927693553663198381014588669520560823880524705954705046) row0_15
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row0_13 : Nat.Prime 479298122681658764982409441996868132292288743246364435144174603707077594972110001305730927 := by
  apply elementary_prime_step 139352666922863209133020535840734894520939326766778439563211350193144557820376281239421677 (a := 0) (b := 316335161535274581252963221605962008478052752922654995295055591894983139666644882556694291)
    (x := 383502950610845830463568361351549609376795009541342245565732088773547336265803338744674497) (y := 245224870833595519003660643599355480304791126138278507314236450874395908146828522189568790) (dinv := 71940894131087703352536110438737027954357379113671294239013942340901416945367590993390740) row0_14
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row0_12 : Nat.Prime 1799507067577748611752151900827887518570503271837238339856732188427950731991986877553754558528667 := by
  apply elementary_prime_step 1541075169929382419260324122226526024872679318944042044934888044596249922440657582185843852555801 (a := 1799507067577748611752151900827887518570503271837238339856732188427950731991986877551401698688155) (b := 1799507067577748611752151900827887518570503271837238339856732188427950731991985487070057452108955)
    (x := 1154723530899692799914330044677548342222760577873667932898360908163431950015534946898170547840009) (y := 1332851981916816711670643649761744636066725682737521764163953857287592010083740977977271105441093) (dinv := 356221477767973100543970279374913942494328187567929622477155991643680178457558748015230082374574) row0_13
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row0_11 : Nat.Prime 3233674316162568462098386091092983921572232782857000232122763440541192033662516916792888113975243609874993 := by
  apply elementary_prime_step 2415735184386718292402089863979545312293232786325365170238907453919289759695710565738339010599188983733513 (a := 1924753907298694901345652393448977495620892224581566725379698519992733006406134043579652310355004073165896) (b := 2950505829707248418301477696822733173591490945803889105206214351977481798413102174203018097162768421273898)
    (x := 2996646579568038066965960105207879721300755966016368512893976793883381807593649935470123642643370732231159) (y := 2662448222503686772993282033825711843106842536896053522008092046791440972102632136469247470209198621029388) (dinv := 3116369635119210799038548456240412386297972268135497054268526680990980077113992592988550092783975811223969) row0_12
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row0_10 : Nat.Prime 19402045896975410772590316546557903529433396697142001397547092887573434075971373250084236346989827779182659 := by
  apply elementary_prime_step 10244522461961328657120883761015491690334890416023569283218678117886754823145751582040717117522893435624 (a := 19402045896975410772590316546557903529433396697142001397547092887573434075971373250084236346989827628654659) (b := 629407744000)
    (x := 10900002429488926186623669693383913118205893461918188969213344400237241650918450638291987476777441997008538) (y := 17017588338530070131965940611178539629952133146391897432455187423227352363334002567370793623424859915877407) (dinv := 9976814884206265022390704034289414826623974358759358189080196952035031271919339705472004181916964338938636) row0_11
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row0_9 : Nat.Prime 8176138553260819952034194934618779894724409968555822241115404387562319321144652466375313801953064066694813499371 := by
  apply elementary_prime_step 4161940785245183075074759376509685458707583744124959399699350743211712744173500411510038051704389454169235701683 (a := 4358570100671063798528854627178374506207766244607170144858613980782224872479035566288703966301759907346634711629) (b := 1318020025201592891617486669172568936240441773502852950879074537201516700747344122514010380532346905089022205097)
    (x := 4081454467479896383138243805287848427004254682296072911789173112954446937331887726281808598416296321579237363987) (y := 2914262627141279951992748536621966580767693148276474228032834571143534761846844756243615142424361768432037125161) (dinv := 3089463851545376389604327183205292617001580864145911792308174046525223184364252953229005456087724689196360375608) row0_10
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row0_8 : Nat.Prime 8387176495664552623620208243258776193325414971892242607765909372514203740584720819529604467606457278715902517318669705989 := by
  apply elementary_prime_step 2543286992944978332374774541861041603572072800688493386381093851760567166058667845667148454050570916612683415364067754688 (a := 0) (b := 1)
    (x := 8065156722311435848685068434164201589065848907281355235919330105455078883045535388798328022879379040169934684965043960128) (y := 7043387713189461645103365840916574501383747239661386164606418594357055039616241552429490035375843108906812115180009735296) (dinv := 6212723330121890832311265365376871254315122201401661190937710646306817585618311718170077383412190576826594457273088671103) row0_9
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row0_7 : Nat.Prime 5425393804085531005777643241203675872236899947525118836510328951679952438518702737870279848050458989773191676614760984075287273149 := by
  apply elementary_prime_step 1432449303450200996587097627915370954176342901428343217855246199888310132009893343163166936819724819315763878222157331412858319363 (a := 0) (b := 1)
    (x := 4472175580230158110078781186677921132106829969089097115468360243760079839839844764404608626487693652855671545961772941268021521925) (y := 3767197636995739548165120639578842632559518084682767115159858291155967639189187240429045653598091649960829492510041036559579948603) (dinv := 1607524090099416594304486886282570628810933317785220396003060430127393315116652663072675510533469330303167904182151402688974006859) row0_8
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row0_6 : Nat.Prime 66515626318526155544255012150091837521953427400974136468858840424206940611418640728326647146968001861919511822614384489323983174735779157845822933 := by
  apply elementary_prime_step 17347553710761641608626205963989896060851866995868958396334635071323982619907566582809792381184483056321474428055927316540992448814611907504227387 (a := 42913359842523006921767346807711925538291697935065921716891351407011505284988103177521907496799260622130665780373517910045353877345361830902801858) (b := 48928643891037180648110255763300390432932415304082083048232237791075505559074036723302269828488865177364793712015555939606892292725346673277237880)
    (x := 21519412922246997702574135120710155130879264249655522217447918374995611022888555144456243847058773702743719546303282221673670956525680275478643811) (y := 21154854977486203757714269892121415619494523861493394482485259651176292718404490379016134497467627517023334507324526335544382703784068840078794407) (dinv := 8638043900068459144630660117715278685333907314320712128910561936388443702722964441788119707087682422715623064568630615174767715893353098733646066) row0_7
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row0_5 : Nat.Prime 300384568454464118437855634869814738249141678142799200293366523355718543800996298000623359924583870321067904007751891251559112124797945126865933454231 := by
  apply elementary_prime_step 179054341016312967289191237468922892204829594913441082888112677518652293451428699217527459883213492398364639758445318234647380647823225612501584498214 (a := 300384568454464118437855634869814738249141678142799200293366523355718543800996298000623359924583870321067904007751684473880003796769244932846720142231) (b := 36191251243309190333816863458093815778056469479424000)
    (x := 243596687908701399775806650101726498876627412632987815284895049436022720803789739723808614515238201452885781201032959061559378299014614525450255965947) (y := 99626810131816558834121561713794340925367021412065320772796034017486681922796250900718148231555481807063230950278965190511013872051123057102145156646) (dinv := 2663612744396050655452147123021508953661010932354134963978217946090252244748395349137895017091475194640319680972537222069218484995435936437103508020) row0_6
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row0_4 : Nat.Prime 11887688957744003586302174526553796414921218749191785928890750531783702443351507819041548783702825368150608765978825766842673254527750956219882998838045285133 := by
  apply elementary_prime_step 5179403148944911628546775881195398590349158002973976270466285883271332370314415422098196564617273768323276024606559110655981405089584540776147642523708376281 (a := 2348277955559424000) (b := 1839102945625451227070630790443108741099510568735994162413514513935258152255431533047153604346434541846719920913064488602830294451187135534120060978300510230)
    (x := 8182559118618064952237217250289806028425364044149890057696293987231009151033226099611977671642431054104800725091820863591311573064649038429385347689352740639) (y := 7101518853250487203712786132762851668948334855908449597703674439744771738690005391791668868884754976847149883888744606034916074083323399424312632625029774869) (dinv := 2711114480457047418439760226064973519352368180970457594989698638846454018892586007868365451234228734579619119003635790322867570309817222148999414687879627825) row0_5
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row0_3 : Nat.Prime 2120181213302600783620579128985396144397614285137104212203594248094155114474184772317793385302273190584208452312970648463213270336841948136091229661019754344165389 := by
  apply elementary_prime_step 1906816826047046579449060769973230506502649063598673172875851541287799129865386136568266719837868786052003992693094070914255426323658599005714460026690353427163155 (a := 1246581712166093220584204267632449803495373542797813251118217171391356197862989984833491557368169271719034187744482837407066604344272534645920153185117199424091289) (b := 1651426914022966551919488732156027246546760878404758739299052641655483893969041575941143885452092724854286874662412509025196564270226116308059904887712237044391860)
    (x := 972139892310805653564076144141628040378149199022238310502708833693798090118962116543129415892011982356103314285085976541654965937691932788703216080505905674188558) (y := 294535979539846815850264231112092760467298850610826896751969956103242436176848642767483096600214769602389527724677982155536849013652364942986026794448527113025082) (dinv := 994125811779699713947286670396844172452341503526502715475196913505420369255800523729136844876808707035466313507265742852579266962219142521116314071741850777573582) row0_4
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row0_2 : Nat.Prime 37357592978391825807394604252722680064285963704115776219027330651419013117035135688624860060077487402912975952898448574183548331300021310388701031247913532407763970017 := by
  apply elementary_prime_step 9481793222516751635082771009810766446732252897794822471449736074888722921056735144603111653434017354199523103693729772124429769871587702820461230137879884979766389356 (a := 10376948132392023619907049530126422334060729684880914706838507892066537157638246774857003586268026247834572344836632358242967429291754177446648751907904753132156938933) (b := 0)
    (x := 23576270183046819888155737242466007453674795484456986908500915339938007982851155370515053367094381418189280894890740282500808886000241734773931093940328572050042740991) (y := 31959358752604031042289691179774478069287610600845739613343770801188398589188596257979575631106371142296306034215235719347618959440241805371641875017676980206936455438) (dinv := 36454729898933588299360425994388642572949422659933510438285153389793838038421725826433234676735010323073246359960320644703891878425185720905223332466846475456619510156) row0_3
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row0_1 : Nat.Prime 21098052633179154339606292256332979671518807890735221844634920463137545556171814989417823918409323903427244524019557478115911595598014834840194831828806705484233445359191521383379 := by
  apply elementary_prime_step 6126916605081996570295738385271916246979690539973202647510721597081496531701809772370334506744757981199671990974940015864237815250727679439490453782395083457808537376583351683280 (a := 13416291595199795560654560500508455378213707985024582042254047213642063824075299589232773636551425687919359271826096824715073519822540121734526583577688553427333438258185871312504) (b := 18461245601497989065081143072908204290399322186330096225569145173559982594835798731478231869485879385185364135647328988600483107083168711610117220537620762918489511467244000989250)
    (x := 14044231375457426501658129563689579756905208515151888292673374011922995592033336239380143275269010397047860499230670438243362654630297713393969819844054859578780560487578351396618) (y := 19321063388144259800695072269126861377622357185838465407613382715459527504173055123778427952543804423392240533083590317426362860499114743414250672986616778881454040513748447036221) (dinv := 5524466829175464147186277644858642993028400662929740679188751404463977565426481416124080803773866379405462785600713637343157876485799453852250532862818720685387965659444687703912) row0_2
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row0_0 : Nat.Prime 1856628631719765581885353718557302211093655094384699522327873000756104008943119719068768502657772144867060143762779442652510825842065057570555484141771551322447765303934985230409663 := by
  apply elementary_prime_step 1266452548990657543529985276639138814118379615719327205746977951945121512102215378284258437504167605842604043488307862971587665681842938144367386565145766154572831887202112836789221 (a := 1856628631719765581885353718557302211093655094384699522327873000756104008943119719068768502657772144867060143762779442652510825842065057570555484141771551322447765303934985178741788) (b := 175774110750)
    (x := 853066908123793218427884277720305551910078670660582394884643327250175711785443386392516771391267189630750417321868428619262349503847613278980177698586883317937626604574256621489841) (y := 906289797935097754887726012478939339943302629302471395370986646630650981986152386703645195053573073128329203961711898046275256411504268309350967864104677862130124969589831230898235) (dinv := 1581720770769762191353279710206420001016233727674661782843329585515856034242233522084738442440722291584571457996055932759918492024274115515162270563412772512908627658643035461438641) row0_1
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row1_23 : Nat.Prime 6626329325960342003809 := by
  apply elementary_prime_step 1198620837753976343361 (a := 0) (b := 2778572028141004746489)
    (x := 3456623822843958975601) (y := 3713036958760070514724) (dinv := 1923606512825577850096) leaf193880269783
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row1_22 : Nat.Prime 23026863192759111295311539090516077921 := by
  apply elementary_prime_step 17025871204618646885223920765868547807 (a := 0) (b := 3858996231977519498796536733607002419)
    (x := 276378514313570585793457429013173693) (y := 4993241544978737168957282598859462019) (dinv := 22460085637488094995735237407563035145) row1_23
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row1_21 : Nat.Prime 141507136957795179634992861258099965861271909667 := by
  apply elementary_prime_step 3876931623351806321414891567778465314242124244 (a := 0) (b := 62487384037937709459719682307703262630293082631)
    (x := 122876160626905177203682391206673980263674124858) (y := 852385970809689139031938643271514252029150283) (dinv := 15885937711790383221926064196038095430827120333) row1_22
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row1_20 : Nat.Prime 6258265347118099350935009840682399594122298226727279941 := by
  apply elementary_prime_step 952057968137186080683446756094554780832506149711264886 (a := 0) (b := 2280226266968191785441925068060479792763808901107213276)
    (x := 5958935411222639834717417363868807581608704966358643184) (y := 4695355794937372773521641851382457588360892709510174045) (dinv := 2294060138721918733063826518346425609547146655962305330) row1_21
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row1_19 : Nat.Prime 694210373203776593463294874939245058607881136093249900459611902871 := by
  apply elementary_prime_step 149351172267765444321849558499596993066882046040393491431365104039 (a := 323547549134894388760422727841673902456927321339266399187357663398) (b := 505206250745739817844343260049364472788872112722271536813224675303)
    (x := 108329690983096502552361550526574982155590184958439168621593500076) (y := 615791730243028365418482441515073055522795566681159340974394553491) (dinv := 515443490988942056594416494506249560098859225338080454548233435103) row1_20
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row1_18 : Nat.Prime 12825536644939772564234372814502552239012237769344257885376522415909981 := by
  apply elementary_prime_step 10273637905695941150392280285761842331004637475252675611271992351798036 (a := 0) (b := 12355127502931749061727867103532852628906950803300010653932128432362752)
    (x := 2319604213606811126731374652678789617880219235806594240687906603811461) (y := 7811224405093835663053580327556830836012065421506721819285171247187768) (dinv := 7188212425471037512389749185096453453630589824821715844681916648632004) row1_19
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row1_17 : Nat.Prime 30618570364441103259640053266908531493706575545623009767065486600201455051937 := by
  apply elementary_prime_step 21446170273138121869568559041696296969915606186458722482172455459935323697838 (a := 0) (b := 21893526415218692879471540601286035392814366208143463597658087251049037831768)
    (x := 19221214708439490752896392473885064494927516627885146123631400951333299829609) (y := 27405654114553087741885843629248764412216434319239832586172126847600021099369) (dinv := 3869818808981755833438828921917890918898078389036403514050881047006098700579) row1_18
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row1_16 : Nat.Prime 5878765509972691825850890227246438046786926112516300596902028575888644298439937 := by
  apply elementary_prime_step 1057532056497288518506027046281158619045405700154414719666988288030821893621617 (a := 0) (b := 1)
    (x := 2757855166659544247442196062840426127474064936399129624000215181340040589246424) (y := 5177428434250047789918818039671073703719973185950298834875103009554416019413356) (dinv := 5007837286273033777576684267654373150966640762513885693657283601682919217189576) row1_17
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row1_15 : Nat.Prime 73084812819980504778978267305127717797655605783163956379775912314970413482143334329 := by
  apply elementary_prime_step 1242840256740024909757989607828370911085497185388704110465152795203671605959668090 (a := 0) (b := 1)
    (x := 25148008275439214596394134172941902247289044675500218686647221479665011189247619995) (y := 36782629224918345001843972886571937739422838414735350619883497157453223293346045813) (dinv := 21654759354068297712289856979297101569675735046863394482896566611843085476190617579) row1_16
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row1_14 : Nat.Prime 174110055773272583966633370056428156459928909639760028236258516323322760632858239343332960347 := by
  apply elementary_prime_step 37637117492172253310861068470543289212699267536824609273244096835317656572256951674625413335 (a := 0) (b := 45996468274066677427848348414129533580830667411765008590695835707813275282960544006824338610)
    (x := 77004510517287846042167064185567977489594329917500773567659212578898278024642902746072100838) (y := 2736696906417687385828282073810545084368946819335933810906710985346690574860915527574249938) (dinv := 106665556880702314671366485196718884855108844405626339157774915293129774298883801640818568352) row1_15
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row1_13 : Nat.Prime 40562919131467742677706982361024748465067349154455319189720678432247007007263561817221248029948426225144323 := by
  apply elementary_prime_step 14201534377509566540951015163289953622914838192562752879912185585738988420801492418854052086042974904448389 (a := 40562919131467742677706982361024748465067349154455319189720678432247006800485882708893219329754407011832323) (b := 36191251243309190333816863458093815778056469479424000)
    (x := 38187467638432542850705740774066764149027037370127850566948266556842470402080867498570461980986855104113912) (y := 39476139154631098679806151659761899505697213634331908395915612817934886168788136845499168676968903153238729) (dinv := 22398196705293769196414199742457355593549596423104908317414030129651825910041122711287916537638243563280742) row1_14
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row1_12 : Nat.Prime 6957067948995426949881557665686437683489096255528095160349269134741399770596138427322134347861799240415225081367 := by
  apply elementary_prime_step 6148677840926903512884291360490813322479440182669915476076291718886558676859719136277288284924666469749279426614 (a := 6957067948995426949881557665686437683489096255528095160349269134741399770596138427322134282860087258358129913367) (b := 6378745995050415640528904257536000)
    (x := 5110684573230987280641188531725685506486161049133573008127352863310740444262886856932683695968275276514939248066) (y := 2746923003394874363271171164907597987046406282242977875188183804524890745847991213010364552079962852593094428319) (dinv := 973808466932824408392829505827763330904585902332237392618717547945683098113717645622065072826943065074568373966) row1_13
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row1_11 : Nat.Prime 18012412442453029002826293202633107764005632822358936145852282868190304108579594791363117880699127959441571150020746211 := by
  apply elementary_prime_step 5665526939206237972825034633795894249053808451233063344310371971391446940581714799650710615520147121381350607194261475 (a := 18012412442453029002826293202633107764005632822358936145852282868190304108579594791363117880699127959441571146629651427) (b := 18012412442453029002826293202633107764005632822358936145852282868190304108579594791363117880699127959441493163883633635)
    (x := 16999002140761781877565281304322893208404850233592879723029068811324173372797986320865428366005012350691326195664650008) (y := 3368423380071782915227417179796826203045311012756876597738080496234239980366226155582451227416091391878975458486985463) (dinv := 5286990793206627150877939607611486898349534025201480477911953426898467999912414532556788061094587501109442655947454047) row1_12
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row1_10 : Nat.Prime 542750011715994669913161866781740803145017728203319463946820989030290916169167252774601346558720376980995080998880841659941 := by
  apply elementary_prime_step 363503888872680369706817080201851832463987284171739244615436125514495626277746812957381264790886233954726031295174855098067 (a := 542750011715994669913161866781740803145017728203319463946820989030290916169167252774601346558720376980995080998877450565157) (b := 542750011715994669913161866781740803145017728203319463946820989030290916169167252774601346558720376980995080920894704547365)
    (x := 122508253031149080159906780487927883589796990274860980002744886128733136874676691782046980530033335661463297503822761547540) (y := 491417667356675344195995753149849549138465002492598057809473092817324771405116430006323318724729629483860429880694932188064) (dinv := 218977805191022111243086492698467080481302957600272828871943720814862503125158056255126866500483171683166895142016917294950) row1_11
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row1_9 : Nat.Prime 1241812026806195804761314351196622957595800562129194933510326420752205341234388163053496620754112115736291615898866085924889877 := by
  apply elementary_prime_step 1121853513476241007593488532237811761517699789878049073346475173447829956835630757229523866283304015707440829448692638287675538 (a := 1241812026806195804761314351196622957595800562129194933510326420752205341234388163053496620754112115736291613550588130365465877) (b := 1241812026806195804761314351196622957595800562129194933510326420752205341234388163053496620754112114351218213822779580092441877)
    (x := 1058144206555452877816792931390683826734422116429224274763692296740042874247479339018392884995788732870369882494362547975088730) (y := 995344507443116767132638461873193400319166038779037293599040387312261192682968200886510637513913382421284708398225125100926984) (dinv := 655176740207084784776236450882476042790671950716578162668112676102249910715372681507613914248929223716676544627132137189443912) row1_10
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row1_8 : Nat.Prime 1266066996243376196305660547915104247883856258257255712228470635045176911738431655652649767945495244924989798337692240905786436545329947 := by
  apply elementary_prime_step 614787066852695036710739237271526649534010556153398578083667792972347899194766584742930622770293319310875788458482046440268918047090005 (a := 1266066996243376196305660547915104247883856258257255712228470635045176911738431655652649767945495244924989798337627239193804379450161947) (b := 6378745995050415640528904257536000)
    (x := 710239413099970658569870169028918312544943993473390452782771574978643953474222654709703299950284400574069691183384678796817511355454883) (y := 525771246022604746245859632278097934200726074721519978552842677268076517169684941655164952883882867286251006746396958007113305752595612) (dinv := 307749591070921081212694626397472477003784364282610857295225544505975549776047595547002762274041715152713096396425664788342825684363621) row1_9
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row1_7 : Nat.Prime 7531832560651844991822374599546955170661060880372414232047171807883753284707960547454522635859979953796949848368044222073609488846266744707 := by
  apply elementary_prime_step 3837498923365608125677077276553390909293672699591207042227063539789197161659028410335272445935249179738453864216582858886707631259828208007 (a := 7099218286957649110078303226426239594794460680889758554653408550185147126325362352612352258948436799925672157322325009505044561417772239965) (b := 2450332907753001107130947001301882189876258157035768024283294318639159967938578008269806252658924214043367316875607213642742779266693744933)
    (x := 6581407428298971936952036466399826757097451057980526930274039098310893617138733752143932575840403844694145115067430831438755229807949859615) (y := 3444032256707509589656820911972212733182850702303192988754705255633327406650795270325021086462726063822442538221009883685179236051975147307) (dinv := 3399244603607546118735802388087901726834487778331600712383851214835649814477644801854593327800674407351555973445347557247085430316854877302) row1_8
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row1_6 : Nat.Prime 940379464397082659272597067792415939759239888862854840518268304851746212633456879114028394119166034462136817454475884279743050608278052590699581688689 := by
  apply elementary_prime_step 279770105480395098542846602011620444808097230886450380691139477112608993759839859340389059762650402074336976044212417276724884611503319256687985118275 (a := 0) (b := 678299644462121327723197192786845268030172150169087344960751362714390499792151294348313027968299715220923477518546039984066025042103697124086872062668)
    (x := 937362062152958770293164063719144357311311916724515020573727347921594812356637173442185238909216755687850960570744854594601304650839978281166782686931) (y := 642964068855443281074676262504003268200246946843123314857744379082997251885583059941779574697461732100062694253394725418560330369521848840580590118277) (dinv := 370336531546925475069016110248983415247321670797481716235031431190506012881144295918884899858863505828512542499302049951177309750156312329446626513721) row1_7
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row1_5 : Nat.Prime 94978325904105348586532303847034009915683228775148338892345098790026367475963724753506384018628383642505251317354432184145854618643897460957701941341881 := by
  apply elementary_prime_step 40983473203751031178227159307612392601487609946213857378087664796607628103035600581093236315750931604897899121967719322041310287577786615508597598073357 (a := 77163675106243454256058433864875959917938200303251503271967477807537181608753107808923469402698409518164791690481915124941451973456623522635376281966073) (b := 57841195581719794922235009878626639623897646107777483056152519772070595386486723629743056030382933188017647914639997063707798125811505399424556746069947)
    (x := 71433881192542795461488750147991496376921457614515979170354143336182819174820817721256114035891297709069635110509149787362985462627428681698894471562819) (y := 10504111294471516222269529688922442646696526111486117364219757390289068816910435977365269294278244916390115107485635827678964328425196023022667595213261) (dinv := 29382385842532238815117515387366463816670099621949125958118448975806097349446078149486217031464396028717755726019662740783648709129977267677895399535246) row1_6
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row1_4 : Nat.Prime 379913303616421394346129215388136039662732915100593355569380395160105469903824058940004568499698762893679870778322464480367031488991218142424896146936111 := by
  apply elementary_prime_step 148911708411577273396893278569571059734107291158286900738447409338327533523548842146243739838138464592485216943206886574407050094199227025720822603560304 (a := 295589543205546062157901423053065711550282844895539474788864046186758667263191371074634391434967826001218097256633497681527430958508093058111388605363603) (b := 166935960001450481160583322071338847268690314173774830352040619920236498801159611879709023928928155615473474721731106430553417499014975805694917141955432)
    (x := 375123226162240901393873301586865895021139213382221719389924086034272541149388192392004642949761536869901110213944240881286823044758930979850241036869411) (y := 222784036796256245382558775162166190775376493682540312875525992898679080547647779054876989344696997001328077857537206185905384073185108322627168196290927) (dinv := 18121274569280796584579694119000117645459147031456826036857999674549192227804576279944787223762031025244932736555654797568113815297098049613746358479458) row1_5
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row1_3 : Nat.Prime 72082503040988904230686999973435911340932338245993763276036043292641039835697095319733717413492000272472969672520039294747756493195677673842223525531715030786853 := by
  apply elementary_prime_step 32452769006281737922926518707002374534884135899138412714232899413878961882127788887803530136191415043751873259644936753295624687582667325408739544071679219582373 (a := 2352859840512) (b := 9313088667771265162065742014111274214714764238694845899534077803612271321541404437348550728907243849588969386830499978249541475325759785296422829104055014247345)
    (x := 15579558937186493560237948285754200236190720976967122944507382869550125348419659131110486675208225016900550113363077767544193276904053412606868304131032417332570) (y := 55016907946914928058655748837145020651252411561996047225748058378778584335905548710090431726592309675578661748007869591019332832510165548272749580717885352159445) (dinv := 9299892646102390183887999220229487569660238768614507748559628723404239021471364957203333252622297455581400487997902000003362596816906701933994746930396653348553) row1_4
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row1_2 : Nat.Prime 27098335780714163711963317335013629329953398578507665397176609935219009310632787529215748401259214846552916524188191566477180009878561652480281772599127690097579966031 := by
  apply elementary_prime_step 21482239592043686567226524126673346527980622654804258029624708791214540542024846792384620615670543884292675258076121208613082736532171303612493008311203430638764662121 (a := 4410771509939767886490114517025974329730413541586928354244125029846802880501906052906405261378165368402020167446426896885200363270681591433215038401041554200629719807) (b := 22649776696709958932547250905416302440796040797943315328672856775001370446089144992833396979466582453867987886473528423446509194019486421426827201520197100749402869938)
    (x := 20151865292809851950340064757312851961646332916161893960088761593945146358152488903740316118928958034765391399640812199236769800466923219622601313902855774197570793665) (y := 26780289206769334947588785894159596927378558737195483887088394325035952149474055273420790788109765127302812255956775463839938557787925018165235521548066991990621789762) (dinv := 26606395680167234706395462008756487527948472696640759013159382019846568327823806761805260716509518896168534804028385739173630167776114498963524976972691557601445863545) row1_3
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row1_1 : Nat.Prime 504581174112815496128148955021954408234731014056279670069952418222503660492473991089322073634021296948321405546165948672346327386879714383989974532823546059629739343061005901 := by
  apply elementary_prime_step 77892052786977577486956579013028045909800118370962833511653885576331932324284551471688554648367763062359363087006181679129914722299779562134163233036868888886635648890242049 (a := 368979741884967271445492543201167343261856441120988396268546750100894237704913654438124105195367352676152760684617055213738101879548674990633817790131531229365243069485232981) (b := 357657136345301174505809154540079546927282125339600895021470506997102373259097873724632363509922789433384013906785157801766083264827124428963849379254689647316023294229435680)
    (x := 499769925263041284847014942460542371455075424639875285956122359719315916013834668455255297472492362668626486799228317106343588492217115403989749757458540171943305284060532037) (y := 277238302918660538813364680477546334761905294872864164228757967614137040727616974080267906796915051256933146154373640849814472185960017334660699906414862924246423625578763707) (dinv := 339928589325494208949049243944383267990285371738658007507693935209866988699795366283536704877965171917940836096385000737633959852663873375953297411609454437262071827828404953) row1_2
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row1_0 : Nat.Prime 1856628631719765581885353718557302211093655094384699522327873000756104008943119719068768502657772144867060143762779442652510825842065057570555484141771551322447765303934985230409681 := by
  apply elementary_prime_step 712727719850203681496944282888472292517552593315331721620998225988441571849128597740761331901513423500387701488302431479289036610151656820859016771964759146541245800670821270880990 (a := 1725101797491422528598167415661716773019075042668962782668887989481450530344571231188952696099693356237348494002781330713971776138356105354618817611949939077847341494827076422511389) (b := 1712912905523927332045226045309228969727368623565205337957947683463648294634164365217295403781224809553105498076481453682781073352817049865606432408726108347306152493625253106792294)
    (x := 547277000105065948025510386607234404875171248277490258596717459598961667335566011746218750406071786878260150776035615368900078545463025138975553402020803305253990484202951010299593) (y := 832663482829834113120672240923090276097847900364109831590905469717539801613083015202342373609817520141224024338003221274441833725316767823846153881822260857856189185777599738758230) (dinv := 708737013419477501198875395543698394371999399005299893646898499659610736869652611663268450229026287072827034271118604753752279535916452657167750532003664334643799837552168306363910) row1_1
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row2_21 : Nat.Prime 6238972734612863822452591 := by
  apply elementary_prime_step 2199786137719235928450587 (a := 0) (b := 2526832461989517000718003)
    (x := 91081550923969103507750) (y := 2828345483795876619040119) (dinv := 3114838461624273661712612) leaf2468552639371267
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row2_20 : Nat.Prime 1191592859001903826563390763420581969343 := by
  apply elementary_prime_step 553363384716453880241423930242295204271 (a := 0) (b := 214898340425538377476861888978681094177)
    (x := 673448225359780239992200798821416637703) (y := 745571027988979018843869142293074998730) (dinv := 1153697676250048753847093473424513075257) row2_21
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row2_19 : Nat.Prime 125726345992600173951046043290050599193294534529 := by
  apply elementary_prime_step 119723515817981315901483771255839780777656474272 (a := 0) (b := 61650208891545278236621189543540283256270335411)
    (x := 70441346076715949182036230913092292601156750349) (y := 56179418630002904868370295400415103329635740011) (dinv := 77362284108192795463367228905794770053731900038) row2_20
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row2_18 : Nat.Prime 23636553046608832702796659018425210902012612476883 := by
  apply elementary_prime_step 22408021109379548932427134163614576549999768223298 (a := 20972292471872396758322013398938553961003217243935) (b := 21953676836027957779986154834123330505468343193429)
    (x := 799720335841557949093040171213980573566913466801) (y := 10671248017825389132164009494206820680392026815398) (dinv := 23370565549886722523018762192434165352849861624270) row2_19
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row2_17 : Nat.Prime 55144078257738406695624605457398806788934339093245667 := by
  apply elementary_prime_step 18394068055618357295756181575787185577869386187494017 (a := 55144078257738406488846926349070778088740319879933667) (b := 18952827014429216361807741999304991010877869613821667)
    (x := 11195630589493061315256007668966050366971673913283394) (y := 34042574822257148251398929747231481753665077644049691) (dinv := 18135976954886285774682330187086432031742792462529461) row2_18
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row2_16 : Nat.Prime 630462246720723203751076114151902298556601010271354929641 := by
  apply elementary_prime_step 474642188439448697039889030833474938106865484451661130119 (a := 0) (b := 290964100090979395117432850484300132653140314404084368541)
    (x := 278636092708980655409066807000370833710487175776043224408) (y := 356262054053988159185142039105148393369558724552420451747) (dinv := 541486923218692953281784815110565859284956972022972975441) row2_17
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row2_15 : Nat.Prime 116672559713564362227231883097341059984835654901680526049054512227 := by
  apply elementary_prime_step 75106701683567077505060802109212920422604165455441322217816384138 (a := 0) (b := 53338516753376290338677724777787313230934108054147222010184531016)
    (x := 113864828237930091632981429156023427757905964258645993421365711001) (y := 51626816728817340723678246428083018027640404298564606585515484036) (dinv := 82692557477223698195420788533103915386227477698274105744331664815) row2_16
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row2_14 : Nat.Prime 45483163988497076713215168379135049071505579127656362893021760823719507 := by
  apply elementary_prime_step 17773765243790589967409484126692197891034919689565515422197847097460721 (a := 0) (b := 45483163988497076713215168379135049071505579127656362893021760823719506)
    (x := 13079762764862271538560239713171842377856564342251378175476163662901394) (y := 40361574932630558913748785055128915367432470117052206042601935703746074) (dinv := 23583862808850336073518976196588543963002892881007002981566838945632337) row2_15
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row2_13 : Nat.Prime 73639349836185497916994586088303563140519278025828559988248564838287802316970750026153 := by
  apply elementary_prime_step 58019830391994990413486909998473626030246530407314691947186406743045145886728499776506 (a := 36606478620262563817738849042197100371794061977882332781746347643060424470812835544997) (b := 42610031300549738011239978795261193531725841378141274753055657579017596998074002369186)
    (x := 42783465772409767224161895374666233688215613973115153373750574687772866220544700742424) (y := 26325936794381352282578435615413959758868610638818442060733136895572130335895683076778) (dinv := 71203138031643112983013051117519820790942713814074321925454644686341174692088929353560) row2_14
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row2_12 : Nat.Prime 264766600368513148485658184551191046093580038172814783573304011621418878163281727604983951649 := by
  apply elementary_prime_step 118233224049317218682041617838324418010469785571257267295989360117050960388742491741066099095 (a := 157460510058226456515876134452459239932461315236884845183573137592294625368266717422227828826) (b := 0)
    (x := 194580527269363924112003955281627517096604597191004937528378862887847107672657925362618708338) (y := 165745813083867344532902251408170917803765657626761625091211532015515473866894522399692930831) (dinv := 28783475958750777073311891729093976525290146949331404434680915969184203424019435645024888088) row2_13
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row2_11 : Nat.Prime 1977699431551004590259540147513615505352856364822007697656660339495915546573013029800900154215999057889 := by
  apply elementary_prime_step 241271107113411107512526833788763889809422499613344337275735101391980172247287942604485999538104298743 (a := 1163694294626268000682984819317129176616920392058015723833783862500447732745438958168329995232451092492) (b := 0)
    (x := 530087807180563955364925179069086262667493844808573004493327457169560746296001322823673731119594869125) (y := 791448417717539952925177192393459913349133652316211166428153547920424696270218566219940613239651788233) (dinv := 1729826208444382029611473478878669652367476043660685807237123193275925530331110718023857669806301077942) row2_12
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row2_10 : Nat.Prime 408634863649344210551227294918062695539647113502426157101284995542584048810504558239089576274633037455988701763677 := by
  apply elementary_prime_step 297860355315028034658844554441149837994654248435330839574520886127871091940787007858134013228260344312651155437336 (a := 349699909618805109529779552886104202705134143092853080799201483044376098180056144476826729100606570039801755784861) (b := 0)
    (x := 120734645102839692957126313652727878794731837546205786862905325927114820861895379125843809506065281396363159773950) (y := 53170140222997711132147887907452103315852035006703633763178609594866164636298701654821880552643084314235356902464) (dinv := 393901125141709435295865359410073072331018870900032888025764117418032061152892454798523864481126420601941965268973) row2_11
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row2_9 : Nat.Prime 11305174383865908279485165057340909766181279555287306749233015713447384376887170399971755441435007877314563922621753557963693 := by
  apply elementary_prime_step 5032662671927002485895359237430693547252296986224667959961755912958958131959612721661067518851885914937795181538911075186293 (a := 0) (b := 7935332796224655883317370680607599077596108046134771247170291725268394463702493919416295173184345390572655209148505038709168)
    (x := 9395872173325803194909833132871462020934016573746029319299546976100932409315092513880795885820859519772743738529826408760176) (y := 8678509824685016913095304167384450481547590357285041010618278355716813419425043333453515025480392044602603242466758072096231) (dinv := 1674840649461616041405209638124579224619448823005526925812298624214427315094395614810630435768149315157713173721741267846473) row2_10
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row2_8 : Nat.Prime 1040076043315663561712635185275363698488677719086432220929437447308190127914911300498772551581332130530648810732103788937669989 := by
  apply elementary_prime_step 625632758107606983185598762209208537626447164427577650107500682813717878510707213129326988646784646496786754537565233814054906 (a := 51667875) (b := 923906253510127302114457079002600613829027598196954043437414840974310066385188239058463825666531582140522222508577536350565883)
    (x := 195839932531369877277288780280731255132858495272066839293196337571629140371752792623545309455303107464797171512945647933801031) (y := 163425146433533535326744793759925412908838982705262462175536084725178972429704989102638798581024800658120961472396244168808230) (dinv := 719738256590274093019484599684547133771729454625690362329747558961804691743600753269519906603620899347632528561543105551347462) row2_9
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row2_7 : Nat.Prime 3640266151604822465994223148463772944710372016802512773253031065525110085159195771250156620084204451847713976070182486070546342241 := by
  apply elementary_prime_step 788678367519584714021647611853545810902201908201795424851898662622564485637008710660373648106365212821244018092394954457239347762 (a := 3133157748088244580237996566336650328575855439596952969541709749981143367778332916215446700505876614502327203969813036775718380805) (b := 2965632420025304984630692751095434209727217261378207960589055604680151005805310931076356578572900864748926625192287012427716263324)
    (x := 807347284356508365259385275691887991358052745265260729708521891376696433075501220565217301076187812030731935084004442637010725178) (y := 3467746828046173729148881012680004888803149215542060462080346918264871099772453776921034023069392085496268946983457316356053822981) (dinv := 2815950076393925541034872249531324117172259014507703267899662850089286829268809853557120289128806798925692154073956571436379437269) row2_8
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row2_6 : Nat.Prime 618845245772819819219017935238841400600763242856427171453015281139220783023459947114556869009891690550840563489094433531891350334469 := by
  apply elementary_prime_step 232708504475402923511222200287217559231622093130561664941884773505781190597503105946556760911713434849995475770218072393918386529343 (a := 511896239266434637074074919044472270839000216027702363776213710620506634510829990630736214380888332348865064534093919657436929525755) (b := 0)
    (x := 29374698454222181331237082548953434165490833845816904836463985752906757185065494577884621047660221582106842956768540167131119832966) (y := 100323684631339799810547923373359351491787994016721999320381463592475954594957565956451750379079752228637219241933831427273942940792) (dinv := 282685371259813614073273213570828417859940864721032383807307247939931854383572484436323270847695005724926407005797088297332069965056) row2_7
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row2_5 : Nat.Prime 49753301224397395005751384939397132084099562435928175303308069557750230533145573972652008209839147760101450104547467609102548576611538261 := by
  apply elementary_prime_step 38874824792586863674508091150539672784349949970886218160823391149328621403566044952078610642646085070512519071395235617669519695539700630 (a := 206777679108328028700194019213312000) (b := 23358976147392495420976355439777575778897762201518744775302306416434107295708594302434993653824909033986289594143129950172660742042398154)
    (x := 38242507125376921566760599559125576367480912638851873702640159490053482499722770236174249182947642699555257587002387064401497374121047563) (y := 36706859132796764104096912354033620753618790863520895282922574551289018192917977834759858911751154836213810482426003663108182431827078529) (dinv := 20614608016256104923761179762536469010897626259956129349449715927863587004859979403126234433750340622980465457964458810207168260224331176) row2_6
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row2_4 : Nat.Prime 1108008953712102226224388681932085555943690217322304183767013604227201543187075494719023890063007511735724005414168185991471251281065801083172183 := by
  apply elementary_prime_step 429641846232219032999196403932561301746541158645561439398606822276551311958940831700136471954133071613595183379766209932967561391614412449309111 (a := 0) (b := 841162203528785556710841076401452822023015601624576574368844226105390033014872600601069085213960452795033415365447867623405106261066730920180337)
    (x := 958567740153715942815088197874778842443499262290220360448242400096177005741663102937569627038440955127739504333865343288299187886910877564711770) (y := 603997075918098638246608405093208032444792377327123033238824953166276273668694826577494222345930412581683252658014204646438715877322088706853681) (dinv := 492593015866049884825794640535697837291660614782330220373954456877561496855102678024436775799378676464986020935754868345765416115116497228217617) row2_5
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row2_3 : Nat.Prime 47347438610025552331020577156321879976585770366616702380732025335836776343822324492034009650201410591516192616364898301079270438237701574856337417269 := by
  apply elementary_prime_step 10458245734192187671540012900992048556521992525659405009524725614134982819511886623651320809106154847020058225220515052735933716877652835999357687212 (a := 15960695921550428113020038767756966923846844739344047608845527270457530110829003073846954935518957448886936014265968379043054369519193714293743053322) (b := 22170491313596138848966659058670476091257015363276448879669259816338363225816746652151539088593164303642431035622255204106352267246066231800984054742)
    (x := 27984276386184930590042757049116065435836010415467128557843224291126566504657957239494089761425772619549676044590549760154708112385425974189663504043) (y := 35813427333673860889964735202318421804108591256982431301213553518473156318374244385746932822800890874950246568760070874958513477830215415776219577921) (dinv := 23190811426683413294274922695397147711189457484030171034789785148486409221897870826438270180200922668231275323948213491404237790788056992072572776805) row2_4
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row2_2 : Nat.Prime 22097177738628030872340692082973656211999847274868560991397903162349051700496659738086932907438651257028350098378617311453284100595764872212200742363089459332301233 := by
  apply elementary_prime_step 12488866679218312043130825057315446371416297828225153991135627730379516328034090383215519164834585966977144614085262144605604966038456166162884682728744200173716923 (a := 1) (b := 0)
    (x := 8012516119069462652975325252714914351527575934046624190445058350314407851025909105152468866555786349046468566551540959091008111315022341519023488788208128275663283) (y := 20829756634883636613171983932383532712455648927730784385525803274798134334755716503743179133138413836693312274900478654594332011999805933435807758331079812109755580) (dinv := 16572883303971023154255519062230242158999885456151420743548427371761788775372494803565199680578988442771262573783962983589963075446823654159150556772317094499225925) row2_3
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row2_1 : Nat.Prime 21924455105744548278702380862242743066420120855244848698414947519054639171299076781275681123232160225979475807094538848218867383867581689611899009860203312146726477864660482001 := by
  apply elementary_prime_step 19372966547363535281363517001426381469217988632581653437150872425522859917009761717179630144916611385010184417460420200102766953659693171919536093479097378127038980982530618427 (a := 17311934525489924807138192322532484167856111038082637145104183019719216893353453531374036521822356813857147585463367265255784800895627909730126226513297109648656181144169548387) (b := 0)
    (x := 5016395300998086967737203558678161130909240065129446888507269966029876839674143135075337364936511848220729590217596493674541845253889321128711541407218156974549127038176920252) (y := 1545253029664845838636539718703499550002964647976593136205574675305834299551311331790441602067735670341872013357708572446691608736956016096142058426698961696288673480532400823) (dinv := 9707325530660410948841031826633871399923047188640880302256441850586207594211493970049716875118395534190967519111111342386721620466229955478287274309824091775770668393013360722) row2_2
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row2_0 : Nat.Prime 1856628631719765581885353718557302211093655094384699522327873000756104008943119719068768502657772144867060143762779442652510825842065057570555484141771551322447765303934985230409891 := by
  apply elementary_prime_step 1835717856346462614989424324350083625886406831508816881761742780469257294616220764786881591561003121016197132230910722146051552725286121698488073006995614202216002799899725393851386 (a := 1856628631719765581885353718557302211093655094384699522327873000756104008943119719068768502657772144867060143762779442652510825842065057570555484141771551322382763591952928135241891) (b := 1856628631719765581885353718557302211093655094384699522327873000756104008943119719068768502657772144867060143762779442652510825842065057570555484135392805327397349663406080972873891)
    (x := 1392517362135083859750302004788024242834313096316208192326617223347390898257510783635708196556342288956142113916440424411354991887406245219189702627524536599519085378578534973906136) (y := 600585002000532674939387570666433539168750128413814992109202066465826446468811435057613236811927243840544831950394780537230033769748316106658085283860221426100299034739211951133311) (dinv := 1336628866956436009937763419876319810025596603654193364958160908383893652728566757167752405682392064149810903611048195444306622722238508014749605078708614627474919891563907805370314) row2_1
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row3_25 : Nat.Prime 846264317661448380353808073 := by
  apply elementary_prime_step 491384156079892885740291116 (a := 0) (b := 1)
    (x := 834206802830289568957226298) (y := 122582034972984696197713046) (dinv := 532833088897948980222768046) leaf1086481286596567
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row3_24 : Nat.Prime 957971207592760394553144492811 := by
  apply elementary_prime_step 658948639625070382751269244498 (a := 0) (b := 957971207592760394553144492810)
    (x := 840236144887256378420556452408) (y := 84819157021033031743657067277) (dinv := 390284566056309790373503311886) row3_25
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row3_23 : Nat.Prime 2214389420451275355801452151831532716487 := by
  apply elementary_prime_step 1078839669759186513793348513521368604058 (a := 0) (b := 2214389420451275355801452151831532716486)
    (x := 1269085137913699582080196317285056279133) (y := 825579192890026495006891094127159570592) (dinv := 2132374997471598490771768738800735208469) row3_24
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row3_22 : Nat.Prime 806037749044264229512954634853924979582579 := by
  apply elementary_prime_step 413367418681445289397070913906951654246347 (a := 0) (b := 806037749044264229512954634853924979582578)
    (x := 171416133696473272680176228548808302676022) (y := 368812337681749533405219296948025329988168) (dinv := 507505249398240440804452918241360172329772) row3_23
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row3_21 : Nat.Prime 113977250427369296956643983321302030788354598709019 := by
  apply elementary_prime_step 10509059144754117484344265473329489329764587909629 (a := 113977250427369296956643983321302030788354448181019) (b := 629407744000)
    (x := 108858125715069926563041107176104456976425721977673) (y := 60286028940043987119780935939102329239359803891444) (dinv := 83896521577775892203138306038856114052399077105339) row3_22
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row3_20 : Nat.Prime 605666416066714372848306703439245578767855815202014281569546143 := by
  apply elementary_prime_step 234045575086625355922685386570661507027088029146468582886178880 (a := 605666416066714372848306703439245578767855812853736326010122143) (b := 605666416066714372848306703439245577382782413125927775737098143)
    (x := 304189820388531364305608817098079221710724522529914189627169996) (y := 589347620438471566264118865268281234418157859825308940735676676) (dinv := 403739076012656034858835680826698506782216881352997617820440630) row3_21
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row3_19 : Nat.Prime 1465150880430584494704929490609528886846167942839777546833028077310264687 := by
  apply elementary_prime_step 1023875208725831384166018709486673449609258271838818495585998328495713854 (a := 753728870998024433392498848753996277072509457461516494756376773215558475) (b := 818208123259202621502569543235212147107092210223651630001487980098653839)
    (x := 1389367423734300447863636039275348105684138789108372164521163326773235743) (y := 1249133991925646086732967690920800601238564624094063529074198641624389264) (dinv := 1271426366891084508087959186546740175282859040347311844019611155909467685) row3_20
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row3_18 : Nat.Prime 4818212246122980754759554866169892273071090427074408908073249111062173817036994077 := by
  apply elementary_prime_step 183792411521695109673669681142035581079858724474328824945305743765661676581891204 (a := 51667875) (b := 701973925625948852501921363885373127171532734047919373321736809057226613561333090)
    (x := 4205056773832434592151861293861293639704761876117699708721172638409081223795465755) (y := 891049492239123194472871832304329648637883119626304057529244112409325593060937010) (dinv := 807014792201830279516815292982760955539514997157202164526835541446178905699649320) row3_19
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row3_17 : Nat.Prime 9967575461841036685427778998136019801978339396237919263661128495337657077555115651814260183233 := by
  apply elementary_prime_step 6037124038714272826154264006919989642291740129159082893792057487953673859186996897470709969931 (a := 1) (b := 0)
    (x := 3588848506537627349024641688161384366429247806253330305906932591213463242060228003612511806896) (y := 2383478474205286823568904914653377048195394932489941040723739486493864262585967595949518102307) (dinv := 7475681596380777514070834248602014851483754547178439447745846371503242808166336738860695137425) row3_18
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row3_16 : Nat.Prime 10884592404330412060487134665964533623760346620697610414742840847488112006699799610544812981992981 := by
  apply elementary_prime_step 5465481421960848108592136624257688081485258070407073949696984192298748036620345225885393539684189 (a := 1691708105925567707859081915115607642553631389172351791462856590300948874329861146341591697111622) (b := 10591507885812813955055449093540761393939771705222599033259859728375614945350581049183175999722225)
    (x := 2270895567303868732932616746308375911544985254577419813722968450398738131948712161611466618810726) (y := 7649798197665244231005550614380316226745478300061939767588197644022413459063374803443926513486313) (dinv := 627314321379182318152363156146738184735085241404382102398950288048862962282131604831816816289562) row3_17
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row3_15 : Nat.Prime 3395886367952781807111622391116766691509854145707357481912507563882929279181364080620777946689412589618681 := by
  apply elementary_prime_step 3151493569541935694764273925915517273381958211411586021723835769669499594781304308531897317279266128457298 (a := 1183625521220358002333896108270000893982807402241681237146420647690096467325346027489114243025359562811808) (b := 1090605954203969565239928009424266907928811196696529222184731186496811288384817927934702834268818829929421)
    (x := 3080120988770276535709544709010028360992359202702630596339543034615284194499057312069613443618833261187955) (y := 2745555804880522033615738270229759625182247103347756845336636712728323499548387902171836267993137435028192) (dinv := 2848649998562206214177706693123480618307353900425785037676069468572143885544297276458338985782528617972554) row3_16
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row3_14 : Nat.Prime 1008578251281976196712151850161679707378426681275085171750944218698185872461053529401929740371229917524078881 := by
  apply elementary_prime_step 74981573373596975253523585416938080128354554376667117919273205595215600743421989532224073688994668425078044 (a := 1008578251281976196712151850161679707378426681275085171750944218698185872461053529401929740371229914132984097) (b := 1008578251281976196712151850161679707378426681275085171750944218698185872461053529401929740371151931386966305)
    (x := 948214753228946321404539046076097354073275353754904727374967626175252400337504247782688331986290661127531468) (y := 561406446697289453660890740737577361059270693984051421309112181667263841025669656477345613239169170620424893) (dinv := 155891483666625270647029010220719223665397229158026809272812090767673486983778227751979357656872079409093771) row3_15
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row3_13 : Nat.Prime 451843056574325336127044028872432508905535153211238156908504999975604721220294932224740187944529849714403187781 := by
  apply elementary_prime_step 428594802826696176803409994286501417425142802051151778078092130011104956680743134267570895403541341685684117364 (a := 51667875) (b := 128053296742996118396897462192682520844614183735051452910078480031289019102003653637097580359964298628075896082)
    (x := 177465260784084054390260494278215357675101894249560393044788196248619669167800009137385404686843468908732387747) (y := 117065152897008211535194379293646184138023704444452609752910505353081897135736617063645776513103792220948122801) (dinv := 362534036955444649029196719513565544470419814714513068895822953988199814617064261033023875909616445564433281495) row3_14
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row3_12 : Nat.Prime 4066587509168928025143396259851892580149816378901143412054857558596791949712413318799413674946444918401148339839 := by
  apply elementary_prime_step 1813082088005850866120249267022235860800596092977335832220249010735248118252776017943396552760940592505119121737 (a := 3852632939721300261391197661127303538858134262237707712564540014297910082016497864773493949645137412953064379022) (b := 1024348994438881150520703979684950860984368940309976828574097871046618908990289248788409863479930275900805761131)
    (x := 3500894321721006102104955131542907824061893150448422933766389742783292458778272685084133856415905580161442092427) (y := 3950679931186168763223267162968523438592160427343054505002178305703753357337304476445071372089906163484204590502) (dinv := 2999222414251952778232263115431226330480156569842765871339974036842766365215035951449840013631648860436841311323) row3_13
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row3_11 : Nat.Prime 918381856720674029486284037739912012730713931745518623604840043517402885346467225781382611181174998709784478200320201 := by
  apply elementary_prime_step 348226563365495277939237205070471031153942497967377578331834467711214662490797531455812092711065528721028836610945215 (a := 183322943411826361515066301032101336201581049298217034660076904751357138005168836909911548220431802284455094597750613) (b := 897172058501361617890563202290195885072900395394227742835603765269368334329164941268090176475494267039783044904377700)
    (x := 886211008390564600117703609530054988780773468063708437468967056361939964826601580978580562850137169002820226743670858) (y := 611611804446588009635429573165647682754519032176447588850686615631168121256677950679309132103414044445628742118827260) (dinv := 887054195997204490643480922277917895532934522184495946400895327174158200561309840132570467946688302742743895641332641) row3_12
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row3_10 : Nat.Prime 182757989487414131867770523510242490533412072417358206097363438072830061842407881646976411065954828016786700352223021803 := by
  apply elementary_prime_step 43890786370996607927225841955925283909335944315372104916633659454160989751615433009090719617943803750907678666234916837 (a := 182757989487414131867770523510242490533412072417358206097363438072830061842407881646976411065954763015074718295127853803) (b := 6378745995050415640528904257536000)
    (x := 66741141123027389388886691269391345044095527290168028840900908041908363105211400659345554006958650252778611011345811596) (y := 88449542371637694572296383800615106200951334536943280898595631308304970639328884027796026922436142372952203984542521912) (dinv := 181106021465354419030733913499331905043437755945357747825099493334127404394821166827543613111226055619380721711921275366) row3_11
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row3_9 : Nat.Prime 39693015475366534540694355106598833743851726858825845721453550679550561439977685852263730467596792411862581087883749446211573183 := by
  apply elementary_prime_step 31977594334328766604754786148471115549364188166754161829698775004614530753658104196378282585481357126470293597605457795718584308 (a := 0) (b := 1)
    (x := 36730750239215229862492890106079205748809132240405564966785688614822442455573098000132807740212415239648021581885853845201711421) (y := 24900213365329400297010625195176333171946931920551307095643585387780232361079431127415818801754375163552460006669924833792797643) (dinv := 7350558421364173063091547241962746989602171640523304763232139014731585451847719602271061197703109705900477979237731378928069108) row3_10
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row3_8 : Nat.Prime 12542992890215824914859416213685231463057145687388967247979322014961098262787860483098987809122789786098491385466445104726038234937 := by
  apply elementary_prime_step 4294706232083247548476318418290012322197009609706462427454108863047724459593266137491911308573148880667782018568608279943860734856 (a := 2104786770497293802817753769067305658937746100809067245228473648725701544477054490914619779118316521277636453362554120569002301482) (b := 8550202809605474679137632051254964899662387489747683745801153534941282246345558299532530369518842536740555443822355095453300741097)
    (x := 9857917582560016238371273683114903594002936549614678732325543336141462938872071472146679965597281187888245580920221511057658946101) (y := 3774676157691618423132849678232640346196509767360107432280650641298790518250660614048708801413318900929381163082723295714252886568) (dinv := 5332506561117180502466741586741014406960565924440956869500327734680238806710090136713956626147967289337854829142335167365295138891) row3_9
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row3_7 : Nat.Prime 8510001059139991957923686268425623884836932036707244700650411453990330381984990130722542869259936350990792844313603544788321235842013528480467 := by
  apply elementary_prime_step 3490320418938597908511207063751009728722628891741307796102536769540525654473614651159493034837155483868373204465641762438503437578260299191586 (a := 8510001059139991957923686268425623884836932036707244700650411453990330381984990130722542869259936350990792844313603544788321235842013377952467) (b := 8510001059139991957923686268425623884836932036707244700650411453990330381984990130722542869259936350990792844313603544788321235841384120736467)
    (x := 1491761799984204762938163710414422315752498916639871310040135819012337509288090990447947982029527231908524241305580566823329728355889020010527) (y := 6108946016986012902189921411932000959644875399759826201323607266864701291090624095612178395112518855171974990382491032367947046662691728479743) (dinv := 1654892718546451097884679859044257764573931008991189630790614227948474586649014776671461941617263473098523628771958346317670535836603980403198) row3_8
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row3_6 : Nat.Prime 25530003177419975873771058805276871654510796110121734101951234361970991401982145006575270073267035263511457200139379295986356728577935655987521 := by
  apply elementary_prime_step 4593028329834891973955486801356850291840581977915533341948870960420867580064510303617585585835947542693633371783699893739335537779815118666550 (a := 0) (b := 22158640658967225665988771200584419675349607251079739533421571794720108799529074087513142092208905575780029850858584706749604890368760011963314)
    (x := 16341198573912067897523750064659536259446809383112568783380567596399272363442452301924853858238057732508640208615312648508693091835062776781523) (y := 11939784101676038423777463790795492239963770513497095415210891352394476673717684115944814052886516009539984456281203658164434836842348997905148) (dinv := 18769957798152584015299878952194474785352982327058814268759891095318907212327151694101214949083610525080821618322058027151454505963526713098124) row3_7
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row3_5 : Nat.Prime 1225440152516158841941010822653289839416518213285843236893659249374607585970241178561626077696499130442543295064794457606362308854730830386555717 := by
  apply elementary_prime_step 424238393186455202753578911610066737152186677236515958083072500020509206143575715984451862122144041676703852896222817229189194464975201879563684 (a := 0) (b := 1)
    (x := 712179401172875498352645909728056026362721739670978524092486000504108913805302643892800247513341782645040340900347010650985248174716392092512976) (y := 316804495718524422215752616143596132455888476732650841710569153125826081484413061506314180867832300549692430816404840257902567699377877684158936) (dinv := 1043893463254505680171972182260209863206663663169422016613117138356147202863538781737681473593314074080685029129269352775790114950326262921880796) row3_6
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row3_4 : Nat.Prime 141868533690151977760306597323629728053128473883602977607241876681170413568224174189077118489148172340406586520698312395747779918324917772757887025047703 := by
  apply elementary_prime_step 37806775673110066510747085599176956209262171467197532867763026071725337269136798855562718536164550974461090404723755336179749975504915822476839266979975 (a := 0) (b := 19347950808867964944918513720116279217523019162519776636791996397433358999221480865092932919207181185677805828893405446486413451797171255269541701763735)
    (x := 120863802491521101987472762071339190732963400072963530380929025260788297597629318348439232320456974722611549138869024963421964669635748184320161435773439) (y := 133258289797269074725136774294176514324232550778714085023133437724954172080468376048483074568202479284056505538303994643046396505947460624051959448437029) (dinv := 85286494995518094360825104359074669818504174190737614435074740080748531290887308706642464385398757387020990335349181895692319572913843092352763664265830) row3_5
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row3_3 : Nat.Prime 18116469883698717408013392171630192642656452986462216637467180410308780642248661861328760250674044462067418154333479965289334136231841716172398072985499044451 := by
  apply elementary_prime_step 9087599271453103013884483187612975488518480353476119506214012899598415667394777009008774320279793664248955480110491539964271216069865379728614188284520794617 (a := 11367655684918578951831082801674922077797679005023781950791419818847282187867381067786911428677057313994815514338536325544302592681069301415005598076592551979) (b := 17517926126061591834883110534551400637828683848123589161177832902295350133357310150555610456709324462559420209851106371096994108796504230548588932905337352865)
    (x := 8533318018006427455986359736266141838642702047283466928096799070710344152575089667109983763318171811716605036556896456700485696811598529906129936451491563968) (y := 3853509128400496549990566927485207903594431590973434738698055240274680391695521903584116019327678010512110323892480225057188825448809427726937711963670036340) (dinv := 1212622657744134635494226188241998969406416941399075758954486790995364814925847863432773157988911714469401131970636059760276247339532596335086370221507110496) row3_4
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row3_2 : Nat.Prime 75150050666445151103042116565404181757624284257328966758252630603717281813377566192916238508078918269010784790621519290122300425454873568584338216017435261153329981692203 := by
  apply elementary_prime_step 63836052613873982269688155130977099425598252340527347707374007840443075222608441779916183875198153148435913688848072405821146628841691208853008590374793558716414801704296 (a := 27512746331580209687709342408857924792811180478782537760227564856786468907271013535091403198485639637141334125357403073961491823673274966213364895015664063984075097792273) (b := 33920152673588159029680356645826682008495353285200627506494622933722601274262070094290753071294488211933088312617312706080802617231167629955892543652025907962826607945482)
    (x := 25393924573016870785851757460278324058479647923086237603896384098257643964800457133013024686554153517844467635861937476186939998882013369396319086233364143164879581951942) (y := 17869823770501355687768231025338839725847512625156282646248228932594349513262724282986128025649871628379267384861045652437813157506793953336327069629052164170257136850283) (dinv := 22749517071906519788480476129335043846491131981715853429609068145951105785422164335013085028501092382671403845311479190779348539596553779674989911932499982157644506750061) row3_3
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row3_1 : Nat.Prime 8717405877307637527952885521586885083884416973850160143957305150031204690351797678378145891676195794357308494891472609078122569350459357227324465386165991266476421143558079 := by
  apply elementary_prime_step 6309362289173308533253797853158241025746027033787241967248740032245168563631103670570319939830084722718833927310734491217838911955562016762890681919403961786341814247722183 (a := 7557359268912971904376125196298529026652078924558102843524918923511202502722226022594541857352420832919199363087928728737712560218592661808036716372485439410147835973124587) (b := 7993898241971648681315388088073732415740414222207995734862223272313507607073062244865303970506843205375885602196787105271023703505380641080337601280605476560398920340943246)
    (x := 2311794058300766077767213481218730501506718094178471616613014394623233228830396310286896458670939414323514154262658591189851221985005266531611470424456080146590079952444224) (y := 7978800988376558843507434870396465203091319829111830467451776268786370773231719047200955901501486618916227779512525714359781798503809762978360262980267811862458373390015241) (dinv := 4818781140145674587747720831538425830901917433101848198593899382268022432470140709695115997343554754966443223122704520299297276904771567790824444459042124637042125117741991) row3_2
    <;> decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
theorem row3_0 : Nat.Prime 1856628631719765581885353718557302211093655094384699522327873000756104008943119719068768502657772144867060143762779442652510825842065057570555484141771551322447765303934985230410001 := by
  apply elementary_prime_step 948072962876541169918774079763904937025995553156002459127273922404105714485229843026096090959222695214719432855811380421196953005418731099393218182703599995340249768317194672298578 (a := 0) (b := 1199735452904038038753085634093682624579203116015583312507355369028015553447091289399696009463689497846510066727272151671982998190522211418531976585002836290586129819330761781883154)
    (x := 1388328002940972692856200873841489394958726811229462091490926785483332009175410919566586877538632334502699816421539227825231117102426780006548345551960267344374426943178233228642394) (y := 818074217752606382254811404297770485495029282818780442235330180822064417828004419021916423586604014071548141251928541008001529610190628030324910072017399230802733311440089750579084) (dinv := 1360046277230463128174993721778317317222948813363161312542873403836759350750829981731398641330257153658390920418413497240957683984971541692153567775371913030680757228335682379640874) row3_1
    <;> decide +kernel
end Hex.ECPP

namespace Song

def p : ℕ := 1856628631719765581885353718557302211093655094384699522327873000756104008943119719068768502657772144867060143762779442652510825842065057570555484141771551322447765303934985230409663

/-- Binary modular exponentiation of 2 with a bounded number of exponent bits. -/
private def binaryRemainder (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | t+1, e =>
    let y := binaryRemainder m t (e/2)
    if e%2=0 then (y*y)%m else ((y*y)%m*2)%m

private theorem binaryRemainder_eq (m f e : ℕ) (h : e < 2^f) :
    binaryRemainder m f e = 2^e % m := by
  induction f generalizing e with
  | zero =>
    have : e=0 := by simpa using h
    simp [this,binaryRemainder]
  | succ f ih =>
    have lim : e/2 < 2^f := by rw [pow_succ] at h; omega
    rw [binaryRemainder, ih _ lim]
    have square : (2^(e/2) % m * (2^(e/2) % m)) % m =
        2^(e/2+e/2) % m := by rw [pow_add,←Nat.mul_mod]
    rw [square]
    split <;> rename_i parity
    · congr 2
      omega
    · have ex : e=e/2+e/2+1 := by omega
      conv_rhs => rw [ex,pow_succ]
      rw [Nat.mul_mod (2^(e/2+e/2) % m) 2, Nat.mod_mod, ←Nat.mul_mod]

-- A zero entry selects a Fermat witness or one of the four retained offsets.
private def divisors : List ℕ := [0, 2, 5, 2, 3, 2, 37057, 2, 17, 2, 3, 2, 5, 2, 37, 2, 3, 2, 0, 2, 383, 2, 3, 2, 11, 2, 7, 2, 3, 2, 13, 2, 5, 2, 3, 2, 29, 2, 99277, 2, 3, 2, 5, 2, 0, 2, 3, 2, 0, 2, 71, 2, 3, 2, 7, 2, 13, 2, 3, 2, 41, 2, 5, 2, 3, 2, 133379, 2, 7, 2, 3, 2, 5, 2, 0, 2, 3, 2, 47, 2, 58763, 2, 3, 2, 6199, 2, 359, 2, 3, 2, 11, 2, 5, 2, 3, 2, 7, 2, 0, 2, 3, 2, 5, 2, 640477, 2, 3, 2, 13, 2, 7, 2, 3, 2, 89, 2, 727, 2, 3, 2, 317, 2, 5, 2, 3, 2, 641, 2, 57287, 2, 3, 2, 5, 2, 11, 2, 3, 2, 7, 2, 370033, 2, 3, 2, 17, 2, 127, 2, 3, 2, 1249333, 2, 5, 2, 3, 2, 11, 2, 0, 2, 3, 2, 5, 2, 6113, 2, 3, 2, 19, 2, 83, 2, 3, 2, 197, 2, 59, 2, 3, 2, 7, 2, 5, 2, 3, 2, 13, 2, 5297, 2, 3, 2, 5, 2, 7, 2, 3, 2, 0, 2, 11, 2, 3, 2, 0, 2, 19, 2, 3, 2, 29, 2, 5, 2, 3, 2, 1259, 2, 419, 2, 3, 2, 5, 2, 41, 2, 3, 2, 0, 2, 0, 2, 3, 2, 43, 2, 7, 2, 3, 2, 9887, 2, 5, 2, 3, 2, 17, 2, 0, 2, 3, 2, 5, 2, 331, 2, 3, 2, 14533, 2, 23, 2, 3, 2, 7, 2, 11, 2, 3, 2, 0, 2, 5, 2, 3, 2, 239, 2, 7, 2, 3, 2, 5, 2, 94573, 2, 3, 2, 11, 2, 13, 2, 3, 2, 59, 2, 16931, 2, 3, 2, 151, 2, 5, 2, 3, 2, 7, 2, 0, 2, 3, 2, 5, 2, 17, 2, 3, 2, 31, 2, 7, 2, 3, 2, 73, 2, 29, 2, 3, 2, 0, 2, 5, 2, 3, 2, 83, 2, 0]

private def remaining (i : ℕ) : Prop := i=0 ∨ i=18 ∨ i=228 ∨ i=338
private instance (i : ℕ) : Decidable (remaining i) := by unfold remaining; infer_instance

private def verified (i : ℕ) : Bool :=
  if remaining i then true else
    let n := p+i
    let d := divisors[i]?.getD 0
    if d>1 then decide (d<n ∧ n%d=0) else
      decide (2<n ∧ Nat.Coprime 2 n ∧ n-1 < 2^604 ∧ binaryRemainder n 604 (n-1) ≠ 1)

private theorem checked : ∀ i : Fin 339, verified i.val = true := by
  set_option maxRecDepth 50000 in
    decide +kernel

theorem offsets_of_prime (i : ℕ) (hi : i ≤ 338) (hp : (p+i).Prime) :
    i=0 ∨ i=18 ∨ i=228 ∨ i=338 := by
  by_contra bad
  have cert := checked ⟨i,by omega⟩
  have hb : ¬ remaining i := bad
  simp only [verified,hb,if_false] at cert
  let d := divisors[i]?.getD 0
  change (if d>1 then decide (d<p+i ∧ (p+i)%d=0) else _) = true at cert
  split at cert <;> rename_i hd
  · obtain ⟨hlt,hdv⟩ := of_decide_eq_true cert
    rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hdv) with h|h <;> omega
  · obtain ⟨hlt,hcp,hbound,hfail⟩ := of_decide_eq_true cert
    have flt := Nat.ModEq.pow_card_sub_one_eq_one hp hcp
    change 2^(p+i-1) % (p+i) = 1 % (p+i) at flt
    apply hfail
    rw [binaryRemainder_eq _ _ _ hbound,flt,Nat.mod_eq_of_lt (by omega)]
end Song

namespace Song

/- The first four primes from a starting value are recovered from their offsets. -/
set_option maxRecDepth 12000 in
theorem refute_of_offsets (P A B : ℕ)
    (h₀ : P.Prime) (h₁ : (P+18).Prime)
    (h₂ : (P+228).Prime) (h₃ : (P+338).Prime)
    (hgap : ∀ i ≤ 338, (P+i).Prime → i = 0 ∨ i = 18 ∨ i = 228 ∨ i = 338)
    (hs : P + (P+18) = A * A)
    (ht : P + (P+18) + (P+228) + (P+338) = B * B) :
    ¬ (type_of% @OMA.S_oeis_a072849.main) := by
  let good := fun i : ℕ => i = 0 ∨ i = 18 ∨ i = 228 ∨ i = 338
  have counts (k : ℕ) (hk : k ≤ 338) :
      Nat.count Nat.Prime (P+k) = Nat.count Nat.Prime P + Nat.count good k := by
    rw [Nat.count_add]
    congr 1
    apply Nat.le_antisymm
    · apply Nat.count_mono_left
      exact fun i hi hp => hgap i (by omega) hp
    · apply Nat.count_mono_left
      rintro i _ (rfl | rfl | rfl | rfl)
      · simpa using h₀
      · exact h₁
      · exact h₂
      · exact h₃
  let c := Nat.count Nat.Prime P
  have count1 : Nat.count Nat.Prime (P+18) = c + 1 := by
    rw [counts 18 (by decide)]
    exact congrArg (Nat.count Nat.Prime P + ·) (show Nat.count good 18 = 1 by decide)
  have count2 : Nat.count Nat.Prime (P+228) = c + 2 := by
    rw [counts 228 (by decide)]
    exact congrArg (Nat.count Nat.Prime P + ·) (show Nat.count good 228 = 2 by decide)
  have count3 : Nat.count Nat.Prime (P+338) = c + 3 := by
    rw [counts 338 (by decide)]
    exact congrArg (Nat.count Nat.Prime P + ·) (show Nat.count good 338 = 3 by decide)
  have a₀ : Nat.nth Nat.Prime c = P := Nat.nth_count h₀
  have a₁ : Nat.nth Nat.Prime (c+1) = P+18 := count1 ▸ Nat.nth_count h₁
  have a₂ : Nat.nth Nat.Prime (c+2) = P+228 := count2 ▸ Nat.nth_count h₂
  have a₃ : Nat.nth Nat.Prime (c+3) = P+338 := count3 ▸ Nat.nth_count h₃
  intro disjoint
  apply disjoint (c+1) (by omega)
  unfold OMA.S_oeis_a072849.prime
  have hidx (j : ℕ) : c+1+j-1 = c+j := by omega
  simp only [Nat.add_sub_cancel, hidx, a₀, a₁, a₂, a₃]
  exact ⟨⟨A, hs⟩, ⟨B, ht⟩⟩

end Song

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a072849.main) := by
  apply Song.refute_of_offsets Song.p
    1926981386375989663978347118734455187230897704001561805130815438963127317248808605354534188
    2725163211053433828359897028606998523802635399092139645757446676788665726337631935579430894
  · exact Hex.ECPP.row0_0
  · exact Hex.ECPP.row1_0
  · exact Hex.ECPP.row2_0
  · exact Hex.ECPP.row3_0
  · exact Song.offsets_of_prime
  · decide
  · decide

/- License for the Hex ECPP portions adapted above.

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for describing the origin of the Work and
      reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may accept and charge a
      fee for acceptance of support, warranty, indemnity, or other liability
      obligations and/or rights consistent with this License. However, in
      accepting such obligations, You may act only on Your own behalf
      and on Your sole responsibility, not on behalf of any other Contributor,
      and only if You agree to indemnify, defend, and hold each Contributor
      harmless for any liability incurred by, or claims asserted against,
      such Contributor by reason of your accepting any such warranty or
      additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
   implied. See the License for the specific language governing permissions and
   limitations under the License.

-/
