import OMAStatements.S_oeis_a270594
import Mathlib

/-!
# OEIS A270594: the list of n with a(n) = 1 is incomplete

We show a(66738) = 1: the only triple is x = 22, y = 74, z = 13, since
253 + 74^2 + 247^2 = 66738 with 253 = 22*23/2 and 247 = 13*38/2.
As 66738 is not in the conjectured list, part (i) fails.

Certificate: every solution has -12 ≤ z ≤ 13 and 1 ≤ y ≤ 258. A nonnegative remainder
r = 66738 - y² - g(z)² is triangular exactly when 8r + 1 is an odd square. Testing these
discriminants with the integer square root leaves only (z, y) = (13, 74), with root 45.
-/

namespace OMA.A270594Helpers

/-- The triangular number x(x+1)/2. -/
def T (x : ℕ) : ℕ := x * (x + 1) / 2

theorem discriminant (x : ℕ) : 8 * T x + 1 = (2 * x + 1)^2 := by
  unfold T
  have h := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self x)
  nlinarith

/-- The test for one pair (z, y) with z = i - 12. -/
def ok (i y : ℕ) : Bool :=
  let z : ℤ := (i : ℤ) - 12
  let r : ℤ := 66738 - (y : ℤ) ^ 2 - (z * (3 * z - 1) / 2) ^ 2
  let d := 8 * r.toNat + 1
  (y == 0) || decide (r < 0) || (d.sqrt ^ 2 != d) ||
    ((i == 25) && (y == 74) && (d.sqrt == 45))

theorem check : (List.range 26).all (fun i => (List.range 259).all (fun y => ok i y)) = true := by
  decide +kernel

theorem unique (x y : ℕ) (z : ℤ) (h : OMA.S_oeis_a270594.P 66738 x y z) :
    x = 22 ∧ y = 74 ∧ z = 13 := by
  obtain ⟨hy, he⟩ := h
  push_cast at he
  set g : ℤ := z * (3 * z - 1) / 2 with hg
  have hTx : ((T x : ℕ) : ℤ) = (x : ℤ) * (x + 1) / 2 := by
    unfold T; push_cast; rfl
  have hT0 : (0 : ℤ) ≤ (x : ℤ) * (x + 1) / 2 := by rw [← hTx]; exact Int.natCast_nonneg _
  have hg2 : g ^ 2 ≤ 66738 := by nlinarith
  have hy2 : (y : ℤ) ^ 2 ≤ 66738 := by nlinarith
  have hzlo : -12 ≤ z := by
    by_contra hc
    have hw : 520 ≤ z * (3 * z - 1) := by nlinarith
    have : 260 ≤ g := by omega
    nlinarith
  have hzhi : z ≤ 13 := by
    by_contra hc
    have hw : 574 ≤ z * (3 * z - 1) := by nlinarith
    have : 287 ≤ g := by omega
    nlinarith
  have hyle : y ≤ 258 := by
    by_contra hc
    have : (259 : ℤ) ≤ y := by exact_mod_cast (by omega : 259 ≤ y)
    nlinarith
  obtain ⟨i, hi⟩ : ∃ i : ℕ, z = (i : ℤ) - 12 := ⟨(z + 12).toNat, by omega⟩
  have hi26 : i < 26 := by omega
  have hc := List.all_eq_true.mp (List.all_eq_true.mp check i (List.mem_range.mpr hi26)) y
    (List.mem_range.mpr (by omega))
  simp only [ok] at hc
  rw [← hi, ← hg] at hc
  set r : ℤ := 66738 - (y : ℤ) ^ 2 - g ^ 2 with hr
  have hrx : r = ((T x : ℕ) : ℤ) := by rw [hTx, hr]; linarith
  have hrn : r.toNat = T x := by rw [hrx]; exact Int.toNat_natCast _
  rw [hrn, discriminant, Nat.sqrt_eq'] at hc
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    bne_iff_ne, ne_self_iff_false, or_false] at hc
  rcases hc with (h0 | hneg) | ⟨⟨hi25, hy74⟩, hroot⟩
  · omega
  · rw [hrx] at hneg; exact absurd hneg (not_lt.mpr (Int.natCast_nonneg _))
  · exact ⟨by omega, hy74, by omega⟩

end OMA.A270594Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a270594.main) := by
  intro h
  have hset : {t : ℕ × ℕ × ℤ | OMA.S_oeis_a270594.P 66738 t.1 t.2.1 t.2.2} =
      {((22 : ℕ), (74 : ℕ), (13 : ℤ))} := by
    ext ⟨x, y, z⟩
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · exact OMA.A270594Helpers.unique x y z
    · rintro ⟨rfl, rfl, rfl⟩
      refine ⟨by norm_num, by norm_num⟩
  have ha : OMA.S_oeis_a270594.a 66738 = 1 := by
    unfold OMA.S_oeis_a270594.a
    rw [hset, Set.ncard_singleton]
  have hm := (h 66738 (by norm_num)).2 ha
  revert hm
  decide
