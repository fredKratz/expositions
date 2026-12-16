-- Shorter encoding proof, retaining the counting construction and analytic argument of MMexicann (PR #41799).
import OMAStatements.S_mo_101140
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.Floor.Semiring

-- Appending the complements makes every symbol occur in exactly n sets.
-- A word and its block endpoints can encode only finitely many bit matrices.
open Finset OMA.S_mo_101140
open scoped BigOperators

private def rowSet {n : ℕ} (row : Fin n → Bool) : Finset (Fin (n+2)) :=
  Finset.univ.filter fun j => Fin.addCases row (fun a : Fin 2 => a == 0) j = true

private def family {n : ℕ} (bits : Fin (n+2) → Fin n → Bool) :
    Fin ((n+2)+(n+2)) → Finset (Fin (n+2)) :=
  Fin.addCases (fun i => rowSet (bits i)) (fun i => (rowSet (bits i))ᶜ)

private theorem family_regular {n : ℕ} (bits : Fin (n+2) → Fin n → Bool) :
    IsRegular (family bits) := by
  classical
  refine ⟨?_, ?_⟩
  · intro i
    refine Fin.addCases (m := n+2) (n := n+2) ?_ ?_ i
    · intro u
      exact ⟨Fin.natAdd n (0 : Fin 2), by simp [family, rowSet]⟩
    · intro u
      refine ⟨Fin.natAdd n (1 : Fin 2), ?_⟩
      simp only [family, Fin.addCases_right, mem_compl, rowSet, mem_filter, mem_univ, true_and]
      decide
  · intro x
    rw [Finset.card_filter, Fin.sum_univ_add]
    simp only [family, Fin.addCases_left, Fin.addCases_right, Finset.mem_compl]
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _ : Fin (n+2), (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro i hi
        by_cases h : x ∈ rowSet (bits i) <;> simp [h]
      _ = _ := by simp

private theorem family_bits {n : ℕ} (bits : Fin (n+2) → Fin n → Bool)
    (i : Fin (n+2)) (j : Fin n) :
    Fin.castAdd 2 j ∈ family bits (Fin.castAdd (n+2) i) ↔ bits i j = true := by
  simp [family, rowSet]

private abbrev Code (n l b : ℕ) :=
  (Fin l → Fin (n+2)) × (Fin (n+2) → Fin b → (Fin (l+1) × Fin (l+1)))

private theorem cardCode (n l b : ℕ) :
    Fintype.card (Code n l b) = (n+2)^l * (l+1)^(2*b*(n+2)) := by
  simp [Code, pow_mul, pow_two]

private theorem cardBits (n : ℕ) :
    Fintype.card (Fin (n+2) → Fin n → Bool) = 2^(n*(n+2)) := by
  simp [pow_mul]

private def CodeMem {n l b : ℕ} (c : Code n l b) (i : Fin (n+2)) (x : Fin (n+2)) : Prop :=
  ∃ u : Fin b, ∃ j : Fin l,
    ((c.2 i u).1 : ℕ) ≤ j.val ∧ j.val < ((c.2 i u).2 : ℕ) ∧ c.1 j = x

private noncomputable def decode {n l b : ℕ} (c : Code n l b) (i : Fin (n+2)) (j : Fin n) : Bool :=
  Classical.propDecidable (CodeMem c i (Fin.castAdd 2 j)) |>.decide

private theorem splitExists {n m : ℕ} (P : Fin (n+m) → Prop) :
    (∃ i, P i) ↔ (∃ i, P (Fin.castAdd m i)) ∨ ∃ i, P (Fin.natAdd n i) := by
  constructor
  · rintro ⟨i, hi⟩
    induction i using Fin.addCases with
    | left j => exact Or.inl ⟨_,hi⟩
    | right j => exact Or.inr ⟨_,hi⟩
  · rintro (⟨i,h⟩|⟨i,h⟩) <;> exact ⟨_,h⟩
private theorem can_pad {n l b L B : ℕ} (hl : l ≤ L) (hb : b ≤ B) (c : Code n l b) :
    ∃ c' : Code n L B, ∀ i x, CodeMem c' i x ↔ CodeMem c i x := by
  obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le hl
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hb
  let castEnd (v : Fin (l+1)) : Fin (l+z+1) := Fin.castLE (by omega) v
  let word : Fin (l+z) → Fin (n+2) := Fin.addCases c.1 (fun _ : Fin z => 0)
  let ends (i : Fin (n+2)) : Fin (b+t) → Fin (l+z+1) × Fin (l+z+1) := Fin.addCases
    (fun v : Fin b => (castEnd (c.2 i v).1, castEnd (c.2 i v).2))
    (fun _ : Fin t => ((0,0) : Fin (l+z+1) × Fin (l+z+1)))
  refine ⟨(word,ends), ?_⟩
  intro i x
  have outside (v : Fin b) (u : Fin z) : ¬ l+u.val < ((c.2 i v).2).val := by
    have := ((c.2 i v).2).isLt
    omega
  simp [CodeMem, splitExists (n:=b) (m:=t), splitExists (n:=l) (m:=z),
    word, ends, castEnd, outside]

private theorem encoding_bound {n L B : ℕ}
    (h : ∀ bits : Fin (n+2) → Fin n → Bool,
      ∃ (l b : ℕ) (word : Fin l → Fin (n+2)), l ≤ L ∧ b ≤ B ∧
        ∀ i, UsesBlocks word (family bits i) b) :
    2^(n*(n+2)) ≤ (n+2)^L * (L+1)^(2*B*(n+2)) := by
  have hs : Function.Surjective (@decode n L B) := by
    intro bits
    obtain ⟨l, b, word, hl, hb, hrep⟩ := h bits
    choose ends hends using fun i : Fin (n+2) => hrep (Fin.castAdd (n+2) i)
    let c : Code n l b := (word, ends)
    obtain ⟨padded, hp⟩ := can_pad hl hb c
    refine ⟨padded, ?_⟩
    funext i j
    have hm : CodeMem padded i (Fin.castAdd 2 j) ↔ bits i j = true := by
      rw [hp]
      exact (hends i _).symm.trans (family_bits bits i j)
    rcases he : bits i j with _ | _
    · simp [decode, hm, he]
    · simp [decode, hm, he]
  simpa only [cardCode, cardBits] using Fintype.card_le_of_surjective _ hs

open Filter

private theorem eventually_small_log {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, Real.log x ≤ c * x ^ r := by
  filter_upwards [(isLittleO_log_rpow_atTop hr).def hc, eventually_ge_atTop (1 : ℝ)] with x hx hx1
  simpa only [Real.norm_of_nonneg (Real.log_nonneg hx1),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) _)] using hx

private theorem small_floor_log {r d c : ℝ} (hr : r < d) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, (⌊x ^ r⌋₊ : ℝ) * Real.log x ≤ c * x ^ d := by
  filter_upwards [eventually_small_log (sub_pos.mpr hr) hc, eventually_ge_atTop (1 : ℝ)] with x h hx
  have hp : 0 < x := by linarith
  calc
    _ ≤ x ^ r * (c * x ^ (d-r)) := mul_le_mul (Nat.floor_le (Real.rpow_nonneg hp.le _))
      h (Real.log_nonneg hx) (Real.rpow_nonneg hp.le _)
    _ = _ := by rw [mul_left_comm, ← Real.rpow_add hp, add_sub_cancel]

private theorem too_few_codes (α β : ℝ) (ha : α < 2) (hb : β < 1) :
    ∃ n : ℕ, let x := ((n + 2 : ℕ) : ℝ)
      let L := ⌊x ^ α⌋₊
      let B := ⌊x ^ β⌋₊
      (n+2)^L * (L+1)^(2*B*(n+2)) < 2^(n*(n+2)) := by
  let c := Real.log 2 / 32
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨A, hA⟩ := eventually_atTop.mp ((small_floor_log ha hc).and (small_floor_log hb hc))
  obtain ⟨n, hn⟩ := exists_nat_gt (max 4 A)
  rw [max_lt_iff] at hn
  refine ⟨n, ?_⟩
  let x := ((n + 2 : ℕ) : ℝ)
  let L := ⌊x ^ α⌋₊
  let B := ⌊x ^ β⌋₊
  change (n+2)^L * (L+1)^(2*B*(n+2)) < 2^(n*(n+2))
  have hx : x = (n : ℝ) + 2 := by simp [x]
  have hx1 : 1 ≤ x := by linarith [hn.1]
  have hxp : 0 < x := by linarith
  obtain ⟨hpart₁,hpart₂⟩ := hA x (by linarith [hn.2])
  change (L : ℝ) * Real.log x ≤ c * x ^ (2 : ℝ) at hpart₁
  change (B : ℝ) * Real.log x ≤ c * x ^ (1 : ℝ) at hpart₂
  rw [Real.rpow_two] at hpart₁
  rw [Real.rpow_one] at hpart₂
  have hL : (L : ℝ) ≤ x ^ α := Nat.floor_le (Real.rpow_nonneg hxp.le _)
  have hL2 : (L : ℝ) ≤ x ^ 2 := hL.trans (by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by simpa using ha.le))
  have hlogL : Real.log ((L : ℝ) + 1) ≤ 3 * Real.log x := by
    rw [← show Real.log (x ^ (3 : ℕ)) = 3 * Real.log x by rw [Real.log_pow]; norm_num]
    apply Real.log_le_log (by positivity)
    have h₁ : 1 ≤ x ^ 2 := by nlinarith [sq_nonneg (x-1)]
    have h₂ : 1 ≤ x - 1 := by linarith [hn.1]
    have hprod := mul_le_mul h₁ h₂ (by norm_num : (0 : ℝ) ≤ 1) (by positivity : 0 ≤ x ^ 2)
    nlinarith
  have hm : x / 2 ≤ (n : ℝ) := by linarith [hn.1]
  by_contra! h
  have hh : (2 : ℝ) ^ (n*(n+2)) ≤ x ^ L * ((L : ℝ) + 1) ^ (2*B*(n+2)) := by
    rw [hx]
    exact_mod_cast h
  have hsum := Real.log_le_log (by positivity) hh
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hsum
  push_cast at hsum
  simp only [← hx] at hsum
  have low := mul_le_mul_of_nonneg_right hm (show 0 ≤ x * Real.log 2 by positivity)
  have size := mul_le_mul_of_nonneg_left hlogL (show 0 ≤ 2 * (B:ℝ) * x by positivity)
  have scaled := mul_le_mul_of_nonneg_left hpart₂ (show 0 ≤ 6*x by positivity)
  have pos : 0 < Real.log 2 * x ^ 2 := by positivity
  dsimp [c] at hpart₁ scaled
  nlinarith only [hsum, low, size, scaled, hpart₁, pos]

theorem OMA.solution : type_of% @OMA.S_mo_101140.main := by
  rintro ⟨α, β, ha, hb, h⟩
  obtain ⟨n, hn⟩ := too_few_codes α β ha hb
  let x := ((n + 2 : ℕ) : ℝ)
  let L := ⌊x ^ α⌋₊
  let B := ⌊x ^ β⌋₊
  have hge : 2^(n*(n+2)) ≤ (n+2)^L * (L+1)^(2*B*(n+2)) := by
    apply encoding_bound
    intro bits
    obtain ⟨l, b, word, hl, hb, hc⟩ := h (n+2) ((n+2)+(n+2)) (by omega) (family bits)
      (family_regular bits)
    exact ⟨l, b, word, (Nat.le_floor_iff (by positivity)).2 hl,
      (Nat.le_floor_iff (by positivity)).2 hb, hc⟩
  exact (not_le_of_gt hn) hge
