import OMAStatements.S_mo_497105
import Mathlib

/-! The counterexample from MathOverflow 497105 is checked by repeated squaring in the residue ring, using Mathlib’s kernel-proved binary exponentiation. -/

private lemma common_modulus {a r : ℕ} (h :
    npowBinRecAuto (M := ZMod 1040942311) 591403862 (a : ZMod 1040942311) = r) :
    (1040942311 : ℤ) ∣ (a : ℤ)^591403862 - r := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 1040942311).mp
  push_cast
  apply sub_eq_zero.mpr
  change npowRecAuto 591403862 (a : ZMod 1040942311) = _
  rwa [npowRec_eq_npowBinRec]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_497105.main) := by
  intro h
  have h₂ := common_modulus (a:=2) (r:=5) (by decide +kernel)
  have h₃ := common_modulus (a:=3) (r:=7) (by decide +kernel)
  have hg := Int.dvd_coe_gcd h₂ h₃
  simp only [Nat.cast_ofNat] at hg
  rw [h 591403862 (by decide)] at hg
  norm_num at hg