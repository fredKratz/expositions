import OMAStatements.S_oeis_a303932
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic

/- Zhi-Wei Sun's conjecture, OEIS A303932. Counterexample and first Lean disproof
#44106, also in Joey's integer-representation certificates. The shortening
#119655 used Euler's criterion. Quadratic reciprocity instead reduces the
character test to p modulo 44. Among the 907 distinct residuals at least two,
402 odd residuals pass that test. The product of their 71 distinct least
prime factors supplies a proper common divisor for each of them. -/
open OMA.S_oeis_a303932

private def D : ℕ :=
  20964858184029814296257018145099790773499388617346208344031798948760291124006473074192727823408395631107873830601792943085161873365320980796510527488517817593365645123888244827547749154206838580922104327495

private lemma screen : ∀ i : Fin 38, ∀ j : Fin 24,
    let p := 257558146370 - 2^i.val - 3^j.val
    2 ≤ p → (p = 2 ∨ (p % 2 = 1 ∧ jacobiSym 11 (p%44) = 1)) →
      1 < p.gcd D ∧ p.gcd D < p := by decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a303932.main) := by
  intro h
  obtain ⟨⟨p,k,m⟩,hp,h11,hs,he⟩ :=
    Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt (h 128779073185 (by decide)))
  dsimp only at hp h11 hs
  have := Nat.one_le_two_pow (n := k)
  have := Nat.one_le_pow m 3 (by decide)
  change p + 2^k + 3^m = 257558146370 at he
  have bound {b e t : ℕ} (hb : 0 < b) (le : b^e ≤ 257558146370)
      (lt : 257558146370 < b^t) : e < t :=
    lt_of_not_ge fun bad => lt.not_ge ((Nat.pow_le_pow_right hb bad).trans le)
  have key := screen ⟨k,bound (by decide : 0 < 2) (by omega) (by decide)⟩
    ⟨m,bound (by decide : 0 < 3) (by omega) (by decide)⟩
  dsimp only at key
  rw [show 257558146370-2^k-3^m=p by omega] at key
  have : Fact p.Prime := ⟨hp⟩
  have cond : p = 2 ∨ (p % 2 = 1 ∧ jacobiSym 11 (p%44) = 1) := by
    rcases hp.eq_two_or_odd with eq | odd
    · exact Or.inl eq
    · refine Or.inr ⟨odd, ?_⟩
      refine (jacobiSym.mod_right' 11 (Nat.odd_iff.mpr odd)).symm.trans ?_
      rw [← jacobiSym.legendreSym.to_jacobiSym]
      apply (legendreSym.eq_one_iff' p ?_).mpr hs
      exact fun hz => h11 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp
        ((ZMod.natCast_eq_zero_iff _ _).mp hz))
  obtain ⟨lo,hi⟩ := key hp.two_le cond
  exact (Nat.not_prime_of_dvd_of_lt (Nat.gcd_dvd_left p D) lo hi) hp
