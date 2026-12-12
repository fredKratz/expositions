import OMAStatements.S_oeis_a101044
import Mathlib

open OMA.S_oeis_a101044

theorem OMA.solution : type_of% @OMA.S_oeis_a101044.main := by
  intro p hp
  by_cases h2 : p = 2
  · subst p
    exact ⟨0, ⟨⟨Nat.prime_two, by simpa using Nat.prime_two⟩, fun q hq => hq.1.two_le⟩⟩
  have hp2 := hp.two_le
  have hf := hp.coprime_factorial_of_lt (n := p-1) (by omega)
  obtain ⟨P,hP,hPp,hmod⟩ := Nat.forall_exists_prime_gt_and_modEq p (Nat.factorial_ne_zero (p-1)) hf
  have hd := hmod.symm.dvd'
  have hd2 : 2 ∣ P-p := (Nat.dvd_factorial (by decide : 0 < 2) (by omega : 2 ≤ p-1)).trans hd
  obtain ⟨n,hn⟩ := hd2
  have he : p + 2*n = P := by omega
  refine ⟨n, ⟨⟨hp,he ▸ hPp⟩, ?_⟩⟩
  intro q hq
  obtain ⟨hqp,hqs⟩ := hq
  by_contra! hlt
  have hqp : Nat.Prime q := hqp
  have hqd : q ∣ P-p := (Nat.dvd_factorial hqp.pos (by omega : q ≤ p-1)).trans hd
  rw [hn] at hqd
  have h := (Nat.dvd_prime hqs).mp (dvd_add (dvd_refl q) hqd)
  have := hqp.two_le
  omega
