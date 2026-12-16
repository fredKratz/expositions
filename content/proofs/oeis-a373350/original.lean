import OMAStatements.S_oeis_a373350

/-!
# Scott R. Shannon's permutation conjecture for A373350

The first proof, PR #41808, uses powers of 2, 6 and 30 to make each
greedy step possible. For surjectivity, observe that a missing positive
integer could replace any selected term of the same prime-factor count.
All sufficiently late terms exceed the missing integer, so none can have
its count. After two such terms the missing integer is eligible again.
-/

open OMA.S_oeis_a373350

namespace ShannonPermutation

private def compatible (n v : ℕ) :=
  primeCount v ≠ primeCount (a (n+1)) ∧ primeCount v ≠ primeCount (a n)

private def eligible (n v : ℕ) :=
  0 < v ∧ (∀ i : Fin (n+2), v ≠ a i.val) ∧ compatible n v

private theorem step (n : ℕ) : IsLeast {v | eligible n v} (a (n+2)) := by
  have base (c d : ℕ) : ∃ b : ℕ, 1 < b ∧ primeCount b ≠ c ∧ primeCount b ≠ d := by
    have counts : primeCount 2 = 1 ∧ primeCount 6 = 2 ∧ primeCount 30 = 3 := by decide +kernel
    by_cases h : 1 = c ∨ 1 = d
    · by_cases h' : 2 = c ∨ 2 = d
      · exact ⟨30, by decide, by omega, by omega⟩
      · exact ⟨6, by decide, by omega, by omega⟩
    · exact ⟨2, by decide, by omega, by omega⟩
  obtain ⟨b,hb,hc,hd⟩ := base (primeCount (a (n+1))) (primeCount (a n))
  let e := (Finset.range (n+2)).sup a + 1
  have big := Nat.lt_pow_self (n := e) hb
  have hex : ∃ v, eligible n v := by
    refine ⟨b^e, by omega, fun i => ?_, ?_⟩
    · have h : a i.val < e := Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_range.mpr i.isLt))
      omega
    · simpa [compatible, primeCount, Nat.primeFactors_pow b (show e ≠ 0 by simp [e])]
        using And.intro hc hd
  have eqn : a (n+2) = sInf {v | eligible n v} := by rw [a]; simp [eligible, compatible]
  rw [eqn]
  exact ⟨Nat.sInf_mem hex, fun _ hv => Nat.sInf_le hv⟩

theorem permutation : type_of% @OMA.S_oeis_a373350.main := by
  have start : a 0 = 1 ∧ a 1 = 2 := by constructor <;> rw [a] <;> decide
  have fresh (j i : ℕ) (h : i < j) : a j ≠ a i := by
    rcases j with _ | (_ | n)
    · omega
    · obtain rfl : i = 0 := by omega
      simp [start.1, start.2]
    · exact (step n).1.2.1 ⟨i,h⟩
  have inj : Function.Injective a := by
    intro i j h
    rcases lt_trichotomy i j with hlt | he | hgt
    · exact (fresh j i hlt h.symm).elim
    · exact he
    · exact (fresh i j hgt h).elim
  refine ⟨inj, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨n,rfl⟩
    rcases n with _ | (_ | n)
    · exact start.1.ge
    · exact start.2.ge.trans' (by decide)
    · exact (step n).1.1
  intro k hk
  by_contra missing
  obtain ⟨N,large⟩ := (Filter.tendsto_atTop_atTop.mp inj.nat_tendsto_atTop) (k+1)
  have blocked (j : ℕ) (hj : N ≤ j+2) : ¬ compatible j k := by
    intro ok
    have le := (step j).2 (show eligible j k from
      ⟨hk, fun i eq => missing ⟨i.val,eq.symm⟩, ok⟩)
    have := large (j+2) hj
    omega
  have different (j : ℕ) (hj : N ≤ j+2) : primeCount k ≠ primeCount (a (j+2)) := by
    intro same
    apply blocked j hj
    unfold compatible
    rw [same]
    exact (step j).1.2.2
  exact blocked (N+2) (by omega) ⟨different (N+1) (by omega), different N (by omega)⟩

end ShannonPermutation

theorem OMA.solution : type_of% @OMA.S_oeis_a373350.main := ShannonPermutation.permutation
