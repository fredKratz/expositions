import OMAStatements.S_oeis_a329168

namespace OMA.P329168
def p (i : ℕ) : ℕ := [0, 13, 29, 37].getD i 0
def f (i : ℕ) : ℕ := [0, 13, 377, 13949].getD i 0
end OMA.P329168

open OMA.P329168 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a329168.main) := fun H => by
  have hc : ∀ i < 3, 1 ≤ i → (p (i + 1)).Prime ∧ p (i + 1) ∣ 8 ^ (f i + 1) + 1 ∧
      p i < p (i + 1) ∧ f (i + 1) = f i * p (i + 1) := by decide +kernel
  exact (by decide +kernel : ¬ ((8 : ℤ) ^ (f 3 + 1) ≡ -1 [ZMOD (f 3 : ℤ)]))
    (H 8 (by decide) 3 p f (by decide) (by decide) (by decide)
      (fun i hi hi3 => hc i hi3 hi) 3 (by decide) (by decide))
