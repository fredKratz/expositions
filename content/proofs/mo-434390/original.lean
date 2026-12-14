import OMAStatements.S_mo_434390

-- Show b is regular by induction on n (with separate left and right coefficients); then b * y is idempotent.
-- If index 0 is ever used, b = l 0 * x * u * x * r 0; absorb that into the other coefficients.
theorem OMA.solution : type_of% @OMA.S_mo_434390.main := by
  intro S _ n a b h
  suffices ∀ {n} {l r : Fin n → S}, (∀ x, ∃ i t, b = l i * x * t * x * r i) → ∃ y, b = b * y * b by
    exact let ⟨t, w⟩ := this h; ⟨b * t, by rw [← mul_assoc, ← w]⟩
  intro n l r c
  induction n
  · obtain ⟨⟨_, ⟨⟩⟩⟩ := c b
  next _ g =>
    simp [Fin.exists_fin_succ] at c
    by_contra k
    refine k (g fun x => (c x).resolve_left fun ⟨u, h⟩ => k (@g (l ·.succ * x * u * x * r 0)
      (l 0 * x * u * x * r ·.succ) fun y => (c (x * u * x * r 0 * y * l 0 * x * u * x)).elim
      (fun ⟨t, w⟩ => absurd ⟨y * l 0 * x * u * x * t * x * u * x * r 0 * y, ?_⟩ k)
      fun ⟨j, t, w⟩ => ⟨j, l 0 * x * u * x * t * x * u * x * r 0, ?_⟩)) <;> simpa [mul_assoc, h] using w
