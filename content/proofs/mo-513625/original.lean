import OMAStatements.S_mo_513625

open OMA.S_mo_513625

/-- Both positive integer factors can be read as natural numbers. -/
private theorem composite {m : ℕ} {a b : ℤ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (h : (m : ℤ) = a*b) : ¬m.Prime := by
  lift a to ℕ using (by omega) with a
  lift b to ℕ using (by omega) with b
  have eqn : m = a*b := by exact_mod_cast h
  rw [eqn]
  exact Nat.not_prime_mul (by omega) (by omega)

/-- Every nontrivial divisor of a neighbor has a unique possible sign mod six. -/
private theorem factor_sign {a m : ℕ} (hd : a ∣ m) (ha : a ≠ 1)
    (hm : m%6=1 ∨ m%6=5) :
    ∃ x : ℤ, 1 ≤ x ∧ ((a : ℤ)=6*x+1 ∨ (a : ℤ)=6*x-1) := by
  have h2 : ¬ 2 ∣ a := fun h => by have := h.trans hd; omega
  have h3 : ¬ 3 ∣ a := fun h => by have := h.trans hd; omega
  have : 5 ≤ a := by
    by_contra! e
    interval_cases a <;> norm_num at *
  exact ⟨((a+1)/6 : ℕ), by omega, by omega⟩

private theorem recover {m n : ℕ} (hn : 3 ≤ n) (ho : n%2=1)
    (hm : m=3*n-2 ∨ m=3*n+2) (hc : ¬m.Prime) : IsForm n := by
  obtain ⟨a,b,ha,hb,h⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ m)).mp hc
  have hr : m%6=1 ∨ m%6=5 := by omega
  have ha' : a ≠ 1 := by rintro rfl; simp_all
  have hb' : b ≠ 1 := by rintro rfl; simp_all
  obtain ⟨x,hx,ax⟩ := factor_sign (h ▸ dvd_mul_right a b) ha' hr
  obtain ⟨y,hy,by'⟩ := factor_sign (h ▸ dvd_mul_left b a) hb' hr
  refine ⟨x,y,hx,hy,?_⟩
  have prod : (a:ℤ)*(b:ℤ)=m := by exact_mod_cast h
  rcases ax with ax|ax <;> rcases by' with by'|by' <;>
    rw [ax,by'] at prod <;> ring_nf at prod ⊢ <;> omega

theorem OMA.solution : type_of% @OMA.S_mo_513625.main := by
  intro n hodd hn
  have ho := Nat.odd_iff.mp hodd
  constructor
  · have minus : ((3*n-2 : ℕ):ℤ)=3*(n:ℤ)-2 := by omega
    have plus : ((3*n+2 : ℕ):ℤ)=3*(n:ℤ)+2 := by omega
    rintro ⟨p,q⟩ ⟨x,y,hx,hy,h|h|h|h⟩
    · exact composite (a:=6*x-1) (b:=6*y-1) (by omega) (by omega) (by nlinarith [minus]) p
    · exact composite (a:=6*x+1) (b:=6*y+1) (by omega) (by omega) (by nlinarith [minus]) p
    · exact composite (a:=6*x-1) (b:=6*y+1) (by omega) (by omega) (by nlinarith [plus]) q
    · exact composite (a:=6*x+1) (b:=6*y-1) (by omega) (by omega) (by nlinarith [plus]) q
  · intro h
    exact ⟨by_contra fun hc => h (recover hn ho (Or.inl rfl) hc),
      by_contra fun hc => h (recover hn ho (Or.inr rfl) hc)⟩
