import OMAStatements.S_arxiv_2009_08181

namespace OMA.S_arxiv_2009_08181

private theorem upper_exists {i : ℕ} (a : Nat.Partition i) :
    ∃ b : Nat.Partition (i+1), addBox a b := by
  let b : Nat.Partition (i+1) :=
    ⟨1 ::ₘ a.parts, by
      intro r hr
      rcases Multiset.mem_cons.mp hr with rfl | hr
      · decide
      · exact a.parts_pos hr,
     by simp [a.parts_sum, Nat.add_comm]⟩
  exact ⟨b, Or.inl rfl⟩

private theorem lower_exists {i : ℕ} (b : Nat.Partition (i+1)) :
    ∃ a : Nat.Partition i, addBox a b := by
  have hne : b.parts ≠ 0 := by
    intro h
    have hs := b.parts_sum
    simp [h] at hs
  obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero hne
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hr
  have hpos : ∀ x ∈ s, 0 < x := fun x hx =>
    b.parts_pos (hs ▸ Multiset.mem_cons_of_mem hx)
  have hsum := b.parts_sum
  rw [hs, Multiset.sum_cons] at hsum
  have hrpos := b.parts_pos hr
  cases r with
  | zero => omega
  | succ t =>
    cases t with
    | zero =>
      exact ⟨⟨s, fun {x} hx => hpos x hx, by omega⟩, Or.inl hs⟩
    | succ t =>
      let a : Nat.Partition i :=
        ⟨(t+1) ::ₘ s, by
          intro x hx
          rcases Multiset.mem_cons.mp hx with rfl | hx
          · omega
          · exact hpos _ hx,
         by simp only [Multiset.sum_cons]; omega⟩
      refine ⟨a, Or.inr ⟨t+1, Multiset.mem_cons_self .., ?_⟩⟩
      simpa [a] using hs

private theorem tableaux_pos (i : ℕ) (a : Nat.Partition i) : 0 < tableaux i a := by
  classical
  induction i with
  | zero => exact Nat.zero_lt_one
  | succ i ih =>
    obtain ⟨b, hb⟩ := lower_exists a
    rw [tableaux]
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨b, Finset.mem_univ _, by simpa [hb] using ih b⟩

private def Close (a b : ℕ) : Prop := a = b ∨ a = b+1 ∨ b = a+1

private theorem near_exists {i j : ℕ} (h : Close i j) (b : Nat.Partition j) :
    ∃ a : Nat.Partition i, near a b := by
  rcases h with rfl | rfl | rfl
  · exact ⟨b, Or.inl rfl⟩
  · obtain ⟨a, ha⟩ := upper_exists b
    exact ⟨a, Or.inr (Or.inr ha)⟩
  · obtain ⟨a, ha⟩ := lower_exists b
    exact ⟨a, Or.inr (Or.inl ha)⟩

private theorem kernel_sum {k l i j : ℕ} (hk : Close k i) (hl : Close l j)
    (w : Shapes i j) : ∑ v : Shapes k l, youngKernel v w = 1 := by
  classical
  obtain ⟨a, ha⟩ := near_exists hk w.1
  obtain ⟨b, hb⟩ := near_exists hl w.2
  have hw : 0 < ∑ u : Shapes k l, weight u w := by
    apply Finset.sum_pos'
    · intro v _
      unfold weight
      split <;> positivity
    · refine ⟨(a,b), Finset.mem_univ _, ?_⟩
      simp only [weight, ha, hb, and_self, if_true]
      exact mul_pos (by exact_mod_cast tableaux_pos _ a) (by exact_mod_cast tableaux_pos _ b)
  simp only [youngKernel, ← Finset.sum_div, div_self hw.ne']

private theorem K_pos (n k l : ℕ) (h : ∃ d, n = level d k l) : 0 < K n k l := by
  induction n generalizing k l with
  | zero =>
    obtain ⟨d, hd⟩ := h
    simp only [level] at hd
    have hk : k = 0 := by omega
    have hl : l = 0 := by omega
    simp [K, hk, hl]
  | succ n ih =>
    obtain ⟨d, hd⟩ := h
    unfold level at hd
    cases l with
    | succ l =>
      have hp := ih k l ⟨d, by unfold level; omega⟩
      simp only [K, Nat.succ_ne_zero, if_false, Nat.add_one_sub_one]
      omega
    | zero =>
      cases k with
      | succ k =>
        have hp := ih k 1 ⟨d, by unfold level; omega⟩
        simp [K] at *
        omega
      | zero =>
        have hp := ih 0 1 ⟨d-1, by unfold level; omega⟩
        simpa [K] using hp

private noncomputable def mass (p : Law) (d k l : ℕ) : ℝ := ∑ v, scaled p d k l v

private theorem back_sum (p : Law) {k l i j : ℕ} (hk : Close k i) (hl : Close l j)
    (e : ℕ) : ∑ v : Shapes k l, back p v e i j = mass p e i j := by
  unfold back mass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  rw [← Finset.sum_mul, kernel_sum hk hl, one_mul]

private theorem mass_step {p : Law} (hp : Central p) (d k l : ℕ) :
    mass p d k l =
      mass p d k (l+1) + l * mass p (d+1) k (l-1) +
      l * mass p d (k+1) (l-1) + k * mass p (d+1) (k-1) (l+1) := by
  conv_lhs => unfold mass
  simp_rw [hp.2.2, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [back_sum p (by unfold Close; omega) (by unfold Close; omega),
      back_sum p (by unfold Close; omega) (by unfold Close; omega),
      back_sum p (by unfold Close; omega) (by unfold Close; omega),
      back_sum p (by unfold Close; omega) (by unfold Close; omega)]

private abbrev FieldValues := ℕ → ℕ → ℕ → ℝ

private noncomputable def step (f : FieldValues) (d k l : ℕ) : ℝ :=
  f d k (l+1) + l * f (d+1) k (l-1) + l * f d (k+1) (l-1) +
  k * f (d+1) (k-1) (l+1)

private theorem step_mono {f g : FieldValues} (h : ∀ d k l, f d k l ≤ g d k l)
    (d k l : ℕ) : step f d k l ≤ step g d k l := by
  unfold step
  gcongr <;> apply h

private theorem step_mul (a : ℝ) (g : FieldValues) (d k l : ℕ) :
    step (fun d k l => a * g d k l) d k l = a * step g d k l := by
  unfold step
  ring

/-- If the loss of a nonnegative function in one step dominates a harmonic
function g, iteration bounds every natural multiple of g by the same value. -/
private theorem harmonic_vanish {f g : FieldValues}
    (hf : ∀ d k l, 0 ≤ f d k l) (hg : ∀ d k l, 0 ≤ g d k l)
    (fixed : ∀ d k l, g d k l = step g d k l)
    (loss : ∀ d k l, g d k l + step f d k l ≤ f d k l) :
    ∀ d k l, g d k l = 0 := by
  have bound (n : ℕ) : ∀ d k l, (n : ℝ) * g d k l ≤ f d k l := by
    induction n with
    | zero => simpa using hf
    | succ n ih =>
      intro d k l
      have h := step_mono ih d k l
      rw [step_mul, ← fixed] at h
      have he := loss d k l
      push_cast
      linarith
  intro d k l
  apply le_antisymm _ (hg d k l)
  by_contra! hpos
  obtain ⟨n, hn⟩ := exists_nat_gt (f d k l / g d k l)
  exact (not_lt_of_ge (bound n d k l)) ((div_lt_iff₀ hpos).mp hn)

/-- Commuting the addition of a box in the second coordinate past one
branching step produces two extra terms. -/
private theorem raise_step {a : FieldValues} (ha : ∀ d k l, a d k l = step a d k l)
    (d k l : ℕ) :
    a d k (l+1) = a (d+1) k l + a d (k+1) l +
      step (fun e i j => a e i (j+1)) d k l := by
  rw [ha d k (l+1)]
  cases l <;> simp [step, Nat.cast_add, Nat.cast_one] <;> ring

private theorem support {p : Law} (hp : Central p) :
    ∀ d k l (v : Shapes k l), d ≠ 0 ∨ k ≠ 0 → p d k l v = 0 := by
  let a := mass p
  have nonneg : ∀ d k l, 0 ≤ a d k l := by
    intro d k l
    exact Finset.sum_nonneg fun v _ => div_nonneg (hp.1 d k l v) (Nat.cast_nonneg _)
  have ha : ∀ d k l, a d k l = step a d k l := mass_step hp
  have lower : ∀ d k l, a (d+1) k l = 0 := by
    apply harmonic_vanish (f := fun d k l => a d k (l+1))
      (g := fun d k l => a (d+1) k l)
      (fun _ _ _ => nonneg ..) (fun _ _ _ => nonneg ..)
    · intro d k l
      exact ha (d+1) k l
    · intro d k l
      have h := raise_step ha d k l
      linarith [nonneg d (k+1) l]
  have left : ∀ d k l, a d (k+1) l = 0 := by
    apply harmonic_vanish (f := fun d k l => a d k (l+1))
      (g := fun d k l => a d (k+1) l)
      (fun _ _ _ => nonneg ..) (fun _ _ _ => nonneg ..)
    · intro d k l
      rw [ha d (k+1) l]
      simp [step, lower]
    · intro d k l
      have h := raise_step ha d k l
      linarith [nonneg (d+1) k l]
  intro d k l v hbad
  have hz : a d k l = 0 := by
    rcases hbad with hd | hk
    · obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
      exact lower e k l
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      exact left d i l
  have hle : scaled p d k l v ≤ a d k l :=
    Finset.single_le_sum (fun u _ => div_nonneg (hp.1 d k l u) (Nat.cast_nonneg _))
      (Finset.mem_univ v)
  rw [hz] at hle
  have hk : 0 < (K (level d k l) k l : ℝ) := by
    exact_mod_cast K_pos _ _ _ ⟨d,rfl⟩
  exact le_antisymm (by simpa [scaled, div_le_iff₀ hk] using hle) (hp.1 ..)

end OMA.S_arxiv_2009_08181

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_08181.main :=
  fun _ hp => OMA.S_arxiv_2009_08181.support hp
