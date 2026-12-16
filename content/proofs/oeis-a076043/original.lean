import OMAStatements.S_oeis_a076043

/-!
A076043. The greedy squarefree square-sum walk is surjective

Write A for the visited vertices and B for the missed vertices. If a vertex in A has a
neighbour in B, its successor is strictly smaller than that neighbour. The proof uses
this observation at two different scales.

* A uniform squarefree sieve gives weighted degree estimates, with edge weight twice
  the square root of the sum. It also implies existence of the walk.
* A count of collisions among three-step paths shows that a nonempty B has positive
  lower density, whereas A always has positive upper density.
* Opposite-parity endpoints of different colours give many four-step paths. A second
  sieve keeps all intermediate vertices squarefree.
* Comparing weighted degrees gives a fixed positive increase in the visited mass
  when passing down one scale, contradicting the bound on that mass.

The prime-square divisibility argument and the list recursion adapt parts of the public
proof of oeis-a076043.R1.H1 by @pankajarm, https://lefttosolve.com/r/22437.
Original source at commit 0a46723c8804dd74aa2cbf30c937addfe991f7ce
in lefttosolve2/open-math-agents, proofs/oeis-a076043.R1.H1.lean.
-/


/-! ## Counting residues of square roots -/

namespace A76043
open Finset Filter
open OMA.S_oeis_a076043
open scoped Classical
noncomputable section

abbrev cnt {α : Type} (s : Finset α) : ℝ := s.card

lemma cnt_mono {α : Type} {s t : Finset α} (h : s ⊆ t) : cnt s ≤ cnt t :=
  Nat.cast_le.mpr (card_le_card h)

lemma cnt_inj {α β : Type} {s : Finset α} {t : Finset β} (f : α → β)
    (hf : ∀ x ∈ s, f x ∈ t)
    (hi : ∀ x ∈ s, ∀ y ∈ s, f x = f y → x = y) : cnt s ≤ cnt t :=
  Nat.cast_le.mpr (card_le_card_of_injOn f hf (fun _ hx _ hy ↦ hi _ hx _ hy))

lemma cnt_union {α : Type} [DecidableEq α] (s t : Finset α) : cnt (s ∪ t) ≤ cnt s + cnt t := by
  exact_mod_cast card_union_le s t

lemma cnt_sub {α : Type} [DecidableEq α] (s t : Finset α) : cnt s - cnt t ≤ cnt (s \ t) := by
  have h := cnt_mono (show s ⊆ (s \ t) ∪ t by
    intro x hx
    by_cases ht : x ∈ t <;> simp [hx, ht])
  exact sub_le_iff_le_add.mpr (h.trans (cnt_union _ _))

lemma cnt_cover {α β : Type} [DecidableEq α] {s : Finset α} (t : Finset β) (F : β → Finset α)
    (h : ∀ x ∈ s, ∃ y ∈ t, x ∈ F y) : cnt s ≤ ∑ y ∈ t, cnt (F y) := by
  have hs : s ⊆ t.biUnion F := fun x hx ↦ mem_biUnion.mpr (h x hx)
  have h' : s.card ≤ ∑ y ∈ t, (F y).card := (card_le_card hs).trans card_biUnion_le
  exact_mod_cast h'

lemma cnt_fib {α β : Type} [DecidableEq β] {s : Finset α} (t : Finset β) (f : α → β)
    (h : ∀ x ∈ s, f x ∈ t) : cnt s = ∑ y ∈ t, cnt (s.filter (fun x ↦ f x = y)) := by
  have h' := card_eq_sum_card_fiberwise (show Set.MapsTo f ↑s ↑t from h)
  exact_mod_cast h'

lemma cnt_fib_le {α β : Type} [DecidableEq β] {s : Finset α} (t : Finset β) (f : α → β)
    (h : ∀ x ∈ s, f x ∈ t) {C : ℝ}
    (hc : ∀ y ∈ t, cnt (s.filter (fun x ↦ f x = y)) ≤ C) : cnt s ≤ cnt t * C := by
  rw [cnt_fib t f h]
  simpa [cnt] using sum_le_sum hc

@[simp] lemma cnt_prod {α β : Type} (s : Finset α) (t : Finset β) :
    cnt (s ×ˢ t) = cnt s * cnt t := by simp [cnt]

@[simp] lemma cnt_rng (n : ℕ) : cnt (range n) = n := by simp [cnt]

@[simp] lemma cnt_Ioc (n : ℕ) : cnt (Ioc 0 n) = n := by simp [cnt]

@[simp] lemma cnt_Ioc_add (a n : ℕ) : cnt (Ioc a (a + n)) = n := by simp [cnt]

lemma cnt_filter_add {α : Type} (s : Finset α) (P : α → Prop) [DecidablePred P] :
    cnt (s.filter P) + cnt (s.filter (fun x ↦ ¬ P x)) = cnt s := by
  exact_mod_cast card_filter_add_card_filter_not (s := s) P

lemma mod_count {a L q : ℕ} (hq : 0 < q) {s R : Finset ℕ} (f : ℕ → ℕ)
    (hs : ∀ i ∈ s, i ∈ Ioc a (a + L) ∧ f i ∈ R)
    (hi : ∀ i ∈ s, ∀ j ∈ s, f i = f j → i ≡ j [MOD q]) :
    cnt s ≤ ((L : ℝ) / q + 1) * cnt R := by
  have h : cnt s ≤ cnt (range (L / q + 1) ×ˢ R) := by
    apply cnt_inj (fun i ↦ ((i - a) / q, f i))
    · intro i his
      obtain ⟨hi', hfi⟩ := hs i his
      rw [mem_Ioc] at hi'
      exact mem_product.mpr ⟨mem_range.mpr
        (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : i - a ≤ L))), hfi⟩
    · intro i his j hjs he
      obtain ⟨hd, hf⟩ := Prod.mk.inj he
      have hi' := mem_Ioc.mp (hs i his).1
      have hj' := mem_Ioc.mp (hs j hjs).1
      have he' : (i - a) % q = (j - a) % q := by
        apply Nat.ModEq.add_right_cancel' a
        rw [Nat.sub_add_cancel hi'.1.le, Nat.sub_add_cancel hj'.1.le]
        exact hi i his j hjs hf
      have he'' : i - a = j - a := by
        rw [← Nat.div_add_mod (i - a) q, ← Nat.div_add_mod (j - a) q, hd, he']
      omega
  rw [cnt_prod, cnt_rng, Nat.cast_add, Nat.cast_one] at h
  refine h.trans (mul_le_mul_of_nonneg_right (add_le_add_left ?_ _) (Nat.cast_nonneg _))
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < q)]
  exact_mod_cast Nat.div_mul_le_self L q

def roots (x p : ℕ) := (range (p ^ 2)).filter (fun r ↦ r ^ 2 ≡ x [MOD p ^ 2])

lemma root_mem {x p r : ℕ} (hp : 0 < p) (hr : r ^ 2 ≡ x [MOD p ^ 2]) :
    r % (p ^ 2) ∈ roots x p :=
  mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),
    ((Nat.mod_modEq r _).pow 2).trans hr⟩

lemma prime_sq_or {p x y : ℤ} (hp : Prime p) (hdvd : p * p ∣ x * y)
    (hnot : ¬ (p ∣ x ∧ p ∣ y)) : p * p ∣ x ∨ p * p ∣ y := by
  have hp1 : p ∣ x * y := dvd_trans (dvd_mul_right p p) hdvd
  rcases hp.dvd_or_dvd hp1 with ⟨c, hc⟩ | ⟨c, hc⟩
  · left
    have hny : ¬ p ∣ y := fun hy ↦ hnot ⟨⟨c, hc⟩, hy⟩
    rw [hc, mul_assoc] at hdvd
    have hd2 : p ∣ c * y := (mul_dvd_mul_iff_left hp.ne_zero).mp hdvd
    rcases hp.dvd_or_dvd hd2 with ⟨d, hd⟩ | hy
    · exact ⟨d, by rw [hc, hd, mul_assoc]⟩
    · exact absurd hy hny
  · right
    have hnx : ¬ p ∣ x := fun hx ↦ hnot ⟨hx, ⟨c, hc⟩⟩
    rw [hc, mul_left_comm] at hdvd
    have hd2 : p ∣ x * c := (mul_dvd_mul_iff_left hp.ne_zero).mp hdvd
    rcases hp.dvd_or_dvd hd2 with hx | ⟨d, hd⟩
    · exact absurd hx hnx
    · exact ⟨d, by rw [hc, hd, mul_assoc]⟩

lemma root_pair {x p r s : ℕ} (hx : Squarefree x) (hp : p.Prime) (hp2 : 2 < p)
    (hr : r ∈ roots x p) (hs : s ∈ roots x p) :
    r = s ∨ (p ^ 2 : ℕ) ∣ r + s := by
  simp only [roots, mem_filter, mem_range] at hr hs
  have hpZ := Nat.prime_iff_prime_int.mp hp
  have hh : (p : ℤ) * p ∣ ((r : ℤ) - s) * ((r : ℤ) + s) := by
    have h := Nat.modEq_iff_dvd.mp (hs.2.trans hr.2.symm)
    push_cast at h
    rw [← sq, mul_comm, ← sq_sub_sq]
    exact h
  have hn : ¬ ((p : ℤ) ∣ r - (s : ℤ) ∧ (p : ℤ) ∣ r + (s : ℤ)) := by
    rintro ⟨h₁, h₂⟩
    have ht : (p : ℤ) ∣ 2 * r := by
      rw [show (2 : ℤ) * r = ((r : ℤ) - s) + ((r : ℤ) + s) by ring]
      exact dvd_add h₁ h₂
    have hrp : p ∣ r := by
      rcases hpZ.dvd_or_dvd ht with h2 | h3
      · have h2' : p ∣ 2 := by exact_mod_cast h2
        exact absurd (Nat.le_of_dvd (by decide) h2') (not_le.mpr hp2)
      · exact_mod_cast h3
    have hd : p ^ 2 ∣ x := (hr.2.dvd_iff dvd_rfl).mp (pow_dvd_pow_of_dvd hrp 2)
    exact Nat.squarefree_iff_prime_squarefree.mp hx p hp (by simpa [sq] using hd)
  rcases prime_sq_or hpZ hh hn with hv | hv
  · left
    apply Nat.ModEq.eq_of_lt_of_lt _ hs.1 hr.1 |>.symm
    rw [Nat.modEq_iff_dvd]
    simpa [sq] using hv
  · right
    rw [sq]
    exact_mod_cast hv

lemma roots_le {x p : ℕ} (hx : Squarefree x) (hp : p.Prime) : cnt (roots x p) ≤ 2 := by
  by_cases hp2 : p = 2
  · subst p
    have h4 : ∀ b < 4, ((range 4).filter (fun r ↦ r ^ 2 % 4 = b)).card ≤ 2 := by decide
    exact_mod_cast h4 (x % 4) (Nat.mod_lt _ (by decide))
  rcases (roots x p).eq_empty_or_nonempty with he | ⟨r, hr⟩
  · simp [he, cnt]
  have hp' := hp.two_le
  have h : roots x p ⊆ {r, p ^ 2 - r} := by
    intro s hs
    rcases root_pair hx hp (by omega) hr hs with h | ⟨k, hk⟩
    · simp [h]
    have hr' := mem_range.mp (mem_filter.mp hr).1
    have hs' := mem_range.mp (mem_filter.mp hs).1
    by_cases hk0 : k = 0
    · rw [hk0, mul_zero] at hk
      simp [show s = r by omega]
    have hk1 : k = 1 := by
      by_contra hn
      have hh := Nat.mul_le_mul_left (p ^ 2) (by omega : 2 ≤ k)
      omega
    rw [hk1, mul_one] at hk
    simp [show s = p ^ 2 - r by omega]
  exact_mod_cast (card_le_card h).trans card_le_two

lemma count_bad {x p a L : ℕ} (hx : Squarefree x) (hp : p.Prime) :
    cnt ((Ioc a (a + L)).filter (fun r ↦ r ^ 2 ≡ x [MOD p ^ 2])) ≤
    ((L : ℝ) / (p : ℝ) ^ 2 + 1) * 2 := by
  rw [← Nat.cast_pow]
  refine (mod_count (q := p ^ 2) (R := roots x p) (a := a) (L := L)
    (pow_pos hp.pos _) (fun i ↦ i % (p ^ 2)) ?_ ?_).trans
    (mul_le_mul_of_nonneg_left (roots_le hx hp) (by positivity))
  · intro i hi
    exact ⟨(mem_filter.mp hi).1, root_mem hp.pos (mem_filter.mp hi).2⟩
  · intro i _ j _ h
    exact h

end
end A76043

/-! ## A truncated squarefree sieve -/

namespace A76043
open Finset Filter
open scoped Classical
noncomputable section

lemma sum_inj_le {α β : Type} {s : Finset α} {t : Finset β} {f : α → ℝ} {g : β → ℝ}
    (i : α → β) (hi : ∀ x ∈ s, i x ∈ t)
    (hinj : ∀ x ∈ s, ∀ y ∈ s, i x = i y → x = y)
    (hle : ∀ x ∈ s, f x ≤ g (i x)) (hg : ∀ y ∈ t, 0 ≤ g y) :
    ∑ x ∈ s, f x ≤ ∑ y ∈ t, g y := by
  calc
    _ ≤ ∑ x ∈ s, g (i x) := sum_le_sum hle
    _ = ∑ y ∈ s.image i, g y := (sum_image (fun _ hx _ hy ↦ hinj _ hx _ hy)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hi) (fun y hy _ ↦ hg y hy)

lemma inv_tel {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    ∑ i ∈ Icc m n, 1 / ((i : ℝ) * (i + 1)) ≤ 1 / (m : ℝ) := by
  calc
    _ = ∑ i ∈ Icc m n, (-(1 / ((i + 1 : ℕ) : ℝ)) - -(1 / (i : ℝ))) := by
      refine sum_congr rfl ?_
      intro i hi
      have hi' := hm.trans_le (mem_Icc.mp hi).1
      push_cast
      field_simp
      ring
    _ = -(1 / ((n + 1 : ℕ) : ℝ)) - -(1 / (m : ℝ)) :=
      sum_Icc_sub hmn (fun i ↦ -(1 / (i : ℝ)))
    _ ≤ _ := by linarith [show 0 ≤ 1 / ((n + 1 : ℕ) : ℝ) by positivity]

lemma inv_tail {s : Finset ℕ} {P : ℕ} (hp : 0 < P) (hs : ∀ n ∈ s, P < n) :
    ∑ n ∈ s, 1 / (n : ℝ) ^ 2 ≤ 1 / (P : ℝ) := by
  refine le_trans ?_ (inv_tel hp (Nat.le_add_right P (s.sup id)))
  apply sum_inj_le (fun n ↦ n - 1)
  · intro n hn
    have h : n ≤ s.sup id := le_sup (f := id) hn
    have := hs n hn
    rw [mem_Icc]
    omega
  · intro n hn k hk h
    have := hs n hn
    have := hs k hk
    omega
  · intro n hn
    have hn' : 1 < n := by have := hs n hn; omega
    have hn'' : 1 < (n : ℝ) := by exact_mod_cast hn'
    rw [Nat.cast_sub hn'.le, Nat.cast_one]
    apply one_div_le_one_div_of_le
    · exact mul_pos (by linarith) (by linarith)
    · nlinarith
  · intro i _
    positivity

lemma inv_odd {s : Finset ℕ} {m : ℕ} (hm : 0 < m)
    (hs : ∀ n ∈ s, 2 * m + 1 ≤ n ∧ n % 2 = 1) :
    ∑ n ∈ s, 1 / (n : ℝ) ^ 2 ≤ 1 / (4 * (m : ℝ)) := by
  have h := mul_le_mul_of_nonneg_left (inv_tel hm (Nat.le_add_right m (s.sup id)))
    (by norm_num : (0 : ℝ) ≤ 1/4)
  rw [← show 1 / (4 * (m : ℝ)) = 1/4 * (1 / (m : ℝ)) by ring] at h
  rw [mul_sum] at h
  refine le_trans ?_ h
  apply sum_inj_le (fun n ↦ n / 2)
  · intro n hn
    have h' : n ≤ s.sup id := le_sup (f := id) hn
    have := hs n hn
    rw [mem_Icc]
    omega
  · intro n hn k hk h'
    have := hs n hn
    have := hs k hk
    omega
  · intro n hn
    have hc : (n : ℝ) = 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
      have := hs n hn
      exact_mod_cast (by omega : n = 2 * (n / 2) + 1)
    have hn' : 0 < n / 2 := by have := hs n hn; omega
    rw [← show 1 / (4 * (((n / 2 : ℕ) : ℝ) * (((n / 2 : ℕ) : ℝ) + 1))) =
      1 / 4 * (1 / (((n / 2 : ℕ) : ℝ) * (((n / 2 : ℕ) : ℝ) + 1))) by field_simp]
    apply one_div_le_one_div_of_le (by positivity)
    rw [hc]
    nlinarith
  · intro i _
    positivity

lemma prime_inv_sum (P : ℕ) :
    ∑ p ∈ P.primesLE, 1 / (p : ℝ) ^ 2 ≤ 35 / 72 := by
  rw [← sum_filter_add_sum_filter_not P.primesLE (fun p ↦ 5 ≤ p)]
  have h1 := inv_odd (m := 2) (s := P.primesLE.filter (fun p ↦ 5 ≤ p))
    (by decide) (by
      intro p hp
      simp only [mem_filter, Nat.mem_primesLE] at hp
      exact ⟨hp.2, hp.1.2.mod_two_eq_one_iff_ne_two.mpr (by omega)⟩)
  have h2 : P.primesLE.filter (fun p ↦ ¬5 ≤ p) ⊆ {2, 3} := by
    intro p hp
    simp only [mem_filter, Nat.mem_primesLE] at hp
    have := hp.1.2.two_le
    have := hp.1.2.eq_two_or_odd
    simp only [mem_insert, mem_singleton]
    omega
  have h3 := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ ↦ 1 / (p : ℝ) ^ 2) h2
    (fun _ _ _ ↦ by positivity)
  norm_num at h1 h3 ⊢
  linarith

lemma prime_few {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n.primeCounting : ℝ) ≤ ε * n := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually
    (Chebyshev.eventually_primeCounting_le (show (0:ℝ) < 1 by norm_num)),
    (Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop ((Real.log 4 + 1) / ε)),
    eventually_gt_atTop 1] with n h hn hn1
  rw [Nat.floor_natCast] at h
  change (Real.log 4 + 1) / ε ≤ Real.log n at hn
  rw [div_le_iff₀ he] at hn
  refine h.trans ?_
  rw [div_le_iff₀ (Real.log_pos (by exact_mod_cast hn1 : 1 < (n : ℝ)))]
  nlinarith [mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α := ℝ) n)]

def pass (x P r : ℕ) : Prop := ∀ p ∈ P.primesLE, ¬ r ^ 2 ≡ x [MOD p ^ 2]

def period (P : ℕ) : ℕ := 1000 * (P+1) * (P.factorial ^ 2)

def res (x P : ℕ) : Finset ℕ := (Ioc 0 (period P)).filter (pass x P)

def dens (P x : ℕ) := cnt (res x P) / period P

lemma period_ge (P : ℕ) : 1000 * (P + 1) ≤ period P :=
  Nat.le_mul_of_pos_right _ (pow_pos (Nat.factorial_pos _) _)

lemma period_pos (P : ℕ) : 0 < period P := by
  have := period_ge P
  omega

lemma pass_eq {x P r s : ℕ} (h : r ≡ s [MOD period P]) :
    pass x P r ↔ pass x P s := by
  unfold pass
  refine forall_congr' (fun p ↦ forall_congr' (fun hp ↦ not_congr ?_))
  have hh := Nat.mem_primesLE.mp hp
  have hd : p ^ 2 ∣ period P := dvd_mul_of_dvd_right
    (pow_dvd_pow_of_dvd (Nat.dvd_factorial hh.2.pos hh.1) _) _
  have hm := (h.of_dvd hd).pow 2
  exact ⟨fun hr ↦ hm.symm.trans hr, fun hs ↦ hm.trans hs⟩

lemma dens_le (P x : ℕ) : dens P x ≤ 1 := by
  have := period_pos P
  rw [dens, div_le_iff₀ (by positivity : (0:ℝ) < period P), one_mul]
  simpa [res, cnt] using cnt_mono (filter_subset (pass x P) (Ioc 0 (period P)))

lemma bad_total {x : ℕ} (hx : Squarefree x) {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime)
    (a L : ℕ) : cnt ((Ioc a (a + L)).filter (fun r ↦ ∃ p ∈ s, r ^ 2 ≡ x [MOD p ^ 2])) ≤
      2 * (L : ℝ) * (∑ p ∈ s, 1 / (p : ℝ)^2) + 2 * cnt s := by
  refine (cnt_cover s (fun p ↦ (Ioc a (a + L)).filter
      (fun r ↦ r ^ 2 ≡ x [MOD p ^ 2])) ?_).trans ?_
  · intro i hi
    obtain ⟨h, p, hp, he⟩ := mem_filter.mp hi
    exact ⟨p, hp, mem_filter.mpr ⟨h, he⟩⟩
  · refine (sum_le_sum (fun p hp ↦ count_bad (a := a) (L := L) hx (hs p hp))).trans ?_
    rw [mul_sum, mul_comm 2 (cnt s), ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
    apply sum_le_sum
    intros
    exact le_of_eq (by ring)

lemma dens_ge {x : ℕ} (hx : Squarefree x) (P : ℕ) : (1:ℝ)/40 ≤ dens P x := by
  let M := period P
  have h := bad_total hx (s := P.primesLE) (fun p hp ↦ (Nat.mem_primesLE.mp hp).2) 0 M
  have h' := cnt_filter_add (Ioc 0 M) (pass x P)
  simp only [zero_add] at h
  have he : (Ioc 0 M).filter (fun r ↦ ¬ pass x P r) =
      (Ioc 0 M).filter (fun r ↦ ∃ p ∈ P.primesLE, r ^ 2 ≡ x [MOD p ^ 2]) := by
    ext r
    simp [pass]
  rw [he, cnt_Ioc] at h'
  have hm : 1000 * ((P : ℝ) + 1) ≤ M := by exact_mod_cast period_ge P
  have hpc : cnt P.primesLE ≤ (P : ℝ) + 1 := by
    rw [← Nat.cast_one, ← Nat.cast_add, ← cnt_rng]
    apply cnt_mono
    exact fun p hp ↦ mem_range.mpr (Nat.lt_succ_of_le (Nat.mem_primesLE.mp hp).1)
  have hM := period_pos P
  rw [dens, le_div_iff₀ (by positivity : (0 : ℝ) < period P)]
  change 1 / 40 * (M : ℝ) ≤ cnt ((Ioc 0 M).filter (pass x P))
  linarith [mul_le_mul_of_nonneg_left (prime_inv_sum P) (Nat.cast_nonneg (α := ℝ) M)]

def bigBad (x P H r : ℕ) : Prop :=
  ∃ p ∈ H.primesLE.filter (P < ·), r ^ 2 ≡ x [MOD p ^ 2]

lemma bigBad_le {x P : ℕ} (hx : Squarefree x) (hP : 0 < P) (H a L : ℕ) :
    cnt ((Ioc a (a + L)).filter (bigBad x P H)) ≤
      2 * (L : ℝ) * (1 / (P : ℝ)) + 2 * H.primeCounting := by
  rw [show (Ioc a (a + L)).filter (bigBad x P H) =
    (Ioc a (a + L)).filter (fun r ↦ ∃ p ∈ H.primesLE.filter (P < ·), r ^ 2 ≡ x [MOD p ^ 2])
    by ext; simp [bigBad]]
  apply (bad_total hx (s := H.primesLE.filter (P < ·))
    (fun _ hp ↦ (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2) a L).trans
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (inv_tail hP (fun _ h ↦ (mem_filter.mp h).2)) (by positivity)
  · rw [← Nat.primesLE_card_eq_primeCounting]
    exact mul_le_mul_of_nonneg_left (cnt_mono (filter_subset _ _)) (by norm_num)

lemma pass_of_sqfree {x P r : ℕ} (hxr : x ≤ r ^ 2) (hs : Squarefree (r ^ 2 - x)) :
    pass x P r := by
  intro p hp h
  exact Nat.squarefree_iff_prime_squarefree.mp hs p (Nat.mem_primesLE.mp hp).2
    (by rw [← sq]; exact (Nat.modEq_iff_dvd' hxr).mp h.symm)

lemma sqfree_of_pass {x P H r : ℕ} (hxr : x < r ^ 2) (hh : r ^ 2 - x ≤ H ^ 2)
    (hs : pass x P r) (hb : ¬ bigBad x P H r) : Squarefree (r ^ 2 - x) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hd
  rw [← sq] at hd
  have hpH := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    ((Nat.le_of_dvd (by omega) hd).trans hh)
  have he := ((Nat.modEq_iff_dvd' hxr.le).mpr hd).symm
  by_cases h : p ≤ P
  · exact hs p (Nat.mem_primesLE.mpr ⟨h, hp⟩) he
  · exact hb ⟨p, mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpH, hp⟩, by omega⟩, he⟩

end
end A76043

/-! ## Weighted sums from interval counts -/

namespace A76043
open Finset Filter
open scoped Classical
noncomputable section

lemma period_count (a L M : ℕ) (hM : 0 < M) (F : ℕ → Prop) [DecidablePred F]
    (hf : ∀ i j, i ≡ j [MOD M] → (F i ↔ F j)) :
    cnt ((Ioc a (a + L)).filter F) ≤
      (cnt ((Ioc 0 M).filter F) / (M : ℝ)) * L + M := by
  let f : ℕ → ℕ := fun i ↦ (i - 1) % M + 1
  have he (i : ℕ) (hi : 0 < i) : f i ≡ i [MOD M] := by
    unfold f
    simpa [Nat.sub_add_cancel hi] using (Nat.mod_modEq (i - 1) M).add_right 1
  have ht := cnt_mono (filter_subset F (Ioc 0 M))
  rw [cnt_Ioc] at ht
  refine (mod_count (a := a) (L := L) (R := (Ioc 0 M).filter F) hM f ?_ ?_).trans ?_
  · intro i hi
    obtain ⟨hi', hiF⟩ := mem_filter.mp hi
    exact ⟨hi', mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.succ_pos _, Nat.mod_lt _ hM⟩,
      (hf _ _ (he i (Nat.zero_le a |>.trans_lt (mem_Ioc.mp hi').1))).mpr hiF⟩⟩
  · intro i hi j hj hij
    have h1 := he i ((Nat.zero_le a).trans_lt (mem_Ioc.mp (mem_filter.mp hi).1).1)
    have h2 := he j ((Nat.zero_le a).trans_lt (mem_Ioc.mp (mem_filter.mp hj).1).1)
    rw [hij] at h1
    exact h1.symm.trans h2
  · rw [add_mul, one_mul]
    convert add_le_add (le_refl _) ht using 2
    ring

def sfroot (x r : ℕ) := Squarefree (r ^ 2 - x)

def err (P H : ℕ) : ℝ :=
  period P + 2 * (H : ℝ) * (1 / (P : ℝ)) + 2 * H.primeCounting

lemma err_nn (P H : ℕ) : 0 ≤ err P H := by unfold err; positivity

lemma prefix_count {x a L H P : ℕ} (hx : Squarefree x) (hp : 0 < P) (hl : L ≤ H)
    (hb : ∀ r ∈ Ioc a (a + L), x < r ^ 2 ∧ r ^ 2 - x ≤ H ^ 2) :
    |cnt ((Ioc a (a + L)).filter (sfroot x)) - dens P x * L| ≤ err P H := by
  have hm := period_pos P
  have hu := period_count a L (period P) hm (pass x P) (fun _ _ h ↦ pass_eq h)
  have hv := period_count a L (period P) hm (fun r ↦ ¬pass x P r)
    (fun _ _ h ↦ not_congr (pass_eq h))
  have hw := cnt_filter_add (Ioc 0 (period P)) (pass x P)
  have hw' := cnt_filter_add (Ioc a (a + L)) (pass x P)
  rw [cnt_Ioc] at hw
  rw [cnt_Ioc_add] at hw'
  have hsum : dens P x + cnt ((Ioc 0 (period P)).filter (fun r ↦ ¬pass x P r)) / period P = 1 := by
    rw [dens, res, ← add_div, hw, div_self (by positivity)]
  have hb' := bigBad_le hx hp H a L
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · have hs : (Ioc a (a + L)).filter (sfroot x) ⊆ (Ioc a (a + L)).filter (pass x P) := by
      intro r hr
      obtain ⟨hr, hs⟩ := mem_filter.mp hr
      exact mem_filter.mpr ⟨hr, pass_of_sqfree (hb r hr).1.le hs⟩
    change _ ≤ dens P x * L + period P at hu
    unfold err
    linarith only [cnt_mono hs, hu, show (0:ℝ) ≤ 2 * H * (1 / (P:ℝ)) by positivity,
      Nat.cast_nonneg (α := ℝ) H.primeCounting]
  · have hs : (Ioc a (a + L)).filter (pass x P) \ (Ioc a (a + L)).filter (bigBad x P H) ⊆
        (Ioc a (a + L)).filter (sfroot x) := by
      intro r hr
      obtain ⟨hr, hn⟩ := mem_sdiff.mp hr
      obtain ⟨hr, ht⟩ := mem_filter.mp hr
      exact mem_filter.mpr ⟨hr, sqfree_of_pass (hb r hr).1 (hb r hr).2 ht
        (fun h ↦ hn (mem_filter.mpr ⟨hr, h⟩))⟩
    have hsub := (cnt_sub _ _).trans (cnt_mono hs)
    have hL : (L : ℝ) ≤ H := by exact_mod_cast hl
    unfold err
    linarith only [hv, hw', congrArg (fun b : ℝ ↦ b * L) hsum, hb', hsub,
      mul_le_mul_of_nonneg_right hL (show (0:ℝ) ≤ 1 / (P : ℝ) by positivity)]

def pref (a L : ℕ) (f : ℕ → ℝ) := ∑ r ∈ Ioc a (a + L), f r

lemma pref_succ (a L : ℕ) (f : ℕ → ℝ) :
    pref a (L + 1) f = pref a L f + f (a + L + 1) := by
  unfold pref
  rw [← Nat.add_assoc, sum_Ioc_succ_top (Nat.le_add_right _ _)]

lemma wsum_pref (a L : ℕ) (f : ℕ → ℝ) :
    pref a L (fun r ↦ 2 * r * f r) =
      2 * ((a : ℝ) + L) * pref a L f - 2 * ∑ i ∈ range L, pref a i f := by
  induction L with
  | zero => simp [pref]
  | succ L ih =>
    rw [pref_succ, ih, pref_succ, sum_range_succ]
    push_cast
    ring

lemma weighted_pref_le (a L : ℕ) (f : ℕ → ℝ) {E : ℝ} (he : 0 ≤ E)
    (hf : ∀ i ≤ L, |pref a i f| ≤ E) :
    |pref a L (fun r ↦ 2 * r * f r)| ≤ 4 * ((a : ℝ) + L) * E := by
  have h := abs_sum_le_sum_abs (fun i ↦ pref a i f) (range L)
  have h' := h.trans (sum_le_sum (s := range L) (fun i hi ↦ hf i (mem_range.mp hi).le))
  rw [sum_const, card_range, nsmul_eq_mul] at h'
  rw [wsum_pref]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul 2 (∑ i ∈ range L, pref a i f),
    abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * ((a:ℝ) + L)),
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  refine (add_le_add (mul_le_mul_of_nonneg_left (hf L le_rfl) (by positivity))
    (mul_le_mul_of_nonneg_left h' (by norm_num : (0:ℝ) ≤ 2))).trans ?_
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) a) he]

def wroots (x a L : ℕ) : ℝ := ∑ r ∈ (Ioc a (a + L)).filter (sfroot x), 2 * (r : ℝ)

lemma weight_iv (a L : ℕ) :
    (∑ r ∈ Ioc a (a + L), 2 * (r : ℝ)) =
      ((a : ℝ) + L) ^ 2 + ((a : ℝ) + L) - (a ^ 2 + (a : ℝ)) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [← Nat.add_assoc, sum_Ioc_succ_top (Nat.le_add_right _ _), ih]
    push_cast
    ring

lemma wroots_est {x a L H P : ℕ} (hx : Squarefree x) (hp : 0 < P) (hl : L ≤ H)
    (hb : ∀ r ∈ Ioc a (a + L), x < r ^ 2 ∧ r ^ 2 - x ≤ H ^ 2) :
    |wroots x a L - dens P x * (((a : ℝ) + L) ^ 2 + ((a : ℝ) + L) - (a ^ 2 + (a : ℝ)))| ≤
      4 * ((a : ℝ) + L) * err P H := by
  let f : ℕ → ℝ := fun r ↦ (if sfroot x r then 1 else 0) - dens P x
  have h (i : ℕ) (hi : i ≤ L) : |pref a i f| ≤ err P H := by
    have hsub : Ioc a (a + i) ⊆ Ioc a (a + L) := Ioc_subset_Ioc le_rfl (by omega)
    have hv := prefix_count (a := a) hx hp (hi.trans hl) (fun r hr ↦ hb r (hsub hr))
    simp only [pref, f, sum_sub_distrib, ← sum_filter, sum_const, nsmul_eq_mul,
      Nat.card_Ioc, Nat.add_sub_cancel_left, mul_one]
    rw [mul_comm _ (dens P x)]
    exact hv
  have hh := weighted_pref_le a L f (err_nn _ _) h
  simp only [pref, f, mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib,
    ← sum_filter, ← sum_mul, weight_iv] at hh
  rw [mul_comm _ (dens P x)] at hh
  exact hh

end
end A76043

/-! ## Uniform estimates for the weighted degrees -/

namespace A76043
open Finset Filter
open scoped Classical
noncomputable section

def Valid (x : ℕ) := 1 < x ∧ Squarefree x

def ground (N : ℕ) := (Ioc 0 (N ^ 2)).filter Valid

@[simp] lemma mem_ground {x N} : x ∈ ground N ↔ Valid x ∧ x ≤ N ^ 2 := by
  simp only [ground, mem_filter, mem_Ioc, Valid]
  grind

lemma ground_size (N : ℕ) : cnt (ground N) ≤ (N : ℝ) ^ 2 := by
  rw [← Nat.cast_pow]
  exact (cnt_mono (filter_subset Valid (Ioc 0 (N ^ 2)))).trans (by rw [cnt_Ioc])

def edge (x y : ℕ) : ℝ := if IsSquare (x + y) then 2 * ((x + y).sqrt : ℝ) else 0

lemma edge_symm (x y : ℕ) : edge x y = edge y x := by simp [edge, Nat.add_comm x y]

lemma edge_nn (x y : ℕ) : 0 ≤ edge x y := by unfold edge; split <;> positivity

lemma edge_of {x y k : ℕ} (h : x + y = k ^ 2) : edge x y = 2 * (k : ℝ) := by
  have hs : IsSquare (x+y) := ⟨k, h.trans (sq k)⟩
  rw [edge, if_pos hs, h, sq, Nat.sqrt_eq]

lemma edge_bound {x y N : ℕ} (hx : x ≤ N ^ 2) (hy : y ≤ N ^ 2) :
    edge x y ≤ 4 * (N : ℝ) := by
  have hs : Nat.sqrt (x+y) ≤ 2 * N := by
    apply Nat.lt_succ_iff.mp
    rw [Nat.sqrt_lt]
    nlinarith
  have hs' : ((x+y).sqrt : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hs
  unfold edge
  split <;> linarith [Nat.cast_nonneg (α := ℝ) N]

def degree (x H : ℕ) : ℝ := ∑ y ∈ ground H, edge x y

lemma degree_roots {x H : ℕ} (hH : 0 < H) :
    degree x H = wroots x (x + 1).sqrt ((x + H ^ 2).sqrt - (x + 1).sqrt) := by
  let a := (x + 1).sqrt
  let b := (x + H ^ 2).sqrt
  have hab : a ≤ b := Nat.sqrt_le_sqrt (by nlinarith)
  have hmem (r : ℕ) : r ∈ Ioc a b ↔ x + 1 < r ^ 2 ∧ r ^ 2 ≤ x + H ^ 2 := by
    simp only [mem_Ioc, a, b, ← Nat.le_sqrt', not_le.symm]
  unfold degree edge wroots
  change _ = ∑ r ∈ (Ioc a (a + (b - a))).filter (sfroot x), 2 * (r : ℝ)
  rw [Nat.add_sub_of_le hab, ← sum_filter]
  symm
  apply sum_bij (fun r _ ↦ r ^ 2 - x)
  · intro r hr
    simp only [mem_filter, hmem, sfroot] at hr
    rw [mem_filter, mem_ground]
    exact ⟨⟨⟨by omega, hr.2⟩, by omega⟩, ⟨r, by rw [Nat.add_sub_of_le (by omega), sq]⟩⟩
  · intro r hr s hs h
    simp only [mem_filter, hmem] at hr hs
    have he : r ^ 2 = s ^ 2 := by omega
    exact Nat.pow_left_injective (by decide : 2 ≠ 0) he
  · intro y hy
    simp only [mem_filter, mem_ground, Valid] at hy
    obtain ⟨⟨⟨hy1, hy2⟩, hy3⟩, k, hk⟩ := hy
    rw [← sq] at hk
    refine ⟨k, ?_, by omega⟩
    simp only [mem_filter, hmem, sfroot, ← hk, Nat.add_sub_cancel_left]
    exact ⟨⟨by omega, by omega⟩, hy2⟩
  · intro r hr
    simp only [mem_filter, hmem] at hr
    rw [Nat.add_sub_of_le (by omega), sq, Nat.sqrt_eq]

lemma sqrt_error (x : ℕ) :
    |(x.sqrt : ℝ) ^ 2 + x.sqrt - x| ≤ (x.sqrt : ℝ) + 1 := by
  have h1 : (x.sqrt : ℝ) ^ 2 ≤ x := by exact_mod_cast (Nat.le_sqrt'.mp le_rfl)
  have h2 : (x : ℝ) < ((x.sqrt : ℝ) + 1) * (x.sqrt + 1) := by
    exact_mod_cast Nat.lt_succ_sqrt x
  rw [abs_le]
  constructor <;> nlinarith

lemma degree_error {x H R P : ℕ} (hx : Squarefree x) (hxR : x ≤ R ^ 2) (hH : 0 < H)
    (hr : H ≤ R) (hp : 0 < P) :
    |degree x H - dens P x * (H : ℝ) ^ 2| ≤
      8 * (R : ℝ) * err P (2*R) + 4 * R + 3 := by
  let a := (x + 1).sqrt
  let b := (x + H ^ 2).sqrt
  have hab : a ≤ b := Nat.sqrt_le_sqrt (by nlinarith)
  have hb : b ≤ 2 * R := by
    apply Nat.lt_succ_iff.mp
    rw [Nat.sqrt_lt]
    nlinarith
  have hL : b - a ≤ 2 * R := by omega
  have h := wroots_est (a := a) hx hp hL (by
    intro r h
    rw [Nat.add_sub_of_le hab, mem_Ioc] at h
    have h1 := Nat.sqrt_lt.mp h.1
    have h2 := Nat.le_sqrt'.mp h.2
    rw [← sq] at h1
    have h3 : H ^ 2 ≤ (2 * R) ^ 2 := by nlinarith
    exact ⟨by omega, by omega⟩)
  have hs : (a : ℝ) + ((b - a : ℕ) : ℝ) = b := by exact_mod_cast Nat.add_sub_of_le hab
  have hb' : (b : ℝ) ≤ 2 * R := by exact_mod_cast hb
  have ha' : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  rw [hs] at h
  have h1 := sqrt_error (x + 1)
  have h2 := sqrt_error (x + H ^ 2)
  rw [Nat.cast_add, Nat.cast_one] at h1
  rw [Nat.cast_add, Nat.cast_pow] at h2
  change |(a : ℝ) ^ 2 + a - (x + 1 : ℝ)| ≤ (a : ℝ) + 1 at h1
  change |(b : ℝ) ^ 2 + b - ((x : ℝ) + H ^ 2)| ≤ (b : ℝ) + 1 at h2
  have h3 : |((b : ℝ)^2 + b - (a ^ 2 + (a : ℝ))) - H ^ 2| ≤ 4 * (R : ℝ) + 3 := by
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith
  have hd : 0 ≤ dens P x := le_trans (by norm_num) (dens_ge hx P)
  rw [degree_roots hH]
  refine (abs_sub_le _ (dens P x * ((b : ℝ)^2 + b - (a^2 + (a:ℝ)))) _).trans ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg hd, add_assoc _ (4 * (R : ℝ))]
  exact add_le_add (h.trans (mul_le_mul_of_nonneg_right (by linarith) (err_nn _ _)))
    ((mul_le_of_le_one_left (abs_nonneg _) (dens_le _ _)).trans h3)

lemma eventual_scale {e : ℝ} (he : 0 < e) (B : ℝ) :
    ∀ᶠ N : ℕ in atTop, B ≤ e * N := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (B / e))]
    with N h
  exact (div_le_iff₀' he).mp h

lemma degree_est {e : ℝ} (he : 0 < e) :
    ∃ P : ℕ, ∀ᶠ R : ℕ in atTop, ∀ x ∈ ground R, ∀ H : ℕ, 0 < H → H ≤ R →
      |degree x H - dens P x * (H : ℝ) ^ 2| ≤ e * (R : ℝ) ^ 2 := by
  have he' : 0 < e / 100 := by positivity
  obtain ⟨P, hP⟩ := exists_nat_gt (100 / e)
  have hP' : 0 < (P : ℝ) := lt_trans (by positivity) hP
  have hp : 0 < P := by exact_mod_cast hP'
  have hPinv : 1 / (P : ℝ) ≤ e / 100 := by
    field_simp
    linarith [(div_lt_iff₀ he).mp hP]
  refine ⟨P, ?_⟩
  have ht : Tendsto (fun R : ℕ ↦ 2 * R) atTop atTop :=
    tendsto_atTop_mono (f := fun R : ℕ ↦ R) (fun R ↦ by omega) tendsto_id
  filter_upwards [ht.eventually (prime_few he'), eventual_scale he' (period P + 1),
    eventually_ge_atTop 1] with R hpi hr hR
  intro x hx H hh hhr
  obtain ⟨⟨_, hs⟩, hxR⟩ := mem_ground.mp hx
  refine (degree_error hs hxR hh hhr hp).trans ?_
  have hR' : (1:ℝ) ≤ R := by exact_mod_cast hR
  change ((2 * R).primeCounting : ℝ) ≤ _ at hpi
  push_cast at hpi
  have hE : err P (2*R) + 1 ≤ 9 * (e / 100) * R := by
    unfold err
    push_cast
    linarith [mul_le_mul_of_nonneg_right hPinv (Nat.cast_nonneg (α := ℝ) R)]
  nlinarith [mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg (α := ℝ) R),
    show 0 ≤ e * (R : ℝ) ^ 2 by positivity]

end
end A76043

/-! ## Existence of the greedy walk -/

namespace A76043
open Finset Filter
open OMA.S_oeis_a076043
open scoped Classical
noncomputable section

lemma cnt_pos {α : Type} {s : Finset α} : 0 < cnt s ↔ s.Nonempty := by
  rw [cnt, Nat.cast_pos, card_pos]

lemma tendsto_double : Tendsto (fun R : ℕ ↦ 2 * R) atTop atTop :=
  tendsto_atTop_mono (f := fun R : ℕ ↦ R) (fun R ↦ by omega) tendsto_id

def choices (x L : ℕ) := (Ioc L (L + L)).filter (sfroot x)

lemma many_choices :
    ∀ᶠ L : ℕ in atTop, ∀ x : ℕ, Squarefree x → x < L ^ 2 →
      (L : ℝ) / 100 ≤ cnt (choices x L) := by
  obtain ⟨P, hP⟩ : ∃ P : ℕ, 1000 ≤ P := ⟨1000, le_rfl⟩
  have hp : 0 < P := by omega
  have hPinv : 1 / (P : ℝ) ≤ 1/1000 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hP)
  filter_upwards [tendsto_double.eventually
    (prime_few (show (0:ℝ) < 1/1000 by norm_num)),
    eventual_scale (show (0:ℝ) < 1/1000 by norm_num) (period P)] with L hpi hL
  intro x hx hh
  have h := prefix_count (a := L) (L := L) (H := 2 * L) hx hp (by omega) (by
    intro r hr
    rw [mem_Ioc] at hr
    have h1 : L ^ 2 < r ^ 2 := Nat.pow_lt_pow_left hr.1 (by decide)
    have h2 : r ^ 2 ≤ (2 * L) ^ 2 := Nat.pow_le_pow_left (by omega) _
    omega)
  rw [abs_le] at h
  unfold err at h
  change ((2 * L).primeCounting : ℝ) ≤ _ at hpi
  push_cast at h hpi
  unfold choices
  linarith only [h.1, hpi, hL, mul_le_mul_of_nonneg_right hPinv
    (Nat.cast_nonneg (α := ℝ) L), mul_le_mul_of_nonneg_right (dens_ge hx P)
    (Nat.cast_nonneg (α := ℝ) L)]

lemma choice_valid {x L r : ℕ} (hh : x < L ^ 2) (hr : r ∈ choices x L) :
    Valid (r ^ 2 - x) ∧ r ^ 2 - x ≤ (2 * L) ^ 2 ∧ x + (r ^ 2 - x) = r ^ 2 := by
  obtain ⟨hr, hs⟩ := mem_filter.mp hr
  rw [mem_Ioc] at hr
  have h1 := Nat.pow_lt_pow_left hr.1 (by decide : 2 ≠ 0)
  have h2 : r ^ 2 ≤ (2 * L) ^ 2 := Nat.pow_le_pow_left (by omega) _
  exact ⟨⟨by omega, hs⟩, by omega, by omega⟩

lemma exists_eligible_next (a : ℕ) (used : Finset ℕ) (_ha : 1 < a) (hs : Squarefree a) :
    ∃ m : ℕ, eligible used a m := by
  obtain ⟨L, hL, hl⟩ := (many_choices.and (eventually_gt_atTop (a + used.sup id))).exists
  have hL' : 0 < L := by omega
  have hL'' : a < L ^ 2 := by nlinarith
  obtain ⟨r, hr⟩ := cnt_pos.mp (lt_of_lt_of_le (by positivity) (hL a hs hL''))
  obtain ⟨⟨hh, hsf⟩, _, hsq⟩ := choice_valid hL'' hr
  refine ⟨r ^ 2 - a, hh, hsf, ?_, r, hsq.trans (sq r)⟩
  intro hm
  have hM : r ^ 2 - a ≤ used.sup id := le_sup (f := id) hm
  have h1 := (mem_Ioc.mp (mem_filter.mp hr).1).1
  nlinarith

/- The list recursion below adapts the public proof of oeis-a076043.R1.H1.
   Existence at each step follows here from the uniform estimate above. -/
private noncomputable def nextTerm (L : List ℕ) : ℕ := by
  classical
  exact if h : ∃ m : ℕ, eligible L.toFinset (L.getLastD 2) m then Nat.find h else 0

private lemma nextTerm_spec (L : List ℕ) (h : ∃ m : ℕ, eligible L.toFinset (L.getLastD 2) m) :
    eligible L.toFinset (L.getLastD 2) (nextTerm L) ∧
    ∀ m : ℕ, eligible L.toFinset (L.getLastD 2) m → nextTerm L ≤ m := by
  classical
  have heq : nextTerm L = Nat.find h := by
    unfold nextTerm
    exact dif_pos h
  rw [heq]
  exact ⟨Nat.find_spec h, fun m hm ↦ Nat.find_min' h hm⟩

private noncomputable def buildSeq : ℕ → List ℕ
  | 0 => [2]
  | k + 1 => buildSeq k ++ [nextTerm (buildSeq k)]

private noncomputable def greedySeq (n : ℕ) : ℕ :=
  if n = 0 then 0 else (buildSeq (n - 1)).getD (n - 1) 0

private lemma buildSeq_length (k : ℕ) : (buildSeq k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [buildSeq, ih]

private lemma getLastD_append_singleton (L : List ℕ) (x d : ℕ) :
    (L ++ [x]).getLastD d = x := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t' => exact ih

private lemma greedySeq_succ (k : ℕ) : greedySeq (k + 2) = nextTerm (buildSeq k) := by
  unfold greedySeq
  simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
    show k + 2 - 1 = k + 1 by omega]
  rw [buildSeq, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [buildSeq_length]),
    buildSeq_length, Nat.sub_self]
  rfl

private lemma buildSeq_getLastD (k : ℕ) : (buildSeq k).getLastD 2 = greedySeq (k + 1) := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [buildSeq, getLastD_append_singleton, greedySeq_succ]

private lemma buildSeq_toFinset (k : ℕ) :
    (buildSeq k).toFinset = (Finset.Icc 1 (k + 1)).image greedySeq := by
  induction k with
  | zero =>
    ext x
    simp [buildSeq, greedySeq]
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 2) = insert (k + 2) (Finset.Icc 1 (k + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    simp only [buildSeq, List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
      insert_empty_eq, ih, hIcc, Finset.image_insert, greedySeq_succ, Finset.union_singleton]

private lemma greedySeq_step (k : ℕ) :
    (1 < greedySeq (k + 1) ∧ Squarefree (greedySeq (k + 1))) ∧
    (eligible ((Finset.Icc 1 (k + 1)).image greedySeq) (greedySeq (k + 1)) (greedySeq (k + 2)) ∧
     ∀ m : ℕ, eligible ((Finset.Icc 1 (k + 1)).image greedySeq) (greedySeq (k + 1)) m →
       greedySeq (k + 2) ≤ m) := by
  induction k with
  | zero =>
    have h1 : greedySeq 1 = 2 := rfl
    have h2 : 1 < greedySeq 1 ∧ Squarefree (greedySeq 1) := by
      rw [h1]; exact ⟨by decide, Nat.prime_two.squarefree⟩
    refine ⟨h2, ?_⟩
    have hex : ∃ m : ℕ, eligible (buildSeq 0).toFinset ((buildSeq 0).getLastD 2) m := by
      rw [buildSeq_getLastD 0]
      exact exists_eligible_next _ _ h2.1 h2.2
    rw [greedySeq_succ 0, ← buildSeq_toFinset 0, ← buildSeq_getLastD 0]
    exact nextTerm_spec (buildSeq 0) hex
  | succ k ih =>
    have hcur : 1 < greedySeq (k + 2) ∧ Squarefree (greedySeq (k + 2)) :=
      ⟨ih.2.1.1, ih.2.1.2.1⟩
    refine ⟨hcur, ?_⟩
    have hex : ∃ m : ℕ, eligible (buildSeq (k + 1)).toFinset ((buildSeq (k + 1)).getLastD 2) m := by
      rw [buildSeq_getLastD (k + 1)]
      exact exists_eligible_next _ _ hcur.1 hcur.2
    rw [greedySeq_succ (k + 1), ← buildSeq_toFinset (k + 1), ← buildSeq_getLastD (k + 1)]
    exact nextTerm_spec (buildSeq (k + 1)) hex

lemma greedy_exists : ∃ a : ℕ → ℕ, IsGreedy a := by
  refine ⟨greedySeq, rfl, ?_⟩
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact (greedySeq_step k).2

end
end A76043

/-! ## Elementary bounds for collisions -/

namespace A76043
open Finset Filter
open scoped Classical
noncomputable section

lemma cnt_nonneg {α : Type} (s : Finset α) : 0 ≤ cnt s := Nat.cast_nonneg _

lemma mult_bound {s : Finset ℕ} {e : ℕ} {B : ℝ} (he : 0 < e) (hb : 0 ≤ B)
    (hs : ∀ k ∈ s, 0 < k ∧ e ∣ k ∧ (k : ℝ) ≤ B) :
    cnt s ≤ B / (e : ℝ) := by
  rcases s.eq_empty_or_nonempty with h | h
  · rw [h]
    simpa [cnt] using div_nonneg hb (Nat.cast_nonneg (α := ℝ) e)
  let M := s.max' h
  have hm := hs M (max'_mem _ _)
  have hq : cnt s ≤ cnt (Ioc 0 (M / e)) := by
    apply cnt_inj (fun k ↦ k / e)
    · intro k hk
      have h' := hs k hk
      exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h'.1 h'.2.1) he,
        Nat.div_le_div_right (le_max' _ _ hk)⟩
    · intro k hk l hl hkl
      rw [← Nat.div_mul_cancel (hs k hk).2.1, ← Nat.div_mul_cancel (hs l hl).2.1, hkl]
  rw [cnt_Ioc, Nat.cast_div_charZero hm.2.1] at hq
  exact hq.trans (div_le_div_of_nonneg_right hm.2.2 (Nat.cast_nonneg _))

lemma mult_bound_zero {s : Finset ℕ} {e : ℕ} {B : ℝ} (he : 0 < e) (hb : 0 ≤ B)
    (hs : ∀ k ∈ s, e ∣ k ∧ (k : ℝ) ≤ B) : cnt s ≤ B / (e : ℝ) + 1 := by
  have h := mult_bound (s := s.erase 0) he hb (by
    intro k hk
    exact ⟨Nat.pos_of_ne_zero (ne_of_mem_erase hk), hs _ (mem_of_mem_erase hk)⟩)
  have hc : s ⊆ s.erase 0 ∪ {0} := by
    intro k hk
    by_cases h0 : k = 0 <;> simp [hk, h0]
  exact (cnt_mono hc).trans ((cnt_union _ _).trans (add_le_add h (by simp [cnt])))

lemma congr_bound {s : Finset ℕ} {m D : ℕ} (hm : 0 < m)
    (hs : ∀ k ∈ s, 0 < k ∧ k ≤ D)
    (hc : ∀ k ∈ s, ∀ l ∈ s, k ≡ l [MOD m]) : cnt s ≤ (D : ℝ) / m + 1 := by
  rcases s.eq_empty_or_nonempty with h | ⟨k,hk⟩
  · rw [h]
    simp [cnt]
    positivity
  have h := mod_count (a := 0) (L := D) (s := s) (R := {k % m}) hm (fun n ↦ n % m)
    (fun n hn ↦ ⟨mem_Ioc.mpr (by simpa using hs n hn), mem_singleton.mpr (hc n hn k hk)⟩)
    (fun _ _ _ _ h ↦ h)
  simpa [cnt] using h

lemma inv_two (V : ℕ) : ∑ e ∈ Ioc 0 V, 1 / (e : ℝ)^2 ≤ 2 := by
  have hsub : Ioc 0 V ⊆ insert 1 (Ioc 1 V) := by
    intro e he
    simp only [mem_Ioc, mem_insert] at *
    omega
  have hh := sum_le_sum_of_subset_of_nonneg (f := fun e : ℕ ↦ 1 / (e:ℝ)^2) hsub
    (fun _ _ _ ↦ by positivity)
  have hi := inv_tail (s := Ioc 1 V) (by decide : 0 < 1) (fun _ h ↦ (mem_Ioc.mp h).1)
  rw [sum_insert (by simp)] at hh
  norm_num at hh hi ⊢
  linarith

lemma inv_one {V U : ℕ} (h : V ≤ 16 * U ^ 2) :
    ∑ e ∈ Ioc 0 V, 1 / (e : ℝ) ≤ 6 * U := by
  have hc := sum_mul_sq_le_sq_mul_sq (Ioc 0 V) (fun _ ↦ (1:ℝ)) (fun e ↦ 1 / (e:ℝ))
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, div_pow, Nat.card_Ioc,
    Nat.sub_zero] at hc
  have hv : (V : ℝ) ≤ 16 * (U : ℝ)^2 := by exact_mod_cast h
  have h' := hc.trans (mul_le_mul_of_nonneg_left (inv_two V) (Nat.cast_nonneg _))
  nlinarith [Nat.cast_nonneg (α := ℝ) U]

def colset {α β : Type} [DecidableEq β] (s : Finset α) (f : α → β) :=
  (s ×ˢ s).filter (fun p ↦ f p.1 = f p.2)

lemma col_bound {α β : Type} [DecidableEq β] {s : Finset α} {t : Finset β} (f : α → β)
    (ht : ∀ i ∈ s, f i ∈ t) : cnt s ^ 2 ≤ cnt t * cnt (colset s f) := by
  let F := fun b ↦ s.filter (fun a ↦ f a = b)
  have h := sum_mul_sq_le_sq_mul_sq t (fun _ ↦ (1:ℝ)) (fun b ↦ cnt (F b))
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
  rw [cnt_fib t f ht]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (cnt_nonneg _))
  rw [cnt_fib t (fun p ↦ f p.1) (by
    intro p hp
    exact ht _ (mem_product.mp (mem_filter.mp hp).1).1)]
  apply sum_le_sum
  intro b _
  have he : (colset s f).filter (fun p ↦ f p.1 = b) = F b ×ˢ F b := by
    ext p
    simp only [colset, F, mem_filter, mem_product]
    grind
  rw [he, cnt_prod, sq]

abbrev Duo := ℕ × ℕ
abbrev Triple := ℕ × ℕ × ℕ
abbrev Tile := Duo × Duo × Duo

def dif (p : Duo) := (p.1 - p.2) + (p.2 - p.1)
def tot (p : Duo) := p.1 + p.2
def orient (p : Duo) : Bool := decide (p.1 < p.2)
def gap (p : Duo) : ℤ := (p.1 : ℤ)^2 - (p.2 : ℤ)^2
def eSign (b : Bool) : ℤ := if b then -1 else 1

lemma dif_zero (p : Duo) : dif p = 0 ↔ p.1 = p.2 := by unfold dif; omega

lemma duo_ext {p q : Duo} (hd : dif p = dif q) (ht : tot p = tot q)
    (ho : orient p = orient q) : p = q := by
  simp only [orient, decide_eq_decide, dif, tot] at *
  exact Prod.ext (by omega) (by omega)

lemma gap_prod (p : Duo) : gap p = eSign (orient p) * dif p * tot p := by
  simp only [gap, orient, eSign, decide_eq_true_eq, dif, tot]
  by_cases h : p.1 < p.2
  · rw [if_pos h, Nat.sub_eq_zero_of_le h.le, zero_add, Nat.cast_sub h.le]
    push_cast
    ring
  · rw [if_neg h, Nat.sub_eq_zero_of_le (le_of_not_gt h), add_zero,
      Nat.cast_sub (le_of_not_gt h)]
    push_cast
    ring

lemma abs_gap (p : Duo) : (gap p).natAbs = dif p * tot p := by
  rw [gap_prod, Int.natAbs_mul, Int.natAbs_mul]
  simp [eSign]
  split <;> simp

lemma gap_dvd {p : Duo} {n : ℕ} (h : n ∣ dif p) : (n:ℤ) ∣ gap p := by
  rw [Int.natCast_dvd, abs_gap]
  exact dvd_mul_of_dvd_left h _

lemma gap_eq_tot {p q : Duo} (hd : dif p = dif q) (hpos : 0 < dif p)
    (h : gap p = gap q) : tot p = tot q := by
  have hh := congrArg Int.natAbs h
  rw [abs_gap, abs_gap, ← hd] at hh
  exact Nat.eq_of_mul_eq_mul_left hpos hh

lemma gap_mod {p q : Duo} {n : ℕ} (hn : 0 < n)
    (hd : dif p = dif q) (ho : orient p = orient q) (h : (n:ℤ) ∣ gap q - gap p) :
    tot p ≡ tot q [MOD n / n.gcd (dif p)] := by
  apply Nat.ModEq.cancel_left_div_gcd hn
  rw [Nat.modEq_iff_dvd]
  push_cast
  rw [gap_prod, gap_prod, ← hd, ← ho] at h
  unfold eSign at h
  split at h
  · simpa [neg_sub_neg, sub_eq_add_neg, add_comm] using (dvd_neg.mpr h)
  · simpa using h

end
end A76043

/-! ## Fixing the differences between two triples of roots -/

namespace A76043
open Finset Filter
open scoped Classical
noncomputable section

def Balanced (p : Tile) := gap p.1 + gap p.2.1 + gap p.2.2 = 0

structure GoodTile (U V T : ℕ) (p : Tile) : Prop where
  bal : Balanced p
  X : 0 < tot p.1 ∧ tot p.1 ≤ 4 * U
  Z : 0 < tot p.2.2 ∧ tot p.2.2 ≤ 4 * T
  h : dif p.1 ≤ U
  j : 0 < dif p.2.1 ∧ dif p.2.1 ≤ V
  d : 0 < dif p.2.2 ∧ T * dif p.2.2 ≤ 3 * V * dif p.2.1

abbrev Side := Bool × Bool × Bool
def side (p : Tile) : Side := (orient p.1, orient p.2.1, orient p.2.2)
def common (p : Tile) := (Nat.gcd (dif p.2.1) (dif p.2.2)).gcd (dif p.1)

lemma tile_X {p : Tile} (hp : Balanced p) (hj : 0 < dif p.2.1) :
    (Nat.gcd (dif p.2.1) (dif p.2.2)) / common p ∣ tot p.1 := by
  let g := Nat.gcd (dif p.2.1) (dif p.2.2)
  have h : (g:ℤ) ∣ gap p.2.1 + gap p.2.2 :=
    dvd_add (gap_dvd (Nat.gcd_dvd_left _ _)) (gap_dvd (Nat.gcd_dvd_right _ _))
  have h' : (g:ℤ) ∣ gap p.1 := by
    unfold Balanced at hp
    rw [show gap p.1 = -(gap p.2.1 + gap p.2.2) by linarith]
    exact dvd_neg.mpr h
  rw [Int.natCast_dvd, abs_gap] at h'
  apply Nat.modEq_zero_iff_dvd.mp
  apply Nat.ModEq.cancel_left_div_gcd (Nat.gcd_pos_of_pos_left _ hj)
  rw [mul_zero, Nat.modEq_zero_iff_dvd]
  exact h'

lemma tile_Z {p q : Tile} (hp : Balanced p) (hq : Balanced q) (hj : 0 < dif p.2.1)
    (hs : side p = side q) (hh : dif p.1 = dif q.1) (hj' : dif p.2.1 = dif q.2.1)
    (hd : dif p.2.2 = dif q.2.2) (hx : tot p.1 = tot q.1) :
    tot p.2.2 ≡ tot q.2.2 [MOD dif p.2.1 / (dif p.2.1).gcd (dif p.2.2)] := by
  simp only [side, Prod.mk.injEq] at hs
  apply gap_mod hj hd hs.2.2
  unfold Balanced at hp hq
  rw [duo_ext hh hx hs.1] at hp
  rw [show gap q.2.2 - gap p.2.2 = gap p.2.1 - gap q.2.1 by linarith]
  exact dvd_sub (gap_dvd dvd_rfl) (gap_dvd (dvd_of_eq hj'))

lemma tile_ext {p q : Tile} (hp : Balanced p) (hq : Balanced q) (hj : 0 < dif p.2.1)
    (hs : side p = side q) (hh : dif p.1 = dif q.1) (hj' : dif p.2.1 = dif q.2.1)
    (hd : dif p.2.2 = dif q.2.2) (hx : tot p.1 = tot q.1) (hz : tot p.2.2 = tot q.2.2) :
    p = q := by
  simp only [side, Prod.mk.injEq] at hs
  have h1 := duo_ext hh hx hs.1
  have h3 := duo_ext hd hz hs.2.2
  unfold Balanced at hp hq
  rw [h1, h3] at hp
  have h2 := duo_ext hj' (gap_eq_tot hj' hj (by linarith)) hs.2.1
  exact Prod.ext h1 (Prod.ext h2 h3)

lemma tile_column {s : Finset Tile} {U V T : ℕ} (hVT : V ≤ T)
    (hgood : ∀ p ∈ s, GoodTile U V T p)
    {o : Side} {h j d X : ℕ} (hj : 0 < j) (hjv : j ≤ V)
    (hf : ∀ p ∈ s, side p = o ∧ dif p.1 = h ∧ dif p.2.1 = j ∧ dif p.2.2 = d ∧
      tot p.1 = X) :
    cnt s ≤ 5 * (T : ℝ) * Nat.gcd j d / j := by
  let z : Tile → ℕ := fun p ↦ tot p.2.2
  let g := Nat.gcd j d
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hj
  have hgj : g ∣ j := Nat.gcd_dvd_left _ _
  have hj' : 0 < j / g := Nat.div_pos (Nat.le_of_dvd hj hgj) hg
  have hzo : cnt s ≤ cnt (s.image z) := by
    apply cnt_inj z (fun _ h ↦ mem_image_of_mem _ h)
    intro p hp q hq he
    obtain ⟨op,ap,bp,cp,xp⟩ := hf p hp
    obtain ⟨oq,aq,bq,cq,xq⟩ := hf q hq
    exact tile_ext (hgood p hp).bal (hgood q hq).bal (hgood p hp).j.1
      (op.trans oq.symm) (ap.trans aq.symm) (bp.trans bq.symm) (cp.trans cq.symm)
      (xp.trans xq.symm) he
  have hz : cnt (s.image z) ≤ ((4*T : ℕ) : ℝ) / ((j / g : ℕ) : ℝ) + 1 := by
    apply congr_bound hj'
    · intro k hk
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hk
      exact (hgood p hp).Z
    · intro k hk l hl
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hk
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hl
      obtain ⟨op,ap,bp,cp,xp⟩ := hf p hp
      obtain ⟨oq,aq,bq,cq,xq⟩ := hf q hq
      have h := tile_Z (hgood p hp).bal (hgood q hq).bal (hgood p hp).j.1
        (op.trans oq.symm) (ap.trans aq.symm) (bp.trans bq.symm) (cp.trans cq.symm)
        (xp.trans xq.symm)
      rw [bp, cp] at h
      exact h
  refine (hzo.trans hz).trans ?_
  rw [Nat.cast_div_charZero hgj, Nat.cast_mul, Nat.cast_ofNat]
  change _ ≤ 5 * (T : ℝ) * g / j
  have htg : (j : ℝ) ≤ (T : ℝ) * g := by
    exact_mod_cast (hjv.trans hVT).trans (Nat.le_mul_of_pos_right T hg)
  field_simp
  linarith

lemma tile_fiber {s : Finset Tile} {U V T : ℕ} (hVT : V ≤ T)
    (hgood : ∀ p ∈ s, GoodTile U V T p)
    {o : Side} {h j d e : ℕ} (hj : 0 < j) (hjv : j ≤ V) (he : 0 < e)
    (hf : ∀ p ∈ s, side p = o ∧ common p = e ∧ dif p.1 = h ∧
      dif p.2.1 = j ∧ dif p.2.2 = d) :
    cnt s ≤ 20 * (U : ℝ) * T * e / j := by
  let g := Nat.gcd j d
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hj
  rcases s.eq_empty_or_nonempty with h0 | ⟨p,hp⟩
  · rw [h0, cnt, card_empty, Nat.cast_zero]
    positivity
  have hed : e ∣ g := by
    obtain ⟨_,hep,_,hjp,hdp⟩ := hf p hp
    unfold common at hep
    rw [hjp, hdp] at hep
    exact hep ▸ Nat.gcd_dvd_left _ _
  let x : Tile → ℕ := fun p ↦ tot p.1
  have hge := Nat.div_pos (Nat.le_of_dvd hg hed) he
  have hx : cnt (s.image x) ≤ (4 * (U : ℝ)) / ((g / e : ℕ) : ℝ) := by
    apply mult_bound hge (by positivity)
    intro X hX
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hX
    have h1 := (hgood p hp).X
    have h2 := tile_X (hgood p hp).bal (hgood p hp).j.1
    obtain ⟨_,hep,_,hjp,hdp⟩ := hf p hp
    rw [hep,hjp,hdp] at h2
    exact ⟨h1.1, h2, by dsimp [x]; exact_mod_cast h1.2⟩
  have hcol : cnt s ≤ cnt (s.image x) * (5 * (T : ℝ) * g / j) := by
    apply cnt_fib_le _ x (fun _ h ↦ mem_image_of_mem _ h)
    intro X _
    apply tile_column (U := U) (V := V) (o := o) (h := h) (X := X) hVT
      (fun _ h ↦ hgood _ (mem_filter.mp h).1) hj hjv
    intro p hp
    obtain ⟨hp, hx⟩ := mem_filter.mp hp
    obtain ⟨ho,_,hh,hj,hd⟩ := hf p hp
    exact ⟨ho,hh,hj,hd,hx⟩
  refine hcol.trans ((mul_le_mul_of_nonneg_right hx (by positivity)).trans ?_)
  rw [Nat.cast_div_charZero hed]
  exact le_of_eq (by field_simp; ring)

end
end A76043

/-! ## Summing over the common divisor of the differences -/

namespace A76043
open Finset Filter
open scoped Classical
noncomputable section

lemma common_prop {U V T : ℕ} {p : Tile} (hg : GoodTile U V T p) :
    0 < common p ∧ common p ≤ V ∧ common p ∣ dif p.1 ∧
      common p ∣ dif p.2.1 ∧ common p ∣ dif p.2.2 := by
  have h1 := Nat.gcd_dvd_left ((dif p.2.1).gcd (dif p.2.2)) (dif p.1)
  have h2 := h1.trans (Nat.gcd_dvd_left _ _)
  have h3 := h1.trans (Nat.gcd_dvd_right _ _)
  exact ⟨Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ hg.j.1),
    (Nat.le_of_dvd hg.j.1 h2).trans hg.j.2, Nat.gcd_dvd_right _ _, h2, h3⟩

lemma tile_sum_d {s : Finset Tile} {U V T : ℕ} (hVT : V ≤ T)
    (hgood : ∀ p ∈ s, GoodTile U V T p)
    {o : Side} {h j e : ℕ} (hj : 0 < j) (hjv : j ≤ V) (he : 0 < e)
    (hf : ∀ p ∈ s, side p = o ∧ common p = e ∧ dif p.1 = h ∧ dif p.2.1 = j) :
    cnt s ≤ 60 * (U : ℝ) * V := by
  let D : Tile → ℕ := fun p ↦ dif p.2.2
  have ht := hj.trans_le (hjv.trans hVT)
  have hD : cnt (s.image D) ≤ (3 * (V : ℝ) * j / T) / e := by
    apply mult_bound he (by positivity)
    intro d hd
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
    obtain ⟨_,hpe,_,hpj⟩ := hf p hp
    have hd := (hgood p hp).d
    have hc := (common_prop (hgood p hp)).2.2.2.2
    rw [hpe] at hc
    rw [hpj] at hd
    refine ⟨hd.1, hc, ?_⟩
    rw [le_div_iff₀' (by positivity : (0:ℝ) < T)]
    exact_mod_cast hd.2
  have hh : cnt s ≤ cnt (s.image D) * (20 * (U : ℝ) * T * e / j) := by
    apply cnt_fib_le _ D (fun _ hp ↦ mem_image_of_mem _ hp)
    intro d _
    apply tile_fiber (o := o) (h := h) (d := d) hVT
      (fun _ h ↦ hgood _ (mem_filter.mp h).1) hj hjv he
    intro p hp
    obtain ⟨hp, hd⟩ := mem_filter.mp hp
    obtain ⟨ho,he,hh,hj⟩ := hf p hp
    exact ⟨ho,he,hh,hj,hd⟩
  refine hh.trans ((mul_le_mul_of_nonneg_right hD (by positivity)).trans ?_)
  exact le_of_eq (by field_simp; ring)

lemma tile_sum_j {s : Finset Tile} {U V T : ℕ} (hVT : V ≤ T)
    (hgood : ∀ p ∈ s, GoodTile U V T p)
    {o : Side} {h e : ℕ} (he : 0 < e)
    (hf : ∀ p ∈ s, side p = o ∧ common p = e ∧ dif p.1 = h) :
    cnt s ≤ 60 * (U : ℝ) * V ^ 2 / e := by
  let J : Tile → ℕ := fun p ↦ dif p.2.1
  have hJ : cnt (s.image J) ≤ (V : ℝ) / e := by
    apply mult_bound he (by positivity)
    intro j hj
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
    have h := (hgood p hp).j
    have hc := (common_prop (hgood p hp)).2.2.2.1
    rw [(hf p hp).2.1] at hc
    exact ⟨h.1, hc, by exact_mod_cast h.2⟩
  have hh : cnt s ≤ cnt (s.image J) * (60 * (U : ℝ) * V) := by
    apply cnt_fib_le _ J (fun _ hp ↦ mem_image_of_mem _ hp)
    intro j hj
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
    apply tile_sum_d (o := o) (h := h) hVT
      (fun _ h ↦ hgood _ (mem_filter.mp h).1) (hgood p hp).j.1 (hgood p hp).j.2 he
    intro q hq
    obtain ⟨hq, hj⟩ := mem_filter.mp hq
    obtain ⟨ho,he,hh⟩ := hf q hq
    exact ⟨ho,he,hh,hj⟩
  refine hh.trans ((mul_le_mul_of_nonneg_right hJ (by positivity)).trans ?_)
  exact le_of_eq (by ring)

lemma tile_sum_h {s : Finset Tile} {U V T : ℕ} (hVT : V ≤ T)
    (hgood : ∀ p ∈ s, GoodTile U V T p)
    {o : Side} {e : ℕ} (he : 0 < e)
    (hf : ∀ p ∈ s, side p = o ∧ common p = e) :
    cnt s ≤ 60 * (U : ℝ) * V ^ 2 * (U * (1 / (e : ℝ)^2) + 1 / (e : ℝ)) := by
  let H : Tile → ℕ := fun p ↦ dif p.1
  have hH : cnt (s.image H) ≤ (U : ℝ) / e + 1 := by
    apply mult_bound_zero he (by positivity)
    intro h hh
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hh
    have hc := (common_prop (hgood p hp)).2.2.1
    rw [(hf p hp).2] at hc
    exact ⟨hc, by exact_mod_cast (hgood p hp).h⟩
  have hh : cnt s ≤ cnt (s.image H) * (60 * (U : ℝ) * V ^ 2 / e) := by
    apply cnt_fib_le _ H (fun _ hp ↦ mem_image_of_mem _ hp)
    intro h _
    apply tile_sum_j (o := o) (h := h) hVT (fun _ h ↦ hgood _ (mem_filter.mp h).1) he
    intro q hq
    obtain ⟨hq, hh⟩ := mem_filter.mp hq
    obtain ⟨ho,he⟩ := hf q hq
    exact ⟨ho,he,hh⟩
  refine hh.trans ((mul_le_mul_of_nonneg_right hH (by positivity)).trans ?_)
  exact le_of_eq (by field_simp)

lemma tile_sum_e {s : Finset Tile} {U V T : ℕ} (hVT : V ≤ T) (hVU : V ≤ 16 * U ^ 2)
    (hgood : ∀ p ∈ s, GoodTile U V T p)
    {o : Side} (hf : ∀ p ∈ s, side p = o) :
    cnt s ≤ 480 * (U : ℝ)^2 * V ^ 2 := by
  rw [cnt_fib (Ioc 0 V) common (by
    intro p hp
    have h := common_prop (hgood p hp)
    exact mem_Ioc.mpr ⟨h.1, h.2.1⟩)]
  calc
    _ ≤ ∑ e ∈ Ioc 0 V, 60 * (U : ℝ) * V ^ 2 * (U * (1 / (e : ℝ)^2) + 1 / (e : ℝ)) := by
      apply sum_le_sum
      intro e he
      apply tile_sum_h (o := o) hVT (fun _ hp ↦ hgood _ (mem_filter.mp hp).1) (mem_Ioc.mp he).1
      exact fun _ hp ↦ ⟨hf _ (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib, ← mul_sum]
      have hb := add_le_add (mul_le_mul_of_nonneg_left (inv_two V)
        (Nat.cast_nonneg (α := ℝ) U)) (inv_one hVU)
      exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans (le_of_eq (by ring))

lemma tile_bound {s : Finset Tile} {U V T : ℕ} (hVT : V ≤ T) (hVU : V ≤ 16 * U ^ 2)
    (hgood : ∀ p ∈ s, GoodTile U V T p) :
    cnt s ≤ 3840 * (U : ℝ)^2 * V ^ 2 := by
  have h : cnt s ≤ cnt (univ : Finset Side) * (480 * (U : ℝ)^2 * V ^ 2) := by
    apply cnt_fib_le _ side (fun _ _ ↦ mem_univ _)
    intro o _
    apply tile_sum_e (o := o) hVT hVU (fun _ hp ↦ hgood _ (mem_filter.mp hp).1)
    exact fun _ hp ↦ (mem_filter.mp hp).2
  have hc : cnt (univ : Finset Side) = 8 := by norm_num [cnt, Side]
  rw [hc] at h
  exact h.trans (le_of_eq (by ring))

end
end A76043

/-! ## Three roots in a common interval -/

namespace A76043
open Finset Filter
open scoped Classical
noncomputable section

def value (p : Triple) : ℤ := (p.1 : ℤ)^2 - (p.2.1 : ℤ)^2 + (p.2.2 : ℤ)^2

def tile (p q : Triple) : Tile := ((p.1,q.1),(q.2.1,p.2.1),(p.2.2,q.2.2))

lemma tile_bal {p q : Triple} (h : value p = value q) : Balanced (tile p q) := by
  simp only [value] at h
  simp only [Balanced, gap, tile]
  linarith

def shuf (k : Fin 6) (p : Tile) : Tile :=
  match k.val with
  | 0 => p
  | 1 => (p.1,p.2.2,p.2.1)
  | 2 => (p.2.1,p.1,p.2.2)
  | 3 => (p.2.1,p.2.2,p.1)
  | 4 => (p.2.2,p.1,p.2.1)
  | _ => (p.2.2,p.2.1,p.1)

lemma shuf_inj (k : Fin 6) : Function.Injective (shuf k) := by
  rintro ⟨a,b,c⟩ ⟨u,v,w⟩ h
  fin_cases k <;> simp [shuf] at h ⊢ <;> tauto

lemma shuf_tile_inj (k : Fin 6) :
    Function.Injective (fun p : Triple × Triple ↦ shuf k (tile p.1 p.2)) := by
  rintro ⟨⟨a,b,c⟩,⟨x,y,z⟩⟩ ⟨⟨A,B,C⟩,⟨X,Y,Z⟩⟩ h
  have ht := shuf_inj k h
  simp only [tile, Prod.mk.injEq] at ht ⊢
  tauto

def InBox (U V T : ℕ) (p : Triple) :=
  (0 < p.1 ∧ p.1 ≤ 2 * U) ∧ (0 < p.2.1 ∧ p.2.1 ≤ 2 * V) ∧
    (0 < p.2.2 ∧ p.2.2 ≤ 2 * T)

lemma collision_main {s : Finset Triple} {U V T : ℕ} (hVT : V ≤ T) (hVU : V ≤ 16 * U ^ 2)
    (hT : T ≤ U * V) (hs : ∀ p ∈ s, InBox U V T p)
    (hgood : ∀ p ∈ s, ∀ q ∈ s, value p = value q → p ≠ q →
      ∃ k : Fin 6, GoodTile U V T (shuf k (tile p q))) :
    cnt (colset s value) ≤ 24000 * (U : ℝ)^2 * V^2 := by
  have hs' : cnt s ≤ 8 * (U : ℝ)^2 * V^2 := by
    have h : s ⊆ Ioc 0 (2*U) ×ˢ Ioc 0 (2*V) ×ˢ Ioc 0 (2*T) := by
      intro p hp
      simp only [mem_product, mem_Ioc]
      exact hs p hp
    refine (cnt_mono h).trans ?_
    rw [cnt_prod,cnt_prod,cnt_Ioc,cnt_Ioc,cnt_Ioc]
    push_cast
    have hT' : (T : ℝ) ≤ (U:ℝ)*V := by exact_mod_cast hT
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hT'
        (by norm_num : (0:ℝ) ≤ 2)) (by positivity)) (by positivity)).trans (le_of_eq (by ring))
  let D := (colset s value).filter (fun p ↦ p.1 = p.2)
  let F := fun k ↦ (colset s value).filter (fun p ↦ GoodTile U V T (shuf k (tile p.1 p.2)))
  have hd : cnt D ≤ cnt s := by
    apply cnt_inj Prod.fst
    · intro p hp
      exact (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
    · intro p hp q hq hh
      exact Prod.ext hh (by rw [← (mem_filter.mp hp).2, ← (mem_filter.mp hq).2, hh])
  have hf (k : Fin 6) : cnt (F k) ≤ 3840 * (U : ℝ)^2 * V^2 := by
    let f := fun p : Triple × Triple ↦ shuf k (tile p.1 p.2)
    have h : cnt (F k) ≤ cnt ((F k).image f) :=
      cnt_inj f (fun _ hp ↦ mem_image_of_mem _ hp) (fun _ _ _ _ h ↦ shuf_tile_inj k h)
    apply h.trans (tile_bound hVT hVU ?_)
    intro t ht
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
    exact (mem_filter.mp hp).2
  have hc : colset s value ⊆ D ∪ univ.biUnion F := by
    intro p hp
    by_cases h : p.1 = p.2
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,h⟩)
    · obtain ⟨hp',he⟩ := mem_filter.mp hp
      obtain ⟨h1,h2⟩ := mem_product.mp hp'
      obtain ⟨k,hk⟩ := hgood _ h1 _ h2 he h
      exact mem_union_right _ (mem_biUnion.mpr ⟨k,mem_univ _,mem_filter.mpr ⟨hp,hk⟩⟩)
  have hu := cnt_cover (s := univ.biUnion F) univ F (fun _ h ↦ mem_biUnion.mp h)
  have hh := hu.trans (sum_le_sum (s := univ) (fun i _ ↦ hf i))
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
  push_cast at hh
  refine ((cnt_mono hc).trans (cnt_union _ _)).trans ?_
  linarith only [hs',hd,hh, show 0 ≤ (U : ℝ)^2 * V^2 by positivity]

lemma gap_zero (p : Duo) : gap p = 0 ↔ dif p = 0 := by
  rw [← Int.natAbs_eq_zero, abs_gap, mul_eq_zero]
  unfold dif tot
  omega

lemma dense_good {p q : Triple} {L : ℕ}
    (hp : p.1 ∈ Ioc 0 L ∧ p.2.1 ∈ Ioc 0 L ∧ p.2.2 ∈ Ioc 0 L)
    (hq : q.1 ∈ Ioc 0 L ∧ q.2.1 ∈ Ioc 0 L ∧ q.2.2 ∈ Ioc 0 L)
    (he : value p = value q) (hne : p ≠ q) :
    ∃ k : Fin 6, GoodTile L L L (shuf k (tile p q)) := by
  let r := tile p q
  have hb : Balanced r := tile_bal he
  have hr : ∀ k, Balanced (shuf k r) := by
    intro k
    unfold Balanced at *
    fin_cases k <;> simp [shuf] <;> linarith
  have hd : (0 < dif r.2.1 ∧ 0 < dif r.2.2) ∨
      (0 < dif r.1 ∧ 0 < dif r.2.2) ∨ (0 < dif r.1 ∧ 0 < dif r.2.1) := by
    have hz : ¬ (dif r.1 = 0 ∧ dif r.2.1 = 0 ∧ dif r.2.2 = 0) := by
      simp only [r, tile, dif_zero]
      exact fun h ↦ hne (Prod.ext h.1 (Prod.ext h.2.1.symm h.2.2))
    unfold Balanced at hb
    have := gap_zero r.1
    have := gap_zero r.2.1
    have := gap_zero r.2.2
    omega
  have hchoice : ∃ k, 0 < dif (shuf k r).2.2 ∧ dif (shuf k r).2.2 ≤ dif (shuf k r).2.1 := by
    rcases hd with h | h | h
    · rcases le_total (dif r.2.2) (dif r.2.1) with hh | hh
      · exact ⟨0,h.2,hh⟩
      · exact ⟨1,h.1,hh⟩
    · rcases le_total (dif r.2.2) (dif r.1) with hh | hh
      · exact ⟨2,h.2,hh⟩
      · exact ⟨3,h.1,hh⟩
    · rcases le_total (dif r.2.1) (dif r.1) with hh | hh
      · exact ⟨4,h.2,hh⟩
      · exact ⟨5,h.1,hh⟩
  obtain ⟨k,hk1,hk2⟩ := hchoice
  have hl : (0 < tot (shuf k r).1 ∧ tot (shuf k r).1 ≤ 4*L) ∧
      (0 < tot (shuf k r).2.2 ∧ tot (shuf k r).2.2 ≤ 4*L) ∧
      dif (shuf k r).1 ≤ L ∧ dif (shuf k r).2.1 ≤ L := by
    simp only [mem_Ioc] at hp hq
    fin_cases k <;> simp [r, tile, shuf, tot, dif] <;> omega
  exact ⟨k, hr k, hl.1, hl.2.1, hl.2.2.1, ⟨hk1.trans_le hk2, hl.2.2.2⟩,
    ⟨hk1, by nlinarith⟩⟩

lemma dense_collision {s : Finset Triple} {L : ℕ}
    (hs : ∀ p ∈ s, p.1 ∈ Ioc 0 L ∧ p.2.1 ∈ Ioc 0 L ∧ p.2.2 ∈ Ioc 0 L) :
    cnt (colset s value) ≤ 24000 * (L : ℝ)^2 * L^2 := by
  apply collision_main (T := L) le_rfl (by nlinarith) (by nlinarith)
  · intro p hp
    have := hs p hp
    simp only [mem_Ioc] at this
    unfold InBox
    omega
  · exact fun p hp q hq ↦ dense_good (hs p hp) (hs q hq)

end
end A76043

/-! ## Three roots on successively larger scales -/

namespace A76043
open Finset Filter
open scoped Classical
noncomputable section

def Window (U V T : ℕ) (p : Triple) :=
  p.1 ∈ Ioc U (U + U) ∧ p.2.1 ∈ Ioc V (V + V) ∧ p.2.2 ∈ Ioc T (T + T)

lemma sparse_good {p q : Triple} {U V T : ℕ} (hVT : V ≤ T) (hVU : 4 * U ^ 2 < V)
    (hp : Window U V T p) (hq : Window U V T q)
    (he : value p = value q) (hne : p ≠ q) :
    GoodTile U V T (tile p q) := by
  let r := tile p q
  have hb : Balanced r := tile_bal he
  have hu : dif r.1 ≤ U ∧ 0 < tot r.1 ∧ tot r.1 ≤ 4 * U := by
    simp only [Window, mem_Ioc] at hp hq
    simp only [dif,tot,r,tile]
    omega
  have hv : dif r.2.1 ≤ V ∧ 2 * V < tot r.2.1 ∧ tot r.2.1 ≤ 4 * V := by
    simp only [Window, mem_Ioc] at hp hq
    simp only [dif,tot,r,tile]
    omega
  have ht : 2 * T < tot r.2.2 ∧ tot r.2.2 ≤ 4 * T := by
    simp only [Window, mem_Ioc] at hp hq
    simp only [tot,r,tile]
    omega
  have hsmall : (gap r.1).natAbs < V := by
    rw [abs_gap]
    exact (Nat.mul_le_mul hu.1 hu.2.2).trans_lt (by nlinarith)
  have hlarge : (gap r.2.1).natAbs ≤ 4 * V * dif r.2.1 := by
    rw [abs_gap,mul_comm]
    exact Nat.mul_le_mul_right _ hv.2.2
  have hlower : 2 * T * dif r.2.2 ≤ (gap r.2.2).natAbs := by
    rw [abs_gap,mul_comm (dif _)]
    exact Nat.mul_le_mul_right _ ht.1.le
  have hlower' : 2 * V * dif r.2.1 ≤ (gap r.2.1).natAbs := by
    rw [abs_gap,mul_comm (dif _)]
    exact Nat.mul_le_mul_right _ hv.2.1.le
  have hj : 0 < dif r.2.1 := by
    by_contra! h
    have hj0 := (gap_zero r.2.1).mpr (by omega)
    unfold Balanced at hb
    have hd0 : dif r.2.2 = 0 := by
      by_contra hn
      have : 2 * T ≤ 2 * T * dif r.2.2 := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hh0 : dif r.1 = 0 := by
      have := (gap_zero r.2.2).mpr hd0
      exact (gap_zero r.1).mp (by omega)
    have hj' := (gap_zero r.2.1).mp hj0
    simp only [dif_zero, r, tile] at hd0 hh0 hj'
    exact hne (Prod.ext hh0 (Prod.ext hj'.symm hd0))
  have hd : 0 < dif r.2.2 := by
    by_contra! h
    have hd0 := (gap_zero r.2.2).mpr (by omega)
    unfold Balanced at hb
    have : 2 * V ≤ 2 * V * dif r.2.1 := Nat.le_mul_of_pos_right _ hj
    omega
  have hdt : T * dif r.2.2 ≤ 3 * V * dif r.2.1 := by
    have h1 : (gap r.2.2).natAbs ≤ (gap r.1).natAbs + (gap r.2.1).natAbs := by
      unfold Balanced at hb
      omega
    have h2 := Nat.le_mul_of_pos_right V hj
    linarith
  exact ⟨hb, hu.2, ⟨(Nat.zero_le _).trans_lt ht.1, ht.2⟩, hu.1, ⟨hj,hv.1⟩, hd, hdt⟩

lemma sparse_collision {s : Finset Triple} {U V T : ℕ}
    (hVT : V ≤ T) (hVU : 4 * U ^ 2 < V) (hVU' : V ≤ 16 * U ^ 2)
    (hT : T ≤ U * V) (hs : ∀ p ∈ s, Window U V T p) :
    cnt (colset s value) ≤ 24000 * (U : ℝ)^2 * V^2 := by
  apply collision_main hVT hVU' hT
  · intro p hp
    have := hs p hp
    simp only [Window,mem_Ioc] at this
    unfold InBox
    omega
  · intro p hp q hq he hne
    exact ⟨0,sparse_good hVT hVU (hs p hp) (hs q hq) he hne⟩

end
end A76043

/-! ## The successor map on the visited vertices -/

namespace A76043
open Finset Filter
open OMA.S_oeis_a076043
open scoped Classical
noncomputable section

def Hit (a : ℕ → ℕ) (x : ℕ) := ∃ n, 1 ≤ n ∧ a n = x

def seen (a : ℕ → ℕ) (N : ℕ) := (ground N).filter (Hit a)
def lost (a : ℕ → ℕ) (N : ℕ) := (ground N).filter (fun x ↦ ¬Hit a x)

def follow (a : ℕ → ℕ) (x : ℕ) :=
  if h : Hit a x then a (Nat.find h + 1) else 0

variable {a : ℕ → ℕ} {x y N : ℕ}

@[simp] lemma mem_seen : x ∈ seen a N ↔ x ∈ ground N ∧ Hit a x := mem_filter
@[simp] lemma mem_lost : x ∈ lost a N ↔ x ∈ ground N ∧ ¬Hit a x := mem_filter

lemma seen_le (a : ℕ → ℕ) (N : ℕ) : cnt (seen a N) ≤ (N : ℝ)^2 :=
  (cnt_mono (filter_subset (Hit a) _)).trans (ground_size _)

lemma hit_valid (ha : IsGreedy a) (hx : Hit a x) : Valid x := by
  obtain ⟨n, hn, rfl⟩ := hx
  rcases eq_or_lt_of_le hn with h | h
  · rw [← h, ha.1]
    exact ⟨by decide, Nat.prime_two.squarefree⟩
  · obtain ⟨k, hk, rfl⟩ : ∃ k, 1 ≤ k ∧ n = k+1 := ⟨n - 1, by omega, by omega⟩
    exact ⟨(ha.2 k hk).1.1, (ha.2 k hk).1.2.1⟩

lemma seq_inj (ha : IsGreedy a) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (he : a m = a n) :
    m = n := by
  have hl : ∀ i j, 1 ≤ i → i < j → a i ≠ a j := by
    intro i j hi hj he
    obtain ⟨k, hk, rfl⟩ : ∃ k, 1 ≤ k ∧ j = k+1 := ⟨j - 1, by omega, by omega⟩
    exact (ha.2 k hk).1.2.2.1 (mem_image.mpr ⟨i,mem_Icc.mpr ⟨hi, by omega⟩,he⟩)
  exact le_antisymm (le_of_not_gt (fun h ↦ hl _ _ hn h he.symm))
    (le_of_not_gt (fun h ↦ hl _ _ hm h he))

lemma hit_follow (hx : Hit a x) : Hit a (follow a x) := by
  rw [follow, dif_pos hx]
  exact ⟨_,Nat.succ_pos _,rfl⟩

lemma follow_inj (ha : IsGreedy a) : Set.InjOn (follow a) {x | Hit a x} := by
  intro x hx y hy he
  change Hit a x at hx
  change Hit a y at hy
  rw [follow, dif_pos hx, follow, dif_pos hy] at he
  have h := Nat.succ.inj (seq_inj ha (Nat.succ_pos _) (Nat.succ_pos _) he)
  exact (Nat.find_spec hx).2.symm.trans ((congrArg a h).trans (Nat.find_spec hy).2)

lemma follow_adj (ha : IsGreedy a) (hx : Hit a x) : IsSquare (x + follow a x) := by
  have h := (ha.2 _ (Nat.find_spec hx).1).1.2.2.2
  rw [(Nat.find_spec hx).2] at h
  rw [follow, dif_pos hx]
  exact h

lemma follow_lt (ha : IsGreedy a) (hx : Hit a x) (hy : Valid y) (hm : ¬Hit a y)
    (he : IsSquare (x+y)) : follow a x < y := by
  have ne : follow a x ≠ y := fun h ↦ hm (h ▸ hit_follow hx)
  apply lt_of_le_of_ne _ ne
  rw [follow, dif_pos hx]
  apply (ha.2 _ (Nat.find_spec hx).1).2
  refine ⟨hy.1, hy.2, ?_, ?_⟩
  · intro h
    obtain ⟨i,hi,he⟩ := mem_image.mp h
    exact hm ⟨i,(mem_Icc.mp hi).1,he⟩
  · rwa [(Nat.find_spec hx).2]

lemma forced_lost {k : ℕ} (ha : IsGreedy a) (_hx : Valid x) (hy : Valid y)
    (hm : ¬Hit a y) (he : x + y = k ^ 2) (hky : y + 1 < 2 * k) : ¬Hit a x := by
  intro hh
  have hlt := follow_lt ha hh hy hm ⟨k,he.trans (sq _)⟩
  obtain ⟨r,hr⟩ := follow_adj ha hh
  have hrk : r < k := by
    by_contra! hn
    have h := Nat.pow_le_pow_left hn 2
    rw [sq r] at h
    omega
  nlinarith

lemma follow_bound (ha : IsGreedy a) (s : Finset ℕ) (m : ℕ)
    (hs : ∀ x ∈ s, Hit a x) (hf : ∀ x ∈ s, follow a x ≤ m ^ 2) :
    cnt s ≤ cnt (seen a m) := by
  apply cnt_inj (follow a)
  · intro x hx
    have h := hit_follow (hs x hx)
    exact mem_seen.mpr ⟨mem_ground.mpr ⟨hit_valid ha h, hf x hx⟩, h⟩
  · exact fun x hx y hy ↦ follow_inj ha (hs x hx) (hs y hy)

lemma exists_exit (ha : IsGreedy a) (hN : 2 ≤ N) :
    ∃ x ∈ seen a N, N ^ 2 < follow a x := by
  by_contra! hn
  have h2 : 2 ∈ seen a N := mem_seen.mpr
    ⟨mem_ground.mpr ⟨⟨by decide, Nat.prime_two.squarefree⟩,by nlinarith⟩,⟨1,le_rfl,ha.1⟩⟩
  have hin : (seen a N).image (follow a) ⊆ (seen a N).erase 2 := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have h := (mem_seen.mp hx).2
    have h' := hit_follow h
    apply mem_erase.mpr
    refine ⟨?_, mem_seen.mpr ⟨mem_ground.mpr ⟨hit_valid ha h',hn x hx⟩,h'⟩⟩
    intro he
    rw [follow, dif_pos h] at he
    have hh := seq_inj ha (Nat.succ_pos _) (le_refl 1) (he.trans ha.1.symm)
    have := (Nat.find_spec h).1
    omega
  have hc := card_le_card hin
  rw [card_image_iff.mpr (by
    intro x hx y hy
    exact follow_inj ha (mem_seen.mp hx).2 (mem_seen.mp hy).2)] at hc
  exact (not_le.mpr (card_erase_lt_of_mem h2)) hc

lemma chain_value {x y z w u v t : ℕ} (h1 : x+y = u^2) (h2 : y+z = v^2)
    (h3 : z+w = t^2) : value (u,v,t) = (x:ℤ) + w := by
  unfold value
  dsimp only
  have h1' : (x:ℤ)+y = (u:ℤ)^2 := by exact_mod_cast h1
  have h2' : (y:ℤ)+z = (v:ℤ)^2 := by exact_mod_cast h2
  have h3' : (z:ℤ)+w = (t:ℤ)^2 := by exact_mod_cast h3
  linarith

lemma chain_count {s : Finset Triple} {t : Finset ℕ} (x : ℕ)
    (ht : ∀ p ∈ s, ∃ y ∈ t, value p = (x:ℤ) + y) :
    cnt s ^ 2 ≤ cnt t * cnt (colset s value) := by
  have hh : ∀ p ∈ s, value p ∈ t.image (fun y : ℕ ↦ (x:ℤ) + y) := by
    intro p hp
    obtain ⟨y,hy,he⟩ := ht p hp
    exact mem_image.mpr ⟨y,hy,he.symm⟩
  exact (col_bound value hh).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr card_image_le) (cnt_nonneg _))

end
end A76043

/-! ## One missed vertex forces a positive lower density of missed vertices -/

namespace A76043
open Finset Filter
open OMA.S_oeis_a076043
open scoped Classical
noncomputable section

def expand {α β : Type} [DecidableEq α] [DecidableEq β] (s : Finset α) (F : α → Finset β) :=
  s.biUnion (fun x ↦ (F x).image (fun y ↦ (x,y)))

@[simp] lemma mem_expand {α β : Type} [DecidableEq α] [DecidableEq β]
    {p : α × β} {s : Finset α} {F : α → Finset β} :
    p ∈ expand s F ↔ p.1 ∈ s ∧ p.2 ∈ F p.1 := by
  rcases p with ⟨x,y⟩
  simp [expand]

lemma cnt_expand {α β : Type} [DecidableEq α] [DecidableEq β] (s : Finset α)
    (F : α → Finset β) : cnt (expand s F) = ∑ x ∈ s, cnt (F x) := by
  unfold expand cnt
  rw [card_biUnion (by
    intro x _ y _ hxy
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨u,_,rfl⟩ := mem_image.mp hp
    obtain ⟨v,_,h⟩ := mem_image.mp hq
    exact hxy (Prod.mk.inj h).1.symm), Nat.cast_sum]
  apply sum_congr rfl
  intro x _
  rw [card_image_iff.mpr (by
    intro a _ b _ h
    exact (Prod.mk.inj h).2)]

lemma cnt_expand_ge {α β : Type} [DecidableEq α] [DecidableEq β] {s : Finset α}
    {F : α → Finset β} {C : ℝ} (h : ∀ x ∈ s, C ≤ cnt (F x)) :
    cnt s * C ≤ cnt (expand s F) := by
  rw [cnt_expand]
  simpa [cnt] using sum_le_sum h

def blocked (a : ℕ → ℕ) (N M : ℕ) :=
  (seen a N).filter (fun z ↦ follow a z ≤ M ^ 2)

lemma blocked_le {a : ℕ → ℕ} (ha : IsGreedy a) (N M : ℕ) :
    cnt (blocked a N M) ≤ cnt (seen a M) :=
  follow_bound ha _ _ (fun _ hz ↦ (mem_seen.mp (mem_filter.mp hz).1).2)
    (fun _ hz ↦ (mem_filter.mp hz).2)

def raw (w U V T : ℕ) :=
  expand (choices w U) (fun u ↦
    expand (choices (u ^ 2 - w) V) (fun v ↦ choices (v ^ 2 - (u ^ 2 - w)) T))

def Rich (L : ℕ) := ∀ x : ℕ, Squarefree x → x < L ^ 2 → (L : ℝ)/100 ≤ cnt (choices x L)

lemma raw_many {w U V T : ℕ} (hw : Valid w) (hwU : w < U ^ 2)
    (hUV : 2 * U < V) (hVT : 2 * V < T) (hu : Rich U) (hv : Rich V) (ht : Rich T) :
    ((U : ℝ)/100) * (V/100 * (T/100)) ≤ cnt (raw w U V T) := by
  refine (mul_le_mul_of_nonneg_right (hu w hw.2 hwU) (by positivity)).trans ?_
  apply cnt_expand_ge
  intro u hu'
  obtain ⟨h1,h2,_⟩ := choice_valid hwU hu'
  have h2' := h2.trans_lt (Nat.pow_lt_pow_left hUV (by decide : 2 ≠ 0))
  refine (mul_le_mul_of_nonneg_right (hv _ h1.2 h2') (by positivity)).trans ?_
  apply cnt_expand_ge
  intro v hv'
  obtain ⟨h3,h4,_⟩ := choice_valid h2' hv'
  exact ht _ h3.2 (h4.trans_lt (Nat.pow_lt_pow_left hVT (by decide)))

lemma raw_end {a : ℕ → ℕ} (ha : IsGreedy a) {w U V T : ℕ}
    (hw : Valid w) (hm : ¬Hit a w) (hwU : w < U) (hUV : 4 * U ^ 2 < V) (hVT : 2 * V < T)
    (p : Triple) (hp : p ∈ raw w U V T) :
    ∃ y ∈ lost a (2*T) ∪ blocked a (2*T) (2*V), value p = (w:ℤ) + y := by
  rcases p with ⟨u,v,t⟩
  simp only [raw,mem_expand] at hp
  obtain ⟨hu,hv,ht⟩ := hp
  have h1 := (mem_Ioc.mp (mem_filter.mp hu).1).1
  have h2 := (mem_Ioc.mp (mem_filter.mp hv).1).1
  obtain ⟨hx,hu',hxu⟩ := choice_valid (hwU.trans_le (Nat.le_self_pow (by decide) _)) hu
  have hu'' : u ^ 2 - w < V := hu'.trans_lt (by nlinarith)
  obtain ⟨hy,hv',hyv⟩ := choice_valid (hu''.trans_le (Nat.le_self_pow (by decide) _)) hv
  obtain ⟨hz,ht',hzt⟩ := choice_valid
    (hv'.trans_lt (Nat.pow_lt_pow_left hVT (by decide))) ht
  have hx' := forced_lost ha hx hw hm ((Nat.add_comm _ _).trans hxu) (by omega)
  have hy' := forced_lost ha hy hx hx' ((Nat.add_comm _ _).trans hyv) (by omega)
  let z := t ^ 2 - (v ^ 2 - (u ^ 2 - w))
  refine ⟨z, ?_, chain_value hxu hyv hzt⟩
  have hzg : z ∈ ground (2*T) := mem_ground.mpr ⟨hz,ht'⟩
  by_cases h : Hit a z
  · have hf := follow_lt ha h hy hy' ⟨t, (Nat.add_comm _ _).trans (hzt.trans (sq _))⟩
    exact mem_union_right _ (mem_filter.mpr ⟨mem_seen.mpr ⟨hzg,h⟩,hf.le.trans hv'⟩)
  · exact mem_union_left _ (mem_lost.mpr ⟨hzg,h⟩)

lemma lost_dense_stage {a : ℕ → ℕ} (ha : IsGreedy a) {w U V T : ℕ}
    (hw : Valid w) (hm : ¬Hit a w) (hwU : w < U) (hUV : 4 * U ^ 2 < V)
    (hVU : V ≤ 16 * U ^ 2) (hVT : 100000000000 * V ≤ T) (hT : T ≤ U * V)
    (hu : Rich U) (hv : Rich V) (ht : Rich T) :
    (T : ℝ)^2 / 100000000000000000 ≤ cnt (lost a (2*T)) := by
  have hU : 0 < U := by omega
  have hV : 0 < V := by omega
  have hV' : 2 * V < T := by omega
  have hUV' : 2 * U < V := by nlinarith
  have hu' : w < U ^ 2 := hwU.trans_le (Nat.le_self_pow (by decide) _)
  have h1 := raw_many hw hu' hUV' hV' hu hv ht
  have h2 := chain_count w (raw_end ha hw hm hwU hUV hV')
  have h3 := sparse_collision (s := raw w U V T) (by omega : V ≤ T) hUV hVU hT (by
    intro p hp
    simp only [raw,mem_expand,choices,mem_filter] at hp
    exact ⟨hp.1.1,hp.2.1.1,hp.2.2.1⟩)
  have h4 := (cnt_union (lost a (2*T)) (blocked a (2*T) (2*V))).trans
    (add_le_add_right ((blocked_le ha _ _).trans (seen_le _ _)) _)
  push_cast at h4
  have hc := (pow_le_pow_left₀ (by positivity) h1 2).trans
    (h2.trans (mul_le_mul h4 h3 (cnt_nonneg _) (by unfold cnt; positivity)))
  have hv' : 100000000000 * (V:ℝ) ≤ T := by exact_mod_cast hVT
  have hs := pow_le_pow_left₀ (by positivity) hv' 2
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (U:ℝ)^2 * (V:ℝ)^2 by positivity)
  linarith only [hc, mul_le_mul_of_nonneg_left hs (show 0 ≤ (U:ℝ)^2 * (V:ℝ)^2 by positivity),
    show 0 ≤ (U:ℝ)^2 * (V:ℝ)^2 * (T:ℝ)^2 by positivity]
lemma lost_dense {a : ℕ → ℕ} (ha : IsGreedy a) {w : ℕ} (hw : Valid w) (hm : ¬Hit a w) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ)^2 / 10^21 ≤ cnt (lost a N) := by
  obtain ⟨L, hL⟩ := eventually_atTop.1 many_choices
  let D := 1000000000000 + L + w
  filter_upwards [eventually_ge_atTop (2 * D^5)] with N hN
  let Q := Nat.nthRoot 5 (N/2)
  have hQ : D ≤ Q := (Nat.le_nthRoot_iff (by decide : (5:ℕ) ≠ 0)).2 (by omega)
  have hQ0 : 1000000000000 ≤ Q := by dsimp [D] at hQ; omega
  have hU : Q ≤ Q^2 := Nat.le_self_pow (by decide) _
  have hV : 4 * (Q^2)^2 < 10 * Q^4 := by
    have h : 0 < Q^4 := by positivity
    linarith
  have hV' : 10 * Q^4 ≤ 16 * (Q^2)^2 := by nlinarith [show 0 ≤ Q^4 by positivity]
  have hT : 100000000000 * (10 * Q^4) ≤ Q^5 := by
    linarith [Nat.mul_le_mul_right (Q^4) hQ0]
  have hT' : Q^5 ≤ Q^2 * (10 * Q^4) := by
    linarith [Nat.mul_le_mul_right (Q^4) hU, show 0 ≤ Q^6 by positivity]
  have hUV : Q^2 ≤ 10 * Q^4 := by nlinarith
  have hVT : 10 * Q^4 ≤ Q^5 := by omega
  have hwQ : w < Q := by dsimp [D] at hQ; omega
  have hLQ : L ≤ Q := by dsimp [D] at hQ; omega
  have hb := lost_dense_stage ha hw hm (hwQ.trans_le hU) hV hV' hT hT'
    (hL _ (by omega)) (hL _ (by omega)) (hL _ (by omega))
  have hl : 2 * Q^5 ≤ N := by
    have h : Q^5 ≤ N/2 := Nat.pow_nthRoot_le (Or.inl (by decide))
    omega
  have hu : N ≤ 64 * Q^5 := by
    have h : N/2 < (Q+1)^5 := Nat.lt_pow_nthRoot_add_one (by decide) _
    have h' := Nat.pow_le_pow_left (show Q+1 ≤ 2 * Q by omega) 5
    rw [mul_pow] at h'
    omega
  have hs : lost a (2 * Q^5) ⊆ lost a N := by
    intro x hx
    simp only [mem_lost, mem_ground] at hx ⊢
    exact ⟨⟨hx.1.1, hx.1.2.trans (Nat.pow_le_pow_left hl 2)⟩,hx.2⟩
  refine le_trans ?_ (hb.trans (cnt_mono hs))
  push_cast
  have hu' : (N:ℝ) ≤ 64 * (Q:ℝ)^5 := by exact_mod_cast hu
  linarith only [pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) N) hu' 2,
    show 0 ≤ (Q : ℝ)^10 by positivity]

end
end A76043

/-! ## Many visited vertices at record scales -/

namespace A76043
open Finset Filter
open OMA.S_oeis_a076043
open scoped Classical
noncomputable section

def nb (x N : ℕ) := (ground N).filter (fun y ↦ IsSquare (x+y))

@[simp] lemma mem_nb {x y N : ℕ} :
    y ∈ nb x N ↔ y ∈ ground N ∧ IsSquare (x+y) := mem_filter

lemma nb_upper {x N : ℕ} (hx : x ∈ ground N) :
    cnt (nb x N) ≤ 2 * (N : ℝ) := by
  have h : cnt (nb x N) ≤ cnt (Ioc 0 (2*N)) := by
    apply cnt_inj (fun y ↦ (x+y).sqrt)
    · intro y hy
      obtain ⟨hy, k, hk⟩ := mem_nb.mp hy
      obtain ⟨⟨_,_⟩,hy'⟩ := mem_ground.mp hy
      obtain ⟨⟨_,_⟩,hx'⟩ := mem_ground.mp hx
      rw [hk, Nat.sqrt_eq,mem_Ioc]
      constructor <;> nlinarith
    · intro y hy z hz he
      obtain ⟨_,k,hk⟩ := mem_nb.mp hy
      obtain ⟨_,l,hl⟩ := mem_nb.mp hz
      rw [hk, hl, Nat.sqrt_eq, Nat.sqrt_eq] at he
      rw [he] at hk
      omega
  rw [cnt_Ioc, Nat.cast_mul,Nat.cast_ofNat] at h
  exact h

lemma degree_upper {x N m : ℕ} (hx : x ∈ ground N) (hm : m ≤ N) :
    degree x m ≤ cnt (nb x m) * (4 * (N : ℝ)) := by
  have h : degree x m = ∑ y ∈ nb x m, edge x y := by
    unfold degree nb
    rw [sum_filter]
    apply sum_congr rfl
    intro y _
    by_cases h : IsSquare (x+y) <;> simp [edge,h]
  rw [h]
  refine (sum_le_sum (s := nb x m) (g := fun _ ↦ 4 * (N : ℝ)) ?_).trans (by simp [cnt])
  intro y hy
  exact edge_bound (mem_ground.mp hx).2
    ((mem_ground.mp (mem_nb.mp hy).1).2.trans (Nat.pow_le_pow_left hm _))

lemma nb_lower {D : ℕ} (hd : 0 < D) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ x ∈ ground N,
      c * N ≤ cnt (nb x (N / D)) := by
  let e : ℝ := 1 / (320 * (D : ℝ)^2)
  have he : 0 < e := by unfold e; positivity
  obtain ⟨P,hP⟩ := degree_est he
  refine ⟨e/4, by positivity, ?_⟩
  filter_upwards [hP,eventually_ge_atTop (2*D)] with N hn hl
  intro x hx
  have hN : 0 < N := by omega
  have hm : 0 < N / D := Nat.div_pos (by omega) hd
  have hmn : N / D ≤ N := Nat.div_le_self _ _
  have h := hn x hx _ hm hmn
  have hh := degree_upper hx hmn
  have hb : (N : ℝ) ≤ 2 * D * ((N / D : ℕ) : ℝ) := by
    have := Nat.mod_add_div N D
    have := Nat.mod_lt N hd
    have := Nat.le_mul_of_pos_right D hm
    exact_mod_cast (show N ≤ 2 * D * (N/D) by linarith)
  have hb' : 2 * e * (N:ℝ)^2 ≤ 1 / 40 * ((N/D : ℕ) : ℝ)^2 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hb 2)
      (show (0:ℝ) ≤ 2 * e by positivity)).trans ?_
    unfold e
    exact le_of_eq (by field_simp; ring)
  have hg := dens_ge (mem_ground.mp hx).1.2 P
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < N by positivity)
  linarith only [hh, hb', (abs_le.mp h).1,
    mul_le_mul_of_nonneg_right hg (sq_nonneg ((N/D : ℕ) : ℝ))]

def Record (a : ℕ → ℕ) (N : ℕ) : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ N →
    cnt (seen a m)^2 * N ≤ cnt (seen a N)^2 * m

lemma record_large {a : ℕ → ℕ} (ha : IsGreedy a) (L : ℕ) :
    ∃ N : ℕ, L ≤ N ∧ Record a N ∧ 0 < cnt (seen a N) := by
  obtain ⟨c,hc,h⟩ := nb_lower (by decide : 0 < 1)
  obtain ⟨M,hM,hM2,hL⟩ := (h.and ((eventually_ge_atTop 2).and
    (eventual_scale (sq_pos_of_pos hc) ((L:ℝ)^3 + 1)))).exists
  obtain ⟨x,hx,hf⟩ := exists_exit ha hM2
  obtain ⟨hx,hx'⟩ := mem_seen.mp hx
  have hsub : nb x M ⊆ seen a M := by
    intro y hy
    obtain ⟨hy,ha'⟩ := mem_nb.mp hy
    apply mem_seen.mpr
    refine ⟨hy,by_contra (fun hn ↦ ?_)⟩
    have hh := follow_lt ha hx' (mem_ground.mp hy).1 hn ha'
    have := (mem_ground.mp hy).2
    omega
  have hr : c * M ≤ cnt (seen a M) := by
    have h' := hM x hx
    rw [Nat.div_one] at h'
    exact h'.trans (cnt_mono hsub)
  let F : ℕ → ℝ := fun n ↦ cnt (seen a n)^2 / n
  have hMM : M ∈ Ioc 0 M := mem_Ioc.mpr ⟨by omega, le_rfl⟩
  obtain ⟨N,hN,hmax⟩ := exists_max_image (Ioc 0 M) F ⟨M,hMM⟩
  obtain ⟨hN0,hNM⟩ := mem_Ioc.mp hN
  have hM0 : 0 < M := by omega
  have hlow : (L:ℝ)^3 + 1 ≤ F N := by
    refine (hL.trans ?_).trans (hmax M hMM)
    unfold F
    rw [le_div_iff₀ (by positivity : (0:ℝ) < M)]
    linarith [pow_le_pow_left₀ (show 0 ≤ c * M by positivity) hr 2]
  have hup : F N ≤ (N:ℝ)^3 := by
    unfold F
    rw [div_le_iff₀ (by positivity : (0:ℝ) < N)]
    linarith [pow_le_pow_left₀ (cnt_nonneg _) (seen_le a N) 2]
  have hNL : L ≤ N := by
    by_contra! hn
    have hn' : (N : ℝ) < L := by exact_mod_cast hn
    linarith [pow_lt_pow_left₀ hn' (Nat.cast_nonneg _) (by decide : 3 ≠ 0)]
  refine ⟨N,hNL,?_,?_⟩
  · intro m hm hmN
    have hh := hmax m (mem_Ioc.mpr ⟨hm,hmN.trans hNM⟩)
    exact (div_le_div_iff₀ (by positivity : (0:ℝ) < m) (by positivity : (0:ℝ) < N)).mp hh
  · by_contra! hn
    have he := le_antisymm hn (cnt_nonneg _)
    unfold F at hlow
    rw [he,zero_pow (by decide : 2 ≠ 0), zero_div] at hlow
    linarith [show 0 ≤ (L:ℝ)^3 by positivity]

end
end A76043

/-! ## Extending a family of paths through visited vertices -/

namespace A76043
open Finset Filter
open OMA.S_oeis_a076043
open scoped Classical
noncomputable section

lemma record_small {c : ℝ} (hc : 0 < c) :
    ∃ D : ℕ, 0 < D ∧ ∀ (a : ℕ → ℕ) (N : ℕ), 0 < N → Record a N →
      cnt (seen a (N / D)) ≤ c * cnt (seen a N) := by
  obtain ⟨D,hD⟩ := exists_nat_gt (1 / c^2)
  have hD' : (0:ℝ) < D := lt_trans (by positivity) hD
  have hd : 0 < D := by exact_mod_cast hD'
  refine ⟨D, hd, ?_⟩
  intro a N hN hr
  by_cases h0 : N / D = 0
  · apply (seen_le _ _).trans
    rw [h0,Nat.cast_zero,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg hc.le (cnt_nonneg _)
  have h := hr (N / D) (Nat.pos_of_ne_zero h0) (Nat.div_le_self _ _)
  have hm : ((N / D : ℕ) : ℝ) * D ≤ N := by exact_mod_cast Nat.div_mul_le_self N D
  have h1 : cnt (seen a (N/D))^2 * D ≤ cnt (seen a N)^2 := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < N by positivity)
    linarith only [mul_le_mul_of_nonneg_right h hD'.le,
      mul_le_mul_of_nonneg_left hm (sq_nonneg (cnt (seen a N)))]
  have hd2 := (div_lt_iff₀ (sq_pos_of_pos hc)).mp hD
  have h2 : cnt (seen a (N/D))^2 ≤ (c * cnt (seen a N))^2 := by
    linarith only [mul_le_mul_of_nonneg_right hd2.le (sq_nonneg (cnt (seen a (N/D)))),
      mul_le_mul_of_nonneg_right h1 (sq_nonneg c)]
  exact le_of_sq_le_sq h2 (mul_nonneg hc.le (cnt_nonneg _))

variable {α : Type} [DecidableEq α] {a : ℕ → ℕ} {N D i : ℕ} {c : ℝ}

def Packed (a : ℕ → ℕ) (N i : ℕ) (c : ℝ) (s : Finset α) (f : α → ℕ) : Prop :=
  (∀ p ∈ s, f p ∈ seen a N) ∧
  (∀ y ∈ ground N, cnt (s.filter (fun p ↦ f p = y)) ≤ (2 * (N : ℝ))^i) ∧
  c * cnt (seen a N) * (N:ℝ)^i ≤ cnt s

def live (a : ℕ → ℕ) (N D : ℕ) (s : Finset α) (f : α → ℕ) :=
  s.filter (fun p ↦ (N / D)^2 < follow a (f p))

def extendP (a : ℕ → ℕ) (N D : ℕ) (s : Finset α) (f : α → ℕ) :=
  expand (live a N D s f) (fun p ↦ nb (f p) (N/D))

lemma packed_zero (a : ℕ → ℕ) (N : ℕ) : Packed a N 0 1 (seen a N) id := by
  refine ⟨fun _ hp ↦ hp, ?_, by simp⟩
  intro y _
  have h : (seen a N).filter (fun p ↦ id p = y) ⊆ {y} :=
    fun p hp ↦ mem_singleton.mpr (mem_filter.mp hp).2
  exact (cnt_mono h).trans (by simp [cnt])

lemma mem_extendP {s : Finset α} {f : α → ℕ} {p : α × ℕ} :
    p ∈ extendP a N D s f ↔
    p.1 ∈ s ∧ (N / D)^2 < follow a (f p.1) ∧
      p.2 ∈ ground (N / D) ∧ IsSquare (f p.1 + p.2) := by
  simp [extendP,live,and_assoc]

lemma ground_mono {m n : ℕ} (hmn : m ≤ n) : ground m ⊆ ground n := by
  intro x hx
  obtain ⟨hv,hh⟩ := mem_ground.mp hx
  exact mem_ground.mpr ⟨hv,hh.trans (Nat.pow_le_pow_left hmn _)⟩

omit [DecidableEq α] in
lemma packed_live (ha : IsGreedy a) {s : Finset α} {f : α → ℕ}
    (hp : Packed a N i c s f)
    (hsmall : cnt (seen a (N/D)) ≤ c / (2 * 2^i) * cnt (seen a N)) :
    c / 2 * cnt (seen a N) * (N:ℝ)^i ≤ cnt (live a N D s f) := by
  let b := s.filter (fun p ↦ ¬ (N/D)^2 < follow a (f p))
  have hb : cnt b ≤ cnt (blocked a N (N/D)) * (2 * (N:ℝ))^i := by
    apply cnt_fib_le _ f
    · intro p h
      obtain ⟨h,h'⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨hp.1 _ h,le_of_not_gt h'⟩
    · intro y hy
      have h := hp.2.1 y (mem_seen.mp (mem_filter.mp hy).1).1
      refine (cnt_mono ?_).trans h
      intro p hp'
      obtain ⟨h1,h2⟩ := mem_filter.mp hp'
      exact mem_filter.mpr ⟨(mem_filter.mp h1).1,h2⟩
  have hb' := hb.trans (mul_le_mul_of_nonneg_right
    ((blocked_le ha _ _).trans hsmall) (by positivity))
  have hb'' : cnt b ≤ c / 2 * cnt (seen a N) * (N:ℝ)^i := by
    apply hb'.trans
    rw [mul_pow]
    exact le_of_eq (by field_simp)
  have ht : cnt (live a N D s f) + cnt b = cnt s := cnt_filter_add s _
  linarith only [hb'',ht,hp.2.2]

lemma packed_new (ha : IsGreedy a) {s : Finset α} {f : α → ℕ} (hp : Packed a N i c s f)
    {b : ℝ} (hb : 0 < b) (hn : ∀ x ∈ ground N, b * N ≤ cnt (nb x (N/D)))
    (hsmall : cnt (seen a (N/D)) ≤ c / (2 * 2^i) * cnt (seen a N)) :
    Packed a N (i+1) (c / 2 * b) (extendP a N D s f) Prod.snd := by
  refine ⟨?_,?_,?_⟩
  · intro p h
    obtain ⟨h1,h2,h3,h4⟩ := mem_extendP.mp h
    have hh := (mem_seen.mp (hp.1 _ h1)).2
    apply mem_seen.mpr
    refine ⟨ground_mono (Nat.div_le_self _ _) h3, ?_⟩
    by_contra hn'
    have := follow_lt ha hh (mem_ground.mp h3).1 hn' h4
    have := (mem_ground.mp h3).2
    omega
  · intro y hy
    have h : cnt ((extendP a N D s f).filter (fun p ↦ p.2 = y)) ≤
        cnt (nb y N) * (2 * (N:ℝ))^i := by
      apply cnt_fib_le _ (fun p ↦ f p.1)
      · intro p h
        obtain ⟨h,h'⟩ := mem_filter.mp h
        obtain ⟨h1,_,_,h4⟩ := mem_extendP.mp h
        apply mem_nb.mpr
        exact ⟨(mem_seen.mp (hp.1 _ h1)).1, by rwa [add_comm, ← h']⟩
      · intro x hx
        apply le_trans _ (hp.2.1 x (mem_nb.mp hx).1)
        apply cnt_inj Prod.fst
        · intro p h
          obtain ⟨h,h'⟩ := mem_filter.mp h
          exact mem_filter.mpr ⟨(mem_extendP.mp (mem_filter.mp h).1).1,h'⟩
        · intro p hp q hq he
          exact Prod.ext he (((mem_filter.mp (mem_filter.mp hp).1).2).trans
            (mem_filter.mp (mem_filter.mp hq).1).2.symm)
    rw [pow_succ']
    exact h.trans (mul_le_mul_of_nonneg_right (nb_upper hy) (by positivity))
  · have h := packed_live ha hp hsmall
    have h1 : cnt (live a N D s f) * (b * N) ≤ cnt (extendP a N D s f) := by
      apply cnt_expand_ge
      intro p h
      exact hn _ (mem_seen.mp (hp.1 _ (mem_filter.mp h).1)).1
    apply le_trans _ ((mul_le_mul_of_nonneg_right h (show 0 ≤ b * N by positivity)).trans h1)
    exact le_of_eq (by ring)

lemma packed_step (ha : IsGreedy a) (i : ℕ) {c : ℝ} (hc : 0 < c) (α : Type) [DecidableEq α] :
    ∃ D : ℕ, ∃ c' : ℝ, 0 < c' ∧ ∀ᶠ N : ℕ in atTop, Record a N →
      ∀ s : Finset α, ∀ f : α → ℕ, Packed a N i c s f →
        Packed a N (i+1) c' (extendP a N D s f) Prod.snd := by
  obtain ⟨D,hD,h⟩ := record_small (show 0 < c / (2 * 2^i) by positivity)
  obtain ⟨b,hb,hb'⟩ := nb_lower hD
  refine ⟨D,c/2*b,by positivity,?_⟩
  filter_upwards [hb',eventually_gt_atTop 0] with N hN hn
  intro hr s f hp
  exact packed_new ha hp hb hN (h a N hn hr)

end
end A76043

/-! ## Positive upper density of the visited vertices -/

namespace A76043
open Finset Filter
open OMA.S_oeis_a076043
open scoped Classical
noncomputable section

lemma large_fiber {α β : Type} [DecidableEq β] {s : Finset α} {t : Finset β}
    (f : α → β) (h : ∀ x ∈ s, f x ∈ t) {C : ℝ}
    (ht : 0 < cnt t) (hs : cnt t * C ≤ cnt s) :
    ∃ y ∈ t, C ≤ cnt (s.filter (fun x ↦ f x = y)) := by
  by_contra! hn
  rw [cnt_fib t f h] at hs
  have hh := sum_lt_sum_of_nonempty (cnt_pos.mp ht) hn
  rw [sum_const, nsmul_eq_mul] at hh
  exact hh.not_ge hs

abbrev Route := ((ℕ × ℕ) × ℕ) × ℕ

def routeOK (a : ℕ → ℕ) (N : ℕ) (p : Route) :=
  p.1.1.1 ∈ seen a N ∧ p.1.1.2 ∈ ground N ∧ p.1.2 ∈ ground N ∧ p.2 ∈ seen a N ∧
  IsSquare (p.1.1.1 + p.1.1.2) ∧ IsSquare (p.1.1.2 + p.1.2) ∧ IsSquare (p.1.2 + p.2)

def encode (p : Route) : Triple :=
  ((p.1.1.1 + p.1.1.2).sqrt, (p.1.1.2 + p.1.2).sqrt, (p.1.2 + p.2).sqrt)

lemma recover {x y : ℕ} (h : IsSquare (x+y)) : x+y = (x+y).sqrt ^ 2 := by
  obtain ⟨k,hk⟩ := h
  rw [hk, Nat.sqrt_eq, sq]

lemma route_root {x y N : ℕ} (hx : x ∈ ground N) (hy : y ∈ ground N) (h : IsSquare (x+y)) :
    (x+y).sqrt ∈ Ioc 0 (2*N) := by
  obtain ⟨⟨hx,_⟩,hx'⟩ := mem_ground.mp hx
  obtain ⟨⟨hy,_⟩,hy'⟩ := mem_ground.mp hy
  obtain ⟨k,hk⟩ := h
  rw [hk, Nat.sqrt_eq, mem_Ioc]
  constructor <;> nlinarith

lemma route_inj {a : ℕ → ℕ} {N : ℕ} {p q : Route}
    (hp : routeOK a N p) (hq : routeOK a N q) (h1 : p.1.1.1 = q.1.1.1)
    (he : encode p = encode q) : p = q := by
  obtain ⟨_,_,_,_,hp1,hp2,hp3⟩ := hp
  obtain ⟨_,_,_,_,hq1,hq2,hq3⟩ := hq
  simp only [encode,Prod.mk.injEq] at he
  have h : ∀ {x y u v : ℕ}, x = u → IsSquare (x+y) → IsSquare (u+v) →
      (x+y).sqrt = (u+v).sqrt → y = v := by
    intro x y u v hxu h1 h2 he
    have h' := recover h1
    rw [he,← recover h2] at h'
    omega
  have h2 := h h1 hp1 hq1 he.1
  have h3 := h h2 hp2 hq2 he.2.1
  have h4 := h h3 hp3 hq3 he.2.2
  exact Prod.ext (Prod.ext (Prod.ext h1 h2) h3) h4

lemma route_density {a : ℕ → ℕ} {N x : ℕ} (hN : 0 < N)
    {s : Finset Route} {c : ℝ} (hc : 0 < c) (hs : c * (N:ℝ)^3 ≤ cnt s)
    (hp : ∀ p ∈ s, routeOK a N p ∧ p.1.1.1 = x) :
    c^2 / 384000 * (N:ℝ)^2 ≤ cnt (seen a N) := by
  have hinj : cnt s ≤ cnt (s.image encode) := by
    apply cnt_inj encode (fun _ h ↦ mem_image_of_mem _ h)
    exact fun p hp' q hq' ↦ route_inj (hp p hp').1 (hp q hq').1
      ((hp p hp').2.trans (hp q hq').2.symm)
  have hval : cnt (s.image encode) ^ 2 ≤ cnt (seen a N) * cnt (colset (s.image encode) value) := by
    apply chain_count x
    intro t ht
    obtain ⟨p, hp', rfl⟩ := mem_image.mp ht
    obtain ⟨⟨_,_,_,h,h1,h2,h3⟩,he⟩ := hp p hp'
    exact ⟨p.2,h,by rw [← he]; exact chain_value (recover h1) (recover h2) (recover h3)⟩
  have hcol := dense_collision (s := s.image encode) (L := 2*N) (by
    intro t ht
    obtain ⟨p,hp',rfl⟩ := mem_image.mp ht
    obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := (hp p hp').1
    exact ⟨route_root (mem_seen.mp h1).1 h2 h5, route_root h2 h3 h6,
      route_root h3 (mem_seen.mp h4).1 h7⟩)
  have hv := (pow_le_pow_left₀ (by positivity) (hs.trans hinj) 2).trans
    (hval.trans (mul_le_mul_of_nonneg_left hcol (cnt_nonneg _)))
  push_cast at hv
  apply le_of_mul_le_mul_right _ (show 0 < (N:ℝ)^4 by positivity)
  linarith only [hv]

lemma seen_dense {a : ℕ → ℕ} (ha : IsGreedy a) :
    ∃ d : ℝ, 0 < d ∧ ∀ L : ℕ, ∃ N : ℕ, L ≤ N ∧ d * (N:ℝ)^2 ≤ cnt (seen a N) := by
  obtain ⟨D,c,hc,h⟩ := packed_step ha 0 (show (0:ℝ) < 1 by norm_num) ℕ
  obtain ⟨D',c',hc',h'⟩ := packed_step ha 1 hc (ℕ × ℕ)
  obtain ⟨D'',c'',hc'',h''⟩ := packed_step ha 2 hc' ((ℕ × ℕ) × ℕ)
  refine ⟨c''^2 / 384000, by positivity, ?_⟩
  intro L
  obtain ⟨L',hL'⟩ := eventually_atTop.mp (h.and (h'.and h''))
  obtain ⟨N,hN,hr,hpos⟩ := record_large ha (L+L'+1)
  obtain ⟨h1,h2,h3⟩ := hL' N (by omega)
  let t := extendP a N D (seen a N) id
  let t' := extendP a N D' t Prod.snd
  let t'' := extendP a N D'' t' Prod.snd
  have p1 : Packed a N 1 c t Prod.snd := h1 hr _ _ (packed_zero a N)
  have p2 : Packed a N 2 c' t' Prod.snd := h2 hr _ _ p1
  have p3 : Packed a N 3 c'' t'' Prod.snd := h3 hr _ _ p2
  have hroute : ∀ p ∈ t'', routeOK a N p := by
    intro p hp
    obtain ⟨hp',_,_,he3⟩ := mem_extendP.mp hp
    obtain ⟨hp'',_,_,he2⟩ := mem_extendP.mp hp'
    obtain ⟨hp0,_,_,he1⟩ := mem_extendP.mp hp''
    exact ⟨hp0, (mem_seen.mp (p1.1 _ hp'')).1, (mem_seen.mp (p2.1 _ hp')).1,
      p3.1 _ hp, he1, he2, he3⟩
  have hc3 : cnt (seen a N) * (c'' * (N:ℝ)^3) ≤ cnt t'' := by
    convert p3.2.2 using 1
    ring
  obtain ⟨x,_,hx⟩ := large_fiber (fun p : Route ↦ p.1.1.1)
    (fun p hp ↦ (hroute p hp).1) hpos hc3
  exact ⟨N, by omega, route_density (x := x) (by omega) hc'' hx (fun p hp ↦
    ⟨hroute _ (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩)⟩

end
end A76043

/-! ## Choosing opposite-parity endpoints of different colours -/

namespace A76043
open Finset Filter
open scoped Classical
noncomputable section

lemma square_bad_bound {s : Finset ℕ} (hs : ∀ p ∈ s, 0 < p) (M : ℕ) :
    cnt ((Ioc 0 M).filter (fun z ↦ ∃ p ∈ s, p ^ 2 ∣ z)) ≤
    (M : ℝ) * ∑ p ∈ s, 1 / (p : ℝ)^2 := by
  apply le_trans (cnt_cover s (fun p ↦ (Ioc 0 M).filter (fun z ↦ p ^ 2 ∣ z)) ?_)
  · rw [mul_sum]
    apply sum_le_sum
    intro p hp
    rw [mul_one_div, ← Nat.cast_pow]
    apply mult_bound (pow_pos (hs p hp) 2) (Nat.cast_nonneg M)
    intro z hz
    obtain ⟨hz,hd⟩ := mem_filter.mp hz
    obtain ⟨h1,h2⟩ := mem_Ioc.mp hz
    exact ⟨h1,hd,by exact_mod_cast h2⟩
  · intro z hz
    obtain ⟨hz,p,hp,hd⟩ := mem_filter.mp hz
    exact ⟨p,hp,mem_filter.mpr ⟨hz,hd⟩⟩

lemma odd_primes_sum {P : ℕ} (hp : 2 ≤ P) :
    ∑ p ∈ P.primesLE.erase 2, 1 / (p : ℝ)^2 ≤ 17/72 := by
  have h := prime_inv_sum P
  rw [← add_sum_erase P.primesLE _ (Nat.mem_primesLE.mpr ⟨hp, Nat.prime_two⟩)] at h
  norm_num at h ⊢
  linarith

def parity (s : Finset ℕ) (k : ℕ) := s.filter (fun x ↦ x % 2 = k)

lemma ample_parity {N k : ℕ} (hn : 100 ≤ N) (hk : k ≤ 1) :
    (N : ℝ)^2 / 100 ≤ cnt (parity (ground N) k) := by
  let M := N^2
  let R := M / 4 - 1
  let g : ℕ → ℕ := fun n ↦ 4 * n + (2-k)
  let s := (Ioc 0 R).image g
  let b := (Ioc 0 M).filter (fun z ↦ ∃ p ∈ M.primesLE.erase 2, p^2 ∣ z)
  have hm : 10000 ≤ M := by unfold M; nlinarith
  have hsub : s \ b ⊆ parity (ground N) k := by
    intro z hz
    obtain ⟨hz,hb⟩ := mem_sdiff.mp hz
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hz
    simp only [mem_Ioc, R] at hn
    have hv : 1 < g n ∧ g n ≤ M := by unfold g; omega
    apply mem_filter.mpr
    refine ⟨mem_ground.mpr ⟨⟨hv.1,?_⟩,hv.2⟩, by unfold g; omega⟩
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp hd
    rw [← sq] at hd
    have hp2 : p ≠ 2 := by
      intro he
      subst p
      unfold g at hd
      omega
    have hpl : p ≤ M := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
      ((Nat.le_of_dvd (by omega) hd).trans hv.2)
    exact hb (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hv.2⟩,p,
      mem_erase.mpr ⟨hp2,Nat.mem_primesLE.mpr ⟨hpl,hp⟩⟩,hd⟩)
  have hs : cnt s = R := by
    unfold s cnt
    rw [card_image_iff.mpr (by intro x _ y _ he; unfold g at he; omega),
      Nat.card_Ioc, Nat.sub_zero]
  have hb : cnt b ≤ (M:ℝ) * (17/72) := by
    apply (square_bad_bound (s := M.primesLE.erase 2)
      (fun p hp ↦ (Nat.mem_primesLE.mp (mem_of_mem_erase hp)).2.pos) M).trans
    exact mul_le_mul_of_nonneg_left (odd_primes_sum (by omega)) (Nat.cast_nonneg _)
  apply le_trans _ ((cnt_sub _ _).trans (cnt_mono hsub))
  have hM : (10000:ℝ) ≤ M := by exact_mod_cast hm
  have hR : (M:ℝ) ≤ 4 * R + 8 := by
    exact_mod_cast (show M ≤ 4*R+8 by unfold R; omega)
  rw [← Nat.cast_pow]
  change (M:ℝ) / 100 ≤ _
  linarith

lemma parity_sum (s : Finset ℕ) : cnt (parity s 0) + cnt (parity s 1) = cnt s := by
  have he : parity s 1 = s.filter (fun x ↦ ¬x % 2 = 0) := by
    ext x
    simp only [parity,mem_filter]
    apply and_congr_right
    intro _
    omega
  rw [he]
  exact cnt_filter_add _ _

lemma color_sum (a : ℕ → ℕ) (N k : ℕ) :
    cnt (parity (seen a N) k) + cnt (parity (lost a N) k) = cnt (parity (ground N) k) := by
  have e1 : parity (seen a N) k = (parity (ground N) k).filter (Hit a) := by
    ext
    simp only [parity,mem_seen,mem_filter]
    tauto
  have e2 : parity (lost a N) k = (parity (ground N) k).filter (fun x ↦ ¬Hit a x) := by
    ext
    simp only [parity,mem_lost,mem_filter]
    tauto
  rw [e1,e2]
  exact cnt_filter_add _ _

def trim (s : Finset ℕ) (N C : ℕ) :=
  s.filter (fun x ↦ C * x + 2 * N^2 ≤ C * N^2)

lemma trim_large {s : Finset ℕ} {N C : ℕ} (hc : 0 < C) (hn : C ≤ N)
    (hs : s ⊆ ground N) (hl : 4 * (N:ℝ)^2 / C ≤ cnt s) :
    (N:ℝ)^2 / C ≤ cnt (trim s N C) := by
  let t := s.filter (fun x ↦ ¬ C*x+2*N^2 ≤ C*N^2)
  let f : ℕ → ℕ := fun x ↦ N^2+1-x
  have ht : cnt t ≤ cnt (t.image f) := by
    apply cnt_inj f (fun _ h ↦ mem_image_of_mem _ h)
    intro x hx y hy h
    have hx' := (mem_ground.mp (hs (mem_filter.mp hx).1)).2
    have hy' := (mem_ground.mp (hs (mem_filter.mp hy).1)).2
    unfold f at h
    omega
  have hi : cnt (t.image f) ≤ 3 * (N:ℝ)^2 / C := by
    rw [← div_one (3 * (N:ℝ)^2 / C), ← Nat.cast_one (R := ℝ)]
    apply mult_bound (by decide) (by positivity)
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨hx,h⟩ := mem_filter.mp hx
    have hh := (mem_ground.mp (hs hx)).2
    refine ⟨by unfold f; omega, one_dvd _, ?_⟩
    rw [le_div_iff₀' (by positivity : (0:ℝ) < C)]
    have he : C * f x + C*x = C*(N^2+1) := by
      rw [← mul_add, show f x+x = N^2+1 by unfold f; omega]
    exact_mod_cast (show C*f x ≤ 3*N^2 by nlinarith)
  have hsum : cnt (trim s N C) + cnt t = cnt s := cnt_filter_add _ _
  rw [mul_div_assoc] at hl hi
  linarith

structure Separated (a : ℕ → ℕ) (N C : ℕ) (s t : Finset ℕ) : Prop where
  cs : (N:ℝ)^2 / C ≤ cnt s
  ct : (N:ℝ)^2 / C ≤ cnt t
  left : ∀ x ∈ s, x ∈ ground N ∧ x % 2 = 1 ∧ C*x+2*N^2 ≤ C*N^2
  right : ∀ y ∈ t, y ∈ ground N ∧ y % 2 = 0 ∧ C*y+2*N^2 ≤ C*N^2
  opp : ∀ x ∈ s, ∀ y ∈ t, Hit a x ↔ ¬Hit a y

lemma separate {a : ℕ → ℕ} {N C : ℕ} (hc : 1000 ≤ C) (hn : C ≤ N)
    (hs : 8 * (N:ℝ)^2 / C ≤ cnt (seen a N)) (ht : 8 * (N:ℝ)^2 / C ≤ cnt (lost a N)) :
    ∃ s t, Separated a N C s t := by
  let s := seen a N
  let t := lost a N
  let b := 4 * (N:ℝ)^2 / C
  have hc' : 0 < C := by omega
  have hB (k : ℕ) (hk : k ≤ 1) : 2*b ≤ cnt (parity s k) + cnt (parity t k) := by
    rw [color_sum]
    apply le_trans _ (ample_parity (by omega) hk)
    have hh : (1000:ℝ) ≤ C := by exact_mod_cast hc
    unfold b
    field_simp
    nlinarith
  have hA (v : Finset ℕ) (hv : 8 * (N:ℝ)^2 / C ≤ cnt v) :
      2 * b ≤ cnt (parity v 0) + cnt (parity v 1) := by
    rw [parity_sum]
    unfold b
    rw [mul_div_assoc] at hv ⊢
    linarith
  have hh : (b ≤ cnt (parity s 1) ∧ b ≤ cnt (parity t 0)) ∨
      (b ≤ cnt (parity t 1) ∧ b ≤ cnt (parity s 0)) := by
    have h1 := hB 0 (by decide)
    have h2 := hB 1 le_rfl
    have h3 := hA s hs
    have h4 := hA t ht
    by_cases h : b ≤ cnt (parity s 1)
    · by_cases h' : b ≤ cnt (parity t 0)
      · exact Or.inl ⟨h,h'⟩
      · exact Or.inr ⟨by linarith,by linarith⟩
    · exact Or.inr ⟨by linarith,by linarith⟩
  have aux (v w : Finset ℕ) (hv : v ⊆ ground N) (hw : w ⊆ ground N)
      (ho : ∀ x ∈ v, ∀ y ∈ w, Hit a x ↔ ¬Hit a y)
      (h : b ≤ cnt (parity v 1) ∧ b ≤ cnt (parity w 0)) :
      ∃ s t, Separated a N C s t := by
    refine ⟨trim (parity v 1) N C,trim (parity w 0) N C,
      trim_large hc' hn ((filter_subset _ _).trans hv) h.1,
      trim_large hc' hn ((filter_subset _ _).trans hw) h.2,?_,?_,?_⟩
    · intro x hx
      simp only [trim,parity,mem_filter] at hx
      exact ⟨hv hx.1.1,hx.1.2,hx.2⟩
    · intro y hy
      simp only [trim,parity,mem_filter] at hy
      exact ⟨hw hy.1.1,hy.1.2,hy.2⟩
    · intro x hx y hy
      simp only [trim,parity,mem_filter] at hx hy
      exact ho x hx.1.1 y hy.1.1
  rcases hh with h | h
  · exact aux s t (filter_subset _ _) (filter_subset _ _) (fun _ hx _ hy ↦
      iff_of_true (mem_seen.mp hx).2 (mem_lost.mp hy).2) h
  · exact aux t s (filter_subset _ _) (filter_subset _ _) (fun _ hx _ hy ↦
      iff_of_false (mem_lost.mp hx).2 (not_not.mpr (mem_seen.mp hy).2)) h

end
end A76043

/-! ## Sieving three simultaneous congruences -/

namespace A76043
open Finset Filter
open scoped Classical
noncomputable section

def Smooth (a b p r s z : ℕ) :=
  ¬ r^2 ≡ a [MOD p^2] ∧ ¬ s^2 ≡ b [MOD p^2] ∧ ¬ p^2 ∣ z

def Steady (q : ℕ) (f : ℕ → ℕ) := ∀ i j, f i ≡ f j [MOD q] → i ≡ j [MOD q]

lemma steady_linear {q u : ℕ} (hu : q.Coprime u) (w : ℕ) :
    Steady q (fun i ↦ w + u * i) := by
  intro i j h
  exact Nat.ModEq.cancel_left_of_coprime hu (Nat.ModEq.add_left_cancel' w h)

lemma steady_shift {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    {f : ℕ → ℕ} (hf : Steady (p^2) f) (w : ℕ) :
    Steady (p^2) (fun i ↦ f (w + 9*i)) := by
  have h3 : p.Coprime 3 := hp.coprime_iff_not_dvd.mpr (fun h ↦ by
    have := Nat.le_of_dvd (by decide) h
    omega)
  have h9 : (p^2).Coprime 9 := (h3.pow_left 2).pow_right 2
  intro i j h
  exact steady_linear h9 w _ _ (hf _ _ h)

lemma linear_root_bad {f : ℕ → ℕ} {x p : ℕ} (hx : Squarefree x) (hp : p.Prime)
    (hf : Steady (p^2) f) (L : ℕ) :
    cnt ((Ioc 0 L).filter (fun i ↦ (f i)^2 ≡ x [MOD p^2])) ≤
    ((L:ℝ) / (p:ℝ)^2 + 1) * 2 := by
  rw [← Nat.cast_pow]
  apply le_trans (mod_count (q := p^2) (a := 0) (L := L) (R := roots x p)
    (pow_pos hp.pos _) (fun i ↦ f i % p^2) ?_ ?_)
  · exact mul_le_mul_of_nonneg_left (roots_le hx hp) (by positivity)
  · intro i hi
    exact ⟨by rw [zero_add]; exact (mem_filter.mp hi).1,root_mem hp.pos (mem_filter.mp hi).2⟩
  · intro i _ j _ h
    exact hf _ _ h

lemma linear_bad {f : ℕ → ℕ} {p : ℕ} (hp : p.Prime)
    (hf : Steady (p^2) f) (L : ℕ) :
    cnt ((Ioc 0 L).filter (fun i ↦ p^2 ∣ f i)) ≤ (L:ℝ) / (p:ℝ)^2 + 1 := by
  rw [← Nat.cast_pow]
  apply congr_bound (pow_pos hp.pos _)
  · intro i hi
    exact mem_Ioc.mp (mem_filter.mp hi).1
  · intro i hi j hj
    exact hf _ _ ((Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hi).2).trans
      (Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hj).2).symm)

lemma smooth_bad {r s z : ℕ → ℕ} {a b p : ℕ} (ha : Squarefree a)
    (hb : Squarefree b) (hp : p.Prime) (hr : Steady (p^2) r) (hs : Steady (p^2) s)
    (hz : Steady (p^2) z) (L : ℕ) :
    cnt ((Ioc 0 L).filter (fun i ↦ ¬ Smooth a b p (r i) (s i) (z i))) ≤
      5 * (L:ℝ) * (1 / (p:ℝ)^2) + 5 := by
  let A := (Ioc 0 L).filter (fun i ↦ (r i)^2 ≡ a [MOD p^2])
  let B := (Ioc 0 L).filter (fun i ↦ (s i)^2 ≡ b [MOD p^2])
  let C := (Ioc 0 L).filter (fun i ↦ p^2 ∣ z i)
  have hsub : (Ioc 0 L).filter (fun i ↦ ¬ Smooth a b p (r i) (s i) (z i)) ⊆ A ∪ B ∪ C := by
    intro i hi
    have hi := mem_filter.mp hi
    simp only [A,B,C,Smooth,mem_filter,mem_union] at hi ⊢
    tauto
  refine ((cnt_mono hsub).trans (cnt_union _ _)).trans ?_
  have hh := add_le_add ((cnt_union A B).trans (add_le_add (linear_root_bad ha hp hr L)
    (linear_root_bad hb hp hs L))) (linear_bad hp hz L)
  exact hh.trans (le_of_eq (by ring))

lemma smooth_large {r s z : ℕ → ℕ} {a b P L : ℕ} (ha : Squarefree a)
    (hb : Squarefree b) (hL : 40 * (P+1) ≤ L)
    (h : ∀ p ∈ P.primesLE, 5 ≤ p → Steady (p^2) r ∧ Steady (p^2) s ∧ Steady (p^2) z) :
    (L:ℝ) / 4 ≤ cnt ((Ioc 0 L).filter
      (fun i ↦ ∀ p ∈ P.primesLE, 5 ≤ p → Smooth a b p (r i) (s i) (z i))) := by
  let S := P.primesLE.filter (5 ≤ ·)
  let F := fun i ↦ ∀ p ∈ P.primesLE, 5 ≤ p → Smooth a b p (r i) (s i) (z i)
  have hsum : cnt ((Ioc 0 L).filter (fun i ↦ ¬F i)) ≤
      ∑ p ∈ S, (5 * (L:ℝ) * (1 / (p:ℝ)^2) + 5) := by
    refine (cnt_cover S (fun p ↦ (Ioc 0 L).filter
      (fun i ↦ ¬Smooth a b p (r i) (s i) (z i))) ?_).trans ?_
    · intro i hi
      obtain ⟨hi,hf⟩ := mem_filter.mp hi
      unfold F at hf
      push Not at hf
      obtain ⟨p,hp,h5,hb⟩ := hf
      exact ⟨p,mem_filter.mpr ⟨hp,h5⟩,mem_filter.mpr ⟨hi,hb⟩⟩
    · apply sum_le_sum
      intro p hp
      obtain ⟨hp,h5⟩ := mem_filter.mp hp
      obtain ⟨hr,hs,hz⟩ := h _ hp h5
      exact smooth_bad ha hb (Nat.mem_primesLE.mp hp).2 hr hs hz L
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at hsum
  have hi : ∑ p ∈ S, 1 / (p:ℝ)^2 ≤ 1 / 8 := by
    have hh := inv_odd (s := S) (by decide : 0 < 2) (by
      intro p hp
      obtain ⟨hp,h5⟩ := mem_filter.mp hp
      exact ⟨h5,(Nat.mem_primesLE.mp hp).2.mod_two_eq_one_iff_ne_two.mpr (by omega)⟩)
    norm_num at hh ⊢
    exact hh
  have hc : S.card ≤ P+1 := by
    rw [← card_range (P+1)]
    apply card_le_card
    intro p hp
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.mem_primesLE.mp (mem_filter.mp hp).1).1)
  have hL' : 40 * (S.card : ℝ) ≤ L := by
    exact_mod_cast (Nat.mul_le_mul_left _ hc).trans hL
  have ht := cnt_filter_add (Ioc 0 L) F
  rw [cnt_Ioc] at ht
  change _ ≤ cnt ((Ioc 0 L).filter F)
  linarith only [ht, hL',hsum,mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α := ℝ) L)]

lemma smooth_all {r s z : ℕ → ℕ} {a b P L : ℕ} (ha : Squarefree a) (hb : Squarefree b)
    (hP : 3 ≤ P) (hL : 40 * (P+1) ≤ L)
    (h : ∀ p ∈ P.primesLE, 3 ≤ p → Steady (p^2) r ∧ Steady (p^2) s ∧ Steady (p^2) z)
    (h3 : ∀ i j, i ≡ j [MOD 9] → Smooth a b 3 (r i) (s i) (z i) →
      Smooth a b 3 (r j) (s j) (z j)) :
    (L:ℝ)/4 ≤ cnt ((Ioc 0 (18+9*L)).filter
      (fun i ↦ ∀ p ∈ P.primesLE, 3 ≤ p → Smooth a b p (r i) (s i) (z i))) := by
  obtain ⟨hr,hs,hz⟩ := h 3 (Nat.mem_primesLE.mpr ⟨hP,Nat.prime_three⟩) le_rfl
  let F := fun i ↦ Smooth a b 3 (r i) (s i) (z i)
  have hf : cnt ((Ioc 0 18).filter (fun i ↦ ¬ F i)) ≤ 15 := by
    refine (smooth_bad ha hb Nat.prime_three hr hs hz 18).trans ?_
    norm_num
  have ht := cnt_filter_add (Ioc 0 18) F
  rw [cnt_Ioc] at ht
  push_cast at ht
  obtain ⟨w, hw⟩ := cnt_pos.mp (show 0 < cnt ((Ioc 0 18).filter F) by linarith)
  obtain ⟨hw,hF⟩ := mem_filter.mp hw
  rw [mem_Ioc] at hw
  let g := fun i ↦ w + 9*i
  have hh := smooth_large (r := fun i ↦ r (g i)) (s := fun i ↦ s (g i)) (z := fun i ↦ z (g i))
    ha hb hL (by
      intro p hp h5
      obtain ⟨hr,hs,hz⟩ := h p hp (by omega)
      have hp' := (Nat.mem_primesLE.mp hp).2
      exact ⟨steady_shift hp' h5 hr w,steady_shift hp' h5 hs w,steady_shift hp' h5 hz w⟩)
  refine hh.trans (cnt_inj g ?_ ?_)
  · intro i hi
    obtain ⟨hi,hsm⟩ := mem_filter.mp hi
    rw [mem_Ioc] at hi
    apply mem_filter.mpr
    refine ⟨mem_Ioc.mpr (by unfold g;omega),?_⟩
    intro p hp hp3
    by_cases h5 : 5 ≤ p
    · exact hsm p hp h5
    · have hp' := (Nat.mem_primesLE.mp hp).2.eq_two_or_odd
      have he : p = 3 := by omega
      subst p
      exact h3 w (g i) (by change w % 9 = (w + 9*i) % 9; omega) hF
  · intro i _ j _ he
    unfold g at he
    omega

end
end A76043

/-! ## Two compatible differences of squares -/

namespace A76043
open Finset Filter
open scoped Classical
noncomputable section

def stride (h : ℕ) := 2*h*(h+1)
def frame (x h r : ℕ) := x + h^2 + 2*h*r
def runs (C K : ℕ) := K^2 / (500*C)

structure Setup (C N K P h : ℕ) : Prop where
  c : 0 < C
  n : 0 < N
  k : 100 * C ≤ K
  p : 3 ≤ P
  hpos : 0 < h
  hlow : N ≤ K*h
  hhigh : K*(h+1) ≤ 3*N
  hres : h ≡ 1 [MOD P.factorial]
  len : 40 * (P+1) ≤ runs C K

variable {C N K P h : ℕ}

lemma setup_exists (hc : 0 < C) (hp : 3 ≤ P) (hk : 20000*C*(P+1) ≤ K)
    (hn : K * P.factorial ≤ N) : ∃ h, Setup C N K P h := by
  let F := P.factorial
  have hf : 2 ≤ F := Nat.le_of_dvd (Nat.factorial_pos _) (Nat.dvd_factorial (by decide) (by omega))
  have hk' : 100*C ≤ K := by
    have : 20000*C ≤ 20000*C*(P+1) := Nat.le_mul_of_pos_right (20000*C) (Nat.succ_pos P)
    omega
  have hk0 : 0 < K := by omega
  have hN : 0 < N := (Nat.mul_pos hk0 (Nat.factorial_pos P)).trans_le hn
  let q := N / (K*F)
  have hq : (K*F) * q ≤ N := Nat.mul_div_le _ _
  have hq' : N < K*F*q + K*F := by
    have hm := Nat.mod_lt N (show 0 < K*F by positivity)
    have := Nat.div_add_mod N (K*F)
    dsimp [q]
    omega
  refine ⟨F*(q+1)+1,hc,hN,hk',hp,by omega,?_,?_,Nat.ModEq.modulus_mul_add,?_⟩
  · linarith
  · have hh : K*F ≤ N := hn
    have : 2*K ≤ K*F := by nlinarith
    linarith
  · rw [runs, Nat.le_div_iff_mul_le (by positivity : 0 < 500*C)]
    linarith [Nat.le_self_pow (by decide : 2 ≠ 0) K]

lemma Setup.margin (hs : Setup C N K P h) :
    C * ((20 + 9 * runs C K) * stride h) ≤ N^2 := by
  have hc := hs.c
  have hn := hs.n
  have hk : 0 < K := (Nat.mul_pos (by decide) hc).trans_le hs.k
  have hl : 2 ≤ runs C K := by have := hs.len; omega
  have h1 : C*(20+9*runs C K)*18 ≤ K^2 := by
    have h' : 20*18 + (9*runs C K)*18 ≤ 500*runs C K := by omega
    have hh : 500*C*runs C K ≤ K^2 := Nat.mul_div_le _ _
    linarith [Nat.mul_le_mul_left C h']
  have h2 : K^2 * stride h ≤ 18 * N^2 := by
    unfold stride
    have hh := Nat.pow_le_pow_left hs.hhigh 2
    linarith [show 0 ≤ K^2 * (h+1) by positivity]
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hk 2)
  linarith only [Nat.mul_le_mul_right (N^2) h1, Nat.mul_le_mul_left (C*(20+9*runs C K)) h2]

lemma Setup.hsq (hs : Setup C N K P h) {u : ℕ} (hu : u ≤ h+1) :
    2*C*u^2 ≤ N^2 := by
  have h1 : u^2 ≤ stride h := by
    unfold stride
    have := hs.hpos
    nlinarith
  have h2 : 2*u^2 ≤ (20+9*runs C K)*stride h := by nlinarith
  exact (show 2*C*u^2 ≤ C*((20+9*runs C K)*stride h) by
    linarith [Nat.mul_le_mul_left C h2]).trans hs.margin

lemma aligned {A B : ℕ} (hh : 0 < h) (ha : A % 2 = 0) (hb : B % 2 = 0) :
    ∃ u < stride h, A ≡ u [MOD 2*h] ∧ B ≡ u [MOD 2*(h+1)] := by
  have hcop : h.Coprime (h+1) := by rw [Nat.add_comm, Nat.coprime_add_self_right]; simp
  obtain ⟨k,h1,h2⟩ := Nat.chineseRemainder hcop (A/2) (B/2)
  have hw : 0 < stride h := by unfold stride; positivity
  have hr := (Nat.mod_modEq (2*k) (stride h)).symm
  refine ⟨(2*k)%stride h,Nat.mod_lt _ hw,?_,?_⟩
  · have hd : 2*h ∣ stride h := dvd_mul_right _ _
    rw [show A = 2*(A/2) by omega]
    exact (h1.symm.mul_left' 2).trans (hr.of_dvd hd)
  · have hd : 2*(h+1) ∣ stride h := by
      unfold stride
      rw [mul_right_comm]
      exact dvd_mul_right _ _
    rw [show B = 2*(B/2) by omega]
    exact (h2.symm.mul_left' 2).trans (hr.of_dvd hd)

lemma near_top {F M L u : ℕ} (hF : 0 < F) (hu : u < F) (hL : (L+2)*F ≤ M) :
    ∃ z, u ≡ z [MOD F] ∧ z + L*F ≤ M ∧ M ≤ z + (L+2)*F := by
  let q := M / F
  have hq : L+2 ≤ q := (Nat.le_div_iff_mul_le hF).mpr hL
  have h1 : F*q ≤ M := Nat.mul_div_le _ _
  have h2 : M < F*q+F := by
    have := Nat.div_add_mod M F
    have := Nat.mod_lt M hF
    unfold q
    omega
  have hh : F*(q-(L+1)) + F*(L+1) = F*q := by rw [← mul_add, Nat.sub_add_cancel (by omega)]
  refine ⟨F*(q-(L+1))+u,Nat.ModEq.modulus_mul_add.symm,?_,?_⟩ <;> linarith

lemma Setup.base {a b : ℕ} (hs : Setup C N K P h)
    (ha : C*a + 2*N^2 ≤ C*N^2) (hb : C*b + 2*N^2 ≤ C*N^2)
    (hao : a % 2 = 1) (hbe : b % 2 = 0) :
    ∃ r s z, z = frame a h r ∧ z = frame b (h+1) s ∧
      z + (18+9*runs C K)*stride h ≤ N^2 ∧ C*N^2 ≤ C*z + N^2 := by
  have hc := hs.c
  have hh := hs.hpos
  have hp : 2 ∣ P.factorial := Nat.dvd_factorial (by decide) (by have := hs.p;omega)
  have hm : h%2 = 1 := hs.hres.of_dvd hp
  have hp1 : (a+h^2)%2 = 0 := by rw [Nat.add_mod,Nat.pow_mod,hm,hao]
  have hp2 : (b+(h+1)^2)%2 = 0 := by
    rw [Nat.add_mod,Nat.pow_mod,hbe,show (h+1)%2 = 0 by omega]
  obtain ⟨u,hu,ha',hb'⟩ := aligned hh hp1 hp2
  have hl : (18+9*runs C K+2)*stride h ≤ N^2 := by
    rw [show 18+9*runs C K+2 = 20+9*runs C K by omega]
    exact (Nat.le_mul_of_pos_left _ hc).trans hs.margin
  obtain ⟨z,hz,hmax,hmin⟩ := near_top (by unfold stride; positivity) hu hl
  have hlow : C*N^2 ≤ C*z + N^2 := by
    rw [show 18+9*runs C K+2 = 20+9*runs C K by omega] at hmin
    linarith only [hs.margin,Nat.mul_le_mul_left C hmin]
  have hA : a+h^2 ≤ z := by
    apply Nat.le_of_mul_le_mul_left _ hc
    linarith only [ha,hlow, hs.hsq (Nat.le_succ h), show 0 ≤ N^2 by positivity]
  have hB : b+(h+1)^2 ≤ z := by
    apply Nat.le_of_mul_le_mul_left _ hc
    linarith only [hb,hlow, hs.hsq (le_refl (h+1)), show 0 ≤ N^2 by positivity]
  have hd1 : 2*h ∣ stride h := dvd_mul_right _ _
  have hd2 : 2*(h+1) ∣ stride h := by
    unfold stride
    rw [mul_right_comm]
    exact dvd_mul_right _ _
  obtain ⟨r,hr⟩ := (Nat.modEq_iff_dvd' hA).mp (ha'.trans (hz.of_dvd hd1))
  obtain ⟨s,hs'⟩ := (Nat.modEq_iff_dvd' hB).mp (hb'.trans (hz.of_dvd hd2))
  exact ⟨r,s,z,by unfold frame;omega,by unfold frame;omega,hmax,hlow⟩

end
end A76043

/-! ## Four-step paths through the small-prime sieve -/

namespace A76043
open Finset Filter
open scoped Classical
noncomputable section

structure Leg (C H a r : ℕ) : Prop where
  pos : 0 < r
  low : H ≤ 12*C*r
  high : r ≤ H
  valid : 1 < r^2-a

lemma Leg.outer {C H a r : ℕ} (h : Leg C H a r) : a + (r^2-a) = r^2 :=
  Nat.add_sub_of_le (by have := h.valid; omega)

lemma Leg.inner {C H a r : ℕ} (h : Leg C H a r) (d : ℕ) :
    frame a d r + (r^2-a) = (r+d)^2 := by
  unfold frame
  linarith [h.outer]

lemma Leg.bound {C H a r : ℕ} (h : Leg C H a r) : r^2-a ≤ H^2 :=
  (Nat.sub_le _ _).trans (Nat.pow_le_pow_left h.high _)

structure Arc (C N K P h a b r s : ℕ) : Prop where
  left : Leg C (K*N) a r
  right : Leg C (K*N) b s
  same : frame a h r = frame b (h+1) s
  lb : 1 < frame a h r
  ub : frame a h r ≤ N^2
  small : ∀ p ∈ P.primesLE, Smooth a b p r s (frame a h r)

variable {C N K P h a b r s z : ℕ}

lemma Setup.leg (hs : Setup C N K P h) {d : ℕ} (hd : h ≤ d) (hd' : d ≤ h+1)
    (ha : C*a + 2*N^2 ≤ C*N^2) (ha' : a ≤ N^2)
    (hl : C*N^2 ≤ C*z + N^2) (hu : z ≤ N^2) (he : z = frame a d r) :
    Leg C (K*N) a r := by
  have hn := hs.n
  have hc := hs.c
  have hk := hs.k
  unfold frame at he
  have h1 : N^2 ≤ 4*C*d*r := by
    linarith only [ha,hl, hs.hsq hd', congrArg (fun x ↦ C*x) he]
  have h2 : 2*d*r ≤ N^2 := by omega
  have h3 : N ≤ K*d := hs.hlow.trans (Nat.mul_le_mul_left _ hd)
  have h4 : K*d ≤ 3*N := (Nat.mul_le_mul_left _ hd').trans hs.hhigh
  have hlow : K*N ≤ 12*C*r := by
    apply Nat.le_of_mul_le_mul_right _ hn
    linarith only [Nat.mul_le_mul_left K h1, Nat.mul_le_mul_right (4*C*r) h4]
  have hhigh : r ≤ K*N := by
    apply Nat.le_of_mul_le_mul_left _ hn
    linarith only [Nat.mul_le_mul_right r h3, Nat.mul_le_mul_left K h2,show 0 ≤ N*r by positivity]
  have hr : 2*N ≤ r := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 12) hc)
    linarith only [Nat.mul_le_mul_right N hk,hlow,show 0 ≤ C*N by positivity]
  have hh := Nat.pow_le_pow_left hr 2
  have hha : a+1 < r^2 := by nlinarith
  exact ⟨by omega,hlow,hhigh,by omega⟩

lemma frame_shift (x h r s i : ℕ) :
    frame x h (r+s*i) = frame x h r + (2*h*s)*i := by
  unfold frame
  ring

lemma mod4_nsq {x : ℕ} (hx : x % 4 = 2) (k : ℕ) : ¬ k^2 ≡ x [MOD 4] := by
  change k^2 % 4 ≠ x % 4
  rw [hx, Nat.pow_mod]
  have h := Nat.mod_lt k (by decide : 0 < 4)
  interval_cases k%4 <;> decide

lemma smooth_two (hh : h % 2 = 1) (hb : Squarefree b) (hbe : b % 2 = 0)
    (he : frame a h r = frame b (h+1) s) : Smooth a b 2 r s (frame a h r) := by
  have h4 : ¬ 4 ∣ b := Nat.squarefree_iff_prime_squarefree.mp hb 2 Nat.prime_two
  have h2 : b % 4 = 2 := by omega
  have h4j : frame b (h+1) s % 4 = 2 := by
    obtain ⟨t,ht⟩ : ∃ t, h+1 = 2*t := ⟨(h+1)/2, by omega⟩
    rw [ht,frame,show b+(2*t)^2+2*(2*t)*s = b+4*(t^2+t*s) by ring,
      Nat.add_mul_mod_self_left]
    exact h2
  rw [← he] at h4j
  refine ⟨?_,mod4_nsq h2 s,?_⟩
  · intro ha
    apply mod4_nsq h4j (r+h)
    rw [frame,show (r+h)^2 = r^2 + h^2 + 2*h*r by ring]
    exact (ha.add_right _).add_right _
  · change ¬4 ∣ frame a h r
    omega

lemma Setup.regular (hs : Setup C N K P h) {p : ℕ} (hp : p ∈ P.primesLE)
    (hp3 : 3 ≤ p) :
    (p^2).Coprime (h+1) ∧ (p^2).Coprime h ∧ (p^2).Coprime (stride h) := by
  obtain ⟨hp',hpr⟩ := Nat.mem_primesLE.mp hp
  have hres := hs.hres.of_dvd (Nat.dvd_factorial hpr.pos hp')
  have hn : ¬p ∣ 2 := fun h ↦ by have := Nat.le_of_dvd (by decide) h;omega
  have hh : p.Coprime h := hpr.coprime_iff_not_dvd.mpr
    (fun h ↦ hpr.ne_one (Nat.eq_one_of_dvd_one ((hres.dvd_iff dvd_rfl).mp h)))
  have hj : p.Coprime (h+1) := hpr.coprime_iff_not_dvd.mpr
    (fun h ↦ hn (((hres.add_right 1).dvd_iff dvd_rfl).mp h))
  have h2 := hpr.coprime_iff_not_dvd.mpr hn
  exact ⟨hj.pow_left _,hh.pow_left _,((h2.mul_right hh).mul_right hj).pow_left _⟩

def arcs (C N K P h a b : ℕ) :=
  ((Ioc 0 (K*N)) ×ˢ (Ioc 0 (K*N))).filter (fun q ↦ Arc C N K P h a b q.1 q.2)

lemma arc_count (hs : Setup C N K P h) (ha : a ∈ ground N) (hb : b ∈ ground N)
    (hao : a % 2 = 1) (hbe : b % 2 = 0)
    (ha' : C*a+2*N^2 ≤ C*N^2) (hb' : C*b+2*N^2 ≤ C*N^2) :
    (K:ℝ)^2 / (4000*C) ≤ cnt (arcs C N K P h a b) := by
  obtain ⟨r,s,z,hr,hs',hmax,hmin⟩ := hs.base ha' hb' hao hbe
  let R := fun i ↦ r+(h+1)*i
  let S := fun i ↦ s+h*i
  let Z := fun i ↦ z+stride h*i
  obtain ⟨⟨ha1,haf⟩,ha2⟩ := mem_ground.mp ha
  obtain ⟨⟨hb1,hbf⟩,hb2⟩ := mem_ground.mp hb
  have hmany := smooth_all (r := R) (s := S) (z := Z) haf hbf hs.p hs.len (by
    intro p hp hp3
    obtain ⟨hj,hh,hd⟩ := hs.regular hp hp3
    exact ⟨steady_linear hj _,steady_linear hh _,steady_linear hd _⟩) (by
    intro i j hij h0
    have h1 : R i ≡ R j [MOD 9] := (hij.mul_left _).add_left _
    have h2 : S i ≡ S j [MOD 9] := (hij.mul_left _).add_left _
    have h3 : Z i ≡ Z j [MOD 9] := (hij.mul_left _).add_left _
    exact ⟨fun h ↦ h0.1 ((h1.pow 2).trans h),
      fun h ↦ h0.2.1 ((h2.pow 2).trans h),
      fun h ↦ h0.2.2 ((h3.dvd_iff dvd_rfl).mpr h)⟩)
  have hc := hs.c
  have hh : h%2 = 1 := hs.hres.of_dvd
    (Nat.dvd_factorial (by decide : 0 < 2) (by have := hs.p;omega))
  have hL : (K:ℝ)^2 / (4000*C) ≤ (runs C K:ℝ) / 4 := by
    have hpos : 0 < 500*C := by positivity
    have h : K^2 ≤ 500*C*(runs C K)+500*C := by
      have := Nat.div_add_mod (K^2) (500*C)
      have := Nat.mod_lt (K^2) hpos
      unfold runs
      omega
    have hl : 1 ≤ runs C K := by have := hs.len;omega
    have hp : (K:ℝ)^2 ≤ 1000*C*(runs C K:ℝ) := by
      exact_mod_cast (show K^2 ≤ 1000*C*runs C K by nlinarith)
    field_simp
    linarith
  refine (hL.trans hmany).trans (cnt_inj (fun i ↦ (R i,S i)) ?_ ?_)
  · intro i hi
    obtain ⟨hi,hsm⟩ := mem_filter.mp hi
    have hi' := (mem_Ioc.mp hi).2
    have hlo : C*N^2 ≤ C*(Z i)+N^2 :=
      hmin.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) _)
    have hup : Z i ≤ N^2 := by
      unfold Z
      rw [mul_comm]
      exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi') _).trans hmax
    have hR : Z i = frame a h (R i) := by
      unfold R Z stride
      rw [frame_shift,hr]
    have hS : Z i = frame b (h+1) (S i) := by
      unfold Z S stride
      rw [frame_shift,hs',mul_right_comm 2 h]
    have hleft := hs.leg le_rfl (Nat.le_succ _) ha' ha2 hlo hup hR
    have hright := hs.leg (Nat.le_succ _) le_rfl hb' hb2 hlo hup hS
    have hsame := hR.symm.trans hS
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨mem_Ioc.mpr ⟨hleft.pos,hleft.high⟩,
      mem_Ioc.mpr ⟨hright.pos,hright.high⟩⟩,hleft,hright,hsame,?_,hR ▸ hup,?_⟩
    · unfold frame
      omega
    · intro p hp
      by_cases he : p = 2
      · subst p
        exact smooth_two hh hbf hbe hsame
      have h2 := (Nat.mem_primesLE.mp hp).2.two_le
      exact hR ▸ hsm p hp (by omega)
  · intro i _ j _ he
    have h := (Prod.mk.inj he).1
    unfold R at h
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) (Nat.add_left_cancel h)

end
end A76043

/-! ## Removing the large prime squares in aggregate -/

namespace A76043
open Finset Filter
open scoped Classical
noncomputable section

abbrev Quad := (ℕ × ℕ) × (ℕ × ℕ)

def mid (h : ℕ) (p : Quad) := frame p.1.1 h p.2.1
def highL (p : Quad) := p.2.1^2 - p.1.1
def highR (p : Quad) := p.2.2^2 - p.1.2
def bundle (C N K P h : ℕ) (A B : Finset ℕ) :=
  expand (A ×ˢ B) (fun q ↦ arcs C N K P h q.1 q.2)

def badRoot (P H : ℕ) (A : Finset ℕ) :=
  expand A (fun a ↦ (Ioc 0 H).filter (bigBad a P H))

def badMid (P N : ℕ) :=
  (Ioc 0 (N^2)).filter (fun z ↦ ∃ p ∈ N.primesLE.filter (P < ·), p^2 ∣ z)

def pureQuad (N H h : ℕ) (p : Quad) :=
  highL p ∈ ground H ∧ highR p ∈ ground H ∧ mid h p ∈ ground N

def purified (N H h : ℕ) (s : Finset Quad) := s.filter (pureQuad N H h)

variable {C N K P h H : ℕ} {A B : Finset ℕ} {a : ℕ → ℕ} {p : Quad}

lemma bundle_props (hp : p ∈ bundle C N K P h A B) :
    p.1.1 ∈ A ∧ p.1.2 ∈ B ∧ Arc C N K P h p.1.1 p.1.2 p.2.1 p.2.2 := by
  obtain ⟨hp1,hp2⟩ := mem_expand.mp hp
  exact ⟨(mem_product.mp hp1).1,(mem_product.mp hp1).2,(mem_filter.mp hp2).2⟩

lemma bundle_ge (hs : Setup C N K P h) (hsep : Separated a N C A B) :
    (N:ℝ)^2 * ((K:ℝ)*N)^2 / (4000*(C:ℝ)^3) ≤ cnt (bundle C N K P h A B) := by
  have h : cnt (A ×ˢ B) * ((K:ℝ)^2 / (4000*C)) ≤ cnt (bundle C N K P h A B) := by
    apply cnt_expand_ge
    intro q hq
    obtain ⟨hA,hB⟩ := mem_product.mp hq
    obtain ⟨ha,ho,ha'⟩ := hsep.left _ hA
    obtain ⟨hb,he,hb'⟩ := hsep.right _ hB
    exact arc_count hs ha hb ho he ha' hb'
  rw [cnt_prod] at h
  have hc := hs.c
  have hh := mul_le_mul hsep.cs hsep.ct (by positivity) (cnt_nonneg _)
  apply le_trans _ ((mul_le_mul_of_nonneg_right hh (by positivity)).trans h)
  exact le_of_eq (by field_simp)

lemma badRoot_le (hP : 0 < P) (hA : A ⊆ ground N)
    (hpi : (H.primeCounting : ℝ) ≤ 1 / P * H) :
    cnt (badRoot P H A) ≤ (N:ℝ)^2 * (4 * H / (P:ℝ)) := by
  rw [badRoot,cnt_expand]
  have he : ∀ x ∈ A, cnt ((Ioc 0 H).filter (bigBad x P H)) ≤ 4 * (H:ℝ) / P := by
    intro x hx
    have hh := bigBad_le (mem_ground.mp (hA hx)).1.2 hP H 0 H
    rw [zero_add] at hh
    apply hh.trans
    rw [mul_div_assoc]
    linarith only [hpi, show (H:ℝ) / P = 1/P * H by ring]
  apply (sum_le_sum he).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ((cnt_mono hA).trans (ground_size _)) (by positivity)

lemma badMid_le (hP : 0 < P) (N : ℕ) :
    cnt (badMid P N) ≤ (N:ℝ)^2 * (1/P) := by
  unfold badMid
  apply (square_bad_bound (fun p hp ↦ (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2.pos) _).trans
  rw [Nat.cast_pow]
  exact mul_le_mul_of_nonneg_left (inv_tail hP (fun _ h ↦ (mem_filter.mp h).2)) (by positivity)

lemma pure_of_no_bad {r s u v : ℕ} (arc : Arc C N K P h u v r s)
    (h1 : ¬bigBad u P (K*N) r) (h2 : ¬bigBad v P (K*N) s)
    (h3 : frame u h r ∉ badMid P N) :
    pureQuad N (K*N) h ((u,v),(r,s)) := by
  refine ⟨mem_ground.mpr ⟨⟨arc.left.valid,?_⟩,arc.left.bound⟩,
    mem_ground.mpr ⟨⟨arc.right.valid,?_⟩,arc.right.bound⟩,
    mem_ground.mpr ⟨⟨arc.lb,?_⟩,arc.ub⟩⟩
  · exact sqfree_of_pass (by have := arc.left.valid; omega : u < r^2) arc.left.bound
      (fun p hp ↦ (arc.small p hp).1) h1
  · exact sqfree_of_pass (by have := arc.right.valid; omega : v < s^2) arc.right.bound
      (fun p hp ↦ (arc.small p hp).2.1) h2
  · apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp hd
    change p*p ∣ frame u _ r at hd
    rw [← sq] at hd
    by_cases he : p ≤ P
    · exact (arc.small p (Nat.mem_primesLE.mpr ⟨he,hp⟩)).2.2 hd
    have hz := Nat.zero_lt_one.trans arc.lb
    have hpn := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
      ((Nat.le_of_dvd hz hd).trans arc.ub)
    exact h3 (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hz,arc.ub⟩,p,
      mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpn,hp⟩,by omega⟩,hd⟩)

lemma quad_ext {p q : Quad}
    (hp : p ∈ bundle C N K P h A B) (hq : q ∈ bundle C N K P h A B)
    (hm : mid h p = mid h q) (hr : p.2.1 = q.2.1) (hs : p.2.2 = q.2.2) : p = q := by
  have hh := (bundle_props hp).2.2.same
  have hh' := (bundle_props hq).2.2.same
  unfold mid at hm
  rw [hr] at hm hh
  rw [hs] at hh
  unfold frame at hm hh hh'
  exact Prod.ext (Prod.ext (by omega) (by omega)) (Prod.ext hr hs)

lemma removal_bound (hP : 0 < P) (hsep : Separated a N C A B)
    (hpi : ((K*N).primeCounting : ℝ) ≤ 1 / P * (K*N : ℕ)) :
    cnt (bundle C N K P h A B) ≤
      cnt (purified N (K*N) h (bundle C N K P h A B)) +
        9 * ((N:ℝ)^2 * ((K:ℝ)*N)^2) / P := by
  let T := bundle C N K P h A B
  let L := T.filter (fun p ↦ bigBad p.1.1 P (K*N) p.2.1)
  let R := T.filter (fun p ↦ bigBad p.1.2 P (K*N) p.2.2)
  let M := T.filter (fun p ↦ mid h p ∈ badMid P N)
  let G := purified N (K*N) h T
  let I := Ioc 0 (K*N)
  have hall : T ⊆ G ∪ (L ∪ R ∪ M) := by
    intro p hp
    by_cases h1 : bigBad p.1.1 P (K*N) p.2.1
    · exact mem_union_right _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp,h1⟩)))
    by_cases h2 : bigBad p.1.2 P (K*N) p.2.2
    · exact mem_union_right _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp,h2⟩)))
    by_cases h3 : mid h p ∈ badMid P N
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hp,h3⟩))
    exact mem_union_left _ (mem_filter.mpr
      ⟨hp,pure_of_no_bad (bundle_props hp).2.2 h1 h2 h3⟩)
  have hL : cnt L ≤ cnt (badRoot P (K*N) A ×ˢ I) := by
    apply cnt_inj (fun p ↦ ((p.1.1,p.2.1),p.2.2))
    · intro p hp
      obtain ⟨hp,hb⟩ := mem_filter.mp hp
      obtain ⟨h1,_,ha⟩ := bundle_props hp
      exact mem_product.mpr ⟨mem_expand.mpr ⟨h1,mem_filter.mpr
        ⟨mem_Ioc.mpr ⟨ha.left.pos,ha.left.high⟩,hb⟩⟩,mem_Ioc.mpr ⟨ha.right.pos,ha.right.high⟩⟩
    · intro p hp q hq he
      simp only [Prod.mk.injEq] at he
      exact quad_ext (mem_filter.mp hp).1 (mem_filter.mp hq).1
        (by unfold mid; rw [he.1.1,he.1.2]) he.1.2 he.2
  have hR : cnt R ≤ cnt (badRoot P (K*N) B ×ˢ I) := by
    apply cnt_inj (fun p ↦ ((p.1.2,p.2.2),p.2.1))
    · intro p hp
      obtain ⟨hp,hb⟩ := mem_filter.mp hp
      obtain ⟨_,h2,ha⟩ := bundle_props hp
      exact mem_product.mpr ⟨mem_expand.mpr ⟨h2,mem_filter.mpr
        ⟨mem_Ioc.mpr ⟨ha.right.pos,ha.right.high⟩,hb⟩⟩,mem_Ioc.mpr ⟨ha.left.pos,ha.left.high⟩⟩
    · intro p hp q hq he
      simp only [Prod.mk.injEq] at he
      have hp' := (mem_filter.mp hp).1
      have hq' := (mem_filter.mp hq).1
      exact quad_ext hp' hq' (by unfold mid; rw [(bundle_props hp').2.2.same,
        (bundle_props hq').2.2.same,he.1.1,he.1.2]) he.2 he.1.2
  have hM : cnt M ≤ cnt (badMid P N ×ˢ I ×ˢ I) := by
    apply cnt_inj (fun p ↦ (mid h p,p.2.1,p.2.2))
    · intro p hp
      obtain ⟨hp,hb⟩ := mem_filter.mp hp
      have ha := (bundle_props hp).2.2
      exact mem_product.mpr ⟨hb,mem_product.mpr ⟨mem_Ioc.mpr ⟨ha.left.pos,ha.left.high⟩,
        mem_Ioc.mpr ⟨ha.right.pos,ha.right.high⟩⟩⟩
    · intro p hp q hq he
      simp only [Prod.mk.injEq] at he
      exact quad_ext (mem_filter.mp hp).1 (mem_filter.mp hq).1 he.1 he.2.1 he.2.2
  simp only [cnt_prod,I,cnt_Ioc] at hL hR hM
  have hA := badRoot_le (A := A) (N := N) hP (fun _ hx ↦ (hsep.left _ hx).1) hpi
  have hB := badRoot_le (A := B) (N := N) hP (fun _ hx ↦ (hsep.right _ hx).1) hpi
  have hL' := hL.trans (mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _))
  have hR' := hR.trans (mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg _))
  have hM' := hM.trans (mul_le_mul_of_nonneg_right (badMid_le hP N) (by positivity))
  apply ((cnt_mono hall).trans (cnt_union _ _)).trans
  apply add_le_add (le_refl _)
  refine ((cnt_union _ _).trans
    (add_le_add ((cnt_union _ _).trans (add_le_add hL' hR')) hM')).trans ?_
  push_cast
  exact le_of_eq (by ring)

def cut (C : ℕ) := 80000*C^3

lemma purified_ge (hs : Setup C N K (cut C) h) (hsep : Separated a N C A B)
    (hpi : ((K*N).primeCounting : ℝ) ≤ 1 / (cut C:ℝ) * (K*N : ℕ)) :
    (N:ℝ)^2 * ((K:ℝ)*N)^2 / (8000*(C:ℝ)^3) ≤
      cnt (purified N (K*N) h (bundle C N K (cut C) h A B)) := by
  have hc := hs.c
  have h := (bundle_ge hs hsep).trans (removal_bound (by have := hs.p;omega) hsep hpi)
  let V := (N:ℝ)^2 * ((K:ℝ)*N)^2
  have hv : V / (8000*(C:ℝ)^3) + 9 * V / (cut C : ℝ) ≤ V / (4000*(C:ℝ)^3) := by
    unfold cut
    push_cast
    field_simp
    unfold V
    nlinarith [show 0 ≤ (N:ℝ)^2 * ((K:ℝ)*N)^2 by positivity]
  exact le_of_add_le_add_right (hv.trans h)

end
end A76043

/-! ## Counting the multiplicity of a crossing edge -/

namespace A76043
open Finset Filter
open scoped Classical
noncomputable section

def branch (h : ℕ) (k : Fin 4) (p : Quad) : Duo :=
  match k.val with
  | 0 => (p.1.1, highL p)
  | 1 => (mid h p, highL p)
  | 2 => (mid h p, highR p)
  | _ => (p.1.2, highR p)

def spare (k : Fin 4) (p : Quad) := if k.val < 2 then p.2.2 else p.2.1

def cross (a : ℕ → ℕ) (N H : ℕ) :=
  (seen a N ×ˢ lost a H) ∪ (lost a N ×ˢ seen a H)

def bridge (a : ℕ → ℕ) (N H C : ℕ) :=
  (cross a N H).filter (fun p ↦ (H:ℝ) ≤ 6 * (C:ℝ) * edge p.1 p.2)

variable {a : ℕ → ℕ} {C N K P H h : ℕ} {A B : Finset ℕ} {p q : Quad}

lemma branch_inj (hp : p ∈ bundle C N K P h A B) (hq : q ∈ bundle C N K P h A B)
    (k : Fin 4) (he : branch h k p = branch h k q) (hf : spare k p = spare k q) : p = q := by
  have hp' := (bundle_props hp).2.2
  have hq' := (bundle_props hq).2.2
  have resolve {x y z w r s : ℕ} (hx : x+y = r^2) (hy : z+w = s^2)
      (h1 : x = z) (h2 : y = w) : r = s := by
    apply Nat.pow_left_injective (by decide : 2 ≠ 0)
    change r^2 = s^2
    rw [← hx,← hy,h1,h2]
  fin_cases k <;> simp [branch,spare] at he hf
  · have hr := resolve hp'.left.outer hq'.left.outer he.1 he.2
    exact quad_ext hp hq (by unfold mid;rw [he.1,hr]) hr hf
  · have hr := resolve (hp'.left.inner h) (hq'.left.inner h) he.1 he.2
    exact quad_ext hp hq he.1 (Nat.add_right_cancel hr) hf
  · have hm : frame p.1.2 (h+1) p.2.2 = frame q.1.2 (h+1) q.2.2 :=
      hp'.same.symm.trans (he.1.trans hq'.same)
    have hs := resolve (hp'.right.inner (h+1)) (hq'.right.inner (h+1)) hm he.2
    exact quad_ext hp hq he.1 hf (Nat.add_right_cancel hs)
  · have hs := resolve hp'.right.outer hq'.right.outer he.1 he.2
    exact quad_ext hp hq (by unfold mid;rw [hp'.same,hq'.same,he.1,hs]) hf hs

lemma branch_count (k : Fin 4) {s : Finset Quad} (hs : s ⊆ bundle C N K P h A B)
    (t : Finset Duo) :
    cnt (s.filter (fun p ↦ branch h k p ∈ t)) ≤ cnt t * ((K*N:ℕ):ℝ) := by
  rw [← cnt_Ioc (K*N), ← cnt_prod]
  apply cnt_inj (fun p ↦ (branch h k p,spare k p))
  · intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    have hh := (bundle_props (hs hp)).2.2
    refine mem_product.mpr ⟨he,mem_Ioc.mpr ?_⟩
    unfold spare
    split
    · exact ⟨hh.right.pos,hh.right.high⟩
    · exact ⟨hh.left.pos,hh.left.high⟩
  · intro p hp q hq he
    exact branch_inj (hs (mem_filter.mp hp).1) (hs (mem_filter.mp hq).1) k
      (Prod.mk.inj he).1 (Prod.mk.inj he).2

lemma bridge_of {x y r : ℕ} (gx : x ∈ ground N) (gy : y ∈ ground H)
    (he : x+y = r^2) (hl : H ≤ 12*C*r) (hd : ¬ (Hit a x ↔ Hit a y)) :
    (x,y) ∈ bridge a N H C := by
  apply mem_filter.mpr
  constructor
  · simp only [cross,mem_union,mem_product,mem_seen,mem_lost]
    tauto
  · change (H:ℝ) ≤ 6 * (C:ℝ) * edge x y
    rw [edge_of he]
    have h' : (H:ℝ) ≤ 12 * (C:ℝ) * r := by exact_mod_cast hl
    linarith

lemma path_cross (hsep : Separated a N C A B)
    (hp : p ∈ purified N (K*N) h (bundle C N K P h A B)) :
    ∃ k : Fin 4, branch h k p ∈ bridge a N (K*N) C := by
  obtain ⟨hp,hL,hR,hM⟩ := mem_filter.mp hp
  obtain ⟨hA,hB,ha⟩ := bundle_props hp
  have h1 := (hsep.left _ hA).1
  have h2 := (hsep.right _ hB).1
  have h3 := hsep.opp _ hA _ hB
  by_cases e1 : Hit a p.1.1 ↔ Hit a (highL p)
  · by_cases e2 : Hit a (mid h p) ↔ Hit a (highL p)
    · by_cases e3 : Hit a (mid h p) ↔ Hit a (highR p)
      · have e4 : ¬ (Hit a p.1.2 ↔ Hit a (highR p)) := by tauto
        exact ⟨3,bridge_of h2 hR ha.right.outer ha.right.low e4⟩
      · have he : mid h p + highR p = (p.2.2 + (h+1))^2 := by
          unfold mid
          rw [ha.same]
          exact ha.right.inner _
        have hl := ha.right.low.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ (h+1)))
        exact ⟨2,bridge_of hM hR he hl e3⟩
    · have hl := ha.left.low.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ h))
      exact ⟨1,bridge_of hM hL (ha.left.inner h) hl e2⟩
  · exact ⟨0,bridge_of h1 hL ha.left.outer ha.left.low e1⟩

lemma pure_to_bridge (hsep : Separated a N C A B) :
    cnt (purified N (K*N) h (bundle C N K P h A B)) ≤
      4 * (cnt (bridge a N (K*N) C) * ((K*N:ℕ):ℝ)) := by
  let s := purified N (K*N) h (bundle C N K P h A B)
  let t := bridge a N (K*N) C
  have hs : s ⊆ bundle C N K P h A B := filter_subset _ _
  have hcov := cnt_cover (s := s) (univ : Finset (Fin 4))
    (fun k ↦ s.filter (fun p ↦ branch h k p ∈ t)) (by
      intro p hp
      obtain ⟨k,hk⟩ := path_cross hsep hp
      exact ⟨k,mem_univ _,mem_filter.mpr ⟨hp,hk⟩⟩)
  have hh := hcov.trans (sum_le_sum (fun k _ ↦ branch_count k hs t))
  rw [sum_const, card_univ, Fintype.card_fin,nsmul_eq_mul] at hh
  push_cast at hh ⊢
  exact hh

end
end A76043

/-! ## A uniform lower bound for the weight of crossing edges -/

namespace A76043
open Finset Filter
open scoped Classical
noncomputable section

def weight (X Y : Finset ℕ) := ∑ x ∈ X, ∑ y ∈ Y, edge x y

lemma weight_symm (X Y : Finset ℕ) : weight X Y = weight Y X := by
  unfold weight
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ ↦ sum_congr rfl (fun _ _ ↦ edge_symm _ _))

lemma weight_nn (X Y : Finset ℕ) : 0 ≤ weight X Y :=
  sum_nonneg (fun _ _ ↦ sum_nonneg (fun _ _ ↦ edge_nn _ _))

lemma weight_box (X Y : Finset ℕ) :
    weight X Y = ∑ p ∈ X ×ˢ Y, edge p.1 p.2 := (sum_product' X Y edge).symm

lemma weight_split (X : Finset ℕ) (a : ℕ → ℕ) (H : ℕ) :
    weight X (ground H) = weight X (seen a H) + weight X (lost a H) := by
  unfold weight
  rw [← sum_add_distrib]
  exact sum_congr rfl (fun x _ ↦ (sum_filter_add_sum_filter_not _ (Hit a) (edge x)).symm)

lemma weight_cross (a : ℕ → ℕ) (N H : ℕ) :
    ∑ p ∈ cross a N H, edge p.1 p.2 =
      weight (seen a N) (lost a H) + weight (lost a N) (seen a H) := by
  rw [weight_box,weight_box,cross,sum_union]
  apply disjoint_left.mpr
  intro p hp hq
  exact (mem_lost.mp (mem_product.mp hq).1).2 (mem_seen.mp (mem_product.mp hp).1).2

lemma bridge_weight (a : ℕ → ℕ) (N H C : ℕ) :
    cnt (bridge a N H C) * (H:ℝ) ≤ 6 * C *
      (weight (seen a N) (lost a H) + weight (lost a N) (seen a H)) := by
  rw [← weight_cross]
  have h : (∑ _ ∈ bridge a N H C, (H:ℝ)) ≤
      ∑ p ∈ bridge a N H C, 6 * (C:ℝ) * edge p.1 p.2 :=
    sum_le_sum (fun _ hp ↦ (mem_filter.mp hp).2)
  rw [sum_const,nsmul_eq_mul,← mul_sum] at h
  exact h.trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (filter_subset _ _) (fun _ _ _ ↦ edge_nn _ _)) (by positivity))

def gain (C : ℕ) : ℝ := 1 / (192000 * (C:ℝ)^4)

lemma gain_pos {C : ℕ} (hc : 0 < C) : 0 < gain C := by unfold gain; positivity

lemma crossing {a : ℕ → ℕ} {N K C h : ℕ} {A B : Finset ℕ}
    (hs : Setup C N K (cut C) h) (hsep : Separated a N C A B)
    (hpi : ((K*N).primeCounting : ℝ) ≤ 1 / (cut C:ℝ) * (K*N : ℕ)) :
    gain C * ((N:ℝ)^2 * ((K*N:ℕ):ℝ)^2) ≤
      weight (seen a N) (lost a (K*N)) + weight (lost a N) (seen a (K*N)) := by
  have h1 := (purified_ge hs hsep hpi).trans (pure_to_bridge hsep)
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (bridge_weight a N (K*N) C)
    (by norm_num : (0:ℝ) ≤ 4))
  have hc := hs.c
  apply le_of_mul_le_mul_left _ (show 0 < 24 * (C:ℝ) by positivity)
  rw [gain]
  push_cast
  convert h2 using 1
  · field_simp
    ring
  · ring

lemma mixing (a : ℕ → ℕ) {C K : ℕ} (hc : 1000 ≤ C)
    (hk : 20000*C*(cut C+1) ≤ K) :
    ∀ᶠ N : ℕ in atTop, 8 * (N:ℝ)^2 / C ≤ cnt (seen a N) →
      8 * (N:ℝ)^2 / C ≤ cnt (lost a N) →
      gain C * ((N:ℝ)^2 * ((K*N:ℕ):ℝ)^2) ≤
        weight (seen a N) (lost a (K*N)) + weight (lost a N) (seen a (K*N)) := by
  have hc' : 0 < C := by omega
  have hp : 3 ≤ cut C := by
    unfold cut
    have := Nat.one_le_pow 3 C hc'
    omega
  have hk' : 0 < K := lt_of_lt_of_le (by positivity) hk
  have hp' : 0 < cut C := by omega
  have ht : Tendsto (fun N : ℕ ↦ K*N) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ ↦ n)
      (fun N ↦ Nat.le_mul_of_pos_left N hk') tendsto_id
  filter_upwards [ht.eventually (prime_few (show 0 < 1 / (cut C : ℝ) by positivity)),
    eventually_ge_atTop (K*(cut C).factorial),eventually_ge_atTop C] with N hpi hn hn'
  intro hs hl
  obtain ⟨h, hh⟩ := setup_exists hc' hp hk hn
  obtain ⟨s,t,hsep⟩ := separate hc hn' hs hl
  exact crossing hh hsep hpi

end
end A76043

/-! ## Comparison of the weighted degrees at two scales -/

namespace A76043
open Finset Filter
open OMA.S_oeis_a076043
open scoped Classical
noncomputable section

def ratio (a : ℕ → ℕ) (P N : ℕ) : ℝ :=
  (∑ x ∈ seen a N, dens P x) / (N : ℝ)^2

lemma ratio_mass (a : ℕ → ℕ) (P : ℕ) {N : ℕ} (hn : 0 < N) :
    ratio a P N * (N:ℝ)^2 = ∑ x ∈ seen a N, dens P x :=
  div_mul_cancel₀ _ (by positivity)

lemma ratio_top (a : ℕ → ℕ) (P : ℕ) {N : ℕ} (hn : 0 < N) :
    ratio a P N * (N:ℝ)^2 ≤ cnt (seen a N) := by
  rw [ratio_mass a P hn]
  simpa [cnt] using sum_le_sum (s := seen a N) (fun x _ ↦ dens_le P x)

lemma ratio_bound (a : ℕ → ℕ) (P : ℕ) {N : ℕ} (hn : 0 < N) : ratio a P N ≤ 1 := by
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (N:ℝ)^2 by positivity)
  rw [one_mul]
  exact (ratio_top a P hn).trans (seen_le a N)

lemma ratio_bottom (a : ℕ → ℕ) (P : ℕ) {N : ℕ} (hn : 0 < N) :
    cnt (seen a N) * (1/40) ≤ ratio a P N * (N:ℝ)^2 := by
  rw [ratio_mass a P hn]
  have hh := sum_le_sum (s := seen a N)
    (fun _ hx ↦ dens_ge (mem_ground.mp (mem_seen.mp hx).1).1.2 P)
  rw [sum_const,nsmul_eq_mul] at hh
  exact hh

def Accurate (e : ℝ) (N H P : ℕ) : Prop :=
  ∀ x ∈ ground H, ∀ r : ℕ, 0 < r → r ≤ H →
    |degree x r - dens P x * (r:ℝ)^2| ≤ e * (N:ℝ)^2

lemma accurate_at {e : ℝ} (he : 0 < e) {K : ℕ} (hk : 0 < K) :
    ∃ P : ℕ, ∀ᶠ N : ℕ in atTop, Accurate e N (K*N) P := by
  obtain ⟨P,hP⟩ := degree_est (show 0 < e / (K:ℝ)^2 by positivity)
  have ht : Tendsto (fun N : ℕ ↦ K*N) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ ↦ n)
      (fun N ↦ Nat.le_mul_of_pos_left N hk) tendsto_id
  refine ⟨P,?_⟩
  filter_upwards [ht.eventually hP] with N h
  intro x hx r hr hR
  apply (h x hx r hr hR).trans
  push_cast
  exact le_of_eq (by field_simp)

variable {a : ℕ → ℕ} {e : ℝ} {N H P : ℕ}

lemma Accurate.sum_est (hh : Accurate e N H P) (he : 0 < e)
    {s : Finset ℕ} (hs : s ⊆ ground H) {r : ℕ} (hr : 0 < r) (hh' : r ≤ H) :
    |weight s (ground r) - (∑ x ∈ s, dens P x) * (r:ℝ)^2| ≤ e * ((N:ℝ)^2 * H^2) := by
  have h := (abs_sum_le_sum_abs (fun x ↦ degree x r - dens P x * (r:ℝ)^2) s).trans
    (sum_le_sum (fun x hx ↦ hh x (hs hx) r hr hh'))
  rw [sum_sub_distrib,← sum_mul,sum_const,nsmul_eq_mul] at h
  refine h.trans ?_
  have hc := (cnt_mono hs).trans (ground_size _)
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans (le_of_eq (by ring))

lemma Accurate.compare (hh : Accurate e N H P) (he : 0 < e) (hn : 0 < N)
    (hNH : N ≤ H) (a : ℕ → ℕ) :
    weight (seen a N) (lost a H) - weight (lost a N) (seen a H) ≤
      (ratio a P N - ratio a P H + 2*e) * ((N:ℝ)^2 * H^2) := by
  have hH := hn.trans_le hNH
  have hs : seen a N ⊆ ground H :=
    (filter_subset _ (ground N)).trans (ground_mono hNH)
  have ht : seen a H ⊆ ground H := filter_subset _ _
  have h1 := (abs_le.mp (hh.sum_est he hs hH le_rfl)).2
  have h2 := (abs_le.mp (hh.sum_est he ht hn hNH)).1
  rw [← ratio_mass a P hn,weight_split _ a] at h1
  rw [← ratio_mass a P hH,weight_split _ a,weight_symm (seen a H) (seen a N),
    weight_symm (seen a H) (lost a N)] at h2
  linarith only [h1,h2]

lemma greedy_cut (ha : IsGreedy a) (H N : ℕ) :
    weight (lost a N) (seen a H) = weight (blocked a H N) (lost a N) := by
  rw [weight_symm]
  unfold weight blocked
  rw [sum_filter]
  refine sum_congr rfl ?_
  intro x hx
  split
  · rfl
  · rename_i hn
    refine sum_eq_zero ?_
    intro y hy
    obtain ⟨hy,hy'⟩ := mem_lost.mp hy
    have he : ¬ IsSquare (x+y) := by
      intro hh
      exact hn ((follow_lt ha (mem_seen.mp hx).2 (mem_ground.mp hy).1 hy' hh).le.trans
        (mem_ground.mp hy).2)
    exact if_neg he

lemma Accurate.greedy_upper (hh : Accurate e N H P) (ha : IsGreedy a)
    (he : e ≤ 1) (hn : 0 < N) (hNH : N ≤ H) :
    weight (lost a N) (seen a H) ≤ 2 * (N:ℝ)^4 := by
  rw [greedy_cut ha]
  have hc := (blocked_le ha H N).trans (seen_le a N)
  have hub : ∀ x ∈ blocked a H N, ∑ y ∈ lost a N, edge x y ≤ 2 * (N:ℝ)^2 := by
    intro x hx
    have hh' := (abs_le.mp (hh x (mem_seen.mp (mem_filter.mp hx).1).1 N hn hNH)).2
    have hlo : (∑ y ∈ lost a N, edge x y) ≤ degree x N :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ edge_nn _ _)
    refine hlo.trans ?_
    linarith only [hh', mul_le_mul_of_nonneg_right (dens_le P x) (sq_nonneg (N:ℝ)),
      mul_le_mul_of_nonneg_right he (sq_nonneg (N:ℝ))]
  apply (sum_le_sum hub).trans
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans (le_of_eq (by ring))

end
end A76043

/-! ## Descent in scale and surjectivity -/

namespace A76043
open Finset Filter
open OMA.S_oeis_a076043
open scoped Classical
noncomputable section

variable {a : ℕ → ℕ} {e δ d : ℝ} {C N K P : ℕ}

lemma increase (ha : IsGreedy a) (hn : 0 < N) (hk : 0 < K)
    (he : 0 < e) (he1 : e ≤ 1) (he2 : 8*e ≤ δ) (he3 : 8*e ≤ gain C)
    (hc1 : 8/(C:ℝ) ≤ δ/2) (hc2 : 8/(C:ℝ) ≤ 1/10^21)
    (hk' : 2 ≤ e * (K:ℝ)^2) (hacc : Accurate e N (K*N) P)
    (hlost : (N:ℝ)^2 / 10^21 ≤ cnt (lost a N))
    (hmix : 8 * (N:ℝ)^2 / C ≤ cnt (seen a N) → 8 * (N:ℝ)^2 / C ≤ cnt (lost a N) →
      gain C * ((N:ℝ)^2 * ((K*N:ℕ):ℝ)^2) ≤
        weight (seen a N) (lost a (K*N)) + weight (lost a N) (seen a (K*N)))
    (hhigh : δ ≤ ratio a P (K*N)) :
    ratio a P (K*N) + e ≤ ratio a P N := by
  let W := (N:ℝ)^2 * ((K*N:ℕ):ℝ)^2
  let E := weight (lost a N) (seen a (K*N))
  let F := weight (seen a N) (lost a (K*N))
  have hW : 0 < W := by unfold W; positivity
  have hNK := Nat.le_mul_of_pos_left N hk
  have hE : E ≤ e*W := by
    refine (hacc.greedy_upper ha he1 hn hNK).trans ?_
    unfold W
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hk' (show 0 ≤ (N:ℝ)^4 by positivity)]
  have hF : 0 ≤ F := weight_nn _ _
  have hcomp : F-E ≤ (ratio a P N - ratio a P (K*N) + 2*e)*W := hacc.compare he hn hNK a
  have hlow : δ/2 ≤ ratio a P N := by
    have h : ratio a P (K*N) ≤ ratio a P N + 3*e := by
      apply le_of_mul_le_mul_right _ hW
      linarith only [hcomp,hE,hF]
    linarith only [h,hhigh,he2,he]
  have hs : 8 * (N:ℝ)^2 / C ≤ cnt (seen a N) := by
    apply le_trans _ (ratio_top a P hn)
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (hc1.trans hlow) (sq_nonneg _)
  have hl : 8 * (N:ℝ)^2 / C ≤ cnt (lost a N) := by
    refine le_trans ?_ hlost
    rw [mul_div_right_comm]
    exact (mul_le_mul_of_nonneg_right hc2 (sq_nonneg _)).trans (le_of_eq (by ring))
  have hm : gain C * W ≤ F+E := hmix hs hl
  apply le_of_mul_le_mul_right _ hW
  linarith only [hm,hcomp,hE,mul_le_mul_of_nonneg_right he3 hW.le,mul_pos he hW]

lemma growth (ha : IsGreedy a) {w : ℕ} (hw : Valid w) (hm : ¬Hit a w) (hd : 0 < δ) :
    ∃ K P : ℕ, 0 < K ∧ ∃ e : ℝ, 0 < e ∧ ∀ᶠ N : ℕ in atTop,
      δ ≤ ratio a P (K*N) → ratio a P (K*N) + e ≤ ratio a P N := by
  obtain ⟨C,hC⟩ := exists_nat_gt (max (1000:ℝ) (max (8*10^21) (16/δ)))
  obtain ⟨hc,hb,ht⟩ := (show (1000:ℝ)<C ∧ 8*10^21 < (C:ℝ) ∧ 16/δ < (C:ℝ) by
    simpa only [max_lt_iff] using hC)
  have hc' : 1000 ≤ C := by exact_mod_cast hc.le
  have hc0 : 0 < C := by omega
  have hc1 : 8 / (C : ℝ) ≤ δ/2 := by
    field_simp
    linarith [(div_lt_iff₀ hd).mp ht]
  have hc2 : 8 / (C : ℝ) ≤ 1/10^21 := by
    field_simp
    linarith
  let e := min 1 (min (δ/8) (gain C/8))
  have he : 0 < e := by have := gain_pos hc0; unfold e; positivity
  have he1 : e ≤ 1 := min_le_left _ _
  have he2 : 8*e ≤ δ := by
    have hh : e ≤ δ/8 := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith
  have he3 : 8*e ≤ gain C := by
    have hh : e ≤ gain C/8 := le_trans (min_le_right _ _) (min_le_right _ _)
    linarith
  obtain ⟨K,hk,hk'⟩ := ((eventually_ge_atTop (20000*C*(cut C+1))).and
    (eventual_scale he 2)).exists
  have hk0 : 0 < K := lt_of_lt_of_le (by positivity) hk
  have hk2 : 2 ≤ e * (K:ℝ)^2 := hk'.trans (mul_le_mul_of_nonneg_left
    (by exact_mod_cast (Nat.le_self_pow (by decide : 2 ≠ 0) K)) he.le)
  obtain ⟨P,hP⟩ := accurate_at he hk0
  refine ⟨K,P,hk0,e,he,?_⟩
  filter_upwards [hP, mixing a hc' hk, lost_dense ha hw hm, eventually_gt_atTop 0]
    with N hacc hmix hl hn
  exact increase ha hn hk0 he he1 he2 he3 hc1 hc2 hk2 hacc hl hmix

lemma ratio_large_multiple (hd : 0 < d) (h : ∀ L : ℕ, ∃ M : ℕ, L ≤ M ∧
    d * (M:ℝ)^2 ≤ cnt (seen a M)) {B : ℕ} (hb : 0 < B) (P L : ℕ) :
    ∃ N : ℕ, L ≤ N ∧ 0 < N ∧ d/160 ≤ ratio a P (B*N) := by
  obtain ⟨R,hR,hr⟩ := h (B*(L+1))
  have hB : B ≤ R := (Nat.le_mul_of_pos_right _ (Nat.succ_pos L)).trans hR
  let N := R / B + 1
  have hn : L ≤ N := by
    have hh := (Nat.le_div_iff_mul_le hb).mpr
      (show (L+1)*B ≤ R by rw [mul_comm]; exact hR)
    unfold N
    omega
  have hN : 0 < N := Nat.succ_pos _
  have h1 : R ≤ B*N := by
    unfold N
    rw [mul_add,mul_one]
    have := Nat.div_add_mod R B
    have := Nat.mod_lt R hb
    omega
  have h2 : B*N ≤ 2*R := by
    unfold N
    rw [mul_add,mul_one]
    have := Nat.mul_div_le R B
    omega
  have hsub : seen a R ⊆ seen a (B*N) := by
    intro x hx
    obtain ⟨hg,hh⟩ := mem_seen.mp hx
    exact mem_seen.mpr ⟨ground_mono h1 hg,hh⟩
  have h3 := (mul_le_mul_of_nonneg_right (hr.trans (cnt_mono hsub))
    (show (0:ℝ) ≤ 1/40 by norm_num)).trans (ratio_bottom a P (Nat.mul_pos hb hN))
  have h2' : ((B*N : ℕ) : ℝ) ≤ 2*R := by exact_mod_cast h2
  refine ⟨N,hn,hN,?_⟩
  apply le_of_mul_le_mul_right _ (show 0 < ((B*N:ℕ):ℝ)^2 by positivity)
  linarith only [h3,mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) h2' 2) hd.le]

lemma no_growth (hd : 0 < d) (h : ∀ L : ℕ, ∃ M : ℕ, L ≤ M ∧
    d * (M:ℝ)^2 ≤ cnt (seen a M)) (hk : 0 < K) (he : 0 < e)
    (hg : ∀ᶠ N : ℕ in atTop, d/160 ≤ ratio a P (K*N) →
      ratio a P (K*N) + e ≤ ratio a P N) : False := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp hg
  have step (j : ℕ) (N : ℕ) (hn : L ≤ N) (h0 : d/160 ≤ ratio a P (K^j*N)) :
      d/160 + j*e ≤ ratio a P N := by
    induction j generalizing N with
    | zero => simpa using h0
    | succ j ih =>
      rw [pow_succ, mul_assoc] at h0
      have hh := ih (K*N) (hn.trans (Nat.le_mul_of_pos_left N hk)) h0
      have h1 := hL N hn (by linarith [show 0 ≤ (j:ℝ)*e by positivity])
      push_cast
      linarith
  obtain ⟨j,hj⟩ := exists_nat_gt (1/e)
  obtain ⟨N,hn,hN,h0⟩ := ratio_large_multiple hd h (pow_pos hk j) P L
  have hh := (step j N hn h0).trans (ratio_bound a P hN)
  linarith [(div_lt_iff₀ he).mp hj]

lemma greedy_surjective {a : ℕ → ℕ} (ha : IsGreedy a) (w : ℕ) (hw : Valid w) :
    Hit a w := by
  by_contra hm
  obtain ⟨d,hd,h⟩ := seen_dense ha
  obtain ⟨K,P,hk,e,he,hg⟩ := growth ha hw hm (show 0 < d/160 by positivity)
  exact no_growth hd h hk he hg

end
end A76043

theorem OMA.solution : type_of% @OMA.S_oeis_a076043.main := by
  obtain ⟨a,ha⟩ := A76043.greedy_exists
  exact ⟨a,ha,fun w hw hs ↦ A76043.greedy_surjective ha w ⟨hw,hs⟩⟩
