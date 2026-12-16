import OMAStatements.S_oeis_a230497

/-!
# Prescribing the binary digit parities of consecutive powers

For any finite pattern there is an odd integer whose first powers have exactly
those digit-sum parities. At degree `r`, add two bits spaced far apart from a
previous integer. We can place the second bit in either of two slots. Both
placements give the same lower-degree profiles. At degree `r` the closer
placement makes precisely two terms overlap, and the overlap changes parity.
The induction permits lower-degree corrections to account for both new bits.
-/

namespace PowerPatterns

abbrev Profile := ℕ → ℕ → ZMod 2

def weight (x : ℕ) : ZMod 2 := ((Nat.digits 2 x).count 1 : ℕ)

def profile (x : ℕ) : Profile := fun i c => weight (c * x ^ i)

def transform (s : Profile) : Profile := fun i c =>
  ∑ j ∈ Finset.range (i + 1), ∑ l ∈ Finset.range (j + 1),
    s (i-j) (c * i.choose j * j.choose l)

def Agrees (i d : ℕ) (s t : Profile) : Prop := ∀ j < i, ∀ c ≤ d, s j c = t j c

def PairStep : Prop :=
  ∀ (r x d : ℕ), 2 ≤ r → Odd x →
    ∃ y z : ℕ, Odd y ∧ Odd z ∧
      Agrees r d (profile y) (transform (profile x)) ∧
      Agrees r d (profile z) (transform (profile x)) ∧
      profile y r 1 ≠ profile z r 1

end PowerPatterns

namespace PowerPatterns

abbrev Idx := ℕ × ℕ

def triangle (i : ℕ) : Finset Idx :=
  (Finset.range (i+1) ×ˢ Finset.range (i+1)).filter (fun p => p.2 ≤ p.1)

def slot (m : ℕ) (p : Idx) : ℕ := p.1 - p.2 + m*p.2

def coeff (i c x u v : ℕ) (p : Idx) : ℕ :=
  c * i.choose p.1 * p.1.choose p.2 * x^(i-p.1) * 2^(u*(p.1-p.2)+v*p.2)

def binval (a m u v x : ℕ) := x + 2^(u+a) + 2^(v+m*a)

def TermsExpand : Prop := ∀ i c x a m u v : ℕ,
  c * (binval a m u v x)^i =
    ∑ p ∈ triangle i, coeff i c x u v p * 2^(a * slot m p)

def TermsWeight : Prop := ∀ i c x u v : ℕ,
  (∑ p ∈ triangle i, weight (coeff i c x u v p)) = transform (profile x) i c

def Pack : Prop := ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (f e : ι → ℕ) (a : ℕ),
  Set.InjOn e s → (∀ p ∈ s, f p < 2^a) →
  weight (∑ p ∈ s, f p * 2^(a*e p)) = ∑ p ∈ s, weight (f p)

end PowerPatterns

namespace PowerPatterns

theorem weight_zero : weight 0 = 0 := by simp [weight]

theorem weight_one : weight 1 = 1 := by simp [weight]

theorem weight_bit (b n : ℕ) (hb : b < 2) : weight (b + 2 * n) = weight n + (b : ZMod 2) := by
  by_cases h : b = 0 ∧ n = 0
  · obtain ⟨rfl, rfl⟩ := h
    simp [weight_zero]
  · have hd : Nat.digits 2 (b + 2 * n) = b :: Nat.digits 2 n :=
      Nat.digits_add 2 (by norm_num) b n hb (by omega)
    unfold weight
    rw [hd, List.count_cons]
    obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
    all_goals simp

/-- Concatenation of binary blocks adds the weights. -/
theorem weight_concat (a x y : ℕ) (hx : x < 2 ^ a) :
    weight (x + 2 ^ a * y) = weight x + weight y := by
  induction a generalizing x with
  | zero =>
    have : x = 0 := by simpa using hx
    subst this
    simp [weight_zero]
  | succ a ih =>
    have hb : x % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have hq : x / 2 < 2 ^ a := by
      rw [pow_succ] at hx
      omega
    have e1 : x + 2 ^ (a + 1) * y = x % 2 + 2 * (x / 2 + 2 ^ a * y) := by
      have : 2 ^ (a + 1) * y = 2 * (2 ^ a * y) := by ring
      omega
    have e2 : x % 2 + 2 * (x / 2) = x := Nat.mod_add_div x 2
    have h2 := weight_bit (x % 2) (x / 2) hb
    rw [e2] at h2
    rw [e1, weight_bit _ _ hb, ih _ hq, h2]
    ring

theorem weightShift (w t : ℕ) : weight (w * 2 ^ t) = weight w := by
  have h := weight_concat t 0 w (by positivity)
  rw [Nat.zero_add, weight_zero, zero_add] at h
  rw [Nat.mul_comm]
  exact h

theorem pack : Pack := by
  intro ι _ s f e a hinj hf
  induction s using Finset.strongInductionOn generalizing e with
  | _ t ih =>
    rcases t.eq_empty_or_nonempty with rfl | hne
    · simp [weight_zero]
    obtain ⟨p, hpt, hmin'⟩ := t.exists_min_image e hne
    obtain ⟨s, hp, rfl⟩ : ∃ s, p ∉ s ∧ t = insert p s :=
      ⟨t.erase p, Finset.notMem_erase _ _, (Finset.insert_erase hpt).symm⟩
    have hmin : ∀ q ∈ s, e p ≤ e q := fun q hq => hmin' q (Finset.mem_insert_of_mem hq)
    have hlt : ∀ q ∈ s, e p < e q := by
      intro q hq
      refine lt_of_le_of_ne (hmin q hq) (fun h => ?_)
      have : p = q := hinj (by simp) (by simp [hq]) h
      exact hp (this ▸ hq)
    obtain ⟨e', he'⟩ : ∃ e' : ι → ℕ, ∀ q, e' q = e q - (e p + 1) := ⟨_, fun _ => rfl⟩
    have hinj' : Set.InjOn e' (s : Set ι) := by
      intro q hq r hr h
      have h1 := hlt q hq
      have h2 := hlt r hr
      rw [he', he'] at h
      exact hinj (by simp [Finset.mem_coe.1 hq]) (by simp [Finset.mem_coe.1 hr]) (by omega)
    have hf' : ∀ q ∈ s, f q < 2 ^ a := fun q hq => hf q (Finset.mem_insert_of_mem hq)
    have hsum : ∑ q ∈ s, f q * 2 ^ (a * e q)
        = (2 ^ a * ∑ q ∈ s, f q * 2 ^ (a * e' q)) * 2 ^ (a * e p) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun q hq => ?_)
      have h1 := hlt q hq
      have h2 : e q = e' q + 1 + e p := by rw [he']; omega
      have h3 : a * e q = a + a * e' q + a * e p := by rw [h2]; ring
      rw [h3, pow_add, pow_add]
      ring
    rw [Finset.sum_insert hp, Finset.sum_insert hp, hsum, ← add_mul, weightShift,
      weight_concat a _ _ (hf p (Finset.mem_insert_self _ _)), ih s (Finset.ssubset_insert hp) e' hinj' hf']

theorem collideWeight (s h : ℕ) (lo : 2 ^ h ≤ s) (hi : s < 2 ^ (h + 1)) :
    weight (2 ^ h + s) = weight s := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le lo
  have hr : r < 2 ^ h := by
    rw [pow_succ] at hi
    omega
  have hr' : r < 2 ^ (h + 1) := by
    rw [pow_succ]
    omega
  have e1 : 2 ^ h + (2 ^ h + r) = r + 2 ^ (h + 1) * 1 := by
    rw [pow_succ]
    omega
  have e2 : 2 ^ h + r = r + 2 ^ h * 1 := by omega
  rw [e1, weight_concat _ _ _ hr', e2, weight_concat _ _ _ hr]

end PowerPatterns

namespace PowerPatterns

private lemma sum_triangle {M : Type} [AddCommMonoid M] (i : ℕ) (f : Idx → M) :
    ∑ p ∈ triangle i, f p = ∑ j ∈ Finset.range (i+1), ∑ l ∈ Finset.range (j+1), f (j, l) := by
  unfold triangle
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext l
  simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
  omega

private lemma weight_mul_two_pow (y k : ℕ) : weight (y * 2^k) = weight y := by
  rcases Nat.eq_zero_or_pos y with h | h
  · simp [h]
  · unfold weight
    rw [mul_comm, Nat.digits_base_pow_mul (by norm_num) h]
    simp [List.count_append, List.count_replicate]

theorem termsExpand : TermsExpand := by
  intro i c x a m u v
  rw [sum_triangle]
  have h : binval a m u v x = (2^(v+m*a) + 2^(u+a)) + x := by
    unfold binval; ring
  rw [h, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [add_pow, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  have e : 2^(u*(j-l)+v*l) * 2^(a * (j-l+m*l)) = (2^(v+m*a))^l * (2^(u+a))^(j-l) := by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    congr 1
    ring
  simp only [coeff, slot, Nat.cast_id]
  rw [mul_assoc (c * i.choose j * j.choose l * x^(i-j)), e]
  ring

theorem termsWeight : TermsWeight := by
  intro i c x u v
  rw [sum_triangle]
  unfold transform profile
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun l _ => ?_))
  simp only [coeff]
  rw [weight_mul_two_pow]

end PowerPatterns

namespace PowerPatterns

lemma mem_triangle {i : ℕ} {p : Idx} : p ∈ triangle i ↔ p.1 ≤ i ∧ p.2 ≤ p.1 := by
  simp only [triangle, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

lemma digit_pair_eq {m k l k' l' : ℕ} (hk : k < m) (hk' : k' < m)
    (h : k + m * l = k' + m * l') : k = k' ∧ l = l' := by
  have h1 := congrArg (· % m) h
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hk'] at h1
  subst h1
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel h)⟩

lemma slot_injOn {i m : ℕ} (h : i < m) : Set.InjOn (slot m) (triangle i : Set Idx) := by
  intro p hp q hq hpq
  rw [Finset.mem_coe, mem_triangle] at hp hq
  unfold slot at hpq
  obtain ⟨h1, h2⟩ := digit_pair_eq (by omega) (by omega) hpq
  exact Prod.ext (by omega) h2

lemma slot_injOn_erase {r : ℕ} (hr : 2 ≤ r) :
    Set.InjOn (slot r) ((triangle r).erase (1,1) : Set Idx) := by
  have key : ∀ q : Idx, q ∈ triangle r → q ≠ (1,1) → q ≠ (r,0) →
      q.1 - q.2 < r := by
    intro q hq _ h0
    rw [mem_triangle] at hq
    by_contra hc
    apply h0
    exact Prod.ext (show q.1 = r by omega) (show q.2 = 0 by omega)
  have top : ∀ q : Idx, q ∈ triangle r → q ≠ (1,1) → slot r q = r → q = (r,0) := by
    intro q hq h1 hs
    by_contra h0
    have hk := key q hq h1 h0
    unfold slot at hs
    have hs' : (q.1 - q.2) + r * q.2 = 0 + r * 1 := by omega
    obtain ⟨a, b⟩ := digit_pair_eq hk (by omega) hs'
    rw [mem_triangle] at hq
    exact h1 (Prod.ext (show q.1 = 1 by omega) b)
  have s0 : slot r (r,0) = r := by simp [slot]
  intro p hp q hq hpq
  rw [Finset.coe_erase] at hp hq
  obtain ⟨hp, hp1⟩ := hp
  obtain ⟨hq, hq1⟩ := hq
  rw [Finset.mem_coe] at hp hq
  rw [Set.mem_singleton_iff] at hp1 hq1
  by_cases hp0 : p = (r,0)
  · rw [hp0, s0] at hpq
    rw [hp0, top q hq hq1 hpq.symm]
  by_cases hq0 : q = (r,0)
  · rw [hq0, s0] at hpq
    exact absurd (top p hp hp1 hpq) hp0
  have hk := key p hp hp1 hp0
  have hk' := key q hq hq1 hq0
  unfold slot at hpq
  obtain ⟨h1, h2⟩ := digit_pair_eq hk hk' hpq
  rw [mem_triangle] at hp hq
  exact Prod.ext (by omega) h2

theorem makePair (E : TermsExpand) (W : TermsWeight) (P : Pack)
    (C : ∀ s h : ℕ, 2^h ≤ s → s < 2^(h+1) → weight (2^h+s) = weight s)
    (S : ∀ w t : ℕ, weight (w*2^t) = weight w) : PairStep := by
  intro r x d hr hx
  obtain ⟨s, hs⟩ : ∃ s, s = r * x^(r-1) := ⟨_, rfl⟩
  have hs0 : s ≠ 0 := by
    rw [hs]
    exact Nat.mul_ne_zero (by omega) (pow_ne_zero _ hx.pos.ne')
  obtain ⟨h, hh⟩ : ∃ h, h = Nat.log 2 s := ⟨_, rfl⟩
  have hlo : 2^h ≤ s := hh ▸ Nat.pow_log_le_self 2 hs0
  have hhi : s < 2^(h+1) := hh ▸ Nat.lt_pow_succ_log_self (by norm_num) s
  obtain ⟨u, hu⟩ : ∃ u, u = h+1 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = r*u - h := ⟨_, rfl⟩
  have hru : 2*u ≤ r*u := Nat.mul_le_mul_right u hr
  have hvh : u*r = v + h := by
    rw [Nat.mul_comm]; omega
  have hv0 : v ≠ 0 := by omega
  have hu0 : u ≠ 0 := by omega
  obtain ⟨B, hB⟩ : ∃ B, B = ∑ j ∈ Finset.range (r+1), ∑ c ∈ Finset.range (max d 1 + 1),
      ∑ p ∈ triangle j, coeff j c x u v p := ⟨_, rfl⟩
  have hsum : ∀ j ≤ r, ∀ c ≤ max d 1, ∑ p ∈ triangle j, coeff j c x u v p ≤ B := by
    intro j hj c hc
    rw [hB]
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun j => ∑ c ∈ Finset.range (max d 1 + 1), ∑ p ∈ triangle j, coeff j c x u v p)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le hj)))
    exact Finset.single_le_sum
      (f := fun c => ∑ p ∈ triangle j, coeff j c x u v p)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le hc))
  have hBlt : B < 2^B := Nat.lt_two_pow_self
  have hcoeff : ∀ j ≤ r, ∀ c ≤ max d 1, ∀ p ∈ triangle j, coeff j c x u v p < 2^B := by
    intro j hj c hc p hp
    exact lt_of_le_of_lt (le_trans
      (Finset.single_le_sum (f := coeff j c x u v) (fun _ _ => Nat.zero_le _) hp)
      (hsum j hj c hc)) hBlt
  have hodd : ∀ m, m ≠ 0 → Odd (binval B m u v x) := by
    intro m hm
    have e1 : Even (2^(u+B)) := (Nat.even_pow).2 ⟨even_two, by omega⟩
    have e2 : Even (2^(v+m*B)) := (Nat.even_pow).2 ⟨even_two, by omega⟩
    exact (hx.add_even e1).add_even e2
  have good : ∀ m j c, j < m → j ≤ r → c ≤ max d 1 →
      profile (binval B m u v x) j c = transform (profile x) j c := by
    intro m j c hjm hj hc
    unfold profile
    rw [E j c x B m u v, P (triangle j) _ _ B (slot_injOn hjm) (hcoeff j hj c hc)]
    exact W j c x u v
  refine ⟨binval B (r+1) u v x, binval B r u v x, hodd _ (by omega), hodd _ (by omega),
    ?_, ?_, ?_⟩
  · intro j hj c hc
    exact good (r+1) j c (by omega) (by omega) (le_trans hc (le_max_left _ _))
  · intro j hj c hc
    exact good r j c hj (by omega) (le_trans hc (le_max_left _ _))
  · rw [good (r+1) r 1 (by omega) le_rfl (le_max_right _ _)]
    change transform (profile x) r 1 ≠ weight (1 * (binval B r u v x)^r)
    rw [← W r 1 x u v, E r 1 x B r u v]
    obtain ⟨f, hf⟩ : ∃ f, f = coeff r 1 x u v := ⟨_, rfl⟩
    rw [← hf]
    have h10 : ((r,0) : Idx) ∈ triangle r := mem_triangle.2 ⟨le_rfl, Nat.zero_le _⟩
    have h11 : ((1,1) : Idx) ∈ triangle r := mem_triangle.2 ⟨show 1 ≤ r by omega, le_rfl⟩
    have hne : ((r,0) : Idx) ≠ (1,1) := by
      intro hc
      exact absurd (congrArg Prod.snd hc) (by simp)
    have h10' : ((r,0) : Idx) ∈ (triangle r).erase (1,1) := Finset.mem_erase.2 ⟨hne, h10⟩
    obtain ⟨t, ht⟩ : ∃ t, t = ((triangle r).erase (1,1)).erase (r,0) := ⟨_, rfl⟩
    have split : ∀ g : Idx → ℕ, ∑ p ∈ (triangle r).erase (1,1), g p
        = g (r,0) + ∑ p ∈ t, g p := by
      intro g
      rw [ht, Finset.add_sum_erase _ g h10']
    have splitw : ∀ g : Idx → ZMod 2, ∑ p ∈ (triangle r).erase (1,1), g p
        = g (r,0) + ∑ p ∈ t, g p := by
      intro g
      rw [ht, Finset.add_sum_erase _ g h10']
    obtain ⟨g, hg⟩ : ∃ g : Idx → ℕ,
        g = Function.update f (r,0) (f (r,0) + f (1,1)) := ⟨_, rfl⟩
    have g0 : g (r,0) = f (r,0) + f (1,1) := by rw [hg, Function.update_self]
    have gt : ∀ p ∈ t, g p = f p := by
      intro p hp
      rw [ht] at hp
      rw [hg, Function.update_of_ne (Finset.mem_erase.1 hp).1]
    have hgb : ∀ p ∈ (triangle r).erase (1,1), g p < 2^B := by
      intro p hp
      by_cases hp0 : p = (r,0)
      · rw [hp0, g0]
        refine lt_of_le_of_lt (le_trans ?_ (hsum r le_rfl 1 (le_max_right _ _))) hBlt
        rw [← hf, ← Finset.add_sum_erase _ f h11, ← Finset.add_sum_erase _ f h10']
        omega
      · rw [hg, Function.update_of_ne hp0, hf]
        exact hcoeff r le_rfl 1 (le_max_right _ _) p (Finset.mem_erase.1 hp).2
    have regroup : ∑ p ∈ triangle r, f p * 2^(B * slot r p)
        = ∑ p ∈ (triangle r).erase (1,1), g p * 2^(B * slot r p) := by
      have e : slot r (1,1) = slot r (r,0) := by simp [slot]
      rw [← Finset.add_sum_erase _ (fun p => f p * 2^(B * slot r p)) h11,
        split, split, g0, e]
      rw [Finset.sum_congr rfl (fun p hp => by rw [gt p hp] :
        ∀ p ∈ t, g p * 2^(B * slot r p) = f p * 2^(B * slot r p))]
      rw [Nat.add_mul]
      omega
    rw [regroup, P _ g (slot r) B (slot_injOn_erase hr) hgb,
      ← Finset.add_sum_erase _ (fun p => weight (f p)) h11, splitw, splitw, g0,
      Finset.sum_congr rfl (fun p hp => by rw [gt p hp] :
        ∀ p ∈ t, weight (g p) = weight (f p))]
    have f0 : f (r,0) = 2^h * 2^v := by
      have : f (r,0) = 2^(u*r) := by simp [hf, coeff]
      rw [this, hvh, Nat.add_comm, pow_add]
    have f1 : f (1,1) = s * 2^v := by
      simp [hf, coeff, hs]
    have w0 : weight (f (r,0)) = 1 := by
      rw [f0, ← pow_add, ← Nat.one_mul (2^(h+v)), S]
      simp [weight]
    have w1 : weight (f (1,1)) = weight s := by rw [f1, S]
    have w01 : weight (f (r,0) + f (1,1)) = weight s := by
      rw [f0, f1, ← Nat.add_mul, S, C s h hlo hhi]
    rw [w0, w1, w01]
    intro hc
    have h1 := add_left_cancel hc
    exact one_ne_zero (add_right_cancel (h1.trans (zero_add _).symm))

end PowerPatterns

namespace PowerPatterns

private def loose (i : ℕ) (s : Profile) : ZMod 2 :=
  ∑ j ∈ Finset.range i, ∑ l ∈ Finset.range (j+2),
    s (i-(j+1)) (i.choose (j+1) * (j+1).choose l)

private theorem transform_one (s : Profile) (i : ℕ) :
    transform s i 1 = s i 1 + loose i s := by
  unfold transform loose
  rw [Finset.sum_range_succ']
  simp [show ∀ n : ℕ, n + 2 = 1 + (n + 1) by omega, add_comm]

private theorem lower_bound {n i j l c d : ℕ} (hi : i ≤ n) (hj : j ≤ i) (hc : c ≤ d) :
    c * i.choose j * j.choose l ≤ d * 2^n * 2^n := by
  apply Nat.mul_le_mul
  · exact Nat.mul_le_mul hc ((Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) hi))
  · exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) (hj.trans hi))

private theorem transform_agrees {i n d : ℕ} (hi : i ≤ n) {s t : Profile}
    (h : Agrees i (d * 2^n * 2^n) s t) : Agrees i d (transform s) (transform t) := by
  intro k hk c hc
  unfold transform
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro l _
  apply h _ (by omega)
  apply lower_bound (by omega : k ≤ n) (by simpa using hj) hc

private theorem loose_agrees {i n d : ℕ} (hi : i ≤ n) (hd : 1 ≤ d) {s t : Profile}
    (h : Agrees i (d * 2^n * 2^n) s t) : loose i s = loose i t := by
  unfold loose
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro l _
  have hj' : j < i := Finset.mem_range.mp hj
  apply h _ (by omega)
  simpa using lower_bound (j := j+1) (l := l) hi (by omega) hd

private theorem two_choices : ∀ a b v : ZMod 2, a ≠ b → a ≠ v → b = v := by decide

private theorem force_aux (pair : PairStep) (n : ℕ) (hn : 1 ≤ n) :
    ∀ (d : ℕ) (F : ℕ → Profile → ZMod 2),
    (∀ i, 1 ≤ i → i ≤ n → ∀ s t, Agrees i d s t → F i s = F i t) →
    ∃ x : ℕ, Odd x ∧ ∀ i, 1 ≤ i → i ≤ n → profile x i 1 = F i (profile x) := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro d F hF
    have h := hF 1 (by decide) (by decide) (profile 1) (profile 3) (by
      intro j hj c _
      have : j = 0 := by omega
      simp [this, profile])
    by_cases h1 : profile 1 1 1 = F 1 (profile 1)
    · refine ⟨1, by decide, ?_⟩
      intro i hi hi'
      have hEq : i = 1 := by omega
      simpa only [hEq] using h1
    · refine ⟨3, by decide, ?_⟩
      intro i hi hi'
      obtain rfl : i = 1 := by omega
      rw [← h]
      exact two_choices _ _ _ (by decide : profile 1 1 1 ≠ profile 3 1 1) h1
  | succ n hn ih =>
    intro d F hF
    let b := max d 1
    have hd : d ≤ b := le_max_left ..
    have hb : 1 ≤ b := le_max_right ..
    let G := fun i s => F i (transform s) - loose i s
    obtain ⟨x, hx, hG⟩ := ih (b * 2^(n+1) * 2^(n+1)) G (by
      intro i hi hin s t hst
      unfold G
      rw [loose_agrees (by omega : i ≤ n+1) hb hst]
      apply congrArg (fun z => z - loose i t)
      apply hF i hi (by omega)
      intro j hj c hc
      exact transform_agrees (by omega : i ≤ n+1) hst j hj c (hc.trans hd))
    obtain ⟨y,z,hy,hz,hY,hZ,hdiff⟩ := pair (n+1) x b (by omega) hx
    have good (w : ℕ) (hw : Agrees (n+1) b (profile w) (transform (profile x))) :
        ∀ i, 1 ≤ i → i ≤ n → profile w i 1 = F i (profile w) := by
      intro i hi hin
      rw [hF i hi (by omega) (profile w) (transform (profile x))
        (fun j hj c hc => hw j (by omega) c (hc.trans hd))]
      rw [hw i (by omega) 1 hb, transform_one]
      have he := hG i hi hin
      change profile x i 1 = F i (transform (profile x)) - loose i (profile x) at he
      exact (eq_sub_iff_add_eq.mp he)
    have same (w : ℕ) (hw : Agrees (n+1) b (profile w) (transform (profile x))) :
        F (n+1) (profile w) = F (n+1) (transform (profile x)) :=
      hF _ (by omega) (by omega) _ _ (fun j hj c hc => hw j hj c (hc.trans hd))
    suffices ∃ w : ℕ, Odd w ∧ Agrees (n+1) b (profile w) (transform (profile x)) ∧
        profile w (n+1) 1 = F (n+1) (transform (profile x)) by
      obtain ⟨w,hw,hW,he⟩ := this
      refine ⟨w,hw,fun i hi hin => ?_⟩
      rcases Nat.lt_or_eq_of_le hin with lt | rfl
      · exact good w hW i hi (by omega)
      · exact he.trans (same w hW).symm
    by_cases h : profile y (n+1) 1 = F (n+1) (transform (profile x))
    · exact ⟨y,hy,hY,h⟩
    · refine ⟨z,hz,hZ,?_⟩
      exact two_choices _ _ _ hdiff h

theorem arbitrary_patterns (pair : PairStep) (n : ℕ) (hn : 1 ≤ n) (target : ℕ → ZMod 2) :
    ∃ x : ℕ, Odd x ∧ ∀ i, 1 ≤ i → i ≤ n → profile x i 1 = target i :=
  force_aux pair n hn 0 (fun i _ => target i) (by intros; rfl)

end PowerPatterns

open PowerPatterns in
theorem OMA.solution : type_of% @OMA.S_oeis_a230497.main := by
  intro n hn
  obtain ⟨x, hx, hp⟩ := arbitrary_patterns
    (makePair termsExpand termsWeight pack collideWeight weightShift) n (by omega)
    (fun i => if i = 1 then 0 else 1)
  refine ⟨x, hx, ?_, ?_⟩
  · apply ZMod.natCast_eq_zero_iff_even.mp
    simpa [profile, weight] using hp 1 (by decide) (by omega)
  · intro i hi hin
    apply ZMod.natCast_eq_one_iff_odd.mp
    simpa [profile, weight, show i ≠ 1 by omega] using hp i (by omega) hin
