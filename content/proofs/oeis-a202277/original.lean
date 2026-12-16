import OMAStatements.S_oeis_a202277

/- Classify the divisor sums outside the multiples of 6 or 8, then count the remaining possibilities by the square factor of an input. -/
namespace OMA.A202277Images

open ArithmeticFunction Finset

def sqShape (n : ℕ) : Prop := ∃ t : ℕ, n = t ^ 2 ∨ n = 2 * t ^ 2

lemma sqShape_mul {m n : ℕ} (hm : sqShape m) (hn : sqShape n) : sqShape (m*n) := by
  obtain ⟨a,ha|ha⟩ := hm <;> obtain ⟨b,hb|hb⟩ := hn
  · exact ⟨a*b, Or.inl (by rw [ha,hb]; ring)⟩
  · exact ⟨a*b, Or.inr (by rw [ha,hb]; ring)⟩
  · exact ⟨a*b, Or.inr (by rw [ha,hb]; ring)⟩
  · exact ⟨2*a*b, Or.inl (by rw [ha,hb]; ring)⟩

def onePrimeShape (n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ ∃ b, sqShape b ∧ n = p * b

lemma onePrimeShape_mul {m n : ℕ} (hm : sqShape m) (hn : onePrimeShape n) :
    onePrimeShape (m*n) := by
  obtain ⟨p,hp,hp1,b,hb,h⟩ := hn
  exact ⟨p,hp,hp1,m*b,sqShape_mul hm hb,by rw [h]; ring⟩

lemma geom_pair_dvd (p t : ℕ) : p+1 ∣ ∑ i ∈ range (2*t+2), p^i := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show 2*(t+1)+2 = (2*t+2)+1+1 by omega, sum_range_succ, sum_range_succ]
    rw [add_assoc, pow_succ p (2*t+2), ← mul_one_add]
    exact dvd_add ih (by rw [add_comm 1]; exact dvd_mul_left _ _)

lemma sigma_shape (n : ℕ) :
    4 ∣ sigma 1 n ∨ sqShape n ∨ 2 ∣ sigma 1 n ∧ onePrimeShape n := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p i hp =>
    obtain ⟨t,ht⟩ | ⟨t,ht⟩ := Nat.even_or_odd i
    · right; left
      exact ⟨p^t,Or.inl (by rw [ht, ← two_mul, Nat.mul_comm 2, pow_mul])⟩
    · have heq : i = 2*t+1 := by omega
      by_cases h2 : p = 2
      · right; left
        exact ⟨p^t, Or.inr (by rw [h2,heq,pow_succ,Nat.mul_comm 2 t,pow_mul]; ring)⟩
      obtain ⟨u, hu⟩ := hp.odd_of_ne_two h2
      have he : p+1 ∣ sigma 1 (p^i) := by
        rw [sigma_one_apply_prime_pow hp,heq]
        exact geom_pair_dvd p t
      by_cases h4 : p%4=1
      · right; right
        exact ⟨dvd_trans (by omega) he, p,hp,h4,(p^t)^2, ⟨p^t,Or.inl rfl⟩,
          by rw [heq,pow_succ,Nat.mul_comm 2 t,pow_mul]; ring⟩
      · left; exact dvd_trans (by omega) he
  | coprime a b ha hb hab ia ib =>
    rw [isMultiplicative_sigma.map_mul_of_coprime hab]
    rcases ia with h|h|⟨ea,pa⟩
    · exact Or.inl (dvd_mul_of_dvd_left h _)
    · rcases ib with g|g|⟨eb,pb⟩
      · exact Or.inl (dvd_mul_of_dvd_right g _)
      · exact Or.inr (Or.inl (sqShape_mul h g))
      · exact Or.inr (Or.inr ⟨dvd_mul_of_dvd_right eb _,onePrimeShape_mul h pb⟩)
    · rcases ib with g|g|⟨eb,pb⟩
      · exact Or.inl (dvd_mul_of_dvd_right g _)
      · exact Or.inr (Or.inr ⟨dvd_mul_of_dvd_left ea _,mul_comm b a ▸ onePrimeShape_mul g pa⟩)
      · exact Or.inl (Nat.mul_dvd_mul ea eb)


def goodCore (r : ℕ) : Prop :=
  r % 12 = 1 ∧ ∀ p : ℕ, p.Prime → p ∣ r → p % 12 = 1

lemma goodCore_mul {a b : ℕ} (ha : goodCore a) (hb : goodCore b) : goodCore (a*b) := by
  refine ⟨by rw [Nat.mul_mod,ha.1,hb.1], ?_⟩
  intro p hp h
  rcases hp.dvd_mul.mp h with h|h
  · exact ha.2 p hp h
  · exact hb.2 p hp h

def coreShape (eligible : ℕ → Prop) (n : ℕ) : Prop :=
  ∃ t r : ℕ, eligible r ∧ n = t^2*r

lemma coreShape_sq {f : ℕ → Prop} {a b : ℕ} (h : coreShape f b) :
    coreShape f (a^2*b) := by
  obtain ⟨t,r,hr,hb⟩ := h
  exact ⟨a*t,r,hr,by rw [hb]; ring⟩

def singleCore (r : ℕ) : Prop := r.Prime ∧ (r=3 ∨ r%24=19)

lemma residual_core (n : ℕ) :
    3 ∣ sigma 1 n ∨ 8 ∣ sigma 1 n ∨ (∃ t : ℕ, n=t^2) ∨
    (2 ∣ sigma 1 n ∧ coreShape goodCore n) ∨ (4 ∣ sigma 1 n ∧ coreShape singleCore n) := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p i hp =>
    obtain ⟨t,ht⟩ | ⟨t,ht⟩ := Nat.even_or_odd i
    · exact Or.inr (Or.inr (Or.inl ⟨p^t,by rw [ht, ← two_mul, Nat.mul_comm 2, pow_mul]⟩))
    · have heq : i = 2*t+1 := by omega
      have hpow : p^i = (p^t)^2*p := by rw [heq,pow_succ,Nat.mul_comm 2 t,pow_mul]
      have he : p+1 ∣ sigma 1 (p^i) := by
        rw [sigma_one_apply_prime_pow hp,heq]
        exact geom_pair_dvd p t
      by_cases h3 : 3 ∣ p+1
      · exact Or.inl (dvd_trans h3 he)
      right
      by_cases h8 : 8 ∣ p+1
      · exact Or.inl (dvd_trans h8 he)
      right; right
      have h2 : p ≠ 2 := by rintro rfl; exact h3 (by decide)
      obtain ⟨u,hu⟩ := hp.odd_of_ne_two h2
      have hdiv : 3 ∣ p → p = 3 := by
        intro e
        rcases (Nat.dvd_prime hp).mp e with he|he <;> omega
      by_cases h : p%12 = 1
      · left
        refine ⟨dvd_trans (by omega) he,p^t,p,⟨h,?_⟩,hpow⟩
        intro q hq hd
        rcases (Nat.dvd_prime hp).mp hd with e|e
        · exact (hq.ne_one e).elim
        · simpa [e]
      · right
        by_cases hd : 3∣p
        · have he3 := hdiv hd
          exact ⟨dvd_trans (by omega) he,p^t,p,⟨hp,Or.inl he3⟩,hpow⟩
        · have h19 : p%24=19 := by
            have w₂ := Nat.mod_mod_of_dvd p (by decide : 2 ∣ 24)
            have w₃ := Nat.mod_mod_of_dvd p (by decide : 3 ∣ 24)
            have w₈ := Nat.mod_mod_of_dvd p (by decide : 8 ∣ 24)
            have w₁₂ := Nat.mod_mod_of_dvd p (by decide : 12 ∣ 24)
            have hp24 := Nat.mod_lt p (by decide : 0<24)
            interval_cases e : p%24 <;> simp at w₂ w₃ w₈ w₁₂ <;> omega
          have w₄ := Nat.mod_mod_of_dvd p (by decide : 4 ∣ 24)
          rw [h19] at w₄
          exact ⟨dvd_trans (by omega) he,p^t,p,⟨hp,Or.inr h19⟩,hpow⟩
  | coprime a b ha hb hab ia ib =>
    rw [isMultiplicative_sigma.map_mul_of_coprime hab]
    rcases ia with da|da|⟨t,et⟩|⟨da,ca⟩|⟨da,ca⟩
    · exact Or.inl (dvd_mul_of_dvd_left da _)
    · exact Or.inr (Or.inl (dvd_mul_of_dvd_left da _))
    · rcases ib with db|db|⟨s,es⟩|⟨db,cb⟩|⟨db,cb⟩
      · exact Or.inl (dvd_mul_of_dvd_right db _)
      · exact Or.inr (Or.inl (dvd_mul_of_dvd_right db _))
      · exact Or.inr (Or.inr (Or.inl ⟨t*s,by rw [et,es]; ring⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨dvd_mul_of_dvd_right db _,et ▸ coreShape_sq cb⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨dvd_mul_of_dvd_right db _,et ▸ coreShape_sq cb⟩)))
    · rcases ib with db|db|⟨s,es⟩|⟨db,cb⟩|⟨db,cb⟩
      · exact Or.inl (dvd_mul_of_dvd_right db _)
      · exact Or.inr (Or.inl (dvd_mul_of_dvd_right db _))
      · right; right; right; left
        exact ⟨dvd_mul_of_dvd_left da _,by rw [es,mul_comm a]; exact coreShape_sq ca⟩
      · obtain ⟨t,r,hr,et⟩ := ca
        obtain ⟨s,k,hk,es⟩ := cb
        right; right; right; left
        exact ⟨dvd_mul_of_dvd_left da _,t*s,r*k,goodCore_mul hr hk,by rw [et,es]; ring⟩
      · exact Or.inr (Or.inl (Nat.mul_dvd_mul da db))
    · rcases ib with db|db|⟨s,es⟩|⟨db,cb⟩|⟨db,cb⟩
      · exact Or.inl (dvd_mul_of_dvd_right db _)
      · exact Or.inr (Or.inl (dvd_mul_of_dvd_right db _))
      · right; right; right; right
        exact ⟨dvd_mul_of_dvd_left da _,by rw [es,mul_comm a]; exact coreShape_sq ca⟩
      · exact Or.inr (Or.inl (Nat.mul_dvd_mul da db))
      · exact Or.inr (Or.inl (Nat.mul_dvd_mul da (dvd_trans (by decide : 2∣4) db)))


def rough (Z : Finset ℕ) (x : ℕ) : Finset ℕ :=
  (Icc 1 x).filter fun r => (r%24=1 ∨ r%24=13 ∨ r%24=19) ∧ ∀ p ∈ Z, ¬ p ∣ r

def candidates (Z : Finset ℕ) (x : ℕ) : Finset ℕ :=
  rough Z x ∪ insert 3 (Z.filter (fun p => p%24=19))

def boundedCandidates (Z : Finset ℕ) (x : ℕ) : Finset ℕ := candidates Z x ∩ Icc 1 x

lemma core_residue {r : ℕ} (h : goodCore r ∨ singleCore r) :
    r=3 ∨ r%24=1 ∨ r%24=13 ∨ r%24=19 := by
  rcases h with h|⟨hp,e|e⟩
  · have h₁ := h.1
    have h₂ := Nat.mod_mod_of_dvd r (by decide : 12 ∣ 24)
    have h₃ := Nat.mod_lt r (by decide : 0<24)
    omega
  · exact Or.inl e
  · exact Or.inr (Or.inr (Or.inr e))

lemma mem_candidates {Z : Finset ℕ} (hZ : ∀ p ∈ Z, p.Prime ∧ p%12≠1)
    {x r : ℕ} (hr : 0 < r) (hrx : r ≤ x) (h : goodCore r ∨ singleCore r) :
    r ∈ boundedCandidates Z x := by
  apply mem_inter.mpr
  refine ⟨?_,mem_Icc.mpr ⟨hr,hrx⟩⟩
  by_cases h3 : r=3
  · exact mem_union_right _ (mem_insert.mpr (Or.inl h3))
  have hres := (core_residue h).resolve_left h3
  by_cases hfree : ∀ p ∈ Z, ¬ p ∣ r
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hr,hrx⟩,hres,hfree⟩)
  push Not at hfree
  obtain ⟨q,hq,hqr⟩ := hfree
  obtain ⟨hqp,hq12⟩ := hZ q hq
  rcases h with h|⟨h,e|e⟩
  · exact (hq12 (h.2 q hqp hqr)).elim
  · contradiction
  · have eq : q = r := ((Nat.dvd_prime h).mp hqr).resolve_left hqp.ne_one
    exact mem_union_right _ (mem_insert.mpr (Or.inr (mem_filter.mpr ⟨eq ▸ hq,e⟩)))

lemma scaled_sigma (a b : ℕ) (ha : 0<a) (hb : 0<b) :
    b * sigma 1 a ≤ sigma 1 (a*b) := by
  have sub : a.divisors.image (fun d => b*d) ⊆ (a*b).divisors := by
    intro k hk
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hk
    apply Nat.mem_divisors.mpr
    have hdvd := (Nat.mem_divisors.mp hd).1
    exact ⟨by rw [mul_comm a]; exact Nat.mul_dvd_mul_left _ hdvd,Nat.mul_ne_zero ha.ne' hb.ne'⟩
  rw [sigma_one_apply,sigma_one_apply,Finset.mul_sum]
  calc
    _ = ∑ d ∈ a.divisors.image (fun i => b*i), d := by
      rw [sum_image]
      exact fun i hi j hj eq => Nat.eq_of_mul_eq_mul_left hb eq
    _ ≤ _ := sum_le_sum_of_subset sub

lemma self_le_sigma (n : ℕ) (h : 0<n) : n ≤ sigma 1 n := by
  simpa using scaled_sigma 1 n (by decide) h

def values (m : ℕ) : Finset ℕ := (Icc 1 m).image (sigma 1) ∩ Icc 1 m

lemma values_complement (m : ℕ) :
    (values m).card + OMA.S_oeis_a202277.countNonSigma m = m := by
  classical
  have eq : (Icc 1 m).filter (fun k => ¬ ∃ x : ℕ, 0 < x ∧ sigma 1 x = k) =
      Icc 1 m \ values m := by
    ext k
    simp only [mem_filter,mem_sdiff,values,mem_inter,mem_image,mem_Icc]
    constructor
    · rintro ⟨hk,hn⟩
      refine ⟨hk,?_⟩
      rintro ⟨⟨i,hi,e⟩,_⟩
      exact hn ⟨i,hi.1,e⟩
    · rintro ⟨hk,hn⟩
      refine ⟨hk,?_⟩
      rintro ⟨i,hi,e⟩
      have hle := self_le_sigma i hi
      exact hn ⟨⟨i,⟨hi,by omega⟩,e⟩,hk⟩
  unfold OMA.S_oeis_a202277.countNonSigma
  rw [eq,add_comm,card_sdiff_add_card_eq_card (show values m ⊆ Icc 1 m from inter_subset_right)]
  simp

def residueCover (x q : ℕ) (res : Finset ℕ) : Finset ℕ :=
  ((range (x/q+1)).product res).image (fun p => q*p.1 + p.2)

lemma mem_residueCover {r x q : ℕ} {res : Finset ℕ} (hr : r≤x) (h : r%q∈res) :
    r∈residueCover x q res := by
  exact mem_image.mpr ⟨(r/q,r%q), mem_product.mpr ⟨mem_range.mpr
    (Nat.lt_succ_of_le (Nat.div_le_div_right hr)),h⟩,Nat.div_add_mod r q⟩

lemma card_residueCover (x q : ℕ) (res : Finset ℕ) :
    (residueCover x q res).card ≤ (x/q+1)*res.card := by
  simpa [residueCover] using (Finset.card_image_le (s := (range (x/q+1)).product res)
    (f := fun p => q*p.1+p.2))

def baseCover (m : ℕ) : Finset ℕ := residueCover m 24 {0,6,8,12,16,18}

lemma base_mem {k m : ℕ} (h : 6∣k ∨ 8∣k) (hm : k ≤ m) : k∈baseCover m := by
  apply mem_residueCover hm
  have h6 := Nat.mod_mod_of_dvd k (by decide : 6∣24)
  have h8 := Nat.mod_mod_of_dvd k (by decide : 8∣24)
  have hk := Nat.mod_lt k (by decide : 0<24)
  interval_cases e : k%24 <;> simp at * <;> omega

def loose (x : ℕ) := insert 3 (residueCover x 24 {1,13,19})

lemma mem_loose {x r : ℕ} (h : goodCore r ∨ singleCore r) (hrx : r≤x) : r∈loose x := by
  rcases core_residue h with e|e|e|e
  · exact mem_insert.mpr (Or.inl e)
  all_goals exact mem_insert.mpr (Or.inr (mem_residueCover hrx (by simp [e])))

lemma card_loose (x : ℕ) : (loose x).card ≤ 3*(x/24)+4 := by
  have h₁ := card_insert_le 3 (residueCover x 24 {1,13,19})
  have h₂ := card_residueCover x 24 {1,13,19}
  simp at h₂
  unfold loose
  omega


lemma goodCore_one : goodCore 1 := by
  refine ⟨rfl,fun p hp hd => ?_⟩
  exact (hp.ne_one (Nat.dvd_one.mp hd)).elim

lemma sq_as_core {n : ℕ} {t : ℕ} (e : n=t^2) :
    coreShape (fun r => goodCore r ∨ singleCore r) n :=
  ⟨t,1,Or.inl goodCore_one,by simpa using e⟩

lemma sigma_cover_form (n : ℕ) :
    (6 ∣ sigma 1 n ∨ 8 ∣ sigma 1 n) ∨
    (∃ t : ℕ, n=2*t^2) ∨ coreShape (fun r => goodCore r ∨ singleCore r) n := by
  by_cases even : 2 ∣ sigma 1 n
  · rcases residual_core n with h|h|⟨t,e⟩|⟨_,t,r,h,e⟩|⟨_,t,r,h,e⟩
    · exact Or.inl (Or.inl ((by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd even h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr (sq_as_core e))
    · exact Or.inr (Or.inr ⟨t,r,Or.inl h,e⟩)
    · exact Or.inr (Or.inr ⟨t,r,Or.inr h,e⟩)
  · rcases sigma_shape n with h|⟨t,e|e⟩|⟨h,_⟩
    · exact (even (dvd_trans (by decide : 2∣4) h)).elim
    · exact Or.inr (Or.inr (sq_as_core e))
    · exact Or.inr (Or.inl ⟨t,e⟩)
    · contradiction

def baseHoles (E : ℕ) : Finset ℕ :=
  ((Icc 1 E).filter (fun y => 6∣y ∨ 8∣y)) \ values E

lemma values_down {k m E : ℕ} (hk : k∈values m) (hle : k≤E) : k∈values E := by
  obtain ⟨hi,h⟩ := mem_inter.mp hk
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hi
  have hn₁ := (mem_Icc.mp hn).1
  exact mem_inter.mpr ⟨mem_image.mpr ⟨n,mem_Icc.mpr
    ⟨hn₁,(self_le_sigma _ hn₁).trans hle⟩,rfl⟩,mem_Icc.mpr ⟨(mem_Icc.mp h).1,hle⟩⟩

lemma holes_disjoint (m E : ℕ) : Disjoint (values m) (baseHoles E) := by
  apply disjoint_left.mpr
  intro k hk h
  obtain ⟨hi,hn⟩ := mem_sdiff.mp h
  exact hn (values_down hk (mem_Icc.mp (mem_filter.mp hi).1).2)

lemma holes_base {m E : ℕ} (hE : E ≤ m) : baseHoles E ⊆ baseCover m := by
  intro k hk
  obtain ⟨hi,hn⟩ := mem_filter.mp (mem_sdiff.mp hk).1
  exact base_mem hn ((mem_Icc.mp hi).2.trans hE)

lemma values_le_rows (m E : ℕ) (hE : E ≤ m) (A : ℕ → Finset ℕ)
    (hA : ∀ t r : ℕ, 0<t → 0<r → r*sigma 1 (t^2) ≤ m →
      goodCore r ∨ singleCore r → r∈A t) :
    (values m).card + (baseHoles E).card ≤ 6*(m/24+1) + (m/2).sqrt + ∑ t ∈ Icc 1 m.sqrt, (A t).card := by
  let sqs := (Icc 1 (m/2).sqrt).image (fun t => sigma 1 (2*t^2))
  let src := Icc 1 m.sqrt
  let row (t : ℕ) := (A t).image (fun r => sigma 1 (t^2*r))
  have hsub : values m ⊆ baseCover m ∪ sqs ∪ src.biUnion row := by
    intro k hk
    obtain ⟨hi,hk⟩ := mem_inter.mp hk
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hi
    obtain ⟨hn₁,hn₂⟩ := mem_Icc.mp hn
    have hkm := (mem_Icc.mp hk).2
    rcases sigma_cover_form n with hb|⟨t,e⟩|⟨t,r,hr,e⟩
    · exact mem_union_left _ (mem_union_left _ (base_mem hb hkm))
    · apply mem_union_left; apply mem_union_right
      refine mem_image.mpr ⟨t,mem_Icc.mpr ⟨?_,?_⟩,by rw [e]⟩
      · by_contra! ht; have : t=0 := by omega
        simp [this] at e; omega
      · apply Nat.le_sqrt'.mpr
        apply (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
        omega
    · have ht : 0<t := by
        by_contra! ht; have : t=0 := by omega
        simp [this] at e; omega
      have hpos : 0<r := by
        by_contra! hz; have : r=0 := by omega
        simp [this] at e; omega
      have ht2 : t^2 ≤ n := by
        rw [e]
        exact Nat.le_mul_of_pos_right _ hpos
      apply mem_union_right
      apply mem_biUnion.mpr
      refine ⟨t,mem_Icc.mpr ⟨ht,Nat.le_sqrt'.mpr (ht2.trans hn₂)⟩,?_⟩
      apply mem_image.mpr
      refine ⟨r,hA t r ht hpos ?_ hr,by rw [e]⟩
      exact (scaled_sigma (t^2) r (by positivity) hpos).trans (e ▸ hkm)
  have hb : (baseCover m).card ≤ 6*(m/24+1) := by
    simpa [baseCover,mul_comm] using card_residueCover m 24 {0,6,8,12,16,18}
  have hs : sqs.card ≤ (m/2).sqrt := by
    simpa [sqs] using (card_image_le (s := Icc 1 (m/2).sqrt) (f := fun t => sigma 1 (2*t^2)))
  have hr : (src.biUnion row).card ≤ ∑ t ∈ src, (A t).card := by
    exact card_biUnion_le.trans (sum_le_sum fun t ht => card_image_le)
  have hsub₂ : values m ∪ baseHoles E ⊆ baseCover m ∪ sqs ∪ src.biUnion row := by
    apply union_subset hsub
    intro k hk
    exact mem_union_left _ (mem_union_left _ (holes_base hE hk))
  rw [← card_union_of_disjoint (holes_disjoint m E)]
  exact (card_le_card hsub₂).trans <| (card_union_le _ _).trans <|
    Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hb hs)) hr

lemma values_bound_full (m E : ℕ) (hE : E ≤ m) (Z : Finset ℕ) (hZ : ∀ p ∈ Z, p.Prime ∧ p%12≠1) :
    (values m).card + (baseHoles E).card ≤ 6*(m/24+1) + (m/2).sqrt +
      ∑ t ∈ Icc 1 m.sqrt, (boundedCandidates Z (m / sigma 1 (t^2))).card := by
  apply values_le_rows m E hE
  intro t r ht hr hle h
  exact mem_candidates hZ hr
    ((Nat.le_div_iff_mul_le ((by positivity : 0<t^2).trans_le (self_le_sigma _ (by positivity)))).mpr hle) h

lemma values_bound_split (m T E : ℕ) (hE : E ≤ m) (Z : Finset ℕ) (hZ : ∀ p ∈ Z, p.Prime ∧ p%12≠1) :
    (values m).card + (baseHoles E).card ≤ 6*(m/24+1) + (m/2).sqrt +
      (∑ t ∈ Icc 1 T, (boundedCandidates Z (m / sigma 1 (t^2))).card) +
      ∑ t ∈ Icc (T+1) m.sqrt, (3*(m / t^2 / 24)+4) := by
  let A (t : ℕ) := if t≤T then boundedCandidates Z (m/sigma 1 (t^2)) else loose (m/t^2)
  have hrows := values_le_rows m E hE A (by
    intro t r ht hr hle h
    have ht2 : 0<t^2 := by positivity
    have hd := self_le_sigma _ ht2
    dsimp only [A]
    split
    · exact mem_candidates hZ hr ((Nat.le_div_iff_mul_le (ht2.trans_le hd)).mpr hle) h
    · exact mem_loose h ((Nat.le_div_iff_mul_le ht2).mpr ((Nat.mul_le_mul_left _ hd).trans hle)))
  rw [add_assoc]
  apply hrows.trans
  apply Nat.add_le_add_left
  let s := Icc 1 m.sqrt
  change ∑ t ∈ s, (A t).card ≤ _
  rw [← sum_filter_add_sum_filter_not s (fun t => t≤T)]
  apply Nat.add_le_add
  · calc
      _ = ∑ t ∈ s.filter (fun t => t≤T), (boundedCandidates Z (m/sigma 1 (t^2))).card := by
        apply sum_congr rfl
        intro t ht
        simp [A,(mem_filter.mp ht).2]
      _ ≤ _ := sum_le_sum_of_subset (fun t ht => mem_Icc.mpr
          ⟨(mem_Icc.mp (mem_filter.mp ht).1).1,(mem_filter.mp ht).2⟩)
  · calc
      _ ≤ ∑ t ∈ s.filter (fun t => ¬t≤T), (3*(m/t^2/24)+4) := by
        apply sum_le_sum
        intro t ht
        simpa [A,(mem_filter.mp ht).2] using card_loose (m/t^2)
      _ ≤ _ := sum_le_sum_of_subset (fun t ht => mem_Icc.mpr
          ⟨by have h := (mem_filter.mp ht).2; omega,(mem_Icc.mp (mem_filter.mp ht).1).2⟩)


lemma recip_square_tail_aux (T k : ℕ) (hT : 0<T) :
    (∑ t ∈ Icc (T+1) (T+k), (1 : ℚ)/(t:ℚ)^2) ≤ 1/(T:ℚ)-1/((T:ℚ)+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show T+(k+1) = (T+k)+1 by omega,sum_Icc_succ_top (by omega)]
    push_cast
    have h : 0 < (T:ℚ)+k := by positivity
    have hs : 0 < (T:ℚ)+k+1 := by linarith
    have hd : 1/((T:ℚ)+k+1)^2 ≤ 1/((T:ℚ)+k)-1/((T:ℚ)+k+1) := by
      field_simp
      nlinarith
    rw [← add_assoc (T:ℚ) (k:ℚ) 1]
    linarith

lemma recip_square_tail (T s : ℕ) (hT : 0<T) :
    (∑ t ∈ Icc (T+1) s, (1 : ℚ)/(t:ℚ)^2) ≤ 1/(T:ℚ) := by
  by_cases h : s<T
  · rw [Icc_eq_empty_of_lt (by omega),sum_empty]
    positivity
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
  exact (recip_square_tail_aux T k hT).trans (sub_le_self _ (by positivity))

lemma row_tail (m T : ℕ) (hT : 0<T) :
    ((∑ t ∈ Icc (T+1) m.sqrt, (3*(m/t^2/24)+4) : ℕ) : ℚ) ≤
      m/(8*(T:ℚ)) + 4*m.sqrt := by
  push_cast
  calc
    _ ≤ ∑ t ∈ Icc (T+1) m.sqrt, ((m:ℚ)/8*(1/(t:ℚ)^2)+4) := by
      apply sum_le_sum
      intro t ht
      have hdiv := @Nat.cast_div_le ℚ _ _ _ m (t^2*24)
      rw [Nat.div_div_eq_div_mul]
      push_cast at hdiv
      have hh := mul_le_mul_of_nonneg_left hdiv (by norm_num : 0≤(3:ℚ))
      apply add_le_add_left
      convert hh using 1; ring
    _ = (m:ℚ)/8*(∑ t ∈ Icc (T+1) m.sqrt, 1/(t:ℚ)^2) +
        (#(Icc (T+1) m.sqrt):ℚ)*4 := by rw [sum_add_distrib,← mul_sum]; simp
    _ ≤ (m:ℚ)/8*(1/(T:ℚ)) + (m.sqrt:ℚ)*4 := by
      apply add_le_add (mul_le_mul_of_nonneg_left (recip_square_tail T m.sqrt hT) (by positivity))
      apply mul_le_mul_of_nonneg_right _ (by norm_num)
      exact_mod_cast (show #(Icc (T+1) m.sqrt) ≤ m.sqrt by simp)
    _ = _ := by ring

def sqDen (n : ℕ) : ℕ :=
  if n=0 then 0 else
  ∏ p ∈ n.primeFactors, ∑ i ∈ range (2*n.primeFactorsList.count p+1), p^i

lemma sqDen_eq (n : ℕ) : sqDen n = sigma 1 (n^2) := by
  by_cases h : n=0
  · simp [sqDen,h]
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (pow_ne_zero 2 h)]
  simp [sqDen,h,Nat.factorization_pow,Nat.primeFactors_pow]

end OMA.A202277Images

/- Bound the number of inputs using truncated small-prime valuations. The divisors of the extracted small-prime part give a lower bound for the divisor sum of the input. -/
namespace PreimageEstimate

open Finset
open OMA.S_oeis_a202277

def layer (p : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, a, n => a * f n
  | k + 1, a, n =>
    if p ∣ n then layer p f k (p*a+1) (n/p) else a * f n

def seriesValue (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => p * seriesValue p j + 1

lemma seriesValue_eq {p : ℕ} (hp : Nat.Prime p) (j : ℕ) :
    seriesValue p j = ArithmeticFunction.sigma 1 (p^j) := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  induction j with
  | zero => simp [seriesValue]
  | succ j ih =>
    rw [seriesValue, ih, Finset.mul_sum, Finset.sum_range_succ' (fun k => p^k) (j+1)]
    simp [pow_succ, Nat.mul_comm]

lemma layer_factor (p j k : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    ∃ i ≤ k, ∃ t, n = p^i * t ∧
      layer p f k (seriesValue p j) n = seriesValue p (j+i) * f t := by
  induction k generalizing j n with
  | zero => exact ⟨0, le_rfl, n, by simp, by simp [layer]⟩
  | succ k ih =>
    by_cases h : p ∣ n
    · obtain ⟨i, hi, t, ht, hv⟩ := ih (j+1) (n/p)
      refine ⟨i+1, by omega, t, ?_, ?_⟩
      · calc
          n = p*(n/p) := (Nat.mul_div_cancel' h).symm
          _ = p^(i+1)*t := by rw [ht, pow_succ']; ac_rfl
      · simpa [layer, h, seriesValue, Nat.add_assoc, Nat.add_comm 1 i] using hv
    · exact ⟨0, Nat.zero_le _, n, by simp, by simp [layer,h]⟩

structure Represents (M : ℕ) (f : ℕ → ℕ) : Prop where
  splitDiv : ∀ n, ∃ d t, d ∣ M ∧ n = d*t ∧ f n = t * ArithmeticFunction.sigma 1 d
  scaled : ∀ r, r.Coprime M → ∀ n, f (r*n) = r*f n
  grows : ∀ n, n ≤ f n

lemma layer_grows {p : ℕ} {f : ℕ → ℕ} (hf : ∀ n, n ≤ f n)
    (k a n : ℕ) : a*n ≤ layer p f k a n := by
  induction k generalizing a n with
  | zero => exact Nat.mul_le_mul_left a (hf n)
  | succ k ih =>
    by_cases h : p ∣ n
    · rw [layer, if_pos h]
      calc
        a*n = a*(p*(n/p)) := by rw [Nat.mul_div_cancel' h]
        _ ≤ (p*a+1)*(n/p) := by rw [← Nat.mul_assoc, Nat.mul_comm a p]; gcongr; omega
        _ ≤ _ := ih _ _
    · simpa [layer,h] using Nat.mul_le_mul_left a (hf n)

lemma layer_scaled {p r : ℕ} (hr : r.Coprime p) (f : ℕ → ℕ)
    (hf : ∀ n, f (r*n) = r*f n) (k a n : ℕ) :
    layer p f k a (r*n) = r*layer p f k a n := by
  induction k generalizing a n with
  | zero => simp only [layer, hf]; ac_rfl
  | succ k ih =>
    have hiff : p ∣ r*n ↔ p ∣ n := ⟨hr.symm.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h r⟩
    by_cases h : p ∣ n
    · simp only [layer, if_pos h, if_pos (hiff.mpr h)]
      rw [Nat.mul_div_assoc r h, ih]
    · simp only [layer, if_neg h, if_neg (fun q => h (hiff.mp q)), hf]
      ac_rfl

lemma base_rep : Represents 1 id where
  splitDiv n := ⟨1,n,by simp,by simp,by simp [ArithmeticFunction.sigma_one]⟩
  scaled _ _ _ := rfl
  grows _ := le_rfl

lemma layer_rep {M p : ℕ} {f : ℕ → ℕ} (h : Represents M f)
    (hp : p.Prime) (hcop : p.Coprime M) (k : ℕ) :
    Represents (p^k*M) (layer p f k 1) where
  splitDiv n := by
    obtain ⟨i,hi,t,ht,hv⟩ := layer_factor p 0 k f n
    obtain ⟨d,u,hd,hu,hf⟩ := h.splitDiv t
    refine ⟨p^i*d,u,Nat.mul_dvd_mul (pow_dvd_pow _ hi) hd,?_,?_⟩
    · rw [ht, hu]; ac_rfl
    · change layer p f k (seriesValue p 0) n = _
      rw [hv, Nat.zero_add, seriesValue_eq hp, hf,
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
          ((hcop.coprime_dvd_right hd).pow_left i)]
      ac_rfl
  scaled r hr n := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst k; simpa [layer] using h.scaled r (by simpa using hr) n
    · have ⟨hl,hm⟩ := Nat.coprime_mul_iff_right.mp hr
      apply layer_scaled _ f (h.scaled r hm)
      exact hl.coprime_dvd_right (dvd_pow_self _ hk.ne')
  grows n := by simpa only [one_mul] using layer_grows h.grows k 1 n

lemma scaled_sigma {d t : ℕ} (hd : 0 < d) (ht : 0 < t) :
    t * ArithmeticFunction.sigma 1 d ≤ ArithmeticFunction.sigma 1 (d*t) := by
  rw [ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply, Finset.mul_sum]
  calc
    _ = ∑ y ∈ d.divisors.image (t*·), y := by
      rw [Finset.sum_image]
      exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left ht h
    _ ≤ _ := Finset.sum_le_sum_of_subset (by
      intro y hy
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
      exact Nat.mem_divisors.mpr ⟨by rw [Nat.mul_comm d t]; exact Nat.mul_dvd_mul_left _ (Nat.mem_divisors.mp hb).1,
        Nat.mul_ne_zero hd.ne' ht.ne'⟩)

lemma rep_sigma {M : ℕ} {f : ℕ → ℕ} (h : Represents M f) {n : ℕ} (hn : 0 < n) :
    f n ≤ ArithmeticFunction.sigma 1 n := by
  obtain ⟨d,t,_,he,hf⟩ := h.splitDiv n
  rw [hf,he]
  apply scaled_sigma <;> by_contra! hzero <;> simp_all

def cut (f : ℕ → ℕ) (m z : ℕ) : Finset ℕ :=
  (Icc 1 m).filter (fun n => z*f n ≤ m)

lemma mem_cut {f : ℕ → ℕ} (hf : ∀ n, n ≤ f n) {m z n : ℕ} (hz : 0 < z) :
    n ∈ cut f m z ↔ 0 < n ∧ z*f n ≤ m := by
  simp only [cut, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · omega
  · rintro ⟨hn, h⟩
    refine ⟨⟨hn, le_trans (hf n) (.trans ?_ h)⟩, h⟩
    exact Nat.le_mul_of_pos_left _ hz

lemma cut_mul (f : ℕ → ℕ) (m a z : ℕ) :
    cut (fun n => a*f n) m z = cut f m (z*a) := by
  simp only [cut, Nat.mul_assoc]

lemma card_split {p : ℕ} (hp : 0 < p) {f g h : ℕ → ℕ}
    (hf : ∀ n, n ≤ f n) (hg : ∀ n, n ≤ g n) (hh : ∀ n, n ≤ h n)
    (hd : ∀ n, f (p*n) = g n) (hu : ∀ n, ¬p ∣ n → f n = h n)
    (m z : ℕ) (hz : 0 < z) :
    (cut f m z).card = ((cut h m z).filter (fun n => ¬p ∣ n)).card + (cut g m z).card := by
  have he : cut f m z =
      (cut h m z).filter (fun n => ¬p ∣ n) ∪ (cut g m z).image (p*·) := by
    ext n
    simp only [Finset.mem_union,Finset.mem_filter,Finset.mem_image,
      mem_cut hf hz,mem_cut hh hz, mem_cut hg hz]
    constructor
    · rintro ⟨hn,hv⟩
      by_cases hdv : p ∣ n
      · obtain ⟨t,rfl⟩ := hdv
        exact Or.inr ⟨t, ⟨(by by_contra! hz; simp_all), hd t ▸ hv⟩,rfl⟩
      · exact Or.inl ⟨⟨hn, hu n hdv ▸ hv⟩,hdv⟩
    · rintro (⟨⟨hn,hv⟩,hdv⟩ | ⟨t,⟨ht,hv⟩,rfl⟩)
      · exact ⟨hn, hu n hdv ▸ hv⟩
      · exact ⟨Nat.mul_pos hp ht, hd t ▸ hv⟩
  rw [he, Finset.card_union_of_disjoint, Finset.card_image_of_injective]
  · exact fun _ _ q => Nat.eq_of_mul_eq_mul_left hp q
  · apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hy
    exact (Finset.mem_filter.mp hx).2 (dvd_mul_right p t)

lemma grows_scale {f : ℕ → ℕ} (hf : ∀ n, n ≤ f n) {a : ℕ} (ha : 0 < a) :
    ∀ n, n ≤ a*f n := fun n => (hf n).trans (Nat.le_mul_of_pos_left _ ha)

lemma grows_layer {p : ℕ} {f : ℕ → ℕ} (hf : ∀ n, n ≤ f n) (k : ℕ)
    {a : ℕ} (ha : 0 < a) : ∀ n, n ≤ layer p f k a n := fun n =>
  (Nat.le_mul_of_pos_left _ ha).trans (layer_grows hf k a n)

lemma layer_recurrence {p : ℕ} (hp : 0 < p) {f : ℕ → ℕ} (hf : ∀ n, n ≤ f n)
    (hs : ∀ n, f (p*n) = p*f n) (k m z a : ℕ) (hz : 0 < z) (ha : 0 < a) :
    (cut (layer p f (k+1) a) m z).card + (cut f m (z*(a*p))).card =
    (cut f m (z*a)).card + (cut (layer p f k (p*a+1)) m z).card := by
  have h₁ := card_split hp (grows_layer (p := p) hf (k+1) ha)
    (grows_layer (p := p) hf k (Nat.succ_pos (p*a))) (grows_scale hf ha)
    (fun n => by simp [layer,Nat.mul_div_cancel_left _ hp])
    (fun n ht => by simp [layer,ht]) m z hz
  have h₂ := card_split hp (grows_scale hf ha) (grows_scale hf (Nat.mul_pos ha hp))
    (grows_scale hf ha) (fun n => by rw [hs]; simp only [Nat.mul_assoc])
    (fun _ _ => rfl) m z hz
  simp only [cut_mul] at h₁ h₂
  simp only [Nat.succ_eq_add_one] at h₁
  omega

def deviation (f : ℕ → ℕ) (c : ℚ) (m z : ℕ) : ℚ :=
  2*((cut f m z).card - c*m/z)+1

def Controlled (f : ℕ → ℕ) (c e : ℚ) : Prop :=
  ∀ m z : ℕ, 0 < z → |deviation f c m z| ≤ e

lemma base_control : Controlled id 1 1 := by
  intro m z hz
  have he : cut id m z = Icc 1 (m/z) := by
    ext n
    rw [mem_cut (f := id) (fun _ => le_rfl) hz, Finset.mem_Icc, Nat.le_div_iff_mul_le hz]
    simp [Nat.mul_comm]
    omega
  have hu : (((m/z : ℕ) : ℚ) * z) ≤ m := by exact_mod_cast Nat.div_mul_le_self m z
  have hl : (m : ℚ) < (((m/z : ℕ) : ℚ)+1)*z := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul hz).mp (Nat.lt_succ_self (m/z))
  have hz' : (0 : ℚ) < z := by exact_mod_cast hz
  have hu' := (le_div_iff₀ hz').mpr hu
  have hl' := (div_lt_iff₀ hz').mpr hl
  rw [deviation, he, Nat.card_Icc]
  simp only [Nat.add_sub_cancel,one_mul]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def coefficient (p : ℕ) : ℕ → ℕ → ℚ
  | 0,a => 1/(a : ℚ)
  | k+1,a => 1/(a : ℚ) - 1/((a : ℚ)*p) + coefficient p k (p*a+1)

lemma layer_control {p : ℕ} (hp : 0 < p) {f : ℕ → ℕ} (hf : ∀ n, n ≤ f n)
    (hs : ∀ n, f (p*n) = p*f n) {c e : ℚ} (h : Controlled f c e)
    (k a : ℕ) (ha : 0 < a) :
    Controlled (layer p f k a) (c*coefficient p k a) ((2*(k : ℚ)+1)*e) := by
  induction k generalizing a with
  | zero =>
    intro m z hz
    have h₀ := h m (z*a) (Nat.mul_pos hz ha)
    unfold deviation at *
    change |2*((cut (fun n => a*f n) m z).card - (c*(1/a))*m/z)+1| ≤ _
    rw [cut_mul]
    push_cast at h₀ ⊢
    rw [show c*(1/(a:ℚ))*(m:ℚ)/(z:ℚ) = c*m/((z:ℚ)*a) by ring]
    simpa using h₀
  | succ k ih =>
    intro m z hz
    have hr : (((cut (layer p f (k+1) a) m z).card : ℚ) +
        (cut f m (z*(a*p))).card) =
        (cut f m (z*a)).card + (cut (layer p f k (p*a+1)) m z).card := by
      exact_mod_cast layer_recurrence hp hf hs k m z a hz ha
    have hi := ih (p*a+1) (Nat.succ_pos _) m z hz
    have h₁ := h m (z*a) (Nat.mul_pos hz ha)
    have h₂ := h m (z*(a*p)) (Nat.mul_pos hz (Nat.mul_pos ha hp))
    have hd : deviation (layer p f (k+1) a) (c*coefficient p (k+1) a) m z =
        deviation f c m (z*a) - deviation f c m (z*(a*p)) +
        deviation (layer p f k (p*a+1)) (c*coefficient p k (p*a+1)) m z := by
      simp only [deviation,coefficient,Nat.cast_mul]
      rw [show ((cut (layer p f (k+1) a) m z).card : ℚ) =
        (cut f m (z*a)).card + (cut (layer p f k (p*a+1)) m z).card -
        (cut f m (z*(a*p))).card by linarith]
      ring
    rw [hd]
    calc
      _ ≤ |deviation f c m (z*a) - deviation f c m (z*(a*p))| +
          |deviation (layer p f k (p*a+1)) (c*coefficient p k (p*a+1)) m z| :=
        abs_add_le _ _
      _ ≤ (|deviation f c m (z*a)| + |deviation f c m (z*(a*p))|) +
          |deviation (layer p f k (p*a+1)) (c*coefficient p k (p*a+1)) m z| := by
        gcongr
        exact abs_sub _ _
      _ ≤ (e+e) + ((2*(k : ℚ)+1)*e) := add_le_add (add_le_add h₁ h₂) hi
      _ = _ := by push_cast; ring

def modulus : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p,k)::l => p^k * modulus l

def valid : List (ℕ × ℕ) → Bool
  | [] => true
  | (p,_)::l => decide (p.Prime ∧ p.Coprime (modulus l)) && valid l

def cost : List (ℕ × ℕ) → ℕ → ℕ
  | [] => id
  | (p,k)::l => layer p (cost l) k 1

def slope : List (ℕ × ℕ) → ℚ
  | [] => 1
  | (p,k)::l => slope l * coefficient p k 1

def errorBound : List (ℕ × ℕ) → ℚ
  | [] => 1
  | (_,k)::l => (2*(k : ℚ)+1) * errorBound l

lemma cap_correct (l : List (ℕ × ℕ)) (hv : valid l = true) :
    Represents (modulus l) (cost l) ∧ Controlled (cost l) (slope l) (errorBound l) := by
  induction l with
  | nil => exact ⟨base_rep,base_control⟩
  | cons pk l ih =>
    rcases pk with ⟨p,k⟩
    simp only [valid, Bool.and_eq_true,decide_eq_true_eq] at hv
    obtain ⟨⟨hp,hm⟩,hl⟩ := hv
    obtain ⟨hr,hc⟩ := ih hl
    exact ⟨layer_rep hr hp hm k,layer_control hp.pos hr.grows (hr.scaled p hm) hc k 1 Nat.one_pos⟩

lemma cap_upper (l : List (ℕ × ℕ)) (hv : valid l = true) (m : ℕ) :
    (countSigmaLe m : ℚ) ≤ slope l*m + (errorBound l-1)/2 := by
  obtain ⟨hr,hc⟩ := cap_correct l hv
  have hc' := (abs_le.mp (hc m 1 Nat.one_pos)).2
  simp only [deviation,Nat.cast_one,div_one] at hc'
  have hs : ((Icc 1 m).filter (fun n => ArithmeticFunction.sigma 1 n ≤ m)) ⊆
      cut (cost l) m 1 := by
    intro n hn
    obtain ⟨hn,hs⟩ := Finset.mem_filter.mp hn
    apply (mem_cut hr.grows Nat.one_pos).mpr
    have hpos : 0 < n := (Finset.mem_Icc.mp hn).1
    exact ⟨hpos, by simpa only [one_mul] using (rep_sigma hr hpos).trans hs⟩
  have hcard : (countSigmaLe m : ℚ) ≤ (cut (cost l) m 1).card := by
    exact_mod_cast Finset.card_le_card hs
  linarith

lemma integral_upper (l : List (ℕ × ℕ)) (hv : valid l = true)
    (A B E : ℕ) (hB : 0 < B)
    (hc : slope l ≤ (A : ℚ)/B) (he : (errorBound l-1)/2 ≤ (E : ℚ))
    (m : ℕ) : B*countSigmaLe m ≤ A*m + B*E := by
  have hs := cap_upper l hv m
  have hq : (0 : ℚ) < B := by exact_mod_cast hB
  have hb : (countSigmaLe m : ℚ) ≤ (A : ℚ)/B*m + E :=
    hs.trans (add_le_add (mul_le_mul_of_nonneg_right hc (by positivity)) he)
  have ha := mul_le_mul_of_nonneg_left hb hq.le
  rw [mul_add, ← mul_assoc, show (B : ℚ)*(A/B) = A by field_simp] at ha
  exact_mod_cast ha

lemma upper_large (m : ℕ) :
    1000000*countSigmaLe m ≤ 681801*m + 15592000000 := by
  apply integral_upper [(2,5),(3,3),(5,2),(7,1),(11,1),(13,1),(17,1)] (by decide +kernel)
    681801 1000000 15592 (by decide) (by decide +kernel) (by decide +kernel)

end PreimageEstimate

/- Compute the initial segment exactly. Multiplicities and distinct values contribute separately to the equality test. -/
namespace OMA.FiniteSigma
open OMA.S_oeis_a202277

def trial (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => n
  | t+1, k =>
    if n < k*k then n else if n % k = 0 then k else trial n t (k+2)

lemma trial_eq (n t k : ℕ) (hk : 2 ≤ k) (ht : n < t+k) :
    trial n t k = Nat.minFacAux n k := by
  induction t generalizing k with
  | zero =>
    rw [trial, Nat.minFacAux]
    have : n < k*k := by nlinarith
    simp [this]
  | succ t ih =>
    rw [trial, Nat.minFacAux]
    by_cases h : n < k*k
    · simp [h]
    · simp only [h, if_false, Nat.dvd_iff_mod_eq_zero]
      split
      · rfl
      · apply ih <;> omega

def wheelGate : ℕ := 36362187312343308237908191978622497844074801684595067807218795663968119832564672550353604998289613062149318532287769329350456815925726000644523337334285978306103163294146384971986648048091326497552386466930424881860855684345291680413833226169665212441092813294256787492335190489473168179200000000000000000000000000000000000000000000

lemma gate_factor : wheelGate = Nat.factorial 181 := by decide +kernel

lemma gate_prime {n : ℕ} (hpos : 1 < n) (hb : n ≤ 32768) (hc : n.gcd wheelGate = 1) : n.Prime := by
  have hv : 181 < n.minFac :=
    (Nat.coprime_factorial_iff (by omega : n ≠ 1)).mp (by simpa [Nat.Coprime, ← gate_factor] using hc)
  by_contra hn
  have ht := Nat.minFac_sq_le_self (by omega : 0 < n) hn
  have hl := Nat.mul_self_le_mul_self (by omega : 182 ≤ n.minFac)
  nlinarith

def factorBase (n : ℕ) : ℕ :=
  if n % 2 = 0 then 2 else
  if n ≤ 32768 ∧ n.gcd wheelGate = 1 then n else trial n n 3

lemma factorBase_eq (n : ℕ) : factorBase n = n.minFac := by
  by_cases hh : n % 2 = 0
  · simp [factorBase, Nat.minFac, Nat.dvd_iff_mod_eq_zero, hh]
  by_cases hc : n ≤ 32768 ∧ n.gcd wheelGate = 1
  · rw [factorBase, if_neg hh, if_pos hc]
    by_cases hp : 1 < n
    · exact (gate_prime hp hc.1 hc.2).minFac_eq.symm
    · interval_cases n <;> simp_all
  · simp [factorBase, Nat.minFac, Nat.dvd_iff_mod_eq_zero, hh,hc,trial_eq n n 3 (by decide) (by omega)]

def geo (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => p * geo p k + 1

lemma geo_eq (p k : ℕ) : geo p k = ∑ i ∈ Finset.range (k+1), p^i := by
  induction k with
  | zero => simp [geo]
  | succ k ih =>
    rw [geo, ih, Finset.mul_sum, Finset.sum_range_succ' (fun i => p^i) (k+1)]
    simp only [pow_succ', pow_zero]

def stripPower (p : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0,n => (n,1)
  | t+1,n => if n%p=0 then
      let r := stripPower p t (n/p)
      (r.1, p*r.2+1)
    else (n,1)

lemma stripPower_spec {p : ℕ} (hp : p.Prime) (t n : ℕ) (hn : 0<n) (ht : n ≤ t+1) :
    ∃ e, n = p^e*(stripPower p t n).1 ∧ ¬p ∣ (stripPower p t n).1 ∧
      (stripPower p t n).2 = geo p e := by
  induction t generalizing n with
  | zero =>
    have he : n=1 := by omega
    subst n
    exact ⟨0,by simp [stripPower],hp.not_dvd_one,rfl⟩
  | succ t ih =>
    by_cases h : p ∣ n
    · have hlt := Nat.div_lt_self hn hp.one_lt
      have hpos : 0 < n/p := Nat.div_pos (Nat.le_of_dvd hn h) hp.pos
      obtain ⟨e,he,ha,hb⟩ := ih (n/p) hpos (by omega)
      rw [stripPower,if_pos (Nat.mod_eq_zero_of_dvd h)]
      refine ⟨e+1,?_,ha,?_⟩
      · calc
          n = p*(n/p) := (Nat.mul_div_cancel' h).symm
          _ = p*(p^e*(stripPower p t (n/p)).1) := congrArg (p*·) he
          _ = _ := by simp [pow_succ']; ac_rfl
      · simp [hb,geo]
    · rw [stripPower,if_neg (fun hh => h (Nat.dvd_of_mod_eq_zero hh))]
      exact ⟨0,by simp,h,rfl⟩

def sigmaFastAux : ℕ → ℕ → ℕ
  | 0,n => n
  | t+1,n =>
    if n<2 then n else
    let p := factorBase n
    if p=n then n+1 else
    let r := stripPower p n n
    r.2 * sigmaFastAux t r.1

lemma sigmaFast_spec (t n : ℕ) (ht : n ≤ t+1) :
    sigmaFastAux t n = ArithmeticFunction.sigma 1 n := by
  induction t generalizing n with
  | zero =>
    interval_cases n <;> simp [sigmaFastAux,ArithmeticFunction.sigma_one]
  | succ t ih =>
    by_cases hn : n<2
    · interval_cases n <;> simp [sigmaFastAux,ArithmeticFunction.sigma_one]
    rw [sigmaFastAux,if_neg hn]
    let p := factorBase n
    have hp : p.Prime := by rw [show p = n.minFac from factorBase_eq n]; exact Nat.minFac_prime (by omega)
    change (if p=n then n+1 else _) = _
    by_cases heq : p=n
    · rw [if_pos heq]
      have hprime : n.Prime := heq ▸ hp
      have hs := ArithmeticFunction.sigma_one_apply_prime_pow (i:=1) hprime
      simpa [Finset.sum_range_succ,Nat.add_comm] using hs.symm
    rw [if_neg heq]
    let r := stripPower p n n
    change r.2 * sigmaFastAux t r.1 = _
    obtain ⟨e,he,ha,hb⟩ := stripPower_spec hp n n (by omega) (by omega)
    change n=p^e*r.1 at he
    change ¬p ∣ r.1 at ha
    change r.2=geo p e at hb
    have hd : p ∣ n := by rw [show p = n.minFac from factorBase_eq n]; exact Nat.minFac_dvd n
    have hepos : 0<e := by
      by_contra! hz
      have : e=0 := by omega
      simp [this] at he
      exact ha (he ▸ hd)
    have e2 : 1<p^e := one_lt_pow₀ hp.one_lt (by omega)
    have hr : r.1 < n := by
      have : 0<r.1 := by by_contra! hh; simp [show r.1=0 by omega] at he; omega
      nlinarith
    have hcop : Nat.Coprime (p^e) r.1 := (hp.coprime_iff_not_dvd.mpr ha).pow_left _
    rw [ih _ (by omega),hb,geo_eq, ← ArithmeticFunction.sigma_one_apply_prime_pow hp,
      ← ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop, ← he]

def fastSigma (n : ℕ) := sigmaFastAux n n

lemma fastSigma_eq (n : ℕ) : fastSigma n = ArithmeticFunction.sigma 1 n :=
  sigmaFast_spec n n (by omega)
def mass (xs : List ℕ) := xs.length + xs.toFinset.card

def through (xs : List ℕ) (m : ℕ) := xs.filter fun x => decide (x ≤ m)

def leftOf (xs : List ℕ) (t : ℕ) := xs.filter fun x => decide (x < t)

def fromAt (xs : List ℕ) (t : ℕ) := xs.filter fun x => !(decide (x < t))

lemma mass_cut (xs : List ℕ) (t : ℕ) : mass xs = mass (leftOf xs t) + mass (fromAt xs t) := by
  have hp := List.filter_append_perm (fun x : ℕ => decide (x < t)) xs
  change (leftOf xs t ++ fromAt xs t).Perm xs at hp
  have hd : Disjoint (leftOf xs t).toFinset (fromAt xs t).toFinset := by
    simp only [Finset.disjoint_left, List.mem_toFinset, leftOf, fromAt, List.mem_filter,
      decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    grind
  have hlen := hp.length_eq
  have hcard := congrArg Finset.card (List.toFinset_eq_of_perm _ _ hp)
  rw [List.toFinset_append, Finset.card_union_of_disjoint hd] at hcard
  simp only [List.length_append] at hlen
  unfold mass
  omega

lemma mass_lo (xs : List ℕ) {m t : ℕ} (h : m < t) :
    mass (through xs m) = mass (through (leftOf xs t) m) := by
  congr 1
  unfold through leftOf
  rw [List.filter_filter]
  apply List.filter_congr
  intro x _
  by_cases hx : x ≤ m
  · simp [hx, lt_of_le_of_lt hx h]
  · simp [hx]

lemma mass_hi (xs : List ℕ) {m t : ℕ} (h : t ≤ m) :
    mass (through xs m) = mass (leftOf xs t) + mass (through (fromAt xs t) m) := by
  rw [mass_cut (through xs m) t]
  congr 2
  · unfold leftOf through
    rw [List.filter_filter]
    apply List.filter_congr
    intro x _
    by_cases hx : x < t
    · simp [hx, le_trans hx.le h]
    · simp [hx]
  · unfold fromAt through
    simp [Bool.and_comm]

def scan : ℕ → ℕ → ℕ → List ℕ → ℕ × List ℕ
  | 0, lo, j, xs =>
    let k := j + xs.length + if xs.isEmpty then 0 else 1
    (k, if lo = k then [lo] else [])
  | d+1, lo, j, xs =>
    let mid := lo + 2^d
    let a := scan d lo j (leftOf xs mid)
    let b := scan d mid a.1 (fromAt xs mid)
    (b.1, a.2 ++ b.2)

lemma scan_spec (d lo j : ℕ) (xs : List ℕ)
    (hx : ∀ x ∈ xs, lo ≤ x ∧ x < lo + 2^d) :
    (scan d lo j xs).1 = j + mass xs ∧
      ∀ m, m ∈ (scan d lo j xs).2 ↔
        lo ≤ m ∧ m < lo + 2^d ∧ m = j + mass (through xs m) := by
  induction d generalizing lo j xs with
  | zero =>
    have he : ∀ x ∈ xs, x = lo := by
      intro x h
      obtain ⟨h₁,h₂⟩ := hx x h
      simp only [pow_zero] at h₂
      omega
    have hc : xs.toFinset.card = (if xs.isEmpty then 0 else 1) := by
      cases xs with
      | nil => simp
      | cons a ys =>
        have hs : (a::ys).toFinset = {lo} := by
          ext x
          simp only [List.mem_toFinset, Finset.mem_singleton]
          constructor
          · exact he x
          · rintro rfl
            rw [← he a (by simp)]
            simp
        simp [hs]
    have hm : j + xs.length + (if xs.isEmpty then 0 else 1) = j + mass xs := by
      simp [mass, hc, Nat.add_assoc]
    simp only [scan, hm, pow_zero, true_and]
    intro m
    by_cases h : lo = j + mass xs
    · simp only [h, if_true, List.mem_singleton]
      constructor
      · rintro rfl
        have hf : through xs (j + mass xs) = xs := by
          apply List.filter_eq_self.mpr
          intro a ha
          simp [he a ha, h]
        simp [hf]
      · rintro ⟨h₁,h₂,_⟩
        omega
    · simp only [if_neg h, List.not_mem_nil, false_iff, not_and]
      intro h₁ h₂
      have heq : m = lo := by omega
      have hf : through xs m = xs := by
        apply List.filter_eq_self.mpr
        intro a ha
        simp [he a ha, heq]
      rw [hf, heq]
      exact h
  | succ d ih =>
    let t := lo+2^d
    have ht : lo+2^(d+1) = t + 2^d := by simp [t, pow_succ, Nat.mul_two, Nat.add_assoc]
    have ha := ih lo j (leftOf xs t) (by
      intro x hx'
      obtain ⟨h₁,h₂⟩ := List.mem_filter.mp hx'
      exact ⟨(hx x h₁).1, of_decide_eq_true h₂⟩)
    have hb := ih t (scan d lo j (leftOf xs t)).1 (fromAt xs t) (by
      intro x hx'
      obtain ⟨h₁,h₂⟩ := List.mem_filter.mp hx'
      have h₃ := (hx x h₁).2
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at h₂
      exact ⟨h₂, ht ▸ h₃⟩)
    change (scan d t (scan d lo j (leftOf xs t)).1 (fromAt xs t)).1 = _ ∧
      ∀ m, m ∈ (scan d lo j (leftOf xs t)).2 ++
        (scan d t (scan d lo j (leftOf xs t)).1 (fromAt xs t)).2 ↔ _
    constructor
    · rw [hb.1, ha.1, mass_cut xs t, Nat.add_assoc]
    · intro m
      rw [List.mem_append, ha.2, hb.2, ha.1, ht]
      by_cases h : m < t
      · rw [mass_lo xs h]
        dsimp only [t] at *
        omega
      · rw [mass_hi xs (by omega : t ≤ m)]
        dsimp only [t] at *
        omega


lemma input_le_sigma {n : ℕ} (hn : 0 < n) : n ≤ ArithmeticFunction.sigma 1 n := by
  rw [ArithmeticFunction.sigma_one_apply]
  exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self n hn.ne')

def entries (n : ℕ) := (List.range' 1 n).map fastSigma

lemma range_mem (n x : ℕ) : x ∈ List.range' 1 n ↔ 0 < x ∧ x ≤ n := by
  rw [← List.mem_toFinset, List.toFinset_range'_1_1, Finset.mem_Icc]
  omega

lemma through_entries {m n : ℕ} (hm : m ≤ n) :
    countSigmaLe m = (through (entries n) m).length ∧
    countNonSigma m + (through (entries n) m).toFinset.card = m := by
  classical
  constructor
  · have hset :
        (Finset.Icc 1 m).filter (fun x => ArithmeticFunction.sigma 1 x ≤ m) =
        (Finset.Icc 1 n).filter (fun x => fastSigma x ≤ m) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Icc, fastSigma_eq]
      constructor
      · rintro ⟨⟨hx,hh⟩,hs⟩
        exact ⟨⟨hx,hh.trans hm⟩,hs⟩
      · rintro ⟨⟨hx,_⟩,hs⟩
        exact ⟨⟨hx,(input_le_sigma hx).trans hs⟩,hs⟩
    rw [countSigmaLe, hset, ← List.toFinset_range'_1_1]
    rw [List.Nodup.card_eq_countP (by simp [List.nodup_range'])]
    simp [through, entries, List.filter_map, List.countP_eq_length_filter, Function.comp_def]
  · have hset :
        (Finset.Icc 1 m).filter (fun y => ∃ x : ℕ, 0 < x ∧ ArithmeticFunction.sigma 1 x = y) =
        (through (entries n) m).toFinset := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_Icc, List.mem_toFinset, through, entries,
        List.mem_filter, decide_eq_true_eq, List.mem_map, range_mem, fastSigma_eq]
      constructor
      · rintro ⟨⟨_,hy⟩,x,hx,rfl⟩
        exact ⟨⟨x,⟨hx,((input_le_sigma hx).trans hy).trans hm⟩,rfl⟩,hy⟩
      · rintro ⟨⟨x,⟨hx,_⟩,rfl⟩,hy⟩
        exact ⟨⟨hx.trans_le (input_le_sigma hx),hy⟩,x,hx,rfl⟩
    have hc := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 m)
      (fun y => ∃ x : ℕ, 0 < x ∧ ArithmeticFunction.sigma 1 x = y)
    rw [hset, ← countNonSigma] at hc
    simpa [Nat.add_comm] using hc

lemma hits_full {d m N : ℕ} (hm : m ≤ 2^d) (hN : 2^d ≤ N) :
    m ∈ (scan d 1 0 (through (entries N) (2^d))).2 ↔ m ∈ S := by
  have hb : ∀ y ∈ through (entries N) (2^d), 1 ≤ y ∧ y < 1 + 2^d := by
    intro y hy
    simp only [through, entries, List.mem_filter, List.mem_map, range_mem,
      decide_eq_true_eq, fastSigma_eq] at hy
    obtain ⟨⟨x,⟨hx,_⟩,rfl⟩,hy⟩ := hy
    have := input_le_sigma hx
    omega
  rw [(scan_spec d 1 0 _ hb).2]
  have hf : through (through (entries N) (2 ^ d)) m = through (entries N) m := by
    unfold through
    rw [List.filter_filter]
    apply List.filter_congr
    intro x _
    by_cases h : x ≤ m
    · simp [h, h.trans hm]
    · simp [h]
  obtain ⟨h₁,h₂⟩ := through_entries (hm.trans hN)
  rw [hf]
  change _ ↔ 0 < m ∧ countSigmaLe m = countNonSigma m
  dsimp [mass]
  omega

def missing (n : ℕ) : ℕ := by
  classical
  exact (((Finset.Icc 1 n).filter (fun y => 6 ∣ y ∨ 8 ∣ y)) \
    (((Finset.Icc 1 n).image (ArithmeticFunction.sigma 1)) ∩ Finset.Icc 1 n)).card

def flags (n bits : ℕ) : List ℕ :=
  (List.range' 1 n).filter fun y => decide (6 ∣ y ∨ 8 ∣ y) && bits.testBit y

lemma missing_certificate (n bits k : ℕ) (hc : k ≤ (flags n bits).length)
    (hv : (entries n).all (fun y => !(bits.testBit y)) = true) :
    k ≤ missing n := by
  classical
  have hd : (flags n bits).Nodup := (List.nodup_range' (s := 1) (n := n) 1).filter _
  rw [← List.toFinset_card_of_nodup hd] at hc
  apply hc.trans (Finset.card_le_card _)
  intro y hy
  simp only [flags, List.mem_toFinset, List.mem_filter, range_mem, Bool.and_eq_true,
    decide_eq_true_eq] at hy
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hy.1, hy.2.1⟩, ?_⟩
  rintro hmem
  obtain ⟨x,hx,hx'⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hmem).1
  have hxn := Finset.mem_Icc.mp hx
  have hmem : y ∈ entries n := by
    apply List.mem_map.mpr
    exact ⟨x, (range_mem ..).mpr hxn, (fastSigma_eq x).trans hx'⟩
  have := List.all_eq_true.mp hv y hmem
  simp [hy.2.2] at this
/- Each set bit names a value that the finite divisor-sum table must leave out. The certificate also checks how many lie in the base cover. -/
def gapMask32768 : ℕ := 0x41140011000040100040000040040010100010140010100001000000140000040000040001140000100000040051100000040010140000000000140051100051000040000001000040140050000011000050140050000010040040140010040050000040100041040050140050140050040000140001000010140011140000040011000050040050041010040010040000100050040040000041000010040011000001140010140050100050100000100010040000000010100040100040000010100010000050040040040001100050140011040010040040000000040000000011101050140011000000001040140040100010041000100011040050040010040000000050100040040010140001100050001010100041100010040050040001140010041001000051000040100050000050001010000041040051041010000000140000040010140011040011040050040051000040040050041010040000140001000051140000001000000000140040001010140010000050100010100041000040000010040010040040000010141000000041101000040050001040100050040040040050041000000051000011040050140010040050140000040040000000140000041000100041100040140010000001140010040000000010040000100010040040000010001010000011000040040050140051000001040041000010040010040001040040100050100011000050100040140051040011100010040000140050000040040010100000000010140001000050140010000000000040100040000001040051140010140010100001040050040010000011000050100001040050000000040000040050000041000010100041100010040001100040000010040010000050140010040001100050000000140011000011100011140010040051100000040050040000040051140041140050000050000041100040000050041010100000040000000000100000100050040051040010100040140051000011000010000010100010040000141010000050000010100040040010040050000011100001000050140001100001041000140001040000040010140040100050100000000000000050000010000010000050000000140000100010040010040001100050000000100010000041100040040050000000040010040050100001101010040000140050040000100011040050040010100000040050100000000010100051000050041000040001000000040041040010040010000041000050100040000010040050000051101040040051041000100011100000000010040010100011100040100041000000040010040040000010100000000050040041100010040050140041001010100011100050100010040041000050040011040000040040000050100040000001140050041050100040040050040010140011000000040000000040000011040010000050040000000000140000000050000041000040000040040011100011100010040041000010040010140001140050000000100040040010001010040010040041000050140000000010000050140000100010000050141000000050100040000011040051100010000040100001001000040010100010040010140011000050000011000050000040140000040001100050100010041040000001000010140010000051000000100051140000000040040010040050000000100010100041141010000010000040001040040011000040140010040001100051000000140010000000100040000041040050000040000050000040000050140010100051000040100040000010040010040000000050000000040011100040040010040050100001040040140050001010040050000000040000040000100010040040040010000000140050100000000011100001100050040040100001140040140001000000100040100010000050000040100050000050000010140040100051100010040050100010140050000001040000100001000050040040000010040011000010100010040000140041000040140000040010001010100000040050140050140000040040101051000051100050100010000040040000001040040011000011000010000041040010000001100010040040000000140000140040041000100011040050000050040001000051000010000001000001040000100010040010100000000050040000100050040000000050001010040011100040040050000001000010100010000010040040100050000001000010001010140050000040100050040040000010100000041040040050040010000010000050040000100040000000100011000040100001100040140010040040000000040050000011040010040010100041100041100040140011000011040010000010040010000000040000040040040011040040040050100010000050000000040050000001100011040000140050001000040010000010040050141001100050000011140001000050040000000000140050100050000010000001000010140011000011000050140051000040000050141010140011000001100011100040040000000000100040000040000000140010100010040001040011000010040051040000100010000000140051041001040010100041000010040000140050100000000001100040040010000010140050000000000010000041000010040040040051000050000050140000000010140000000010040000100011040050000040100001000010140010040010100001100000040000100001040040040011000010100011100050140050000001000011040000000010141000140040040000000000000010140051040000000050140040140010000041100010040051100011001000100010000001100000040010100040000010140001000041040011000000040050140000000011040000100050041051000001000000100050000010040010040050000050100000140011040050000000100010040050100050000011100040000010040001000010000040041011000000040000140040040050100000040050040010100000000010000041001000140010100041140010000001000011040050040011000051000001000040000050000010140050040001100050040000140010040040140000000010000010040011040051140000000010040000101010000001100050100040140010001040000010040001000000000000000010000050040000000010000051040010040050100041040010000001100050040040040001100010000050100051000051000040140010000001140050040000040001000010040000000010040001140000100050040010040010000040000010040040040010100050000050000040000050140010000011040000140011040040000001040010040050000000140040100051040011000040100050040000040011100010000050100001000001140040000010040050140000000040000040101050000050100000000000140010100010040010100001140050000050100000040050100040100011000040040050040050000010100000140011040050000040141000000011000000100010100040141000000040040050001010040011140041000050040001000001000010040011000011000010000040040050000001040010040001040010000010100050001000040000100010000050000001100010040001040010000040000000040040040040100050040000000050000050000010040000040000100011000041040011140000141050140040040010140000140010040000000041100000140011000011140050100001000050040000100000040050000000000050000050101040000050040040100050040010100010000000040001000000140010040010040050000000000050040041140000000010100051000000140050140050040010000001000010000000000011000040100050040000000050000000040050000001100010040000100010000000001000000011000011040041040050141000100040000040140010040000100050100040040010000001000050000041040051140000000010040040100001100050040050040010001010000040000000000001100051041050040000000040100010140010000010000040040010040000000010100010040040000040040050100010000050100001000040040011140001000040000040000000040050000050000010100001100010040010000011000040040011140040000000140010040050040040000010100050100010000040040001041010040010100010140050140041000040000010140050040040100040100040040010101000040010000010000010140000140050040000001001040010040000040010100050000001000011100000000010040000040000100010140010000001000000001000000050040000100010000050100011000000000010100001040010100040000050040011000010000040140041000010000041100000000051001000000010040011100010040040100050001040000010100010000050040001140011040040100010040040000010040040000011000050000010000041101010040000000010040010100041140040000050000000000050040000040011000000100010140051100041000000040010001000100010040001000050000000140010040050000000100040140041000010040050100040040010040001040010100000041000000001000010040011040010100010000050040011000000000040040000000000040050140050000050000001000010000051000010000040000010000000000041101010000050000001000000040041140011000000000010040040000010040010040050100000000000000040040010000000100000000050040011000000100050140011000051040000100010000000100001000010000011001010000010000040001050140040000010040050000011000040140010040000000050000000040000040011000010040000140000000000140050100010000010140001000050040001140000000040000050000011000051100050000010100001000010040010000000040040000051040000000011100010040040000001000050040040040010000000040010000010040010000000100050100011000001000000100010000000100000040001000011001000140010040000000010140010100050000000000001000040100010000010000050000000040050100000000050041051000010100000040000040010000010100000040050000000040010040050000000000040040010040000040010100001000050000040000010000000040041000001100010100010140050000000000010040051000010040000000050040010000000100010040050040001140010000000000011000040000000040050000011100010100050000000000000040000100010000000140011000040040010000000040050000000000010040000100010000000000001000000040010000010000010000000000010000000000010000050000000000010000


def joint (N d bits : ℕ) : Bool × List ℕ :=
  let v := entries N
  (v.all (fun y => !(bits.testBit y)), (scan d 1 0 (through v (2^d))).2)

lemma joint_valid {N d bits : ℕ} {xs : List ℕ} (h : joint N d bits = (true,xs)) :
    (entries N).all (fun y => !(bits.testBit y)) = true := by
  exact congrArg (fun z : Bool × List ℕ => z.1) h

lemma joint_solutions {N d bits : ℕ} {xs : List ℕ} (h : joint N d bits = (true,xs)) :
    (scan d 1 0 (through (entries N) (2^d))).2 = xs := by
  exact congrArg (fun z : Bool × List ℕ => z.2) h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma joint_checked : joint 32768 14 gapMask32768 =
    (true, [2,537,639,647,653,655,657,661,663,672,674,684,686]) := by decide +kernel

lemma gapMask_valid : (entries 32768).all (fun y => !(gapMask32768.testBit y)) = true :=
  joint_valid (N:=32768) (d:=14) (bits:=gapMask32768) joint_checked
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma holes_32768 : 2683 ≤ missing 32768 := by
  apply missing_certificate (bits := gapMask32768)
  · decide +kernel
  · exact gapMask_valid


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma holes_16384 : 1260 ≤ missing 16384 := by
  apply missing_certificate (bits := gapMask32768)
  · decide +kernel
  · apply List.all_eq_true.mpr
    intro y hy
    apply List.all_eq_true.mp gapMask_valid
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact List.mem_map.mpr ⟨x, (range_mem ..).mpr
      ⟨((range_mem ..).mp hx).1, le_trans ((range_mem ..).mp hx).2 (by decide)⟩, rfl⟩


lemma small_cases (m : ℕ) (hm : m ≤ 16384) :
    m ∈ S ↔ m ∈ ({2,537,639,647,653,655,657,661,663,672,674,684,686} : Set ℕ) := by
  have h := (hits_full (d:=14) (m:=m) (N:=32768) hm (by decide)).symm
  have he : (scan 14 1 0 (through (entries 32768) (2^14))).2 =
      [2,537,639,647,653,655,657,661,663,672,674,684,686] := joint_solutions (N:=32768) (d:=14) (bits:=gapMask32768) joint_checked
  rw [he] at h
  simpa only [List.mem_cons,List.not_mem_nil,or_false,Set.mem_insert_iff,Set.mem_singleton_iff] using h

end OMA.FiniteSigma

/- Encode sieved residue classes as bits, then certify upper bounds for their counts across the finite range. -/
namespace OMA.FiniteCore
open Finset OMA.A202277Images

def repBits (p count : ℕ) : ℕ :=
  ((1 <<< (p*count))-1) / ((1 <<< p)-1)

lemma repBits_eq (p c : ℕ) (hp : 0 < p) :
    repBits p c = ∑ i ∈ range c, (2:ℕ)^(p*i) := by
  have hpos : 1 < (2:ℕ)^p := Nat.one_lt_two_pow hp.ne'
  have h := geom_sum_mul_of_one_le hpos.le c
  rw [repBits]
  simp only [Nat.shiftLeft_eq, one_mul, pow_mul]
  rw [← h, Nat.mul_div_cancel _ (by omega)]

lemma repBits_test {p c i : ℕ} (hp : 0 < p) :
    (repBits p c).testBit i = true ↔ p ∣ i ∧ i / p < c := by
  let s := (range c).image (p*·)
  have hs : repBits p c = ∑ j ∈ s, (2:ℕ)^j := by
    rw [repBits_eq _ _ hp, Finset.sum_image]
    exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp h
  rw [hs, ← Nat.mem_bitIndices, ← List.mem_toFinset, toFinset_bitIndices_sum_two_pow]
  constructor
  · rintro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    simpa [Nat.mul_div_cancel_left _ hp] using And.intro (dvd_mul_right p j) (mem_range.mp hj)
  · rintro ⟨hd,hl⟩
    exact mem_image.mpr ⟨i/p,mem_range.mpr hl,Nat.mul_div_cancel' hd⟩

def words (ps : List ℕ) (N : ℕ) : ℕ :=
  match ps with
  | [] => (1 <<< (N+1))-1
  | p::qs =>
    let w := words qs N
    w ^^^ (w &&& repBits p (N/p+1))

lemma words_test {ps : List ℕ} (hps : ∀ p ∈ ps, 0 < p) (N i : ℕ) :
    (words ps N).testBit i = true ↔ i ≤ N ∧ ∀ p ∈ ps, ¬p ∣ i := by
  induction ps with
  | nil =>
    simp [words,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one]
  | cons p ps ih =>
    have hp := hps p (by simp)
    specialize ih (fun q hq => hps q (by simp [hq]))
    simp only [words, Nat.testBit_xor, Nat.testBit_and]
    have hrep := repBits_test (p:=p) (c:=N/p+1) (i:=i) hp
    by_cases hi : i ≤ N
    · have hu := Nat.div_le_div_right (c:=p) hi
      simp only [hi,true_and] at ih ⊢
      simp only [List.mem_cons, forall_eq_or_imp]
      cases h₁ : (words ps N).testBit i <;> cases h₂ : (repBits p (N/p+1)).testBit i <;>
        simp_all
    · have hw : (words ps N).testBit i = false := by simpa [hi] using ih
      simp [hw,hi]

def exceptionBits : List ℕ → ℕ
  | [] => 0
  | p::ps => if p%24 = 19 then (1 <<< p) ||| exceptionBits ps else exceptionBits ps

lemma exception_test (ps : List ℕ) (i : ℕ) :
    (exceptionBits ps).testBit i = true ↔ i ∈ ps ∧ i%24=19 := by
  induction ps with
  | nil => simp [exceptionBits]
  | cons p ps ih =>
    by_cases h : p%24=19
    · simp [exceptionBits,h,Nat.shiftLeft_eq,Nat.testBit_or,Nat.testBit_two_pow,ih]
      grind
    · simp [exceptionBits,h,ih]
      grind

def allBits (ps : List ℕ) (N : ℕ) :=
  words ps N ||| exceptionBits ps

def lane (ps : List ℕ) (N a x : ℕ) :=
  (((allBits ps N % (1 <<< (x+1))) >>> a) &&& repBits 24 (N/24+1))

lemma lane_test {ps : List ℕ} (hps : ∀ p ∈ ps, 0 < p) {x N a i : ℕ} (hx : x ≤ N) :
    (lane ps N a x).testBit i = true ↔
      24 ∣ i ∧ i+a ≤ x ∧ ((∀ p ∈ ps, ¬p ∣ i+a) ∨ (i+a ∈ ps ∧ (i+a)%24=19)) := by
  simp only [lane, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight,
    Nat.shiftLeft_eq, one_mul, Nat.testBit_mod_two_pow, allBits,Nat.testBit_or,
    Bool.or_eq_true, words_test hps, exception_test, repBits_test (by decide : 0<24)]
  rw [Nat.add_comm a i]
  by_cases h : i + a < x+1
  · have h₁ : i ≤ N := by omega
    have h₂ := Nat.div_le_div_right (c:=24) h₁
    simp [h, show i+a ≤ N by omega, show i+a ≤ x by omega, show i/24 < N/24+1 by omega]
    tauto
  · simp [h,show ¬ i+a ≤ x by omega]

def laneCount (ps : List ℕ) (N a x : ℕ) := (lane ps N a x) % 16777215

lemma lane_mod_eq (b : ℕ) (hb : ∀ i, b.testBit i = true → 24 ∣ i)
    (hc : b.bitIndices.toFinset.card < 16777215) :
    b % 16777215 = b.bitIndices.toFinset.card := by
  have he : ∀ i ∈ b.bitIndices.toFinset, Nat.ModEq 16777215 (2^i) 1 := by
    intro i hi
    obtain ⟨j,rfl⟩ := hb i (Nat.mem_bitIndices.mp (List.mem_toFinset.mp hi))
    rw [pow_mul]
    simpa using (show Nat.ModEq 16777215 ((2^24)^j) (1^j) from
      (by decide : Nat.ModEq 16777215 (2^24) 1).pow j)
  have ht := Nat.ModEq.sum (s:=b.bitIndices.toFinset) he
  simpa [Nat.ModEq,Nat.mod_eq_of_lt hc] using ht


def laneSet (ps : List ℕ) (N a x : ℕ) : Finset ℕ :=
  (lane ps N a x).bitIndices.toFinset.image (fun i => i+a)

lemma laneSet_mem {ps : List ℕ} (hps : ∀ p ∈ ps, 0 < p)
    {x N a y : ℕ} (hx : x ≤ N) (ha : a < 24) :
    y ∈ laneSet ps N a x ↔
      y%24=a ∧ y ≤ x ∧ ((∀ p ∈ ps, ¬p ∣ y) ∨ (y ∈ ps ∧ y%24=19)) := by
  constructor
  · intro hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    have hi' := (lane_test hps hx).mp (Nat.mem_bitIndices.mp (List.mem_toFinset.mp hi))
    obtain ⟨hd,hj,hh⟩ := hi'
    refine ⟨?_,hj,hh⟩
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt ha]
  · rintro ⟨hmod,hle,hok⟩
    have hdiv : 24 ∣ y-a := by omega
    have ha' : a ≤ y := by omega
    apply mem_image.mpr
    refine ⟨y-a,List.mem_toFinset.mpr (Nat.mem_bitIndices.mpr ?_),by omega⟩
    rw [lane_test hps hx, Nat.sub_add_cancel ha']
    exact ⟨hdiv,hle,hok⟩

lemma laneSet_card {ps : List ℕ} (hps : ∀ p ∈ ps, 0 < p)
    {x N a : ℕ} (hx : x ≤ N) (hN : N+1 < 16777215) :
    (laneSet ps N a x).card = laneCount ps N a x := by
  have hb : ∀ i, (lane ps N a x).testBit i = true → 24 ∣ i :=
    fun i hi => ((lane_test hps hx).mp hi).1
  have hs : (lane ps N a x).bitIndices.toFinset ⊆ range (N+1) := by
    intro i hi
    have h := ((lane_test hps hx).mp (Nat.mem_bitIndices.mp (List.mem_toFinset.mp hi))).2.1
    exact mem_range.mpr (by omega)
  have hc := card_le_card hs
  rw [card_range] at hc
  rw [laneSet, card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)]
  exact (lane_mod_eq _ hb (lt_of_le_of_lt hc hN)).symm

def rankAt (ps : List ℕ) (N x : ℕ) :=
  laneCount ps N 1 x + laneCount ps N 13 x + laneCount ps N 19 x +
    if 3 ≤ x then 1 else 0

lemma cand_le_rank {ps : List ℕ} (hps : ∀ p ∈ ps, 0 < p)
    {x N : ℕ} (hx : x ≤ N) (hN : N+1 < 16777215) :
    (boundedCandidates ps.toFinset x).card ≤ rankAt ps N x := by
  let A := laneSet ps N 1 x
  let B := laneSet ps N 13 x
  let C := laneSet ps N 19 x
  let T : Finset ℕ := if 3≤x then {3} else ∅
  have hs : boundedCandidates ps.toFinset x ⊆ A ∪ B ∪ C ∪ T := by
    intro y hy
    obtain ⟨hc,hyx⟩ := mem_inter.mp hy
    have hl := (mem_Icc.mp hyx).2
    simp only [candidates,mem_union] at hc
    simp only [mem_union]
    simp only [A,B,C, laneSet_mem hps hx (by decide : 1<24),
      laneSet_mem hps hx (by decide : 13<24), laneSet_mem hps hx (by decide : 19<24)]
    rcases hc with h | h
    · obtain ⟨_,hres,hp⟩ := mem_filter.mp h
      have hp' : ∀ p ∈ ps, ¬p ∣ y := by simpa using hp
      tauto
    · rcases mem_insert.mp h with rfl | hp
      · right
        simp [T,hl]
      · obtain ⟨hmem,h19⟩ := mem_filter.mp hp
        have hp' := List.mem_toFinset.mp hmem
        tauto
  have h₁ := card_union_le (s:=A) (t:=B)
  have h₂ := card_union_le (s:=A ∪ B) (t:=C)
  have h₃ := card_union_le (s:=A ∪ B ∪ C) (t:=T)
  have h₄ := card_le_card hs
  have hT : T.card = if 3 ≤ x then 1 else 0 := by split <;> simp_all [T]
  have hA := laneSet_card (a:=1) hps hx hN
  have hB := laneSet_card (a:=13) hps hx hN
  have hC := laneSet_card (a:=19) hps hx hN
  change A.card = _ at hA
  change B.card = _ at hB
  change C.card = _ at hC
  unfold rankAt
  omega

lemma cand_mono (ps : List ℕ) : Monotone (fun x => (boundedCandidates ps.toFinset x).card) := by
  intro x y hxy
  apply card_le_card
  intro n hn
  obtain ⟨hc,hi⟩ := mem_inter.mp hn
  have hi' : n ∈ Icc 1 y := mem_Icc.mpr ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans hxy⟩
  refine mem_inter.mpr ⟨?_,hi'⟩
  rcases mem_union.mp hc with h | h
  · exact mem_union_left _ (mem_filter.mpr ⟨hi',(mem_filter.mp h).2⟩)
  · exact mem_union_right _ h
def grade (x v : ℕ) : Prop := 1000*v ≤ 43*x+230000 ∧ 1000*v ≤ 46*x+80000
instance gradeDec (x v : ℕ) : Decidable (grade x v) := by unfold grade; infer_instance

def gridOK (ps : List ℕ) (N : ℕ) : ℕ → List ℕ → Bool
  | lo, [] => decide (N < lo)
  | lo, u::us =>
    decide (u ≤ N ∧ grade lo (rankAt ps N u)) && gridOK ps N (u+1) us

lemma grid_sound {ps : List ℕ} (hps : ∀ p ∈ ps, 0 < p) {N : ℕ} (hN : N+1 < 16777215)
    (lo : ℕ) (us : List ℕ) (hc : gridOK ps N lo us = true)
    (x : ℕ) (hlo : lo ≤ x) (hx : x ≤ N) : grade x (boundedCandidates ps.toFinset x).card := by
  induction us generalizing lo with
  | nil =>
    simp only [gridOK, decide_eq_true_eq] at hc
    omega
  | cons u us ih =>
    simp only [gridOK, Bool.and_eq_true, decide_eq_true_eq] at hc
    by_cases hu : x ≤ u
    · have hm := cand_mono ps hu
      change (boundedCandidates ps.toFinset x).card ≤ (boundedCandidates ps.toFinset u).card at hm
      have hr := cand_le_rank hps hc.1.1 hN
      have hg := hc.1.2
      unfold grade at *
      omega
    · exact ih (u+1) hc.2 (by omega)

def primes : List ℕ := [5, 7, 11, 17, 19, 23, 29, 31, 41, 43, 47, 53, 59, 67, 71, 79, 83, 89, 101, 103, 107, 113, 127, 131, 137, 139, 149, 151, 163, 167, 173, 179, 191, 197, 199, 211, 223, 227, 233, 239, 251, 257, 263, 269, 271, 281, 283, 293, 307, 311, 317, 331, 347, 353, 359, 367, 379, 383, 389, 401, 419, 431, 439, 443, 449, 461, 463, 467, 479, 487, 491, 499]

lemma primes_pos : ∀ p ∈ primes, 0 < p := by decide +kernel

def cutoffs : List ℕ := [1260, 2352, 3312, 4200, 5112, 5940, 6708, 7500, 8268, 8970, 9660, 10320, 10986, 11700, 12432, 13032, 13668, 14340, 14988, 15642, 16338, 17010, 17592, 18186, 18720, 19356, 19992, 20610, 21282, 21996, 22716, 23472, 24180, 24960, 25800, 26640, 27540, 28572, 29640, 30696, 31848, 33012, 34266, 35616, 36978, 38370, 39882, 41442, 43002, 44628, 46380, 48252, 50220, 52386, 54576, 56820, 59076, 61356, 63600, 65826, 67992, 70488, 72906, 75282, 77892, 80712, 83442, 86388, 89328, 92412, 95592, 98778, 102000, 105396, 108768, 112596, 116730, 120828, 125106, 129732, 134586, 139626, 144972, 150570, 156420, 162996, 169932, 177480, 185652, 193956, 202746, 212226, 222420, 233172, 244956, 257616, 271026, 285960, 301932, 318882, 336900, 356100, 376698, 399096, 423066, 448176, 474906, 503316, 533016, 564840, 598122, 633468, 670626, 709908, 751362, 795642, 841410, 889872, 940770, 994122, 1049940, 1108500, 1169928, 1234116, 1301172, 1371948, 1445796, 1522428, 1602948, 1686372, 1773810, 1865466, 1961106, 2060196, 2163252, 2271132, 2383572, 2500680, 2622156, 2748432, 2879796, 3016680, 3159396, 3307218, 3460692, 3620802, 3786858, 3959652, 4138920, 4324992, 4517328, 4717836, 4925442, 5140356, 5363796, 5594850, 5834556, 6083586, 6341808, 6609816, 6887916, 7175106, 7472826, 7780626, 8099796, 8431332, 8773968, 9128610, 9495090, 9874338, 10267560, 10674360, 11096130, 11532426, 11982876, 12449298, 12933000, 13434036, 13952010, 14486976, 15040740, 15614436, 16000000]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma medium_grid : gridOK primes 16000000 0 cutoffs = true := by decide +kernel

lemma medium (x : ℕ) (hx : x ≤ 16000000) : grade x (boundedCandidates primes.toFinset x).card :=
  grid_sound primes_pos (by decide) 0 cutoffs medium_grid x (Nat.zero_le x) hx

end OMA.FiniteCore

namespace OMA.A202277Bridge

def smallBlock : ℕ → ℕ
  | 0 => 368057469452668826729898681387262870844333280284335659944770355455346991681655957742168209939280077333796091020592081497010291180966359846995016164638976
  | 1 => 578376028350464972922801078353977676087345192251638370871315069227646759741137399774902673666271308477336609271014511443930510914014146694719579628177159
  | 2 => 841274223055221778796801568344982643407969101759080676140370539420228000998696470036375950260470616327639077896504384270934982769903915026605241105320715
  | 3 => 1051592778819027223496001960643595774664707462061062277945599194543808630269998513342770799062030271793129472980052248290448734088904314846466616176218384
  | 4 => 1261911334582832667465513280538291302050623900495252268060883347224819940725571263418753100568110775759635523372820324913360609720727285362805417109099540
  | 5 => 1524809529287541653166164913960755840635627439452489630844128682188936407794165457771976253897789631211943125513857992814484728743630296051935833983817752
  | 6 => 1735128085051394918768403235061933028222479052914792136417780758341388757293355810199336939752885713447741846203023885427038061758615387130534895558663453
  | 7 => 1892867001874249002292803529158469802091326977618538077187216389031151673246804251407072302506607116936814456780224453040981553260984796325439520431481121
  | 8 => 2103185557638006626088965992484627493078414718697309429989990873354166728150586079364644057064368018723842514367364638755327411595149460074202180165575716
  | 9 => 2313504113401859891691204313415910704349380769043393226603611092857893857473092833348165652225445498003368108217647481722110321648875889997545870092478760
  | 10 => 2523822669165665336390404705544627266913885369175827177315383986382764098191441756197748740067402572357520371108925142841365813850891416691206793917639724
  | 11 => 2734141224929470781089605097503455037875644276430947976527017694930734895366307516003618617222614991835734960264425719495788426030058446433267333762920496
  | 12 => 2997039416500236885469903582996252307604993245106373577145468677754231369141256954685248573719159099222121780015309264227442181527982276620459848121005364
  | 13 => 3207357975398033031662805979962964520471656960020347064874726988502346262090251232456154372098687149584454334212393845070339004825756562384837316431132985
  | 14 => 3365096892220887115187206273889612502698202667988237076653040928826677708395555870476477671742117917960689550803251233363374820949347112998716075935612221
  | 15 => 3522835805909750497217904563318050194917568714203028412183931638602548739091024171271508419701426737350688503268515545521312171560119808538162933864087616
  | 16 => 3680574725866595282236006862252585211464923950741643113168139089539741182385721377838256934186127954506030401582759948435206788370499846176274480797795139
  | 17 => 3890893281630400726935207254381304366405776747936616117454889153545940326673256700003228706106681819231500835287938858956797359676469106155963776091178566
  | 18 => 4101211834260215470140705641672027871004913906463876753968085269508692735480553277644890361408726830839535825656540944753595355735739091765017828521626442
  | 19 => 4258950754217060255158807940606562887552269143002491454952292720445385905251522844387181892770911465098128201148013989281639184065069398656146271319772750
  | 20 => 4416689671039914338683208234703102253757908740901023700895028818005617355078764001939521708645810178698977933249248229442458455473911906905779218121052497
  | 21 => 4521848948921817061032808430767461831228335139493905217585201114352723105246290724017919261909123536110716721722188774100649937180942094043781578343339092
  | 22 => 4732167504685622505732008822896178393792839739617129056851132015435409622373125202366955763283598879276878297292104131966140161376507704371618509395220054
  | 23 => 4889906421508428768353371188190156296044714281408669622222731094990454945941044440134194294196346760115521062924826558992797985671898878539774449162017370
  | 24 => 5047645335197339971287107406251264068278308017667563152562013369146971750211328845254946995791750631057241393604554318016511051465597879197056913620426077
  | 25 => 5257963894095136116750320730983957838303175244078079125403231200142050900295267477215465772369992873446826337229756658458834079559914666479568160160768096
  | 26 => 5468282449858893741276172266544133972132059473669517964006884725896099661188652771581585057388610447634281882696521922106857797870734030609077072344409188
  | 27 => 5731180641429707666559508680669601321796523084653540262632518229333691499920866831687471158440775455625209271199699868731532645626555632210803069223987304
  | 28 => 5783760283504649729228010783539776760873451922608483417841536309056447228659177127247867344307291674689817664315739080760442851409074972438200856945192301
  | 29 => 5941499200327503812752411077636316127079091520497805692873578208394350334895336503445536453697490538544994509706167986800738262734093454000886877007015534
  | 30 => 5994078839268455173927211175668495915814304719794246451217592174840318036974056295511426156827556826496720124836311410969913421012361981655776517801734513
  | 31 => 6309556672914163340246322691627553613007439229997684321370671967383406978744883005583375774206860773489694949905075213702101237880300182665807024610243186
  | 32 => 6467295589737017424500412057958114014431223513462213276311573509398357728530526511231851225151878127155418465903625500201057717977479115230200683250088056
  | 33 => 6677614145500822869199612450086833169332519786780223420755093604262852026216627658041564241255687706929815224392925136505837295172670627052387503215246459
  | 34 => 6887932701264628313898812842215552324312929107824529372152991042743771009187628693857528825120171519561291457288471683301606500951721689786650573112573823
  | 35 => 7150830895969385119772813332206557291633553017331971677422046512936352258063380899220509231434942452195571350934877239338794023667940587609259439353463683
  | 36 => 7308569812792239203297213626472990634155078178337512380350257770849779417170687145281259393319024593913604895450935445944372705446863764287186978652850312
  | 37 => 7466308729615093286821613920569530000400274300094587684849983235327413695178210473356337844469412889145035881247301421608180357709722481731662993609689995
  | 38 => 7624047646437947370346014214666069366605913897983909959879880771209647174262361936681424694013336462093381998766773316353146288259294113421657703948652174
  | 39 => 7834366199067762113551512601956792871244607580378923344794753590783259960383477824747101261685257590780878372010861058146536991177090608625163582657630609
  | 40 => 7939525480083655536665125730625127063799048408196557800947943488886403706309860626399978856157427902107951676466766603056028340349041919095767047928649109
  | 41 => 8097264396906461800016177167983229432537277351507584423845874487934899160015830084730847305261506541806149048599215959254947854113078192227135563576612759
  | 42 => 8412742227418227086474313680310770547331952772639771686578907221688904683249395537471887996115986758249860138420046767121311317399436759180507855573457818
  | 43 => 8517901508434120510317615881213123182728190088960863657620137599545084172040950231111014388648371611801124053895422376564639532771712932320491989853315232
  | 44 => 8675640425256974593842016175309665141310177883912725126760160100129001215836757777999218756614662221127894301369634625783691958439656014500203474721088162
  | 45 => 8728220064197925955016816273341844930045391083209165885106318430030139271543874089289095512314432873966586555624912013435523081445876399136755988983817637
  | 46 => 8938538619961731398986327593236543049768099194828932209484208851359790045805536675651883215215697994098357239633924278673874973504068917943087225211627174
  | 47 => 9201436814666440384686979226659004995976754536732840349068023419844551291753556567796659556607709662917909196831978023737353396982810695484378724153600682
  | 48 => 9359175728355351587620715444890006744526233836107952588369481914104963669828921090585265467138784699992231782714397708834122685254731844867786992843206575
  | 49 => 9569494287253147733813617841856718957432454074889678824500416928464438213615229826252946674577772955773991608253858675456130675332300127837643111283208882
  | 50 => 9779812843016905357609780305012982672064099728993688690854321414205865634153172812116659645318196839632864700946321953536207707574160086214333590700209846
  | 51 => 9937551759839807262037218528081980070915738143159550297550956093148164521106676748575744549822338991499885651958089573562755819723716032904134752967768762
  | 52 => 10095290676662661345561618822178519437160934264907415631137842995947800835989419763700938940208269427739672947826912453422477384596219377607154769195810237
  | 53 => 10147870315603612706736418920210699225896147464213066360392551160616096881659221337121499349823035565437069982434844569267341220129042525564140454760464576
  | 54 => 10358188868233427449941917307501422730534841146608079745307423980189709660162027843909807011928445714181528521749005655805644942304839461803291417736561345
  | 55 => 10568507427131223596134819704468134943401504861531263203949520852615822516235686188454735094813490285848421985654120339755202346147859362653539264251676101
  | 56 => 10831405621835932581105782265656578446768363714922503857734600743125219675727568653434453707919522598667377003549183604583560953284900993661112696114366921
  | 57 => 11041724174465795145214318581919759984053056213594056714844925409612243649404599206439945096356576594614623621328007580442838775383709455740286640583528142
  | 58 => 11252042733363591290677531906652453754117479963872325576620823374982368937269323772726891929197549699943546462066068069428747580111137838926209085598782162
  | 59 => 11304622372304542652582021076918654578070837848734763043963002785883055946924755294166286172964251909621007252980762407142239815860085748684642086288807638
  | 60 => 11462361289127396736106421371015193944236920922756332430060364550845413641856517342388932018815155286234801268770770792760515746004939456319099632260470743
  | 61 => 11567520567009299458456021567079553521746903845216966835683072618112894457318354254495734688201593970287254204325917268643746752547973137206534476576512730
  | 62 => 11725259483832105721077383932203634855266988102961996749582838172706670603447495737277236821236080410475216492579088655368316551815134322918523492131200220
  | 63 => 11988157675402919646360720346498996181326450324797743394504860370778394911545696628206178679904817357082209189329468515603901373941054201026910192362643679
  | _ => 0

def smallC (x : ℕ) : ℕ := ((smallBlock (x/64)) >>> (8*(x%64))) % 256

end OMA.A202277Bridge

namespace OMA.FiniteCore
open Finset OMA.A202277Images

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma small_table_ok : (List.range 4096).all (fun i =>
    decide (rankAt primes 4095 i ≤ OMA.A202277Bridge.smallC i)) = true := by
  decide +kernel

lemma small_bound (x : ℕ) (hx : x ≤ 4095) :
    (boundedCandidates primes.toFinset x).card ≤ OMA.A202277Bridge.smallC x := by
  have h := List.all_eq_true.mp small_table_ok x (List.mem_range.mpr (by omega))
  exact (cand_le_rank primes_pos hx (by decide)).trans (of_decide_eq_true h)

end OMA.FiniteCore

namespace RoughEstimate
open Finset

def ok (n : ℕ) : Prop := n % 24 = 1 ∨ n % 24 = 13 ∨ n % 24 = 19

instance okDec (n : ℕ) : Decidable (ok n) := by unfold ok; infer_instance

/- Count points in three residue classes after excluding divisibility by the primes already processed. Multiplication by u keeps track of the class change at the next prime. -/
def sift (ps : List ℕ) (u x : ℕ) : Finset ℕ :=
  (Icc 1 x).filter fun n => ok (u*n) ∧ ps.all (fun q => decide (¬ q ∣ n))

def cnt (ps : List ℕ) (u x : ℕ) := (sift ps u x).card

lemma mem_sift {ps u x n} : n ∈ sift ps u x ↔
    (1 ≤ n ∧ n ≤ x) ∧ ok (u*n) ∧ ∀ p ∈ ps, ¬p ∣ n := by
  simp [sift, List.all_eq_true]

lemma ok_mod (a b : ℕ) (h : a % 24 = b % 24) : ok a ↔ ok b := by
  simp only [ok,h]

lemma cnt_step (ps : List ℕ) (p u x : ℕ) (hp : 0 < p)
    (hc : ∀ q ∈ ps, Nat.Coprime q p) :
    cnt (p::ps) u x + cnt ps (u*p%24) (x/p) = cnt ps u x := by
  have hrem : (sift ps u x).filter (fun n => p ∣ n) =
      (sift ps (u*p%24) (x/p)).image (p*·) := by
    ext n
    constructor
    · intro hn
      obtain ⟨hn,⟨k,rfl⟩⟩ := mem_filter.mp hn
      obtain ⟨⟨h1,h2⟩,h3,h4⟩ := mem_sift.mp hn
      apply mem_image.mpr
      refine ⟨k,mem_sift.mpr ⟨⟨by by_contra! hz; simp_all,
        (Nat.le_div_iff_mul_le hp).mpr (by simpa [Nat.mul_comm] using h2)⟩,?_,?_⟩,rfl⟩
      · apply (ok_mod _ _ ?_).mp h3
        rw [← Nat.mul_assoc, Nat.mod_mul_mod]
      · exact fun q hq hd => h4 q hq (dvd_mul_of_dvd_right hd _)
    · intro hn
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hn
      obtain ⟨⟨h1,h2⟩,h3,h4⟩ := mem_sift.mp hk
      refine mem_filter.mpr ⟨mem_sift.mpr ⟨⟨Nat.mul_pos hp h1,?_⟩,?_,?_⟩,dvd_mul_right _ _⟩
      · simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp).mp h2
      · apply (ok_mod _ _ ?_).mp h3
        rw [Nat.mod_mul_mod, Nat.mul_assoc]
      · exact fun q hq hd => h4 q hq ((hc q hq).dvd_of_dvd_mul_left hd)
  have hkeep : (sift ps u x).filter (fun n => ¬p ∣ n) = sift (p::ps) u x := by
    ext n
    simp only [mem_sift,mem_filter,List.mem_cons,forall_eq_or_imp]
    tauto
  have h := card_filter_add_card_filter_not (s := sift ps u x) (p := fun n => p ∣ n)
  rw [hrem,hkeep,card_image_of_injective _ (fun a b hh => Nat.eq_of_mul_eq_mul_left hp hh)] at h
  exact (Nat.add_comm _ _).trans h

end RoughEstimate

namespace RoughEstimate
open Finset

/- For the initial sieve by 5 and 7, the class pattern repeats every 840 integers. -/
def seedTest (u k : ℕ) : Bool :=
  decide (ok (u*(k+1)) ∧ ¬7 ∣ (k+1) ∧ ¬5 ∣ (k+1))

def seedCount (u x : ℕ) : ℕ := Nat.count (fun k => seedTest u k = true) x

lemma seed_eq (u x : ℕ) : cnt [7,5] u x = seedCount u x := by
  unfold cnt seedCount
  rw [Nat.count_eq_card_filter_range]
  have hi : sift [7,5] u x =
      ((range x).filter fun k => seedTest u k = true).image (·+1) := by
    ext n
    simp only [mem_sift, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,forall_eq,
      mem_image,mem_filter,mem_range,seedTest,decide_eq_true_eq]
    constructor
    · rintro ⟨⟨h1,h2⟩, h3,h4,h5⟩
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
      exact ⟨k,⟨by omega,h3,h4,h5⟩,rfl⟩
    · rintro ⟨k,⟨hk,h₁,h₂,h₃⟩,rfl⟩
      exact ⟨⟨by omega,by omega⟩,h₁,h₂,h₃⟩
  rw [hi,card_image_of_injective _ (fun a b h => Nat.add_right_cancel h)]

lemma seedTest_period (u k : ℕ) : seedTest u (840+k) = seedTest u k := by
  have h : (u*(840+k+1))%24 = (u*(k+1))%24 := by
    rw [show 840+k+1 = 840+(k+1) by omega, Nat.mul_add]
    omega
  have h₇ : 7 ∣ (840+k+1) ↔ 7 ∣ (k+1) := by omega
  have h₅ : 5 ∣ (840+k+1) ↔ 5 ∣ (k+1) := by omega
  unfold seedTest
  apply decide_eq_decide.mpr
  simp only [ok,h,h₇,h₅]

lemma seed_period (u x : ℕ) : seedCount u (840+x) = seedCount u 840 + seedCount u x := by
  unfold seedCount
  rw [Nat.count_add]
  simp only [seedTest_period]

def checkSeed (u : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,n,v => decide (35*v ≤ 3*n+61 ∧ 3*(n+1) ≤ 35*v+61 ∧ v=72)
  | k+1,n,v => decide (35*v ≤ 3*n+61 ∧ 3*(n+1) ≤ 35*v+61) &&
      checkSeed u k (n+1) (if seedTest u n then v+1 else v)

lemma checkSeed_sound (u k n : ℕ) (h : checkSeed u k n (seedCount u n) = true) :
    (∀ x, n ≤ x → x ≤ n+k → 35*seedCount u x ≤ 3*x+61 ∧ 3*(x+1) ≤ 35*seedCount u x+61) ∧
    seedCount u (n+k) = 72 := by
  induction k generalizing n with
  | zero =>
    simp only [checkSeed,decide_eq_true_eq] at h
    constructor
    · intro x hl hu
      have he : n=x := by omega
      subst x
      exact ⟨h.1,h.2.1⟩
    · simpa using h.2.2
  | succ k ih =>
    simp only [checkSeed,Bool.and_eq_true,decide_eq_true_eq] at h
    have hs : seedCount u (n+1) = (if seedTest u n then seedCount u n+1 else seedCount u n) := by
      simp only [seedCount,Nat.count_succ]
      split <;> simp_all
    have hr := ih (n+1) (hs ▸ h.2)
    constructor
    · intro x hl hu
      rcases eq_or_lt_of_le hl with rfl|hlt
      · exact h.1
      · exact hr.1 x hlt (by omega)
    · simpa only [show n+(k+1)=(n+1)+k by omega] using hr.2

def units : List ℕ := [1,5,7,11,13,17,19,23]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma checked_seeds : ∀ u ∈ units, checkSeed u 840 0 0 = true := by decide +kernel

lemma seed_bounds (u : ℕ) (hu : u ∈ units) (x : ℕ) :
    35*cnt [7,5] u x ≤ 3*x+61 ∧ 3*(x+1) ≤ 35*cnt [7,5] u x+61 := by
  have hs := checkSeed_sound u 840 0 (checked_seeds u hu)
  rw [seed_eq]
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x ≤ 840
    · exact hs.1 x (by omega) hx
    · let y := x-840
      have hy : y<x := by dsimp [y]; omega
      have hrec := ih y hy
      have he : x=840+y := by dsimp [y]; omega
      rw [he,seed_period,show seedCount u 840=72 from hs.2]
      omega

end RoughEstimate

namespace RoughEstimate

/- An affine lower bound and upper bound valid at every nonnegative rational cutoff. Slopes and intercepts use the common scale 350000000. -/
structure Band where
  la : ℤ
  lb : ℤ
  ua : ℤ
  ub : ℤ
  deriving Inhabited, DecidableEq

def Holds (ps : List ℕ) (b : Band) : Prop :=
  ∀ u ∈ units, ∀ t : ℚ, 0 ≤ t →
    b.la*t+b.lb ≤ 350000000*(cnt ps u ⌊t⌋₊ : ℚ) ∧
    350000000*(cnt ps u ⌊t⌋₊ : ℚ) ≤ b.ua*t+b.ub

def clipLow (j : ℕ) (b : Band) : Band :=
  if b.la * 2^j + b.lb < 0 then ⟨0,0,b.ua,b.ub⟩ else b

lemma clip_holds {ps b} (h : Holds ps b) (j : ℕ) : Holds ps (clipLow j b) := by
  intro u hu t ht
  have hh := h u hu t ht
  unfold clipLow
  split
  · exact ⟨by simp,hh.2⟩
  · exact hh

def initialBand (j : ℕ) : Band := clipLow j ⟨30000000,-610000000,30000000,610000000⟩

lemma initial_holds (j : ℕ) : Holds [7,5] (initialBand j) := by
  apply clip_holds
  intro u hu t ht
  obtain ⟨hl,hh⟩ := seed_bounds u hu ⌊t⌋₊
  have hl' : (35:ℚ)*cnt [7,5] u ⌊t⌋₊ ≤ 3*(⌊t⌋₊:ℕ)+61 := by exact_mod_cast hl
  have hh' : (3:ℚ)*((⌊t⌋₊:ℕ)+1) ≤ 35*cnt [7,5] u ⌊t⌋₊+61 := by exact_mod_cast hh
  norm_num
  constructor <;> linarith [Nat.floor_le ht, Nat.lt_floor_add_one t]

/- Subtract the previous survivor count at the cutoff divided by p. Rounding the coefficient of a subtracted lower bound downward preserves the resulting upper bound. -/
def combine (p j : ℕ) (a b : Band) : Band :=
  clipLow j ⟨a.la+((-b.ua)/(p:ℤ)),a.lb-b.ub,a.ua-b.la/(p:ℤ),a.ub-b.lb⟩

lemma div_round_le (a : ℤ) {p : ℕ} (hp : 0<p) :
    (((a/(p:ℤ)):ℤ):ℚ) ≤ (a:ℚ)/p := by
  apply (le_div_iff₀ (by exact_mod_cast hp : (0:ℚ)<p)).mpr
  exact_mod_cast Int.ediv_mul_le a (by exact_mod_cast hp.ne' : (p:ℤ)≠0)

lemma combine_holds {ps : List ℕ} {p : ℕ} (hp : 0<p)
    (hc : ∀ q ∈ ps, q.Coprime p) (hu' : ∀ u ∈ units, u*p%24 ∈ units)
    {a b} (ha : Holds ps a) (hb : Holds ps b) (j : ℕ) : Holds (p::ps) (combine p j a b) := by
  apply clip_holds
  intro u hu t ht
  have h₁ := ha u hu t ht
  have h₂ := hb _ (hu' _ hu) (t/p) (by positivity)
  rw [Nat.floor_div_natCast] at h₂
  have hstep : (cnt (p::ps) u ⌊t⌋₊ : ℚ)+cnt ps (u*p%24) (⌊t⌋₊/p)=cnt ps u ⌊t⌋₊ := by
    exact_mod_cast cnt_step ps p u ⌊t⌋₊ hp hc
  have hL := mul_le_mul_of_nonneg_right (div_round_le (-b.ua) hp) ht
  have hU := mul_le_mul_of_nonneg_right (div_round_le b.la hp) ht
  dsimp only
  push_cast at hL ⊢
  rw [div_mul_eq_mul_div, neg_mul, neg_div] at hL
  rw [div_mul_eq_mul_div] at hU
  simp only [mul_div_assoc'] at h₂
  constructor <;> linarith

end RoughEstimate

namespace RoughEstimate

abbrev BandRow := Fin 31 → Band

def bandStep (r : BandRow) (p : ℕ) : BandRow := fun j =>
  let i := j.val - ((p*p).log2 + 1)/2
  combine p j (r j) (r ⟨i, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩)

def eligible (ps : List ℕ) : List ℕ → Bool
  | [] => true
  | p::qs => decide (0<p ∧ (∀ q ∈ ps, q.Coprime p) ∧ ∀ u ∈ units, u*p%24∈units) &&
      eligible (p::ps) qs

def rowTrue (ps : List ℕ) (r : BandRow) : Prop := ∀ j, Holds ps (r j)

lemma advance_row (ps qs : List ℕ) (r : BandRow) (h : rowTrue ps r)
    (he : eligible ps qs = true) :
    rowTrue (qs.reverse++ps) (qs.foldl bandStep r) := by
  induction qs generalizing ps r with
  | nil => simpa using h
  | cons p qs ih =>
    simp only [eligible, Bool.and_eq_true, decide_eq_true_eq] at he
    have step : rowTrue (p::ps) (bandStep r p) := by
      intro j
      exact combine_holds he.1.1 he.1.2.1 he.1.2.2 (h _) (h _) _
    simpa using ih (p::ps) (bandStep r p) step he.2

def readBand (d : List Band) : BandRow := fun j => d[j.val]?.getD default

abbrev BandStage := List ℕ × List Band

def finalPs (ps : List ℕ) : List BandStage → List ℕ
  | [] => ps
  | (qs,_)::ts => finalPs (qs.reverse++ps) ts

def finalBands (r : BandRow) : List BandStage → BandRow
  | [] => r
  | (_,d)::ts => finalBands (readBand d) ts

/- At each checkpoint, verify the new affine coefficients and all coprimality and residue-class conditions needed to propagate them. -/
def checkBands (ps : List ℕ) (r : BandRow) : List BandStage → Bool
  | [] => true
  | (qs,d)::ts =>
    eligible ps qs && decide (∀ j : Fin 31, qs.foldl bandStep r j = readBand d j) &&
      checkBands (qs.reverse++ps) (readBand d) ts

lemma checkBands_sound (ps : List ℕ) (r : BandRow) (ts : List BandStage)
    (h : rowTrue ps r) (hc : checkBands ps r ts = true) :
    rowTrue (finalPs ps ts) (finalBands r ts) := by
  induction ts generalizing ps r with
  | nil => exact h
  | cons st ts ih =>
    obtain ⟨qs,d⟩ := st
    simp only [checkBands,Bool.and_eq_true,decide_eq_true_eq] at hc
    have hh := advance_row ps qs r h hc.1.1
    exact ih _ _ (fun j => hc.1.2 j ▸ hh j) hc.2

def tBand (la lb ua ub : ℤ) : Band := ⟨la,610000000*lb,ua,610000000*ub⟩

def bandStage0 : BandStage :=
  ([11, 17, 19, 23, 29],
    List.replicate 8 (tBand 0 0 30000000 1) ++
    [tBand 21590242 (-6) 27272728 2, tBand 21590242 (-6) 27272728 2, tBand 21590242 (-6) 25668450 4, tBand 21590242 (-6) 24325923 7, tBand 21894210 (-8) 23285529 11, tBand 22106831 (-10) 22505367 16, tBand 22191266 (-12) 22505367 16, tBand 22316337 (-16) 22505367 16, tBand 22421002 (-22) 22496924 17, tBand 22456877 (-26) 22473226 21, tBand 22456877 (-26) 22469137 22, tBand 22456877 (-26) 22462554 26, tBand 22456877 (-26) 22460149 28, tBand 22457535 (-28) 22458136 31, tBand 22457991 (-30) 22458136 31, tBand 22457991 (-30) 22458136 31, tBand 22458118 (-32) 22458136 31, tBand 22458118 (-32) 22458136 31] ++
    List.replicate 5 (tBand 22458118 (-32) 22458124 32))

def bandStage1 : BandStage :=
  ([31, 41, 43, 47, 53],
    List.replicate 8 (tBand 0 0 30000000 1) ++
    [tBand 0 0 27272728 2, tBand 17988781 (-11) 27272728 2, tBand 17988781 (-11) 25668450 4, tBand 17988781 (-11) 24325923 7, tBand 18292749 (-13) 23285529 11, tBand 18723290 (-18) 20843345 37, tBand 18917210 (-22) 20843345 37, tBand 19170470 (-32) 20084891 56, tBand 19446809 (-51) 20076448 57, tBand 19619713 (-73) 20028462 67, tBand 19768698 (-115) 19989441 81, tBand 19866738 (-167) 19958828 101, tBand 19866738 (-167) 19938570 126, tBand 19875775 (-181) 19915200 176, tBand 19879104 (-203) 19900993 232, tBand 19881855 (-233) 19893640 288, tBand 19883883 (-275) 19888919 360, tBand 19885076 (-320) 19887938 386, tBand 19886150 (-392) 19887856 396, tBand 19886875 (-478) 19887709 426, tBand 19887178 (-546) 19887574 472, tBand 19887307 (-604) 19887496 522, tBand 19887350 (-638) 19887445 582])

def bandStage2 : BandStage :=
  ([59, 67, 71, 79, 83],
    List.replicate 8 (tBand 0 0 30000000 1) ++
    [tBand 0 0 27272728 2, tBand 0 0 27272728 2, tBand 15868815 (-16) 25668450 4, tBand 15868815 (-16) 24325923 7, tBand 16172783 (-18) 23285529 11, tBand 16603324 (-23) 20843345 37, tBand 16989968 (-32) 20843345 37, tBand 17243228 (-42) 19279203 92, tBand 17632933 (-71) 18864962 122, tBand 17900708 (-108) 18816976 132, tBand 18123213 (-170) 18756476 156, tBand 18393831 (-352) 18695439 201, tBand 18393831 (-352) 18656049 256, tBand 18488891 (-567) 18614783 356, tBand 18495350 (-608) 18577856 527, tBand 18501490 (-688) 18555613 723, tBand 18506880 (-820) 18538293 1045, tBand 18511094 (-1015) 18525525 1591, tBand 18514061 (-1262) 18525443 1601, tBand 18516942 (-1698) 18522652 2006, tBand 18518843 (-2256) 18522264 2172, tBand 18519874 (-2844) 18521897 2472, tBand 18520576 (-3698) 18521617 2902])

def bandStage3 : BandStage :=
  ([89, 101, 103, 107, 113],
    List.replicate 8 (tBand 0 0 30000000 1) ++
    [tBand 0 0 27272728 2, tBand 0 0 27272728 2, tBand 14397582 (-21) 25668450 4, tBand 14397582 (-21) 24325923 7, tBand 14701550 (-23) 23285529 11, tBand 15132091 (-28) 20843345 37, tBand 15549378 (-38) 20843345 37, tBand 15905742 (-52) 19279203 92, tBand 16313473 (-83) 18686661 138, tBand 16656982 (-131) 18067568 222, tBand 16941931 (-209) 18003653 248, tBand 17279323 (-433) 17926286 306, tBand 17371650 (-537) 17866277 390, tBand 17484284 (-807) 17806388 540, tBand 17554530 (-1098) 17754047 786, tBand 17583611 (-1372) 17713382 1143, tBand 17599712 (-1674) 17682008 1699, tBand 17607028 (-2018) 17656626 2709, tBand 17613091 (-2532) 17644720 3575, tBand 17618320 (-3354) 17639552 4351, tBand 17622527 (-4583) 17634834 5638, tBand 17625514 (-6231) 17633140 6632, tBand 17627583 (-8525) 17632229 7830])

def bandStage4 : BandStage :=
  ([127, 131, 137, 139, 149],
    List.replicate 8 (tBand 0 0 30000000 1) ++
    [tBand 0 0 27272728 2, tBand 0 0 27272728 2, tBand 0 0 25668450 4, tBand 13296203 (-26) 24325923 7, tBand 13600171 (-28) 23285529 11, tBand 14030712 (-33) 20843345 37, tBand 14447999 (-43) 20843345 37, tBand 14904489 (-62) 19279203 92, tBand 15312220 (-93) 18686661 138, tBand 15714626 (-151) 17744405 288, tBand 16048862 (-244) 17491246 363, tBand 16424450 (-488) 17402719 431, tBand 16606435 (-722) 17326904 540, tBand 16719069 (-992) 17251695 740, tBand 16846739 (-1558) 17184802 1066, tBand 16897574 (-2062) 17129167 1578, tBand 16943380 (-2980) 17084319 2394, tBand 16953704 (-3478) 17047751 3824, tBand 16962771 (-4302) 17022899 5850, tBand 16970435 (-5594) 17013026 7406, tBand 16977066 (-7673) 17004173 10043, tBand 16982176 (-10701) 16999058 13042, tBand 16985958 (-15090) 16996760 16070])

def bandStage5 : BandStage :=
  ([151, 163, 167, 173, 179],
    List.replicate 8 (tBand 0 0 30000000 1) ++
    [tBand 0 0 27272728 2, tBand 0 0 27272728 2, tBand 0 0 25668450 4, tBand 12392827 (-31) 24325923 7, tBand 12696795 (-33) 23285529 11, tBand 13127336 (-38) 20843345 37, tBand 13544623 (-48) 20843345 37, tBand 14083238 (-72) 19279203 92, tBand 14490969 (-103) 18686661 138, tBand 14941683 (-171) 17744405 288, tBand 15316346 (-279) 17101740 503, tBand 15723263 (-543) 17004058 581, tBand 15978788 (-907) 16915279 715, tBand 16091422 (-1177) 16827504 965, tBand 16266192 (-2018) 16745877 1396, tBand 16334870 (-2752) 16677965 2063, tBand 16409051 (-4420) 16620418 3189, tBand 16431749 (-5563) 16573299 5114, tBand 16443593 (-6747) 16536759 8400, tBand 16453697 (-8634) 16520521 11386, tBand 16462743 (-11813) 16508277 15373, tBand 16470039 (-16671) 16498752 21752, tBand 16475644 (-23930) 16494707 27760])

def bandStage6 : BandStage :=
  ([191, 197, 199, 211, 223],
    List.replicate 8 (tBand 0 0 30000000 1) ++
    [tBand 0 0 27272728 2, tBand 0 0 27272728 2, tBand 0 0 25668450 4, tBand 11656008 (-36) 24325923 7, tBand 11959976 (-38) 23285529 11, tBand 12390517 (-43) 20843345 37, tBand 12807804 (-53) 20843345 37, tBand 13346419 (-77) 19279203 92, tBand 13821134 (-113) 18686661 138, tBand 14271848 (-181) 17744405 288, tBand 14685913 (-299) 17101740 503, tBand 15125805 (-578) 16706920 746, tBand 15406882 (-962) 16610675 890, tBand 15579497 (-1362) 16512326 1165, tBand 15754267 (-2203) 16420450 1646, tBand 15861361 (-3212) 16339309 2433, tBand 15950095 (-5110) 16271091 3724, tBand 15995935 (-7003) 16212902 5989, tBand 16023564 (-9262) 16166773 9835, tBand 16039018 (-11859) 16140218 14171, tBand 16050319 (-15728) 16121447 20018, tBand 16059873 (-21886) 16108566 28007, tBand 16067585 (-31400) 16100229 38220])

def bandStage7 : BandStage :=
  ([227, 233, 239, 251, 257],
    List.replicate 8 (tBand 0 0 30000000 1) ++
    [tBand 0 0 27272728 2, tBand 0 0 27272728 2, tBand 0 0 25668450 4, tBand 0 0 24325923 7, tBand 11337283 (-43) 23285529 11, tBand 11767824 (-48) 20843345 37, tBand 12185111 (-58) 20843345 37, tBand 12723726 (-82) 19279203 92, tBand 13255049 (-123) 18686661 138, tBand 13705763 (-191) 17744405 288, tBand 14153127 (-319) 17101740 503, tBand 14620884 (-613) 16558436 857, tBand 14923557 (-1017) 16367598 1090, tBand 15146863 (-1547) 16260314 1390, tBand 15321633 (-2388) 16159776 1921, tBand 15461192 (-3672) 16067456 2828, tBand 15562226 (-5800) 15988915 4309, tBand 15627623 (-8443) 15921371 6914, tBand 15668591 (-11777) 15866370 11370, tBand 15694053 (-15920) 15830455 17131, tBand 15707579 (-20568) 15805671 24938, tBand 15719248 (-28151) 15788785 35187, tBand 15728939 (-40170) 15776821 49605])

def bandStage8 : BandStage :=
  ([263, 269, 271, 281, 283],
    List.replicate 8 (tBand 0 0 30000000 1) ++
    [tBand 0 0 27272728 2, tBand 0 0 27272728 2, tBand 0 0 25668450 4, tBand 0 0 24325923 7, tBand 10788217 (-48) 23285529 11, tBand 11218758 (-53) 20843345 37, tBand 11636045 (-63) 20843345 37, tBand 12174660 (-87) 19279203 92, tBand 12755899 (-133) 18686661 138, tBand 13206613 (-201) 17744405 288, tBand 13683339 (-339) 17101740 503, tBand 14175666 (-648) 16558436 857, tBand 14497380 (-1072) 16164124 1315, tBand 14765384 (-1732) 16048960 1640, tBand 14940154 (-2573) 15940784 2221, tBand 15108341 (-4132) 15838606 3248, tBand 15220219 (-6490) 15749976 4944, tBand 15302860 (-9883) 15674182 7889, tBand 15355590 (-14292) 15610778 13005, tBand 15390997 (-20205) 15566124 20266, tBand 15409519 (-26458) 15535661 30133, tBand 15423210 (-35591) 15514361 43292, tBand 15434796 (-50365) 15499197 61915])

def bandStage9 : BandStage :=
  ([293, 307, 311, 317, 331],
    List.replicate 8 (tBand 0 0 30000000 1) ++
    [tBand 0 0 27272728 2, tBand 0 0 27272728 2, tBand 0 0 25668450 4, tBand 0 0 24325923 7, tBand 10306370 (-53) 23285529 11, tBand 10736911 (-58) 20843345 37, tBand 11154198 (-68) 20843345 37, tBand 11692813 (-92) 19279203 92, tBand 12317858 (-143) 18686661 138, tBand 12768572 (-211) 17744405 288, tBand 13271063 (-359) 17101740 503, tBand 13784954 (-683) 16558436 857, tBand 14123378 (-1127) 15993947 1565, tBand 14430608 (-1917) 15871868 1915, tBand 14605378 (-2758) 15756989 2546, tBand 14798686 (-4592) 15646160 3693, tBand 14920082 (-7180) 15547914 5629, tBand 15017856 (-11323) 15464880 8914, tBand 15080910 (-16807) 15393654 14740, tBand 15125042 (-24490) 15340953 23576, tBand 15151001 (-33523) 15305217 35603, tBand 15166585 (-44331) 15279360 52322, tBand 15179951 (-62110) 15261388 75150])

def bandStage10 : BandStage :=
  ([347, 353, 359, 367, 379],
    List.replicate 8 (tBand 0 0 30000000 1) ++
    [tBand 0 0 27272728 2, tBand 0 0 27272728 2, tBand 0 0 25668450 4, tBand 0 0 24325923 7, tBand 9890462 (-58) 23285529 11, tBand 10321003 (-63) 20843345 37, tBand 10738290 (-73) 20843345 37, tBand 11276905 (-97) 19279203 92, tBand 11925133 (-151) 18686661 138, tBand 12390474 (-221) 17744405 288, tBand 12906601 (-375) 17101740 503, tBand 13440508 (-712) 16558436 857, tBand 13794975 (-1174) 15907065 1727, tBand 14128544 (-2050) 15727633 2205, tBand 14316413 (-2943) 15606898 2876, tBand 14523017 (-4942) 15489253 4115, tBand 14657839 (-7778) 15382739 6255, tBand 14766799 (-12463) 15292399 9852, tBand 14840370 (-18892) 15214424 16265, tBand 14892568 (-28067) 15154555 26390, tBand 14926485 (-40092) 15113089 40429, tBand 14946610 (-53705) 15082691 60511, tBand 14961710 (-74193) 15061466 87602])

def bandStage11 : BandStage :=
  ([383, 389, 401, 419, 431],
    List.replicate 8 (tBand 0 0 30000000 1) ++
    [tBand 0 0 27272728 2, tBand 0 0 27272728 2, tBand 0 0 25668450 4, tBand 0 0 24325923 7, tBand 9518993 (-63) 23285529 11, tBand 9949534 (-68) 20843345 37, tBand 10366821 (-78) 20843345 37, tBand 10905436 (-102) 19279203 92, tBand 11553664 (-156) 18686661 138, tBand 12052774 (-231) 17744405 288, tBand 12568901 (-385) 17101740 503, tBand 13122672 (-732) 16558436 857, tBand 13493762 (-1209) 15907065 1727, tBand 13840215 (-2105) 15607009 2505, tBand 14058323 (-3128) 15480943 3201, tBand 14264927 (-5127) 15358130 4490, tBand 14419117 (-8238) 15244946 6750, tBand 14535413 (-13153) 15146580 10617, tBand 14620651 (-20332) 15062676 17390, tBand 14680807 (-30582) 14996417 28285, tBand 14721453 (-44377) 14948241 44029, tBand 14749642 (-62340) 14913372 66451, tBand 14767566 (-85808) 14887952 97962])

def bandStage12 : BandStage :=
  ([439, 443, 449, 461, 463],
    List.replicate 8 (tBand 0 0 30000000 1) ++
    [tBand 0 0 27272728 2, tBand 0 0 27272728 2, tBand 0 0 25668450 4, tBand 0 0 24325923 7, tBand 0 0 23285529 11, tBand 9616788 (-73) 20843345 37, tBand 10034075 (-83) 20843345 37, tBand 10572690 (-107) 19279203 92, tBand 11220918 (-161) 18686661 138, tBand 11750278 (-241) 17744405 288, tBand 12266405 (-395) 17101740 503, tBand 12837969 (-752) 16558436 857, tBand 13223950 (-1244) 15907065 1727, tBand 13581943 (-2160) 15585326 2568, tBand 13827137 (-3313) 15372066 3551, tBand 14033741 (-5312) 15244626 4890, tBand 14205280 (-8698) 15125468 7270, tBand 14328148 (-13843) 15019911 11407, tBand 14423837 (-21772) 14930338 18565, tBand 14491121 (-33097) 14858354 30230, tBand 14537794 (-48662) 14803956 47729, tBand 14573208 (-70975) 14764907 72566, tBand 14594650 (-98585) 14735592 108597])

def bandStage13 : BandStage :=
  ([467, 479, 487, 491, 499],
    List.replicate 8 (tBand 0 0 30000000 1) ++
    [tBand 0 0 27272728 2, tBand 0 0 27272728 2, tBand 0 0 25668450 4, tBand 0 0 24325923 7, tBand 0 0 23285529 11, tBand 9307094 (-78) 20843345 37, tBand 9724381 (-88) 20843345 37, tBand 10262996 (-112) 19279203 92, tBand 10911224 (-166) 18686661 138, tBand 11468738 (-251) 17744405 288, tBand 11984865 (-405) 17101740 503, tBand 12572990 (-772) 16558436 857, tBand 12972830 (-1279) 15907065 1727, tBand 13341563 (-2215) 15585326 2568, tBand 13611967 (-3498) 15274073 3926, tBand 13818571 (-5497) 15142324 5315, tBand 14006257 (-9158) 15017606 7815, tBand 14135242 (-14533) 14905358 12222, tBand 14240658 (-23212) 14810204 19790, tBand 14314575 (-35612) 14732892 32225, tBand 14366858 (-52947) 14672525 51529, tBand 14408996 (-79610) 14629435 78856, tBand 14433758 (-111425) 14596380 119507])

def allStages : List BandStage := [bandStage0, bandStage1, bandStage2, bandStage3, bandStage4, bandStage5, bandStage6, bandStage7, bandStage8, bandStage9, bandStage10, bandStage11, bandStage12, bandStage13]

def allPs := finalPs [7,5] allStages

def computedBands := finalBands (fun j => initialBand j) allStages

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
lemma checked_bands : checkBands [7,5] (fun j => initialBand j) allStages = true := by
  decide +kernel

lemma all_holds (j : Fin 31) : Holds allPs (computedBands j) :=
  checkBands_sound [7,5] (fun j => initialBand j) allStages (fun j => initial_holds j) checked_bands j

end RoughEstimate

namespace RoughEstimate
open Finset OMA.A202277Images

/- The following upper lines include the twelve exceptional candidates. -/
def upperLines : List (ℕ × ℕ) := [(30000000,4810000000),
  (30000000,4810000000),
  (30000000,4810000000),
  (30000000,4810000000),
  (30000000,4810000000),
  (30000000,4810000000),
  (30000000,4810000000),
  (30000000,4810000000),
  (27272728,5420000000),
  (27272728,5420000000),
  (25668450,6640000000),
  (24325923,8470000000),
  (23285529,10910000000),
  (20843345,26770000000),
  (20843345,26770000000),
  (19279203,60320000000),
  (18686661,88380000000),
  (17744405,179880000000),
  (17101740,311030000000),
  (16558436,526970000000),
  (15907065,1057670000000),
  (15585326,1570680000000),
  (15274073,2399060000000),
  (15142324,3246350000000),
  (15017606,4771350000000),
  (14905358,7459620000000),
  (14810204,12076100000000),
  (14732892,19661450000000),
  (14672525,31436890000000),
  (14629435,48106360000000),
  (14596380,72903470000000)]

def upperLine (j : ℕ) := upperLines[j]?.getD (0,0)

lemma lines_check : ∀ j : Fin 31, (computedBands j).ua ≤ ((upperLine j.val).1:ℤ) ∧
    (computedBands j).ub+4200000000 ≤ ((upperLine j.val).2:ℤ) := by decide +kernel

lemma sieve_list : allPs.reverse = OMA.FiniteCore.primes := by decide +kernel

lemma rough_count (x : ℕ) : (rough OMA.FiniteCore.primes.toFinset x).card = cnt allPs 1 x := by
  unfold cnt
  congr 1
  ext n
  rw [mem_sift,← sieve_list]
  simp [rough,ok]

lemma core_upper (x j : ℕ) (hj : j<31) :
    350000000*(boundedCandidates OMA.FiniteCore.primes.toFinset x).card ≤
      (upperLine j).1*x+(upperLine j).2 := by
  let i : Fin 31 := ⟨j,hj⟩
  have h := (all_holds i 1 (by decide) x (by positivity)).2
  rw [Nat.floor_natCast] at h
  have exc : (insert 3 (OMA.FiniteCore.primes.toFinset.filter fun p => p%24=19)).card ≤ 12 := by
    decide +kernel
  have hs : (boundedCandidates OMA.FiniteCore.primes.toFinset x).card ≤
      (candidates OMA.FiniteCore.primes.toFinset x).card := Finset.card_le_card Finset.inter_subset_left
  have hb : (boundedCandidates OMA.FiniteCore.primes.toFinset x).card ≤ cnt allPs 1 x+12 := by
    have hu := card_union_le (rough OMA.FiniteCore.primes.toFinset x)
      (insert 3 (OMA.FiniteCore.primes.toFinset.filter fun p => p%24=19))
    rw [rough_count] at hu
    exact hs.trans (hu.trans (Nat.add_le_add_left exc _))
  have hq : ((boundedCandidates OMA.FiniteCore.primes.toFinset x).card:ℚ) ≤ cnt allPs 1 x+12 := by
    exact_mod_cast hb
  have line := lines_check i
  have hla : ((computedBands i).ua:ℚ) ≤ (upperLine j).1 := by exact_mod_cast line.1
  have hlb : ((computedBands i).ub:ℚ)+4200000000 ≤ (upperLine j).2 := by exact_mod_cast line.2
  have hresult : (350000000:ℚ)*(boundedCandidates OMA.FiniteCore.primes.toFinset x).card ≤
      (upperLine j).1*(x:ℚ)+(upperLine j).2 := by
    linarith [mul_le_mul_of_nonneg_right hla (Nat.cast_nonneg (α:=ℚ) x)]
  exact_mod_cast hresult

end RoughEstimate

namespace RoughEstimate
open Finset ArithmeticFunction OMA.A202277Images OMA.S_oeis_a202277

/- Choose an upper line separately for each of the first one hundred square factors. The remaining reciprocal-square sum telescopes. -/
def tailBand (t : ℕ) : ℕ :=
  if t=1 then 24 else if t≤3 then 21 else if t≤7 then 18 else if t≤16 then 16 else 12

def rowRate (t : ℕ) : ℚ :=
  let b := upperLine (tailBand t)
  ((b.1:ℚ)/(350000000*sqDen t)) + (b.2:ℚ)/(350000000*16000000)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
lemma rates_checked : ∑ t ∈ Icc 1 100, rowRate t ≤ 637/10000 := by decide +kernel

lemma rate_bound (m t : ℕ) (hm : 16000000≤ m) (ht : 0<t) :
    ((boundedCandidates OMA.FiniteCore.primes.toFinset (m / sigma 1 (t^2))).card:ℚ) ≤
    rowRate t*m := by
  let b := upperLine (tailBand t)
  have hj : tailBand t<31 := by unfold tailBand; split_ifs <;> decide
  have h : (350000000:ℚ)*(boundedCandidates OMA.FiniteCore.primes.toFinset
        (m / sigma 1 (t^2))).card ≤ (b.1:ℚ)*(m/sigma 1 (t^2):ℕ)+b.2 := by
    exact_mod_cast core_upper (m / sigma 1 (t^2)) (tailBand t) hj
  have hd := Nat.cast_div_le (α:=ℚ) (m:=m) (n:=sigma 1 (t^2))
  have hmult := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℚ) b.1)
  have hmq : (16000000:ℚ)≤ m := by exact_mod_cast hm
  have hb := mul_le_mul_of_nonneg_right hmq (Nat.cast_nonneg (α:=ℚ) b.2)
  have hσ : (sigma 1 (t^2):ℚ) ≠ 0 := by
    have h₂ : 0<t^2 := by positivity
    exact_mod_cast (h₂.trans_le (self_le_sigma _ h₂)).ne'
  change _ ≤ ((b.1:ℚ)/(350000000*sqDen t)+(b.2:ℚ)/(350000000*16000000))*m
  rw [sqDen_eq,add_mul]
  rw [show (b.1:ℚ)/(350000000*(sigma 1 (t^2):ℚ))*m =
    b.1*(m/(sigma 1 (t^2):ℚ))/350000000 by ring]
  linarith

lemma large_no_hit (m : ℕ) (hm : 16000000≤ m) : countSigmaLe m + (values m).card < m := by
  have hp := PreimageEstimate.upper_large m
  have hz : ∀ p ∈ OMA.FiniteCore.primes.toFinset, p.Prime ∧ p%12≠1 := by
    decide +kernel
  have hv := values_bound_split m 100 0 (Nat.zero_le _) OMA.FiniteCore.primes.toFinset hz
  have vq := Nat.cast_le (α:=ℚ).mpr hv
  have hrows := sum_le_sum (s:=Icc 1 100) (fun t ht => rate_bound m t hm (mem_Icc.mp ht).1)
  have htail := row_tail m 100 (by decide)
  rw [← sum_mul] at hrows
  have hr := mul_le_mul_of_nonneg_right rates_checked (Nat.cast_nonneg (α:=ℚ) m)
  have hroot : 4000*m.sqrt ≤ m := by
    have hs : 4000 ≤ m.sqrt := Nat.le_sqrt.mpr hm
    exact (Nat.mul_le_mul_right m.sqrt hs).trans (Nat.sqrt_le m)
  have hsmall : (m/2).sqrt ≤ m.sqrt := Nat.sqrt_le_sqrt (Nat.div_le_self _ _)
  have hpq : (1000000:ℚ)*countSigmaLe m ≤ 681801*m+15592000000 := by exact_mod_cast hp
  have hm' : (16000000:ℚ)≤ m := by exact_mod_cast hm
  have hs' : (4000:ℚ)*m.sqrt ≤ m := by exact_mod_cast hroot
  have hs'' : ((m/2).sqrt:ℚ) ≤ m.sqrt := by exact_mod_cast hsmall
  have hhole := Nat.cast_nonneg (α:=ℚ) (baseHoles 0).card
  have hdiv := Nat.cast_div_le (α:=ℚ) (m:=m) (n:=24)
  push_cast at vq htail
  have final : (countSigmaLe m : ℚ)+(values m).card < m := by
    linarith
  exact_mod_cast final

end RoughEstimate

namespace PreimageEstimate

open Finset OMA.S_oeis_a202277

lemma identity_card (m z : ℕ) (hz : 0 < z) : (cut id m z).card = m/z := by
  have h : cut id m z = Icc 1 (m/z) := by
    ext n
    rw [mem_cut (f := id) (fun _ => le_rfl) hz, Finset.mem_Icc, Nat.le_div_iff_mul_le hz]
    simp [Nat.mul_comm]
    omega
  rw [h,Nat.card_Icc,Nat.add_sub_cancel]

lemma odd_error (m v : ℕ) (hv : 0 < v) :
    |2*((m/v : ℕ):ℚ) - 2*((m/(v*2) : ℕ):ℚ) - (m:ℚ)/v| ≤ 1 := by
  have qrem := Nat.mod_lt (m/v) (by decide : 0<2)
  have qdiv := Nat.mod_add_div (m/v) 2
  have hq1 : 2*((m/v)/2) ≤ m/v := by omega
  have hq2 : m/v ≤ 2*((m/v)/2)+1 := by omega
  have hu : (((m/v : ℕ) : ℚ) * v) ≤ m := by exact_mod_cast Nat.div_mul_le_self m v
  have hl : (m : ℚ) < (((m/v : ℕ) : ℚ)+1)*v := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul hv).mp (Nat.lt_succ_self (m/v))
  have hv' : (0:ℚ)<v := by exact_mod_cast hv
  have hu' := (le_div_iff₀ hv').mpr hu
  have hl' := (div_lt_iff₀ hv').mpr hl
  rw [← Nat.div_div_eq_div_mul]
  have hq1' : (2 : ℚ) * (((m/v)/2 : ℕ):ℚ) ≤ ((m/v : ℕ):ℚ) := by exact_mod_cast hq1
  have hq2' : ((m/v : ℕ):ℚ) ≤ 2 * (((m/v)/2 : ℕ):ℚ)+1 := by exact_mod_cast hq2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma two_control (k a : ℕ) (ha : 0<a) :
    Controlled (layer 2 id k a) (coefficient 2 k a) ((k : ℚ)+1) := by
  induction k generalizing a with
  | zero =>
    simpa using layer_control (p:=2) (by decide) (f:=id) (fun _ => le_rfl)
      (fun _ => rfl) base_control 0 a ha
  | succ k ih =>
    intro m z hz
    have hr := layer_recurrence (p:=2) (by decide) (f:=id)
      (fun _ => le_rfl) (fun _ => rfl) k m z a hz ha
    have zpos := Nat.mul_pos hz ha
    have z2pos := Nat.mul_pos zpos (by decide : 0<2)
    rw [← Nat.mul_assoc,identity_card _ _ z2pos,identity_card _ _ zpos] at hr
    have hq : ((cut (layer 2 id (k+1) a) m z).card : ℚ) +
        ((m/((z*a)*2) : ℕ):ℚ) = ((m/(z*a) : ℕ):ℚ) + (cut (layer 2 id k (2*a+1)) m z).card := by
      exact_mod_cast hr
    have hb := odd_error m (z*a) zpos
    have hi := ih (2*a+1) (Nat.succ_pos _) m z hz
    have he : deviation (layer 2 id (k+1) a) (coefficient 2 (k+1) a) m z =
        (2*((m/(z*a) : ℕ):ℚ) - 2*((m/(z*a*2) : ℕ):ℚ) - (m:ℚ)/(z*a : ℕ)) +
        deviation (layer 2 id k (2*a+1)) (coefficient 2 k (2*a+1)) m z := by
      simp only [deviation,coefficient,Nat.cast_mul,Nat.cast_ofNat]
      rw [show ((cut (layer 2 id (k+1) a) m z).card : ℚ) =
          ((m/(z*a) : ℕ):ℚ) + (cut (layer 2 id k (2*a+1)) m z).card - ((m/(z*a*2) : ℕ):ℚ)
          by linarith]
      ring
    rw [he]
    exact (abs_add_le _ _).trans ((add_le_add hb hi).trans (by push_cast; linarith))

def tightError : List (ℕ × ℕ) → ℚ
  | [] => 1
  | (p,k)::l =>
    if p=2 ∧ l=[] then (k:ℚ)+1 else (2*(k:ℚ)+1) * tightError l

lemma tight_control (l : List (ℕ × ℕ)) (hv : valid l = true) :
    Controlled (cost l) (slope l) (tightError l) := by
  induction l with
  | nil => exact base_control
  | cons pk l ih =>
    rcases pk with ⟨p,k⟩
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hv
    obtain ⟨⟨hp,hcop⟩,hl⟩ := hv
    by_cases h : p=2 ∧ l=[]
    · obtain ⟨rfl,rfl⟩ := h
      simpa [cost,slope,tightError] using two_control k 1 Nat.one_pos
    · have hr := (cap_correct l hl).1
      simpa only [cost,slope,tightError,if_neg h] using
        layer_control hp.pos hr.grows (hr.scaled p hcop) (ih hl) k 1 Nat.one_pos

lemma tight_integral (l : List (ℕ × ℕ)) (hv : valid l = true) (A B E : ℕ) (hB : 0<B)
    (hc : slope l ≤ (A : ℚ)/B) (he : (tightError l-1)/2 ≤ (E : ℚ))
    (m : ℕ) : B*countSigmaLe m ≤ A*m + B*E := by
  have hcv := tight_control l hv m 1 Nat.one_pos
  have ha := (abs_le.mp hcv).2
  simp only [deviation,Nat.cast_one,div_one] at ha
  have hnum : countSigmaLe m ≤ (cut (cost l) m 1).card := by
    apply card_le_card
    intro n hn
    obtain ⟨hi,hs⟩ := mem_filter.mp hn
    have hpos : 0 < n := (mem_Icc.mp hi).1
    exact mem_filter.mpr ⟨hi,by simpa only [one_mul] using
      (rep_sigma (cap_correct l hv).1 hpos).trans hs⟩
  have hn : (countSigmaLe m : ℚ) ≤ (cut (cost l) m 1).card := by exact_mod_cast hnum
  have hq : (0:ℚ)<B := by exact_mod_cast hB
  have hc' := mul_le_mul_of_nonneg_right hc (show (0:ℚ) ≤ m by positivity)
  have hb : (countSigmaLe m : ℚ) ≤ (A:ℚ)/B*m + E := by linarith
  have hmul := mul_le_mul_of_nonneg_left hb hq.le
  rw [mul_add, ← mul_assoc, show (B:ℚ)*(A/B) = A by field_simp] at hmul
  exact_mod_cast hmul

end PreimageEstimate

namespace OMA.A202277Bridge

open Finset OMA.A202277Images OMA.S_oeis_a202277 PreimageEstimate

def denTable : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 7
  | 3 => 13
  | 4 => 31
  | 5 => 31
  | 6 => 91
  | 7 => 57
  | 8 => 127
  | 9 => 121
  | 10 => 217
  | 11 => 133
  | 12 => 403
  | 13 => 183
  | 14 => 399
  | 15 => 403
  | 16 => 511
  | 17 => 307
  | 18 => 847
  | 19 => 381
  | 20 => 961
  | 21 => 741
  | 22 => 931
  | 23 => 553
  | 24 => 1651
  | 25 => 781
  | 26 => 1281
  | 27 => 1093
  | 28 => 1767
  | 29 => 871
  | 30 => 2821
  | 31 => 993
  | 32 => 2047
  | 33 => 1729
  | 34 => 2149
  | 35 => 1767
  | 36 => 3751
  | 37 => 1407
  | 38 => 2667
  | 39 => 2379
  | 40 => 3937
  | 41 => 1723
  | 42 => 5187
  | 43 => 1893
  | 44 => 4123
  | 45 => 3751
  | 46 => 3871
  | 47 => 2257
  | 48 => 6643
  | 49 => 2801
  | 50 => 5467
  | 51 => 3991
  | 52 => 5673
  | 53 => 2863
  | 54 => 7651
  | 55 => 4123
  | 56 => 7239
  | 57 => 4953
  | 58 => 6097
  | 59 => 3541
  | 60 => 12493
  | 61 => 3783
  | 62 => 6951
  | 63 => 6897
  | 64 => 8191
  | _ => 0

def den (t : ℕ) : ℕ := if t  ≤  64 then denTable t else t^2

lemma den_spec (t : ℕ) (ht : 0< t) :
    0 < den t ∧ den t  ≤  ArithmeticFunction.sigma 1 (t^2) := by
  by_cases h : t  ≤  64
  · have hs : ∀ i : Fin 65, denTable i = sqDen i := by decide +kernel
    rw [den,if_pos h,hs ⟨t,by omega⟩,sqDen_eq]
    exact ⟨by positivity,le_rfl⟩
  · rw [den,if_neg h]
    have hpos : 0< t^2 := by positivity
    exact ⟨hpos,self_le_sigma _ hpos⟩

lemma candidates_mono (Z : Finset ℕ) {x y : ℕ} (h : x  ≤  y) :
    boundedCandidates Z x ⊆ boundedCandidates Z y := by
  intro r hr
  obtain ⟨hc,hi⟩ := mem_inter.mp hr
  have hiy : r ∈ Icc 1 y := mem_Icc.mpr ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans h⟩
  refine mem_inter.mpr ⟨?_,hiy⟩
  rcases mem_union.mp hc with hr | hr
  · exact mem_union_left _ (mem_filter.mpr ⟨hiy,(mem_filter.mp hr).2⟩)
  · exact mem_union_right _ hr

def sumUp (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sumUp f n + f (n+1)

lemma sumUp_eq (f : ℕ → ℕ) (n : ℕ) : sumUp f n = ∑ t ∈ Icc 1 n, f t := by
  induction n with
  | zero => simp [sumUp]
  | succ n ih => rw [sumUp,ih,Finset.sum_Icc_succ_top (by omega : 1≤n+1)]

def rest (f : ℕ → ℕ) (u : ℕ) : ℕ :=
  sumUp (fun t => if t=1 then 0 else f (u/den t)) u.sqrt

lemma rows_separate (m u E H : ℕ) (hm : m ≤ u) (hE : E ≤ m) (hH : H ≤ (baseHoles E).card)
    (Z : Finset ℕ) (hZ : ∀ p ∈ Z, p.Prime ∧ p%12≠1)
    (f : ℕ → ℕ) (hf : ∀ x ≤ u, (boundedCandidates Z x).card ≤ f x) :
    (values m).card + H ≤ 6*(m/24+1) + (u/2).sqrt + (boundedCandidates Z m).card + rest f u := by
  have hrows := values_bound_full m E hE Z hZ
  have hs : (∑ t ∈ Icc 1 m.sqrt, (boundedCandidates Z (m/ArithmeticFunction.sigma 1 (t^2))).card) ≤
      (boundedCandidates Z m).card + rest f u := by
    calc
      _ ≤ ∑ t ∈ Icc 1 m.sqrt, ((if t=1 then (boundedCandidates Z m).card else 0) +
          (if t=1 then 0 else f (u/den t))) := by
        apply sum_le_sum
        intro t ht
        by_cases h : t=1
        · subst t; simp [ArithmeticFunction.sigma_one]
        · simp only [if_neg h,zero_add]
          have hden := den_spec t (mem_Icc.mp ht).1
          apply (card_le_card (candidates_mono Z _)).trans (hf _ (Nat.div_le_self _ _))
          exact (Nat.div_le_div_right hm).trans (Nat.div_le_div_left hden.2 hden.1)
      _ ≤ _ := by
        rw [sum_add_distrib,rest,sumUp_eq]
        apply add_le_add
        · simp only [Finset.sum_ite_eq',Finset.mem_Icc,le_refl,true_and]
          split <;> omega
        · apply sum_le_sum_of_subset
          exact fun t ht => mem_Icc.mpr ⟨(mem_Icc.mp ht).1,(mem_Icc.mp ht).2.trans (Nat.sqrt_le_sqrt hm)⟩
  have hb := Nat.sqrt_le_sqrt (Nat.div_le_div_right (c:=2) hm)
  omega

def cBudget (x : ℕ) : ℕ :=
  if x ≤ 4095 then smallC x else min ((43*x+230000)/1000) ((46*x+80000)/1000)

lemma cBudget_sound (Z : Finset ℕ)
    (hsmall : ∀ x ≤ 4095, (boundedCandidates Z x).card ≤ smallC x)
    (hmedium : ∀ x ≤ 16000000, 1000*(boundedCandidates Z x).card ≤ 43*x+230000 ∧
      1000*(boundedCandidates Z x).card ≤ 46*x+80000) (x : ℕ) (hx : x ≤ 16000000) :
    (boundedCandidates Z x).card ≤ cBudget x := by
  rw [cBudget]
  split
  · exact hsmall x ‹_›
  · obtain ⟨a,b⟩ := hmedium x hx
    omega

def cSlope (second : Bool) : ℕ := if second then 46000 else 43000
def cError (second : Bool) : ℕ := if second then 80 else 230

lemma cLine_sound {x n : ℕ} (hs : 1000*n ≤ 43*x+230000 ∧ 1000*n ≤ 46*x+80000)
    (s : Bool) : 1000000*n ≤ cSlope s*x + 1000000*cError s := by
  cases s <;> simp [cSlope,cError] <;> omega

end OMA.A202277Bridge

namespace OMA.A202277Bridge

open OMA.A202277Images OMA.S_oeis_a202277 PreimageEstimate

def pLayout : ℕ → List (ℕ × ℕ)
  | 0 => [(7, 1), (5, 1), (3, 2), (2, 4)]
  | 1 => [(11, 1), (7, 1), (5, 1), (3, 2), (2, 4)]
  | 2 => [(13, 1), (11, 1), (7, 1), (5, 1), (3, 2), (2, 3)]
  | 3 => [(13, 1), (11, 1), (7, 1), (5, 1), (3, 2), (2, 4)]
  | 4 => [(17, 1), (13, 1), (11, 1), (7, 1), (5, 1), (3, 2), (2, 4)]
  | 5 => [(17, 1), (13, 1), (11, 1), (7, 1), (5, 2), (3, 3), (2, 5)]
  | _ => []

def pRate : ℕ → ℕ
  | 0 => 694548
  | 1 => 689286
  | 2 => 686416
  | 3 => 685499
  | 4 => 683259
  | 5 => 681801
  | _ => 0

def pBias : ℕ → ℕ
  | 0 => 112
  | 1 => 337
  | 2 => 810
  | 3 => 1012
  | 4 => 3037
  | 5 => 8505
  | _ => 0


lemma pLine_sound (i : ℕ) (hi : i < 6) (m : ℕ) :
    1000000*countSigmaLe m ≤ pRate i*m + 1000000*pBias i := by
  apply tight_integral (pLayout i) _ (pRate i) 1000000 (pBias i) (by decide)
  all_goals interval_cases i <;> decide +kernel

abbrev Band := ℕ × ℕ × Bool

def checkBand (l h : ℕ) (b : Band) : Bool :=
  decide (b.1 ≤ 16000000 ∧ b.2.1 < 6 ∧ 4*(pRate b.2.1+cSlope b.2.2) ≤ 3000000 ∧
    4000000*(pBias b.2.1+cError b.2.2) + 1000000*(24+4*((b.1/2).sqrt+rest cBudget b.1)) <
      (3000000-4*(pRate b.2.1+cSlope b.2.2))*l + 4000000*h)

lemma band_sound (Z : Finset ℕ) (hZ : ∀ p ∈ Z, p.Prime ∧ p%12≠1)
    (hsmall : ∀ x ≤ 4095, (boundedCandidates Z x).card ≤ smallC x)
    (hmedium : ∀ x ≤ 16000000, 1000*(boundedCandidates Z x).card ≤ 43*x+230000 ∧
      1000*(boundedCandidates Z x).card ≤ 46*x+80000)
    (m l E H : ℕ) (b : Band) (hl : l ≤ m) (hu : m ≤ b.1) (hE : E ≤ m)
    (hH : H ≤ (baseHoles E).card) (hcheck : checkBand l H b = true) :
    countSigmaLe m + (values m).card < m := by
  rcases b with ⟨u,i,j⟩
  simp only [checkBand,decide_eq_true_eq] at hcheck
  obtain ⟨hub,hi,ha,ht⟩ := hcheck
  have hv := rows_separate m u E H hu hE hH Z hZ cBudget
    (fun x hx => cBudget_sound Z hsmall hmedium x (hx.trans hub))
  have hp := pLine_sound i hi m
  have hc := cLine_sound (hmedium m (hu.trans hub)) j
  have hf := Nat.div_mul_le_self m 24
  have he : (3000000-4*(pRate i+cSlope j))*m + 4*(pRate i+cSlope j)*m = 3000000*m := by
    rw [←Nat.add_mul,Nat.sub_add_cancel ha]
  have hg := Nat.mul_le_mul_left (3000000-4*(pRate i+cSlope j)) hl
  nlinarith only [hv,hp,hc,hf,he,hg,ht]

def checkBands (h top : ℕ) : ℕ → List Band → Bool
  | l,[] => decide (top < l)
  | l,b::bs => checkBand l h b && checkBands h top (b.1+1) bs

lemma bands_sound (Z : Finset ℕ) (hZ : ∀ p ∈ Z, p.Prime ∧ p%12≠1)
    (hsmall : ∀ x ≤ 4095, (boundedCandidates Z x).card ≤ smallC x)
    (hmedium : ∀ x ≤ 16000000, 1000*(boundedCandidates Z x).card ≤ 43*x+230000 ∧
      1000*(boundedCandidates Z x).card ≤ 46*x+80000)
    (m E H top : ℕ) (hE : E ≤ m) (hH : H ≤ (baseHoles E).card) (hm : m ≤ top)
    (l : ℕ) (bs : List Band) (hl : l ≤ m) (hc : checkBands H top l bs = true) :
    countSigmaLe m + (values m).card < m := by
  induction bs generalizing l with
  | nil =>
    simp only [checkBands,decide_eq_true_eq] at hc
    omega
  | cons b bs ih =>
    simp only [checkBands,Bool.and_eq_true] at hc
    by_cases h : m ≤ b.1
    · exact band_sound Z hZ hsmall hmedium m l E H b hl h hE hH hc.1
    · exact ih (b.1+1) (by omega) hc.2

def lowerBands : List Band :=
  [(32767,0,true)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lower_pass : checkBands 1260 32767 16384 lowerBands = true := by decide +kernel

def upperBands : List Band :=
  [(93588,0,true),(131043,1,false),(159840,1,false),(182461,1,false),(202852,2,false),
    (221672,2,false),(237397,3,false),(252940,3,false),(268323,3,false),(283044,3,false),
    (297309,3,false),(311295,3,false),(324899,3,false),(338589,3,false),(352702,3,false),
    (366932,3,false),(379547,3,false),(392748,3,false),(405999,3,false),(419838,3,false),
    (433999,3,false),(448785,3,false),(464047,3,false),(479912,3,false),(495615,3,false),
    (511167,3,false),(525425,3,false),(540630,3,false),(554761,3,false),(570151,3,false),
    (586130,3,false),(602818,3,false),(620681,3,false),(640242,3,false),(660454,3,false),
    (681999,3,false),(704885,3,false),(729863,3,false),(755026,3,false),(782697,3,false),
    (812496,3,false),(844930,3,false),(880046,3,false),(916026,3,false),(956724,4,false),
    (1006446,4,false),(1067744,4,false),(1141636,4,false),(1231939,4,false),(1339757,4,false),
    (1472327,4,false),(1633983,4,false),(1830366,4,false),(2076658,4,false),(2382771,4,false),
    (2771430,4,false),(3261790,4,false),(3883684,4,false),(4688077,5,false),(5791120,5,false),
    (7308134,5,false),(9414187,5,false),(12356364,5,false),(16000000,5,false)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma upper_pass : checkBands 2683 16000000 32768 upperBands = true := by decide +kernel


lemma medium_bridge (Z : Finset ℕ) (hZ : ∀ p ∈ Z, p.Prime ∧ p%12≠1)
    (hsmall : ∀ x ≤ 4095, (boundedCandidates Z x).card ≤ smallC x)
    (hmedium : ∀ x ≤ 16000000, 1000*(boundedCandidates Z x).card ≤ 43*x+230000 ∧
      1000*(boundedCandidates Z x).card ≤ 46*x+80000)
    (h₁ : 1260 ≤ (baseHoles 16384).card) (h₂ : 2683 ≤ (baseHoles 32768).card)
    (m : ℕ) (hl : 16384 ≤ m) (hu : m ≤ 16000000) :
    countSigmaLe m + (values m).card < m := by
  by_cases h : m ≤ 32767
  · exact bands_sound Z hZ hsmall hmedium m 16384 1260 32767 hl h₁ h
      16384 lowerBands hl lower_pass
  · exact bands_sound Z hZ hsmall hmedium m 32768 2683 16000000 (by omega) h₂ hu
      32768 upperBands (by omega) upper_pass

end OMA.A202277Bridge

theorem OMA.solution : type_of% @OMA.S_oeis_a202277.main := by
  ext m
  by_cases hs : m ≤ 16384
  · exact OMA.FiniteSigma.small_cases m hs
  have hlt : OMA.S_oeis_a202277.countSigmaLe m + (OMA.A202277Images.values m).card < m := by
    by_cases hl : 16000000 ≤ m
    · exact RoughEstimate.large_no_hit m hl
    · exact OMA.A202277Bridge.medium_bridge OMA.FiniteCore.primes.toFinset (by decide +kernel)
        OMA.FiniteCore.small_bound OMA.FiniteCore.medium OMA.FiniteSigma.holes_16384
        OMA.FiniteSigma.holes_32768 m (by omega) (by omega)
  have hc := OMA.A202277Images.values_complement m
  have hleft : m ∉ OMA.S_oeis_a202277.S := by
    intro hm
    have he : OMA.S_oeis_a202277.countSigmaLe m = OMA.S_oeis_a202277.countNonSigma m := hm.2
    omega
  have hright : m ∉ ({2,537,639,647,653,655,657,661,663,672,674,684,686} : Set ℕ) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  exact iff_of_false hleft hright
