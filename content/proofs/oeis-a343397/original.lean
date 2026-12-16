import OMAStatements.S_oeis_a343397

/-!
# A343397: the conjecture is false

The number `n = 286592700022252527` is not of the form `2 ^ x + [y ^ 2 / 3] + [z ^ 2 / 4]` with `x, y, z` positive.

* Put `s = n - 2 ^ x`. Splitting `y` mod 3 and `z` mod 2, `s = [y^2/3] + [z^2/4]` makes one of
  `s`, `3 s + 1`, `4 s + 1`, `12 s + 7` equal to `a ^ 2 + 3 b ^ 2` (lemma `forms`).
* A prime `p = 2 (mod 3)`, including `2`, divides a nonzero `a ^ 2 + 3 b ^ 2` to an even power. So a divisor `F`
  of a value `V`, with `F = 2 (mod 3)` and `gcd F (V / F) = 1`, rules `V` out. No primality proofs are needed.
* For each `x` with `2 ^ x <= n` and each of the four values, `F` is the value with its factors 3 removed when that is
  `2 mod 3`, and otherwise the entry of `table`.

How `n` was found: residues of `n` modulo powers of 2 and 3 and squares of small primes `= 2 (mod 3)` were chosen
so that most values are excluded by congruences; a GPU sieve over larger primes `= 2 (mod 3)` then picked
candidates inside these classes, and their values were factored. `n` is not claimed to be the smallest counterexample.
-/

namespace SunA343397


/-- If an odd prime `p ≡ 2 (mod 3)` divides `a ^ 2 + 3 * b ^ 2`, it divides `a` and `b`. -/
lemma dvd_both {p a b : ℕ} (hp : p.Prime) (h3 : p % 3 = 2) (h2 : p ≠ 2)
    (h : p ∣ a ^ 2 + 3 * b ^ 2) : p ∣ a ∧ p ∣ b := by
  have : Fact p.Prime := ⟨hp⟩
  have hz : (a : ZMod p) ^ 2 + 3 * (b : ZMod p) ^ 2 = 0 := by
    have := (ZMod.natCast_eq_zero_iff (a ^ 2 + 3 * b ^ 2) p).mpr h
    push_cast at this
    exact this
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have : (p : ℕ) ∣ 2 := by
      have := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h0)
      exact this
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this
    exact h2 this
  have h3ne : (3 : ZMod p) ≠ 0 := by
    intro h0
    have : (p : ℕ) ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by exact_mod_cast h0)
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp this
    omega
  have hb : (b : ZMod p) = 0 := by
    by_contra hne
    set u : ZMod p := (a : ZMod p) * (b : ZMod p)⁻¹ with hu
    have h1 : (b : ZMod p) * (b : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ hne
    have ha2 : (a : ZMod p) ^ 2 = -3 * (b : ZMod p) ^ 2 := by linear_combination hz
    have hu2 : u ^ 2 = -3 := by
      calc u ^ 2 = (a : ZMod p) ^ 2 * ((b : ZMod p)⁻¹) ^ 2 := by rw [hu]; ring
        _ = -3 * ((b : ZMod p) * (b : ZMod p)⁻¹) ^ 2 := by rw [ha2]; ring
        _ = -3 := by rw [h1]; ring
    set w : ZMod p := (u - 1) * (2 : ZMod p)⁻¹ with hw
    have h2i : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2ne
    have hw2 : w ^ 2 + w + 1 = 0 := by
      have : (2 : ZMod p) ^ 2 * (w ^ 2 + w + 1) = u ^ 2 + 3 := by
        rw [hw]; linear_combination ((u - 1) ^ 2 * (2 * (2 : ZMod p)⁻¹ + 1) + 2 * (u - 1)) * h2i
      rw [hu2] at this
      have h4 : (2 : ZMod p) ^ 2 ≠ 0 := pow_ne_zero 2 h2ne
      have : (2 : ZMod p) ^ 2 * (w ^ 2 + w + 1) = 0 := by rw [this]; ring
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h h4
      · exact h
    have hw3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw2
    have hw1 : w ≠ 1 := by
      intro h1
      rw [h1] at hw2
      apply h3ne
      linear_combination hw2
    have hw0 : w ≠ 0 := by
      intro h0; rw [h0] at hw3; simp at hw3
    have hord : orderOf w = 3 := orderOf_eq_prime hw3 hw1
    have hdvd : orderOf w ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one hw0
    rw [hord] at hdvd
    have := hp.two_le
    omega
  have ha : (a : ZMod p) = 0 := by
    rw [hb] at hz
    have : (a : ZMod p) ^ 2 = 0 := by simpa using hz
    exact pow_eq_zero_iff two_ne_zero |>.mp this
  exact ⟨(ZMod.natCast_eq_zero_iff a p).mp ha, (ZMod.natCast_eq_zero_iff b p).mp hb⟩

/-- `a ^ 2 + 3 * b ^ 2` with `2 ∣` it: either both even, or the value is `4 mod 8`. -/
lemma two_case (a b : ℕ) (h : 2 ∣ a ^ 2 + 3 * b ^ 2) :
    (2 ∣ a ∧ 2 ∣ b) ∨ (a ^ 2 + 3 * b ^ 2) % 8 = 4 := by
  rcases Nat.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> rcases Nat.even_or_odd b with ⟨l, rfl⟩ | ⟨l, rfl⟩
  · left; exact ⟨⟨k, by ring⟩, ⟨l, by ring⟩⟩
  · exfalso; have : (k + k) ^ 2 + 3 * (2 * l + 1) ^ 2 = 2 * (2 * k ^ 2 + 6 * l ^ 2 + 6 * l + 1) + 1 := by ring
    rw [this] at h; omega
  · exfalso; have : (2 * k + 1) ^ 2 + 3 * (l + l) ^ 2 = 2 * (2 * k ^ 2 + 2 * k + 6 * l ^ 2) + 1 := by ring
    rw [this] at h; omega
  · right
    have : (2 * k + 1) ^ 2 + 3 * (2 * l + 1) ^ 2 = 4 * (k * (k + 1) + 3 * (l * (l + 1))) + 4 := by ring
    rw [this]
    have hk : 2 ∣ k * (k + 1) := (Nat.even_mul_succ_self k).two_dvd
    have hl : 2 ∣ l * (l + 1) := (Nat.even_mul_succ_self l).two_dvd
    omega

/-- Primes `p ≡ 2 (mod 3)` (including `2`) divide a nonzero `a ^ 2 + 3 * b ^ 2` to an even power. -/
lemma even_val {p : ℕ} (hp : p.Prime) (h3 : p % 3 = 2) (N : ℕ) :
    ∀ a b : ℕ, N = a ^ 2 + 3 * b ^ 2 → N ≠ 0 → Even (padicValNat p N) := by
  have : Fact p.Prime := ⟨hp⟩
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro a b hN h0
    by_cases hd : p ∣ N
    · have key : (p ∣ a ∧ p ∣ b) ∨ (p = 2 ∧ N % 8 = 4) := by
        by_cases h2 : p = 2
        · subst h2
          rcases two_case a b (hN ▸ hd) with h | h
          · exact Or.inl h
          · exact Or.inr ⟨rfl, hN ▸ h⟩
        · exact Or.inl (dvd_both hp h3 h2 (hN ▸ hd))
      rcases key with ⟨⟨c, rfl⟩, ⟨d, rfl⟩⟩ | ⟨rfl, h8⟩
      · have hM : N = p ^ 2 * (c ^ 2 + 3 * d ^ 2) := by rw [hN]; ring
        have hM0 : c ^ 2 + 3 * d ^ 2 ≠ 0 := by rintro hz; rw [hz] at hM; simp at hM; exact h0 hM
        have hlt : c ^ 2 + 3 * d ^ 2 < N := by
          have h4 : 4 ≤ p ^ 2 := by have := hp.two_le; nlinarith
          rw [hM]; have := Nat.pos_of_ne_zero hM0; nlinarith
        have hev := ih _ hlt c d rfl hM0
        rw [hM, padicValNat.mul (pow_ne_zero 2 hp.ne_zero) hM0, padicValNat.prime_pow]
        exact even_two.add hev
      · obtain ⟨m, hm⟩ : 4 ∣ N := by omega
        have hm2 : ¬ 2 ∣ m := by omega
        have hm0 : m ≠ 0 := by omega
        rw [hm, padicValNat.mul (by norm_num) hm0, padicValNat.eq_zero_of_not_dvd hm2,
          show (4 : ℕ) = 2 ^ 2 by norm_num, padicValNat.prime_pow]
        exact ⟨1, rfl⟩
    · rw [padicValNat.eq_zero_of_not_dvd hd]
      exact Even.zero

/-- A number not divisible by 3 in which primes `≡ 2 (mod 3)` occur to even powers is `1 mod 3`. -/
lemma mod_three (f : ℕ) : f % 3 ≠ 0 →
    (∀ p : ℕ, p.Prime → p % 3 = 2 → Even (padicValNat p f)) → f % 3 = 1 := by
  induction f using Nat.strong_induction_on with
  | _ f ih =>
    intro h3 hev
    by_cases h1 : f = 1
    · rw [h1]
    have hf0 : f ≠ 0 := by rintro rfl; simp at h3
    have hp := Nat.minFac_prime h1
    set p := f.minFac with hpdef
    have : Fact p.Prime := ⟨hp⟩
    have hpf : p ∣ f := Nat.minFac_dvd f
    have hp3 : p % 3 ≠ 0 := by
      intro h; obtain ⟨k, hk⟩ := hpf
      have : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp this
      rw [hk, ← this] at h3; simp at h3
    by_cases hq : p % 3 = 2
    · have hne : padicValNat p f ≠ 0 := by
        have := one_le_padicValNat_of_dvd hf0 hpf; omega
      obtain ⟨k, hk⟩ := hev p hp hq
      have h2 : p ^ 2 ∣ f := by rw [padicValNat_dvd_iff_le hf0]; omega
      obtain ⟨g, hg⟩ := h2
      have hg0 : g ≠ 0 := by rintro rfl; simp at hg; exact hf0 hg
      have hlt : g < f := by
        rw [hg]; have := Nat.pos_of_ne_zero hg0; have h4 : 4 ≤ p ^ 2 := by have := hp.two_le; nlinarith
        nlinarith
      have hg3 : g % 3 ≠ 0 := by intro h; rw [hg, Nat.mul_mod, h] at h3; simp at h3
      have hg1 := ih g hlt hg3 (by
        intro q hq' hq3
        have : Fact q.Prime := ⟨hq'⟩
        have h := hev q hq' hq3
        rw [hg, padicValNat.mul (pow_ne_zero 2 hp.ne_zero) hg0, padicValNat.pow] at h
        exact (Nat.even_add.mp h).mp (even_two_mul _))
      have hsq : p ^ 2 % 3 = 1 := by simp [Nat.pow_mod, hq]
      rw [hg, Nat.mul_mod, hsq, hg1]
    · have hp1 : p % 3 = 1 := by omega
      obtain ⟨g, hg⟩ := hpf
      have hg0 : g ≠ 0 := by rintro rfl; simp at hg; exact hf0 hg
      have hlt : g < f := by rw [hg]; have := hp.two_le; have := Nat.pos_of_ne_zero hg0; nlinarith
      have hg3 : g % 3 ≠ 0 := by intro h; rw [hg, Nat.mul_mod, h] at h3; simp at h3
      have hg1 := ih g hlt hg3 (by
        intro q hq' hq3
        have : Fact q.Prime := ⟨hq'⟩
        have h := hev q hq' hq3
        have hqp : ¬ q ∣ p := fun hd => by
          rw [(Nat.prime_dvd_prime_iff_eq hq' hp).mp hd] at hq3; omega
        rwa [hg, padicValNat.mul hp.ne_zero hg0, padicValNat.eq_zero_of_not_dvd hqp, zero_add] at h)
      rw [hg, Nat.mul_mod, hp1, hg1]

/-- Certificate: `V = F * G`, `gcd F G = 1`, `F ≡ 2 (mod 3)` rules out `V = a ^ 2 + 3 * b ^ 2`. -/
lemma not_rep {a b F G : ℕ} (h : a ^ 2 + 3 * b ^ 2 = F * G) (hg : G ≠ 0)
    (hc : Nat.gcd F G = 1) (h3 : F % 3 = 2) : False := by
  have hf : F ≠ 0 := by rintro rfl; simp at h3
  have := mod_three F (by omega) (by
    intro p hp hp3
    have : Fact p.Prime := ⟨hp⟩
    by_cases hd : p ∣ F
    · have hng : ¬ p ∣ G := fun hdg => hp.one_lt.ne' (Nat.dvd_one.mp (hc ▸ Nat.dvd_gcd hd hdg))
      have hev := even_val hp hp3 (F * G) a b h.symm (mul_ne_zero hf hg)
      rwa [padicValNat.mul hf hg, padicValNat.eq_zero_of_not_dvd hng, add_zero] at hev
    · rw [padicValNat.eq_zero_of_not_dvd hd]; exact Even.zero)
  omega

/-- `s = [y^2/3] + [z^2/4]` forces one of `s`, `3s+1`, `4s+1`, `12s+7` to be `a^2 + 3 b^2`. -/
lemma forms (y z s : ℕ) (h : y ^ 2 / 3 + z ^ 2 / 4 = s) :
    (∃ a b, a ^ 2 + 3 * b ^ 2 = s) ∨ (∃ a b, a ^ 2 + 3 * b ^ 2 = 3 * s + 1) ∨
    (∃ a b, a ^ 2 + 3 * b ^ 2 = 4 * s + 1) ∨ (∃ a b, a ^ 2 + 3 * b ^ 2 = 12 * s + 7) := by
  obtain ⟨u, r, hr, rfl⟩ : ∃ u r, r < 3 ∧ y = 3 * u + r := ⟨y / 3, y % 3, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod y 3).symm⟩
  obtain ⟨w, t, ht, rfl⟩ : ∃ w t, t < 2 ∧ z = 2 * w + t := ⟨z / 2, z % 2, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod z 2).symm⟩
  interval_cases r <;> interval_cases t
  · left; refine ⟨w, u, ?_⟩
    have e1 : (3 * u + 0) ^ 2 / 3 = 3 * u ^ 2 := by
      rw [show (3 * u + 0) ^ 2 = 3 * (3 * u ^ 2) by ring]; omega
    have e2 : (2 * w + 0) ^ 2 / 4 = w ^ 2 := by
      rw [show (2 * w + 0) ^ 2 = 4 * w ^ 2 by ring]; omega
    rw [e1, e2] at h; omega
  · right; right; left; refine ⟨2 * w + 1, 2 * u, ?_⟩
    have e1 : (3 * u + 0) ^ 2 / 3 = 3 * u ^ 2 := by
      rw [show (3 * u + 0) ^ 2 = 3 * (3 * u ^ 2) by ring]; omega
    have e2 : (2 * w + 1) ^ 2 / 4 = w ^ 2 + w := by
      rw [show (2 * w + 1) ^ 2 = 4 * (w ^ 2 + w) + 1 by ring]; omega
    rw [e1, e2] at h; subst h; ring
  · right; left; refine ⟨3 * u + 1, w, ?_⟩
    have e1 : (3 * u + 1) ^ 2 / 3 = 3 * u ^ 2 + 2 * u := by
      rw [show (3 * u + 1) ^ 2 = 3 * (3 * u ^ 2 + 2 * u) + 1 by ring]; omega
    have e2 : (2 * w + 0) ^ 2 / 4 = w ^ 2 := by
      rw [show (2 * w + 0) ^ 2 = 4 * w ^ 2 by ring]; omega
    rw [e1, e2] at h; subst h; ring
  · right; right; right; refine ⟨2 * (3 * u + 1), 2 * w + 1, ?_⟩
    have e1 : (3 * u + 1) ^ 2 / 3 = 3 * u ^ 2 + 2 * u := by
      rw [show (3 * u + 1) ^ 2 = 3 * (3 * u ^ 2 + 2 * u) + 1 by ring]; omega
    have e2 : (2 * w + 1) ^ 2 / 4 = w ^ 2 + w := by
      rw [show (2 * w + 1) ^ 2 = 4 * (w ^ 2 + w) + 1 by ring]; omega
    rw [e1, e2] at h; subst h; ring
  · right; left; refine ⟨3 * u + 2, w, ?_⟩
    have e1 : (3 * u + 2) ^ 2 / 3 = 3 * u ^ 2 + 4 * u + 1 := by
      rw [show (3 * u + 2) ^ 2 = 3 * (3 * u ^ 2 + 4 * u + 1) + 1 by ring]; omega
    have e2 : (2 * w + 0) ^ 2 / 4 = w ^ 2 := by
      rw [show (2 * w + 0) ^ 2 = 4 * w ^ 2 by ring]; omega
    rw [e1, e2] at h; subst h; ring
  · right; right; right; refine ⟨2 * (3 * u + 2), 2 * w + 1, ?_⟩
    have e1 : (3 * u + 2) ^ 2 / 3 = 3 * u ^ 2 + 4 * u + 1 := by
      rw [show (3 * u + 2) ^ 2 = 3 * (3 * u ^ 2 + 4 * u + 1) + 1 by ring]; omega
    have e2 : (2 * w + 1) ^ 2 / 4 = w ^ 2 + w := by
      rw [show (2 * w + 1) ^ 2 = 4 * (w ^ 2 + w) + 1 by ring]; omega
    rw [e1, e2] at h; subst h; ring


def kf (f : ℕ) : ℕ := if f = 0 then 1 else if f = 1 then 3 else if f = 2 then 4 else 12
def cf (f : ℕ) : ℕ := if f = 0 then 0 else if f = 1 then 1 else if f = 2 then 1 else 7

def factorFor (L : List (ℕ × ℕ × ℕ)) (x f V : ℕ) : ℕ :=
  let o := V / Nat.gcd V (3 ^ 100)
  if Nat.beq (o % 3) 2 then o
  else match L.find? (fun t => Nat.beq t.1 x && Nat.beq t.2.1 f) with
    | some t => t.2.2
    | none => 0

def good (L : List (ℕ × ℕ × ℕ)) (n x f : ℕ) : Bool :=
  let V := kf f * (n - 2 ^ x) + cf f
  let F := factorFor L x f V
  Nat.blt n (2 ^ x) || (Nat.beq (V % F) 0 && Nat.beq (Nat.gcd F (V / F)) 1 && Nat.beq (F % 3) 2)

lemma good_spec {L : List (ℕ × ℕ × ℕ)} {n x f a b : ℕ} (hg : good L n x f = true) (hx : 2 ^ x ≤ n)
    (h : a ^ 2 + 3 * b ^ 2 = kf f * (n - 2 ^ x) + cf f) : False := by
  simp only [good, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hg
  rcases hg with hlt | ⟨⟨hmod, hgcd⟩, h3⟩
  · omega
  · set V := kf f * (n - 2 ^ x) + cf f with hV
    set F := factorFor L x f V
    have hFV : F * (V / F) = V := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
    refine not_rep (h.trans hFV.symm) ?_ hgcd h3
    intro h0
    rw [h0, Nat.gcd_zero_right] at hgcd
    rw [hgcd] at h3
    norm_num at h3

def goodAll (L : List (ℕ × ℕ × ℕ)) (n K : ℕ) : Bool :=
  (List.range K).all fun x => Nat.beq x 0 || (List.range 4).all fun f => good L n x f

theorem not_form {L : List (ℕ × ℕ × ℕ)} {n K : ℕ} (hK : n < 2 ^ K) (hall : goodAll L n K = true)
    (x y z : ℕ) (hx0 : 0 < x) : 2 ^ x + y ^ 2 / 3 + z ^ 2 / 4 ≠ n := by
  intro h
  have hxn : 2 ^ x ≤ n := by omega
  have hx : x < K := by
    by_contra hh
    have h1 : 2 ^ K ≤ 2 ^ x := Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hh)
    omega
  simp only [goodAll, List.all_eq_true, List.mem_range, Bool.or_eq_true, Nat.beq_eq] at hall
  have hs : y ^ 2 / 3 + z ^ 2 / 4 = n - 2 ^ x := by omega
  have hg := fun f hf => ((hall x hx).resolve_left (by omega)) f hf
  rcases forms y z _ hs with ⟨a, b, hab⟩ | ⟨a, b, hab⟩ | ⟨a, b, hab⟩ | ⟨a, b, hab⟩
  · exact good_spec (hg 0 (by norm_num)) hxn (by simp [kf, cf]; exact hab)
  · exact good_spec (hg 1 (by norm_num)) hxn (by simp [kf, cf]; exact hab)
  · exact good_spec (hg 2 (by norm_num)) hxn (by simp [kf, cf]; exact hab)
  · exact good_spec (hg 3 (by norm_num)) hxn (by simp [kf, cf]; exact hab)

def table : List (ℕ × ℕ × ℕ) := [
  (1, 0, 11),
  (1, 1, 8),
  (1, 3, 17),
  (2, 1, 2),
  (2, 3, 480113),
  (3, 0, 53),
  (3, 1, 2),
  (3, 3, 5),
  (4, 1, 2),
  (4, 2, 5),
  (4, 3, 383),
  (5, 0, 5),
  (5, 1, 2),
  (5, 3, 59),
  (6, 1, 2),
  (6, 2, 17),
  (6, 3, 11),
  (7, 0, 281),
  (7, 1, 2),
  (7, 3, 5),
  (8, 1, 2),
  (8, 3, 41),
  (9, 0, 5),
  (9, 1, 2),
  (9, 3, 17),
  (10, 1, 2),
  (10, 2, 2441),
  (10, 3, 137),
  (11, 0, 11),
  (11, 1, 2),
  (11, 3, 5),
  (12, 1, 2),
  (12, 3, 881),
  (13, 0, 5),
  (13, 1, 2),
  (13, 3, 396887),
  (14, 1, 2),
  (14, 3, 503),
  (15, 0, 12917),
  (15, 1, 2),
  (15, 3, 5),
  (16, 1, 2),
  (16, 2, 5),
  (16, 3, 11),
  (17, 0, 5),
  (17, 1, 2),
  (17, 3, 17),
  (18, 1, 2),
  (18, 2, 66052997),
  (18, 3, 71),
  (19, 0, 89),
  (19, 1, 2),
  (19, 3, 125),
  (20, 1, 2),
  (20, 3, 23),
  (21, 0, 59),
  (21, 1, 2),
  (21, 3, 1217063),
  (22, 1, 2),
  (22, 2, 17),
  (22, 3, 593),
  (23, 0, 5237),
  (23, 1, 2),
  (23, 3, 5),
  (24, 1, 2),
  (24, 3, 53),
  (25, 0, 5),
  (25, 1, 2),
  (25, 3, 17),
  (26, 1, 2),
  (26, 3, 11),
  (27, 0, 1267067),
  (27, 1, 2),
  (27, 3, 5),
  (28, 1, 2),
  (28, 2, 5),
  (28, 3, 41),
  (29, 0, 5),
  (29, 1, 2),
  (29, 3, 47),
  (30, 1, 2),
  (30, 3, 173),
  (31, 0, 11),
  (31, 1, 2),
  (31, 3, 5),
  (32, 1, 2),
  (32, 3, 1103),
  (33, 0, 5),
  (33, 1, 2),
  (33, 3, 17),
  (34, 1, 2),
  (34, 2, 11),
  (34, 3, 113),
  (35, 0, 863),
  (35, 1, 2),
  (35, 3, 5),
  (36, 1, 2),
  (36, 2, 5),
  (36, 3, 11),
  (37, 0, 5),
  (37, 1, 2),
  (37, 3, 85517),
  (38, 1, 2),
  (38, 3, 3833),
  (39, 0, 7757),
  (39, 1, 2),
  (39, 3, 521),
  (40, 1, 2),
  (40, 2, 5),
  (40, 3, 83),
  (41, 0, 11),
  (41, 1, 2),
  (41, 3, 17),
  (42, 1, 2),
  (42, 2, 417161),
  (42, 3, 23),
  (43, 0, 23909),
  (43, 1, 2),
  (43, 3, 5),
  (44, 1, 2),
  (44, 3, 102563),
  (45, 0, 5),
  (45, 1, 2),
  (45, 3, 1931),
  (46, 1, 2),
  (46, 2, 17),
  (46, 3, 11),
  (47, 0, 3347),
  (47, 1, 2),
  (47, 3, 5),
  (48, 1, 2),
  (48, 3, 41),
  (49, 0, 5),
  (49, 1, 2),
  (49, 3, 17),
  (50, 1, 2),
  (50, 3, 101),
  (51, 0, 11),
  (51, 1, 2),
  (51, 3, 5),
  (52, 1, 2),
  (52, 2, 41),
  (52, 3, 47),
  (53, 0, 5),
  (53, 1, 2),
  (53, 3, 23),
  (54, 1, 2),
  (54, 2, 11),
  (54, 3, 29),
  (55, 0, 53),
  (55, 1, 2),
  (55, 3, 5),
  (56, 1, 2),
  (56, 3, 11),
  (57, 0, 5),
  (57, 1, 2),
  (57, 3, 17)]

set_option maxRecDepth 100000 in
theorem table_good : goodAll table 286592700022252527 58 = true := by
  decide +kernel

end SunA343397

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a343397.main) := by
  intro h
  obtain ⟨x, y, z, hx, -, -, he⟩ := h 286592700022252527 (by norm_num)
  exact SunA343397.not_form (by norm_num) SunA343397.table_good x y z hx he
