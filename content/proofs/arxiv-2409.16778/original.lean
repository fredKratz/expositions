import OMAStatements.S_arxiv_2409_16778
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CliqueRefinement

open Polynomial

/- A vertex is coded by a low degree polynomial. Each old colour
   gets its own evaluation point. -/
theorem hashes {n m k q : ℕ} (hk : 0 < k) (hq : q.Prime)
    (hm : m ≤ q) (hn : n ≤ q ^ k) :
    ∃ h : Fin n → Fin m → Fin q, ∀ u v, u ≠ v →
      (Finset.univ.filter fun i => h u i = h v i).card ≤ k := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨code⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card (Fin k → ZMod q) by
      simpa only [Fintype.card_fun, Fintype.card_fin, ZMod.card] using hn)
  obtain ⟨pt⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin m) ≤ Fintype.card (ZMod q) by
      simpa only [Fintype.card_fin, ZMod.card] using hm)
  let out := Fintype.equivFinOfCardEq (ZMod.card q)
  let P : Fin n → degreeLT (ZMod q) k :=
    fun x => (degreeLTEquiv (ZMod q) k).symm (code x)
  have bound (x : Fin n) : (P x).val.natDegree < k := by
    by_cases hp : (P x).val = 0
    · simpa [hp] using hk
    exact (natDegree_lt_iff_degree_lt hp).mpr (mem_degreeLT.mp (P x).property)
  let h := fun (x : Fin n) (i : Fin m) => out ((P x).val.eval (pt i))
  refine ⟨h, ?_⟩
  intro u v huv
  let T := Finset.univ.filter fun i => h u i = h v i
  change T.card ≤ k
  by_contra! ht
  have eq : (P u).val = (P v).val := by
    apply eq_of_natDegree_lt_card_of_eval_eq _ _
      (f := fun i : T => pt i.val) (pt.injective.comp Subtype.val_injective)
    · exact fun i => out.injective (Finset.mem_filter.mp i.property).2
    rw [Fintype.card_coe]
    exact (max_lt (bound u) (bound v)).trans ht
  exact huv (code.injective ((degreeLTEquiv (ZMod q) k).symm.injective (Subtype.ext eq)))

/- Encoding a function on at most k indices by a table with k slots. -/
theorem tabulate {m k : ℕ} {A : Type} (s : Finset (Fin m))
    (hs : s.card ≤ k) (f : Fin m → A) :
    ∃ t : Fin k → Option (Fin m × A),
      (∀ i ∈ s, ∃ j, t j = some (i, f i)) ∧
      ∀ j i a, t j = some (i, a) → a = f i := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card s ≤ Fintype.card (Fin k) by
      simpa only [Fintype.card_coe, Fintype.card_fin] using hs)
  let t (j : Fin k) : Option (Fin m × A) :=
    if h : ∃ x : s, e x = j then some (h.choose.val, f h.choose.val) else none
  refine ⟨t, ?_, ?_⟩
  · intro i hi
    let x : s := ⟨i, hi⟩
    have he : ∃ y : s, e y = e x := ⟨x, rfl⟩
    refine ⟨e x, ?_⟩
    simp only [t, dif_pos he, e.injective he.choose_spec]
    rfl
  · intro j i a he
    unfold t at he
    split at he
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
      rfl
    contradiction

variable {n m l k q : ℕ}

def L (c : Fin n → Fin n → Fin m) (i : Fin m) (z : Fin n) : Prop :=
  ∃ w, z < w ∧ c z w = i

def R (c : Fin n → Fin n → Fin m) (i : Fin m) (z : Fin n) : Prop :=
  ∃ w, w < z ∧ c w z = i

def Separated (c : Fin n → Fin n → Fin m) : Prop :=
  ∀ i z, L c i z → R c i z → False

noncomputable def flags (c : Fin n → Fin n → Fin m) (i : Fin m)
    (z : Fin n) : Bool × Bool := by
  classical
  exact (decide (L c i z), decide (R c i z))

def Repeats (c : Fin n → Fin n → Fin m) (S : Finset (Fin n)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u < v →
    ∃ x ∈ S, ∃ y ∈ S, x < y ∧ c x y = c u v ∧ (u ≠ x ∨ v ≠ y)

noncomputable def support (c : Fin n → Fin n → Fin m)
    (i : Fin m) (S : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact S.filter fun z => L c i z ∨ R c i z

theorem mem_support {c : Fin n → Fin n → Fin m} {S : Finset (Fin n)}
    {i : Fin m} {z : Fin n} :
    z ∈ support c i S ↔ z ∈ S ∧ (L c i z ∨ R c i z) := by
  classical
  exact Finset.mem_filter

/- In every set without a unique edge there is a colour whose endpoints
   miss at least r vertices of the set. -/
def Thin (c : Fin n → Fin n → Fin m) (r : ℕ) : Prop :=
  ∀ S : Finset (Fin n), 1 < S.card → Repeats c S →
    ∃ u ∈ S, ∃ v ∈ S, u < v ∧ (support c (c u v) S).card + r ≤ S.card

/- The new colour remembers the old colour and the two evaluations
   at its point. At every point of agreement it also stores the old
   colour index and the two endpoint membership flags. -/
structure Records (c : Fin n → Fin n → Fin m) (d : Fin n → Fin n → Fin l)
    (h : Fin n → Fin m → Fin q) : Prop where
  old : ∀ {a b x y}, d a b = d x y → c a b = c x y
  vals : ∀ {a b x y}, d a b = d x y →
    h a (c a b) = h x (c a b) ∧ h b (c a b) = h y (c a b)
  table : ∀ {a b x y i}, a < b → x < y → d a b = d x y → h a i = h b i →
    flags c i a = flags c i x ∧ flags c i b = flags c i y

theorem Records.separated {c : Fin n → Fin n → Fin m}
    {d : Fin n → Fin n → Fin l} {h : Fin n → Fin m → Fin q}
    (hd : Records c d h) (hc : Separated c) : Separated d := by
  rintro i z ⟨w, hzw, hw⟩ ⟨v, hvz, hv⟩
  exact hc (c v z) z ⟨w, hzw, hd.old (hw.trans hv.symm)⟩ ⟨v, hvz, rfl⟩

/- If two distinct vertices on one side of an old colour agree at its
   point, all copies of the edge joining them stay on that side. -/
theorem Records.shrink {c : Fin n → Fin n → Fin m}
    {d : Fin n → Fin n → Fin l} {h : Fin n → Fin m → Fin q}
    (hd : Records c d h) (S : Finset (Fin n)) (i : Fin m)
    (P : Fin n → Prop)
    (transfer : ∀ a x, flags c i a = flags c i x → P a → P x)
    (inside : ∀ z, P z → L c i z ∨ R c i z)
    (outside : ∃ z ∈ support c i S, ¬ P z)
    {u v : Fin n} (hu : u ∈ S) (hv : v ∈ S) (hne : u ≠ v)
    (he : h u i = h v i) (pu : P u) (pv : P v) :
    ∃ a ∈ S, ∃ b ∈ S, a < b ∧ (support d (d a b) S).card < (support c i S).card := by
  have aux (a b : Fin n) (hab : a < b) (heq : h a i = h b i) (pa : P a) (pb : P b) :
      (support d (d a b) S).card < (support c i S).card := by
    have allP (z : Fin n) (hz : z ∈ support d (d a b) S) : P z := by
      rcases (mem_support.mp hz).2 with ⟨w, hzw, hw⟩ | ⟨w, hwz, hw⟩
      · exact transfer a z (hd.table hab hzw hw.symm heq).1 pa
      · exact transfer b z (hd.table hab hwz hw.symm heq).2 pb
    apply Finset.card_lt_card
    have sub : support d (d a b) S ⊆ support c i S := by
      intro z hz
      exact mem_support.mpr ⟨(mem_support.mp hz).1, inside z (allP z hz)⟩
    apply (Finset.ssubset_iff_of_subset sub).mpr
    obtain ⟨z, hz, hp⟩ := outside
    exact ⟨z, hz, fun hz' => hp (allP z hz')⟩
  rcases lt_or_gt_of_ne hne with huv | hvu
  · exact ⟨u, hu, v, hv, huv, aux u v huv he pu pv⟩
  · exact ⟨v, hv, u, hu, hvu, aux v u hvu he.symm pv pu⟩

theorem Records.thin {c : Fin n → Fin n → Fin m}
    {d : Fin n → Fin n → Fin l} {h : Fin n → Fin m → Fin q}
    (hd : Records c d h) (hc : Separated c) {r : ℕ} (ht : Thin c r) :
    Thin d (r + 1) := by
  intro S hS rep
  have oldRep : Repeats c S := by
    intro u hu v hv huv
    obtain ⟨x, hx, y, hy, hxy, eq, ne⟩ := rep u hu v hv huv
    exact ⟨x, hx, y, hy, hxy, hd.old eq, ne⟩
  obtain ⟨u, hu, v, hv, huv, small⟩ := ht S hS oldRep
  obtain ⟨x, hx, y, hy, hxy, eq, ne⟩ := rep u hu v hv huv
  have lu : L c (c u v) u := ⟨v, huv, rfl⟩
  have rv : R c (c u v) v := ⟨u, huv, rfl⟩
  have step : ∃ a ∈ S, ∃ b ∈ S, a < b ∧
      (support d (d a b) S).card < (support c (c u v) S).card := by
    rcases ne with hux | hvy
    · refine hd.shrink S (c u v) (L c (c u v)) ?_ (fun _ hz => Or.inl hz)
        ⟨v, mem_support.mpr ⟨hv, Or.inr rv⟩, fun lv => hc _ v lv rv⟩
        hu hx hux (hd.vals eq.symm).1 lu ⟨y, hxy, hd.old eq⟩
      intro a z hflags ha
      have one : (flags c (c u v) a).1 = true := by simp [flags, ha]
      rw [hflags] at one
      simpa [flags] using one
    · refine hd.shrink S (c u v) (R c (c u v)) ?_ (fun _ hz => Or.inr hz)
        ⟨u, mem_support.mpr ⟨hu, Or.inl lu⟩, hc _ u lu⟩
        hv hy hvy (hd.vals eq.symm).2 rv ⟨x, hxy, hd.old eq⟩
      intro a z hflags ha
      have one : (flags c (c u v) a).2 = true := by simp [flags, ha]
      rw [hflags] at one
      simpa [flags] using one
  obtain ⟨a, ha, b, hb, hab, smaller⟩ := step
  exact ⟨a, ha, b, hb, hab, by omega⟩

def size (m q k : ℕ) := m * (q * (q * (m * 16 + 1) ^ k))

theorem refineColor (c : Fin n → Fin n → Fin m) (hk : 0 < k)
    (hq : q.Prime) (hm : m ≤ q) (hn : n ≤ q ^ k) :
    ∃ d : Fin n → Fin n → Fin (size m q k), ∃ h : Fin n → Fin m → Fin q,
      Records c d h := by
  classical
  obtain ⟨h, hh⟩ := hashes hk hq hm hn
  let A := (Bool × Bool) × (Bool × Bool)
  let T := Fin k → Option (Fin m × A)
  let data (x y : Fin n) (i : Fin m) : A := (flags c i x, flags c i y)
  have tables (x y : Fin n) : ∃ t : T, x < y →
      (∀ i, h x i = h y i → ∃ j, t j = some (i, data x y i)) ∧
      ∀ j i a, t j = some (i, a) → a = data x y i := by
    by_cases hxy : x < y
    · obtain ⟨t, ht, ht'⟩ := tabulate _ (hh x y hxy.ne) (data x y)
      exact ⟨t, fun _ => ⟨fun i hi => ht i (Finset.mem_filter.mpr
        ⟨Finset.mem_univ i, hi⟩), ht'⟩⟩
    exact ⟨fun _ => none, fun hf => (hxy hf).elim⟩
  let t := fun x y => (tables x y).choose
  let C := Fin m × Fin q × Fin q × T
  have cardC : Fintype.card C = size m q k := by
    simp [C, T, A, size]
  let pack := Fintype.equivFinOfCardEq cardC
  let d := fun x y => pack (c x y, h x (c x y), h y (c x y), t x y)
  have parts {a b x y : Fin n} (he : d a b = d x y) :
      c a b = c x y ∧ h a (c a b) = h x (c x y) ∧
      h b (c a b) = h y (c x y) ∧ t a b = t x y := by
    obtain ⟨old, rest⟩ := Prod.mk.inj (pack.injective he)
    obtain ⟨v₁, last⟩ := Prod.mk.inj rest
    exact ⟨old, v₁, Prod.mk.inj last⟩
  refine ⟨d, h, fun he => (parts he).1, ?_, ?_⟩
  · intro a b x y he
    obtain ⟨old, v₁, v₂, _⟩ := parts he
    rw [← old] at v₁ v₂
    exact ⟨v₁, v₂⟩
  · intro a b x y i hab hxy he hi
    obtain ⟨j, hj⟩ := ((tables a b).choose_spec hab).1 i hi
    change t a b j = _ at hj
    rw [(parts he).2.2.2] at hj
    exact Prod.mk.inj (((tables x y).choose_spec hxy).2 j i _ hj)

/- For the initial colouring, display any differing digit and both
   of its values. An endpoint cannot occur on both sides. -/
theorem initial {b j : ℕ} (hj : 0 < j) (hn : n ≤ b ^ j) :
    ∃ c : Fin n → Fin n → Fin (j * (b * b)), Separated c := by
  classical
  obtain ⟨v⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card (Fin j → Fin b) by
      simpa only [Fintype.card_fun, Fintype.card_fin] using hn)
  have differ (x y : Fin n) : ∃ i : Fin j, x < y → v x i ≠ v y i := by
    by_cases hxy : x < y
    · by_contra! h
      exact hxy.ne (v.injective (funext fun i => (h i).2))
    exact ⟨⟨0, hj⟩, fun h => (hxy h).elim⟩
  let f := fun x y => (differ x y).choose
  let pack := Fintype.equivFinOfCardEq
    (show Fintype.card (Fin j × Fin b × Fin b) = j * (b * b) by simp)
  let c (x y : Fin n) := pack (f x y, v x (f x y), v y (f x y))
  refine ⟨c, ?_⟩
  rintro i z ⟨w, hzw, hw⟩ ⟨x, _, hx⟩
  have he : f z w = f x z ∧ v z (f z w) = v x (f x z) ∧
      v w (f z w) = v z (f x z) := by
    simpa only [Prod.mk.injEq] using pack.injective (hw.trans hx.symm)
  exact (differ z w).choose_spec hzw ((congrArg (v z) he.1).trans he.2.2.symm)

theorem thin_zero (c : Fin n → Fin n → Fin m) : Thin c 0 := by
  intro S hS _
  have sub (i : Fin m) : (support c i S).card ≤ S.card :=
    Finset.card_le_card (fun _ hz => (mem_support.mp hz).1)
  obtain ⟨u, hu, v, hv, ne⟩ := Finset.one_lt_card.mp hS
  rcases lt_or_gt_of_ne ne with h | h
  · exact ⟨u, hu, v, hv, h, sub _⟩
  · exact ⟨v, hv, u, hu, h, sub _⟩

/- One refinement, budgeting a slots and a prime between B^a and 2 B^a. -/
theorem size_bound {B a : ℕ} (hB : 17 ≤ B) (ha : 0 < a)
    (hm : m ≤ B) (hq : q ≤ 2 * B ^ a) :
    size m q a ≤ B ^ (8 * a) := by
  have hq' : q ≤ B ^ (a + 1) := by
    rw [pow_succ, mul_comm]
    exact hq.trans (Nat.mul_le_mul_right _ (by omega))
  have tab : m * 16 + 1 ≤ B ^ 2 := by
    rw [sq]
    calc
      m * 16 + 1 ≤ B * 17 := by omega
      _ ≤ B * B := Nat.mul_le_mul_left _ hB
  calc
    size m q a ≤ B * (B ^ (a + 1) * (B ^ (a + 1) * (B ^ 2) ^ a)) :=
      Nat.mul_le_mul hm (Nat.mul_le_mul hq' (Nat.mul_le_mul hq'
        (Nat.pow_le_pow_left tab a)))
    _ = B ^ (1 + (a + 1 + (a + 1 + 2 * a))) := by
      rw [pow_add B 1, pow_one, pow_add B (a + 1), pow_add B (a + 1) (2 * a), pow_mul]
    _ ≤ B ^ (8 * a) := Nat.pow_le_pow_right (by omega) (by omega)

/- Given the desired exponent 1/d, we construct r refinements on up
   to (b^D)^d vertices using at most b^D colours, for all large b. -/
theorem build (r d : ℕ) (hd : 0 < d) :
    ∃ D : ℕ, 0 < D ∧ ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ n : ℕ, n ≤ (b ^ D) ^ d →
      ∃ m : ℕ, 0 < m ∧ m ≤ b ^ D ∧
        ∃ c : Fin n → Fin n → Fin m, Separated c ∧ Thin c r := by
  induction r generalizing d with
  | zero =>
    refine ⟨3, by decide, 3 * d, ?_⟩
    intro b hb n hn
    rw [← pow_mul] at hn
    obtain ⟨c, hc⟩ := initial (by omega : 0 < 3 * d) hn
    have bpos : 0 < b := by omega
    refine ⟨3 * d * (b * b), by positivity, ?_, c, hc, thin_zero c⟩
    calc
      3 * d * (b * b) ≤ b * (b * b) := Nat.mul_le_mul_right _ hb
      _ = b ^ 3 := by ring
  | succ r ih =>
    let a := 8 * d
    have ha : 0 < a := by unfold a; omega
    obtain ⟨D, hD, b₀, base⟩ := ih (8 * a * d) (by positivity)
    refine ⟨D * (8 * a), by positivity, max b₀ 17, ?_⟩
    intro b hb n hn
    let B := b ^ D
    have hB : 17 ≤ B := (le_trans (le_max_right _ _) hb).trans (Nat.le_self_pow hD.ne' b)
    rw [pow_mul b D] at hn ⊢
    have hn' : n ≤ B ^ (8 * a * d) := by rw [pow_mul B (8 * a)]; exact hn
    obtain ⟨m, hm, hmB, c, sep, thin⟩ := base b ((le_max_left _ _).trans hb) n hn'
    have bpos : 0 < B := by omega
    obtain ⟨q, hprime, hlo, hhi⟩ :=
      Nat.exists_prime_lt_and_le_two_mul (B ^ a) (by positivity)
    have hmq : m ≤ q := hmB.trans ((Nat.le_self_pow ha.ne' B).trans hlo.le)
    have hnq : n ≤ q ^ a := by
      have ex : 8 * a * d = a * a := by unfold a; ring
      rw [ex, pow_mul] at hn'
      exact hn'.trans (Nat.pow_le_pow_left hlo.le a)
    obtain ⟨e, h, recs⟩ := refineColor c ha hprime hmq hnq
    have qp := hprime.pos
    refine ⟨size m q a, ?_, size_bound hB ha hmB hhi, e, recs.separated sep,
      recs.thin sep thin⟩
    unfold size
    positivity

/- Round up to the first power that covers n. The extra factor of
   two in the exponent is absorbed by the choice of d. -/
theorem round_up {b₀ s : ℕ} (hs : 0 < s) (hn : (max b₀ 3) ^ s < n) :
    ∃ b ≥ b₀, n ≤ b ^ s ∧ b ^ s ≤ n ^ 2 := by
  have exists_b : ∃ b : ℕ, n ≤ b ^ s := ⟨n, Nat.le_self_pow hs.ne' n⟩
  let b := Nat.find exists_b
  have hb : n ≤ b ^ s := Nat.find_spec exists_b
  have large : max b₀ 3 < b := by
    by_contra! h
    exact hn.not_ge (hb.trans (Nat.pow_le_pow_left h s))
  have prev : (b - 1) ^ s < n :=
    lt_of_not_ge (Nat.find_min exists_b (show b - 1 < b by omega))
  have step : b ≤ (b - 1) ^ 2 := by
    calc
      b ≤ (b - 1) * 2 := by omega
      _ ≤ (b - 1) * (b - 1) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := (sq _).symm
  refine ⟨b, by omega, hb, ?_⟩
  calc
    b ^ s ≤ ((b - 1) ^ 2) ^ s := Nat.pow_le_pow_left step s
    _ = ((b - 1) ^ s) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
    _ ≤ n ^ 2 := Nat.pow_le_pow_left prev.le 2

theorem real_bound {d : ℕ} {ε : ℝ} (hd : 0 < d) (hdε : 2 ≤ ε * (d : ℝ))
    (hn : 1 ≤ n) (hm : m ^ d ≤ n ^ 2) :
    (m : ℝ) ≤ Real.rpow (n : ℝ) ε := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := by positivity
  apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg m)
    (Real.rpow_nonneg hn0 ε) hd.ne').mp
  rw [← Real.rpow_mul_natCast hn0]
  calc
    (m : ℝ) ^ d ≤ (n : ℝ) ^ (2 : ℕ) := by exact_mod_cast hm
    _ = (n : ℝ) ^ ((2 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (n : ℝ) ^ (ε * d) := Real.rpow_le_rpow_of_exponent_le h1 (by simpa using hdε)

theorem unique {t : ℕ} (ht : 2 ≤ t) {c : Fin n → Fin n → Fin m}
    (thin : Thin c (t + 1)) : OMA.S_arxiv_2409_16778.UniqueOnCliques t c := by
  intro S hS
  by_contra missing
  have bad : Repeats c S := by
    intro u hu v hv huv
    by_contra alone
    apply missing
    refine ⟨u, hu, v, hv, huv, ?_⟩
    intro x hx y hy hxy eq
    constructor
    · by_contra h
      exact alone ⟨x, hx, y, hy, hxy, eq, Or.inl (Ne.symm h)⟩
    · by_contra h
      exact alone ⟨x, hx, y, hy, hxy, eq, Or.inr (Ne.symm h)⟩
  obtain ⟨u, _, v, _, _, small⟩ := thin S (by omega) bad
  omega

end CliqueRefinement

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_16778.main := by
  intro t ht ε hε
  obtain ⟨d, hd⟩ := exists_nat_gt (2 / ε)
  have hdpos : 0 < d := by
    have h : (0 : ℝ) < d := lt_trans (by positivity) hd
    exact_mod_cast h
  have hdε : 2 ≤ ε * (d : ℝ) := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hε).mp hd).le
  obtain ⟨D, hD, b₀, plan⟩ := CliqueRefinement.build (t + 1) d hdpos
  refine ⟨(max b₀ 3) ^ (D * d) + 2, by omega, ?_⟩
  intro n hn
  obtain ⟨b, hb, covers, budget⟩ :=
    CliqueRefinement.round_up (b₀ := b₀) (n := n) (Nat.mul_pos hD hdpos) (by omega)
  rw [pow_mul] at covers budget
  obtain ⟨m, hm, hmb, c, _, thin⟩ := plan b hb n covers
  exact ⟨m, hm, CliqueRefinement.real_bound hdpos hdε (by omega)
    ((Nat.pow_le_pow_left hmb d).trans budget), c, CliqueRefinement.unique ht thin⟩
