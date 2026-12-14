import OMAStatements.S_arxiv_2609_13764
import Mathlib

namespace BXM
open Finset

/-! ### the two switches on seven letters -/
def pi7 (s : Bool) (i : ℕ) : ℕ :=
  if s then (if i = 3 then 5 else if i = 4 then 6 else if i = 5 then 3 else if i = 6 then 4 else i) else i

lemma pi_lt (s : Bool) (i : ℕ) (hi : i < 7) : pi7 s i < 7 := by
  unfold pi7; split_ifs <;> omega

lemma pi_invol (s : Bool) (i : ℕ) : pi7 s (pi7 s i) = i := by
  unfold pi7; split_ifs <;> omega

lemma pi_inj (s : Bool) (i j : ℕ) (h : pi7 s i = pi7 s j) : i = j := by
  rw [← pi_invol s i, h, pi_invol]

/-! ### networks -/
def Code : ℕ → Type
  | 0 => Unit
  | m + 1 => (Fin 7 → Code m) × (Fin (7 ^ m) → Bool)

noncomputable def codeFin : (m : ℕ) → Fintype (Code m)
  | 0 => inferInstanceAs (Fintype Unit)
  | m + 1 => by
    classical
    haveI := codeFin m
    exact inferInstanceAs (Fintype ((Fin 7 → Code m) × (Fin (7 ^ m) → Bool)))

noncomputable instance (m : ℕ) : Fintype (Code m) := codeFin m

def gs (m : ℕ) (f : Fin (7 ^ m) → Bool) (y : ℕ) : Bool := f ⟨y % 7 ^ m, Nat.mod_lt _ (by positivity)⟩
def gc (m : ℕ) (f : Fin 7 → Code m) (j : ℕ) : Code m := f ⟨j % 7, Nat.mod_lt _ (by norm_num)⟩

def fstc {m : ℕ} (c : Code (m+1)) : Fin 7 → Code m := Prod.fst c
def sndc {m : ℕ} (c : Code (m+1)) : Fin (7 ^ m) → Bool := Prod.snd c

def ev : (m : ℕ) → Code m → ℕ → ℕ
  | 0, _, _ => 0
  | m + 1, c, x =>
    7 * ev m (gc m (fstc c) (x / 7 ^ m)) (x % 7 ^ m) + pi7 (gs m (sndc c) (ev m (gc m (fstc c) (x / 7 ^ m)) (x % 7 ^ m))) (x / 7 ^ m % 7)

lemma ev_step (m : ℕ) (c : Code (m+1)) (j x : ℕ) (hj : j < 7) (hx : x < 7 ^ m) :
    ev (m+1) c (j * 7 ^ m + x) = 7 * ev m (fstc c ⟨j, hj⟩) x + pi7 (sndc c ⟨ev m (fstc c ⟨j, hj⟩) x % 7 ^ m, Nat.mod_lt _ (by positivity)⟩) j := by
  have h1 : (j * 7 ^ m + x) / 7 ^ m = j := by
    rw [mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hx, add_zero]
  have h2 : (j * 7 ^ m + x) % 7 ^ m = x := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
  have h3 : gc m (fstc c) j = fstc c ⟨j, hj⟩ := by
    unfold gc; congr 1; apply Fin.ext; exact Nat.mod_eq_of_lt hj
  rw [ev, h1, h2, h3, Nat.mod_eq_of_lt hj]
  rfl

lemma split (m x : ℕ) (hx : x < 7 ^ (m+1)) : ∃ j x', j < 7 ∧ x' < 7 ^ m ∧ x = j * 7 ^ m + x' := by
  refine ⟨x / 7 ^ m, x % 7 ^ m, ?_, Nat.mod_lt _ (by positivity), ?_⟩
  · rw [Nat.div_lt_iff_lt_mul (by positivity)]; rw [pow_succ] at hx; linarith
  · rw [mul_comm]; exact (Nat.div_add_mod x (7 ^ m)).symm

lemma ev_lt (m : ℕ) : ∀ (c : Code m) (x : ℕ), x < 7 ^ m → ev m c x < 7 ^ m := by
  induction m with
  | zero => intro c x _; simp [ev]
  | succ m ih =>
    intro c x hx
    obtain ⟨j, x', hj, hx', rfl⟩ := split m x hx
    rw [ev_step m c j x' hj hx']
    have h1 := ih (fstc c ⟨j, hj⟩) x' hx'
    have h2 := pi_lt (sndc c ⟨ev m (fstc c ⟨j, hj⟩) x' % 7 ^ m, Nat.mod_lt _ (by positivity)⟩) j hj
    rw [pow_succ]; omega

lemma ev_inj (m : ℕ) : ∀ (c : Code m) (x x' : ℕ), x < 7 ^ m → x' < 7 ^ m → ev m c x = ev m c x' → x = x' := by
  induction m with
  | zero => intro c x x' hx hx' _; simp at hx hx'; omega
  | succ m ih =>
    intro c x x' hx hx' h
    obtain ⟨j, z, hj, hz, rfl⟩ := split m x hx
    obtain ⟨j', z', hj', hz', rfl⟩ := split m x' hx'
    rw [ev_step m c j z hj hz, ev_step m c j' z' hj' hz'] at h
    have p1 := pi_lt (sndc c ⟨ev m (fstc c ⟨j, hj⟩) z % 7 ^ m, Nat.mod_lt _ (by positivity)⟩) j hj
    have p2 := pi_lt (sndc c ⟨ev m (fstc c ⟨j', hj'⟩) z' % 7 ^ m, Nat.mod_lt _ (by positivity)⟩) j' hj'
    have hy : ev m (fstc c ⟨j, hj⟩) z = ev m (fstc c ⟨j', hj'⟩) z' := by omega
    simp only [hy] at h
    have hjj : j = j' := pi_inj (sndc c ⟨ev m (fstc c ⟨j', hj'⟩) z' % 7 ^ m, Nat.mod_lt _ (by positivity)⟩) _ _ (by omega)
    subst hjj
    rw [ih _ z z' hz hz' hy]

lemma ev_surj (m : ℕ) (c : Code m) (T : ℕ) (hT : T < 7 ^ m) : ∃ x < 7 ^ m, ev m c x = T := by
  have h1 : (range (7 ^ m)).image (ev m c) = range (7 ^ m) := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
      exact mem_range.2 (ev_lt m c x (mem_range.1 hx))
    · rw [card_image_of_injOn]
      intro x hx x' hx' h
      exact ev_inj m c x x' (mem_range.1 (mem_coe.1 hx)) (mem_range.1 (mem_coe.1 hx')) h
  have := mem_range.2 hT
  rw [← h1] at this
  obtain ⟨x, hx, h⟩ := mem_image.1 this
  exact ⟨x, mem_range.1 hx, h⟩

lemma cell_unique (m : ℕ) : ∀ (c : Code m) (L : ℕ), L ≤ m → ∀ x x' : ℕ, x < 7 ^ m → x' < 7 ^ m →
    x / 7 ^ (m - L) = x' / 7 ^ (m - L) → ev m c x / 7 ^ L = ev m c x' / 7 ^ L → x = x' := by
  induction m with
  | zero => intro c L _ x x' hx hx' _ _; simp at hx hx'; omega
  | succ m ih =>
    intro c L hL x x' hx hx' h1 h2
    rcases Nat.eq_zero_or_pos L with rfl | hLp
    · simp only [pow_zero, Nat.div_one] at h2
      exact ev_inj (m+1) c x x' hx hx' h2
    obtain ⟨l, rfl⟩ : ∃ l, L = l + 1 := ⟨L - 1, by omega⟩
    obtain ⟨j, z, hj, hz, rfl⟩ := split m x hx
    obtain ⟨j', z', hj', hz', rfl⟩ := split m x' hx'
    have he : m + 1 - (l + 1) = m - l := by omega
    rw [he] at h1
    have hpow : 7 ^ m = 7 ^ (m - l) * 7 ^ l := by rw [← pow_add]; congr 1; omega
    have key : ∀ a u : ℕ, (a * 7 ^ m + u) / 7 ^ (m - l) = a * 7 ^ l + u / 7 ^ (m - l) := by
      intro a u
      rw [hpow, show a * (7 ^ (m - l) * 7 ^ l) + u = 7 ^ (m - l) * (a * 7 ^ l) + u by ring, Nat.mul_add_div (by positivity)]
    rw [key, key] at h1
    have b1 : z / 7 ^ (m - l) < 7 ^ l := by rw [Nat.div_lt_iff_lt_mul (by positivity)]; rw [hpow] at hz; linarith
    have b2 : z' / 7 ^ (m - l) < 7 ^ l := by rw [Nat.div_lt_iff_lt_mul (by positivity)]; rw [hpow] at hz'; linarith
    have hjj : j = j' := by
      have e1 : (j * 7 ^ l + z / 7 ^ (m - l)) / 7 ^ l = (j' * 7 ^ l + z' / 7 ^ (m - l)) / 7 ^ l := by rw [h1]
      rw [mul_comm j, mul_comm j', Nat.mul_add_div (by positivity), Nat.mul_add_div (by positivity), Nat.div_eq_of_lt b1, Nat.div_eq_of_lt b2] at e1
      omega
    subst hjj
    rw [ev_step m c j z hj hz, ev_step m c j z' hj hz'] at h2
    have p1 := pi_lt (sndc c ⟨ev m (fstc c ⟨j, hj⟩) z % 7 ^ m, Nat.mod_lt _ (by positivity)⟩) j hj
    have p2 := pi_lt (sndc c ⟨ev m (fstc c ⟨j, hj⟩) z' % 7 ^ m, Nat.mod_lt _ (by positivity)⟩) j hj
    rw [pow_succ, mul_comm (7 ^ l) 7, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at h2
    have q1 : (7 * ev m (fstc c ⟨j, hj⟩) z + pi7 (sndc c ⟨ev m (fstc c ⟨j, hj⟩) z % 7 ^ m, Nat.mod_lt _ (by positivity)⟩) j) / 7 = ev m (fstc c ⟨j, hj⟩) z := by omega
    have q2 : (7 * ev m (fstc c ⟨j, hj⟩) z' + pi7 (sndc c ⟨ev m (fstc c ⟨j, hj⟩) z' % 7 ^ m, Nat.mod_lt _ (by positivity)⟩) j) / 7 = ev m (fstc c ⟨j, hj⟩) z' := by omega
    rw [q1, q2] at h2
    rw [ih _ l (by omega) z z' hz hz' (by omega) h2]

lemma cell_exists (m : ℕ) : ∀ (c : Code m) (L : ℕ), L < m → ∀ J T : ℕ, J < 7 ^ L → T < 7 ^ (m - 1 - L) →
    ∃ s : Bool, ∀ i, i < 7 → ∃ x, x < 7 ^ m ∧ x / 7 ^ (m - 1 - L) = 7 * J + i ∧ ev m c x / 7 ^ L = 7 * T + pi7 s i := by
  induction m with
  | zero => intro c L h; omega
  | succ m ih =>
    intro c L hL J T hJ hT
    rcases Nat.eq_zero_or_pos L with rfl | hLp
    · have hT' : T < 7 ^ m := by simpa using hT
      have hJ0 : J = 0 := by simp at hJ; exact hJ
      subst hJ0
      refine ⟨sndc c ⟨T, hT'⟩, fun i hi => ?_⟩
      obtain ⟨x', hx', hx2⟩ := ev_surj m (fstc c ⟨i, hi⟩) T hT'
      refine ⟨i * 7 ^ m + x', ?_, ?_, ?_⟩
      · rw [pow_succ]; nlinarith
      · have : m + 1 - 1 - 0 = m := by omega
        rw [this, mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hx']; omega
      · rw [ev_step m c i x' hi hx', pow_zero, Nat.div_one]
        have : (⟨ev m (fstc c ⟨i, hi⟩) x' % 7 ^ m, Nat.mod_lt _ (by positivity)⟩ : Fin (7 ^ m)) = ⟨T, hT'⟩ := by
          apply Fin.ext; simp only [hx2]; exact Nat.mod_eq_of_lt hT'
        rw [this, hx2]
    obtain ⟨l, rfl⟩ : ∃ l, L = l + 1 := ⟨L - 1, by omega⟩
    have hj : J / 7 ^ l < 7 := by rw [Nat.div_lt_iff_lt_mul (by positivity)]; rw [pow_succ] at hJ; linarith
    have hexp : m + 1 - 1 - (l + 1) = m - 1 - l := by omega
    rw [hexp] at hT ⊢
    obtain ⟨s, hs⟩ := ih (fstc c ⟨J / 7 ^ l, hj⟩) l (by omega) (J % 7 ^ l) T (Nat.mod_lt _ (by positivity)) hT
    refine ⟨s, fun i hi => ?_⟩
    obtain ⟨x', hx', hx2, hx3⟩ := hs i hi
    refine ⟨J / 7 ^ l * 7 ^ m + x', ?_, ?_, ?_⟩
    · rw [pow_succ]; nlinarith
    · have hpow : 7 ^ m = 7 ^ (m - 1 - l) * (7 * 7 ^ l) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      rw [hpow, show J / 7 ^ l * (7 ^ (m - 1 - l) * (7 * 7 ^ l)) + x' = 7 ^ (m - 1 - l) * (J / 7 ^ l * (7 * 7 ^ l)) + x' by ring, Nat.mul_add_div (by positivity), hx2]
      have := Nat.div_add_mod J (7 ^ l)
      nlinarith
    · rw [ev_step m c _ x' hj hx']
      have p1 := pi_lt (sndc c ⟨ev m (fstc c ⟨J / 7 ^ l, hj⟩) x' % 7 ^ m, Nat.mod_lt _ (by positivity)⟩) (J / 7 ^ l) hj
      rw [pow_succ, mul_comm (7 ^ l) 7, ← Nat.div_div_eq_div_mul]
      have q1 : (7 * ev m (fstc c ⟨J / 7 ^ l, hj⟩) x' + pi7 (sndc c ⟨ev m (fstc c ⟨J / 7 ^ l, hj⟩) x' % 7 ^ m, Nat.mod_lt _ (by positivity)⟩) (J / 7 ^ l)) / 7 = ev m (fstc c ⟨J / 7 ^ l, hj⟩) x' := by omega
      rw [q1]; exact hx3

lemma code_inj (m : ℕ) : ∀ c c' : Code m, (∀ x < 7 ^ m, ev m c x = ev m c' x) → c = c' := by
  induction m with
  | zero => intro c c' _; rfl
  | succ m ih =>
    intro c c' h
    have hlt : ∀ j x, j < 7 → x < 7 ^ m → j * 7 ^ m + x < 7 ^ (m+1) := fun j x hj hx => by rw [pow_succ]; nlinarith
    have hy : ∀ (j : Fin 7) x, x < 7 ^ m → ev m (fstc c j) x = ev m (fstc c' j) x := by
      intro j x hx
      have h1 := h _ (hlt j x j.2 hx)
      rw [ev_step m c j x j.2 hx, ev_step m c' j x j.2 hx] at h1
      have p1 := pi_lt (sndc c ⟨ev m (fstc c ⟨j, j.2⟩) x % 7 ^ m, Nat.mod_lt _ (by positivity)⟩) j j.2
      have p2 := pi_lt (sndc c' ⟨ev m (fstc c' ⟨j, j.2⟩) x % 7 ^ m, Nat.mod_lt _ (by positivity)⟩) j j.2
      have : ev m (fstc c ⟨j, j.2⟩) x = ev m (fstc c' ⟨j, j.2⟩) x := by omega
      exact this
    have h1 : fstc c = fstc c' := funext fun j => ih _ _ (hy j)
    have h2 : sndc c = sndc c' := by
      funext T
      obtain ⟨x, hx, hxT⟩ := ev_surj m (fstc c ⟨3, by norm_num⟩) T T.2
      have h3 := h _ (hlt 3 x (by norm_num) hx)
      rw [ev_step m c 3 x (by norm_num) hx, ev_step m c' 3 x (by norm_num) hx, ← h1] at h3
      have e : (⟨ev m (fstc c ⟨3, by norm_num⟩) x % 7 ^ m, Nat.mod_lt _ (by positivity)⟩ : Fin (7 ^ m)) = T := by
        apply Fin.ext; simp only [hxT]; exact Nat.mod_eq_of_lt T.2
      rw [e] at h3
      have h4 : pi7 (sndc c T) 3 = pi7 (sndc c' T) 3 := by omega
      revert h4
      cases sndc c T <;> cases sndc c' T <;> simp [pi7]
    exact Prod.ext h1 h2

/-! ### the finite check -/
def pts (a b c d : Bool) : List (ℕ × ℕ) :=
  (List.range 7).map (fun i => (i, pi7 a i)) ++ (List.range 7).map (fun i => (i, 7 + pi7 b i)) ++
  (List.range 7).map (fun i => (7 + i, pi7 c i)) ++ (List.range 7).map (fun i => (7 + i, 7 + pi7 d i))

def inner (P : List (ℕ × ℕ)) (p1 p2 p3 p4 : ℕ × ℕ) : Bool :=
  P.any fun q => Nat.blt p1.1 q.1 && Nat.blt q.1 p4.1 && Nat.blt p2.2 q.2 && Nat.blt q.2 p3.2

def chk4 (P : List (ℕ × ℕ)) (p1 p2 p3 p4 : ℕ × ℕ) : Bool :=
  !(Nat.ble p3.1 p4.1 && Nat.ble p4.2 p3.2 && Nat.ble p1.2 p4.2 && Nat.ble (p1.1 + 2) p4.1 && !(p3 == p4) && !(p2 == p4)) || inner P p1 p2 p3 p4

def chk1 (P : List (ℕ × ℕ)) (p1 p2 p3 : ℕ × ℕ) : Bool :=
  !(Nat.ble p1.1 p2.1 && Nat.ble p2.2 p1.2 && Nat.ble p1.2 p3.2 && !(p1 == p2) && !(p1 == p3)) || P.all fun p4 => chk4 P p1 p2 p3 p4

def chk (P : List (ℕ × ℕ)) : Bool :=
  P.all fun p2 => P.all fun p3 => !(Nat.ble p2.1 p3.1 && Nat.ble p2.2 p3.2) || P.all fun p1 => chk1 P p1 p2 p3

theorem chk_all : ∀ a b c d : Bool, chk (pts a b c d) = true := by decide +kernel

lemma mem_pts (a b c d : Bool) (J T i : ℕ) (hJ : J < 2) (hT : T < 2) (hi : i < 7) :
    (7 * J + i, 7 * T + pi7 (if J = 0 then (if T = 0 then a else b) else (if T = 0 then c else d)) i) ∈ pts a b c d := by
  unfold pts
  simp only [List.mem_append, List.mem_map, List.mem_range]
  interval_cases J <;> interval_cases T
  · left; left; left; exact ⟨i, hi, by simp⟩
  · left; left; right; exact ⟨i, hi, by simp⟩
  · left; right; exact ⟨i, hi, by simp⟩
  · right; exact ⟨i, hi, by simp⟩

lemma pts_mem (a b c d : Bool) (q : ℕ × ℕ) (hq : q ∈ pts a b c d) : ∃ J T i : ℕ, J < 2 ∧ T < 2 ∧ i < 7 ∧
    q = (7 * J + i, 7 * T + pi7 (if J = 0 then (if T = 0 then a else b) else (if T = 0 then c else d)) i) := by
  unfold pts at hq
  simp only [List.mem_append, List.mem_map, List.mem_range] at hq
  rcases hq with ((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
  · exact ⟨0, 0, i, by norm_num, by norm_num, hi, by simp⟩
  · exact ⟨0, 1, i, by norm_num, by norm_num, hi, by simp⟩
  · exact ⟨1, 0, i, by norm_num, by norm_num, hi, by simp⟩
  · exact ⟨1, 1, i, by norm_num, by norm_num, hi, by simp⟩

lemma use_chk (a b c d : Bool) (p1 p2 p3 p4 : ℕ × ℕ) (h1 : p1 ∈ pts a b c d) (h2 : p2 ∈ pts a b c d) (h3 : p3 ∈ pts a b c d) (h4 : p4 ∈ pts a b c d)
    (c12 : p1.1 ≤ p2.1) (c23 : p2.1 ≤ p3.1) (c34 : p3.1 ≤ p4.1) (c14 : p1.1 + 2 ≤ p4.1)
    (f21 : p2.2 ≤ p1.2) (f14 : p1.2 ≤ p4.2) (f43 : p4.2 ≤ p3.2)
    (n12 : p1 ≠ p2) (n34 : p3 ≠ p4) (n13 : p1 ≠ p3) (n24 : p2 ≠ p4) :
    ∃ q ∈ pts a b c d, p1.1 < q.1 ∧ q.1 < p4.1 ∧ p2.2 < q.2 ∧ q.2 < p3.2 := by
  have h := chk_all a b c d
  unfold chk at h
  have h5 := List.all_eq_true.1 (List.all_eq_true.1 h p2 h2) p3 h3
  have e1 : Nat.ble p2.1 p3.1 = true := Nat.ble_eq_true_of_le c23
  have e2 : Nat.ble p2.2 p3.2 = true := Nat.ble_eq_true_of_le (f21.trans (f14.trans f43))
  rw [e1, e2] at h5
  simp only [Bool.and_self, Bool.not_true, Bool.false_or] at h5
  have h6 := List.all_eq_true.1 h5 p1 h1
  unfold chk1 at h6
  have e3 : Nat.ble p1.1 p2.1 = true := Nat.ble_eq_true_of_le c12
  have e4 : Nat.ble p2.2 p1.2 = true := Nat.ble_eq_true_of_le f21
  have e5 : Nat.ble p1.2 p3.2 = true := Nat.ble_eq_true_of_le (f14.trans f43)
  have e6 : (p1 == p2) = false := beq_eq_false_iff_ne.2 n12
  have e7 : (p1 == p3) = false := beq_eq_false_iff_ne.2 n13
  rw [e3, e4, e5, e6, e7] at h6
  simp only [Bool.and_self, Bool.not_true, Bool.not_false, Bool.false_or] at h6
  have h7 := List.all_eq_true.1 h6 p4 h4
  unfold chk4 at h7
  have e8 : Nat.ble p3.1 p4.1 = true := Nat.ble_eq_true_of_le c34
  have e9 : Nat.ble p4.2 p3.2 = true := Nat.ble_eq_true_of_le f43
  have e10 : Nat.ble p1.2 p4.2 = true := Nat.ble_eq_true_of_le f14
  have e11 : Nat.ble (p1.1 + 2) p4.1 = true := Nat.ble_eq_true_of_le c14
  have e12 : (p3 == p4) = false := beq_eq_false_iff_ne.2 n34
  have e13 : (p2 == p4) = false := beq_eq_false_iff_ne.2 n24
  rw [e8, e9, e10, e11, e12, e13] at h7
  simp only [Bool.and_self, Bool.not_true, Bool.not_false, Bool.false_or] at h7
  unfold inner at h7
  obtain ⟨q, hq, hq2⟩ := List.any_eq_true.1 h7
  simp only [Bool.and_eq_true] at hq2
  obtain ⟨⟨⟨g1, g2⟩, g3⟩, g4⟩ := hq2
  have hb : ∀ u v : ℕ, Nat.blt u v = true → u < v := fun u v h => Nat.le_of_ble_eq_true h
  exact ⟨q, hq, hb _ _ g1, hb _ _ g2, hb _ _ g3, hb _ _ g4⟩

/-! ### the networks avoid the boxed pattern -/
lemma lt_of_div (a b d : ℕ) (h : a / d < b / d) : a < b := by
  by_contra hn
  exact absurd (Nat.div_le_div_right (c := d) (not_lt.1 hn)) (by omega)

theorem avoid (m : ℕ) (c : Code m) (p1 p2 p3 p4 : ℕ) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h4 : p4 < 7 ^ m)
    (w21 : ev m c p2 < ev m c p1) (w14 : ev m c p1 < ev m c p4) (w43 : ev m c p4 < ev m c p3) :
    ∃ x, x < 7 ^ m ∧ p1 < x ∧ x < p4 ∧ ev m c p2 < ev m c x ∧ ev m c x < ev m c p3 := by
  classical
  have hex : ∃ l, l ≤ m ∧ p1 / 7 ^ (m - l) + 2 ≤ p4 / 7 ^ (m - l) := ⟨m, le_rfl, by simp; omega⟩
  set l0 := Nat.find hex with hl0
  obtain ⟨hl1, hl2⟩ := Nat.find_spec hex
  have hl0p : l0 ≠ 0 := by
    intro h0
    rw [← hl0, h0, Nat.sub_zero, Nat.div_eq_of_lt h4] at hl2
    exact Nat.not_succ_le_zero _ hl2
  obtain ⟨L, hL⟩ : ∃ L, l0 = L + 1 := ⟨l0 - 1, by omega⟩
  have hLm : L < m := by rw [← hl0] at hl1; omega
  have hLn : ¬ (L ≤ m ∧ p1 / 7 ^ (m - L) + 2 ≤ p4 / 7 ^ (m - L)) := Nat.find_min hex (by rw [← hl0]; omega)
  have hLn' : p4 / 7 ^ (m - L) ≤ p1 / 7 ^ (m - L) + 1 := by
    by_contra hh; exact hLn ⟨hLm.le, by omega⟩
  rw [← hl0, hL] at hl2
  set h := m - 1 - L with hh
  have hmL1 : m - (L + 1) = h := by omega
  have hmL : m - L = h + 1 := by omega
  rw [hmL1] at hl2
  rw [hmL] at hLn'
  have hm : m = L + 1 + h := by omega
  have hpm : 7 ^ m = 7 ^ (L+1) * 7 ^ h := by rw [hm, pow_add]
  have hpm2 : 7 ^ m = 7 ^ L * 7 ^ (h+1) := by rw [hm, ← pow_add]; congr 1; omega
  have hdd : ∀ x, x / 7 ^ (h+1) = x / 7 ^ h / 7 := fun x => by rw [pow_succ, Nat.div_div_eq_div_mul]
  have hdL : ∀ x, x / 7 ^ (L+1) = x / 7 ^ L / 7 := fun x => by rw [pow_succ, Nat.div_div_eq_div_mul]
  set w := ev m c with hw
  have hwlt : ∀ x, x < 7 ^ m → w x < 7 ^ m := fun x hx => ev_lt m c x hx
  have hC : ∀ x, x < 7 ^ m → x / 7 ^ h < 7 ^ (L+1) := fun x hx => by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← hpm]; exact hx
  have hTb : ∀ v, v < 7 ^ m → v / 7 ^ (L+1) < 7 ^ h := fun v hv => by
    rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← hpm]; exact hv
  have hJb : ∀ x, x < 7 ^ m → x / 7 ^ (h+1) < 7 ^ L := fun x hx => by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← hpm2]; exact hx
  set J0 := p1 / 7 ^ (h+1) with hJ0
  set T0 := w p2 / 7 ^ (L+1) with hT0
  by_cases hT : w p3 / 7 ^ (L+1) ≤ T0 + 1
  swap
  · have hT1 : T0 + 1 < 7 ^ h := lt_of_lt_of_le (by omega) (hTb (w p3) (hwlt p3 (by omega))).le
    set cc := p1 / 7 ^ h + 1 with hcc
    have hccb : cc < 7 ^ (L+1) := lt_of_lt_of_le (by omega) (hC p4 h4).le
    obtain ⟨s, hs⟩ := cell_exists m c L hLm (cc / 7) (T0 + 1) (by rw [Nat.div_lt_iff_lt_mul (by norm_num), ← pow_succ]; exact hccb) hT1
    obtain ⟨x, hx1, hx2, hx3⟩ := hs (cc % 7) (Nat.mod_lt _ (by norm_num))
    have hx2' : x / 7 ^ h = cc := by rw [hx2]; omega
    have hpl := pi_lt s (cc % 7) (Nat.mod_lt _ (by norm_num))
    have hx3' : w x / 7 ^ (L+1) = T0 + 1 := by rw [hdL]; rw [hx3]; omega
    refine ⟨x, hx1, lt_of_div _ _ (7 ^ h) (by omega), lt_of_div _ _ (7 ^ h) (by omega), lt_of_div _ _ (7 ^ (L+1)) (by omega), lt_of_div _ _ (7 ^ (L+1)) (by omega)⟩
  -- the switches
  have hsw : ∀ J T : ℕ, ∃ s : Bool, J < 7 ^ L → T < 7 ^ h → ∀ i, i < 7 → ∃ x, x < 7 ^ m ∧ x / 7 ^ h = 7 * J + i ∧ w x / 7 ^ L = 7 * T + pi7 s i := by
    intro J T
    by_cases hJT : J < 7 ^ L ∧ T < 7 ^ h
    · obtain ⟨s, hs⟩ := cell_exists m c L hLm J T hJT.1 hJT.2
      exact ⟨s, fun _ _ => hs⟩
    · exact ⟨false, fun a b => absurd ⟨a, b⟩ hJT⟩
  choose sw hsw using hsw
  set a := sw J0 T0
  set b := sw J0 (T0 + 1)
  set cc := sw (J0 + 1) T0
  set d := sw (J0 + 1) (T0 + 1)
  have hswit : ∀ J T : ℕ, J < 2 → T < 2 → (if J = 0 then (if T = 0 then a else b) else (if T = 0 then cc else d)) = sw (J0 + J) (T0 + T) := by
    intro J T hJ hT
    interval_cases J <;> interval_cases T <;> simp [a, b, cc, d]
  set co : ℕ → ℕ × ℕ := fun x => (x / 7 ^ h - 7 * J0, w x / 7 ^ L - 7 * T0) with hco
  -- every relevant point is in the table
  have hpt : ∀ x, p1 ≤ x → x ≤ p4 → w p2 ≤ w x → w x ≤ w p3 → co x ∈ pts a b cc d ∧ 7 * J0 ≤ x / 7 ^ h ∧ 7 * T0 ≤ w x / 7 ^ L := by
    intro x hx1 hx2 hx3 hx4
    have hxm : x < 7 ^ m := by omega
    have j1 : J0 ≤ x / 7 ^ (h+1) := Nat.div_le_div_right hx1
    have j2 : x / 7 ^ (h+1) ≤ J0 + 1 := (Nat.div_le_div_right hx2).trans hLn'
    have t1 : T0 ≤ w x / 7 ^ (L+1) := Nat.div_le_div_right hx3
    have t2 : w x / 7 ^ (L+1) ≤ T0 + 1 := (Nat.div_le_div_right hx4).trans hT
    set J := x / 7 ^ (h+1) - J0 with hJ
    set T := w x / 7 ^ (L+1) - T0 with hTT
    have hJe : x / 7 ^ h / 7 = J0 + J := by rw [← hdd]; omega
    have hTe : w x / 7 ^ L / 7 = T0 + T := by rw [← hdL]; omega
    have hi : x / 7 ^ h % 7 < 7 := Nat.mod_lt _ (by norm_num)
    obtain ⟨y, hy1, hy2, hy3⟩ := hsw (J0 + J) (T0 + T) (by have := hJb x hxm; rw [hdd] at this; omega) (by have := hTb (w x) (hwlt x hxm); rw [hdL] at this; omega) (x / 7 ^ h % 7) hi
    have hpl := pi_lt (sw (J0 + J) (T0 + T)) _ hi
    have hyx : y = x := by
      refine cell_unique m c (L+1) (by omega) y x hy1 hxm ?_ ?_
      · rw [hmL1, hy2]; omega
      · change w y / 7 ^ (L+1) = w x / 7 ^ (L+1)
        rw [hdL, hdL, hy3, hTe]; omega
    subst hyx
    have hmem := mem_pts a b cc d J T (y / 7 ^ h % 7) (by omega) (by omega) hi
    rw [hswit J T (by omega) (by omega)] at hmem
    have he : co y = (7 * J + y / 7 ^ h % 7, 7 * T + pi7 (sw (J0 + J) (T0 + T)) (y / 7 ^ h % 7)) := by
      simp only [hco]
      refine Prod.ext ?_ ?_
      · simp only; omega
      · simp only; omega
    rw [he]
    exact ⟨hmem, by omega, by omega⟩
  obtain ⟨m1, u1, v1⟩ := hpt p1 le_rfl (by omega) (by omega) (by omega)
  obtain ⟨m2, u2, v2⟩ := hpt p2 (by omega) (by omega) le_rfl (by omega)
  obtain ⟨m3, u3, v3⟩ := hpt p3 (by omega) (by omega) (by omega) le_rfl
  obtain ⟨m4, u4, v4⟩ := hpt p4 (by omega) le_rfl (by omega) (by omega)
  have hne : ∀ x y, x < 7 ^ m → y < 7 ^ m → 7 * J0 ≤ x / 7 ^ h → 7 * J0 ≤ y / 7 ^ h → 7 * T0 ≤ w x / 7 ^ L → 7 * T0 ≤ w y / 7 ^ L → x ≠ y → co x ≠ co y := by
    intro x y hx hy k1 k2 k3 k4 hxy he
    have e1 := congrArg Prod.fst he
    have e2 := congrArg Prod.snd he
    simp only [hco] at e1 e2
    refine hxy (cell_unique m c (L+1) (by omega) x y hx hy ?_ ?_)
    · rw [hmL1]; omega
    · change w x / 7 ^ (L+1) = w y / 7 ^ (L+1)
      rw [hdL, hdL]; omega
  have d12 : p1 / 7 ^ h ≤ p2 / 7 ^ h := Nat.div_le_div_right h12.le
  have d23 : p2 / 7 ^ h ≤ p3 / 7 ^ h := Nat.div_le_div_right h23.le
  have d34 : p3 / 7 ^ h ≤ p4 / 7 ^ h := Nat.div_le_div_right h34.le
  have f21 : w p2 / 7 ^ L ≤ w p1 / 7 ^ L := Nat.div_le_div_right w21.le
  have f14 : w p1 / 7 ^ L ≤ w p4 / 7 ^ L := Nat.div_le_div_right w14.le
  have f43 : w p4 / 7 ^ L ≤ w p3 / 7 ^ L := Nat.div_le_div_right w43.le
  obtain ⟨q, hq, q1, q2, q3, q4⟩ := use_chk a b cc d (co p1) (co p2) (co p3) (co p4) m1 m2 m3 m4
    (by simp only [hco]; omega) (by simp only [hco]; omega) (by simp only [hco]; omega) (by simp only [hco]; omega)
    (by simp only [hco]; omega) (by simp only [hco]; omega) (by simp only [hco]; omega)
    (hne p1 p2 (by omega) (by omega) u1 u2 v1 v2 (by omega)) (hne p3 p4 (by omega) (by omega) u3 u4 v3 v4 (by omega))
    (hne p1 p3 (by omega) (by omega) u1 u3 v1 v3 (by omega)) (hne p2 p4 (by omega) (by omega) u2 u4 v2 v4 (by omega))
  obtain ⟨J, T, i, hJ, hT2, hi, rfl⟩ := pts_mem a b cc d q hq
  rw [hswit J T hJ hT2] at q3 q4
  have hpl := pi_lt (sw (J0 + J) (T0 + T)) i hi
  simp only [hco] at q1 q2 q3 q4
  have hJ4 := hJb p4 h4
  have hT3 := hTb (w p3) (hwlt p3 (by omega))
  rw [hdd] at hJ4
  rw [hdL] at hT3
  obtain ⟨x, hx1, hx2, hx3⟩ := hsw (J0 + J) (T0 + T) (by omega) (by omega) i hi
  exact ⟨x, hx1, lt_of_div _ _ (7 ^ h) (by omega), lt_of_div _ _ (7 ^ h) (by omega), lt_of_div _ _ (7 ^ L) (by omega), lt_of_div _ _ (7 ^ L) (by omega)⟩

/-! ### counting -/
lemma card_code (m : ℕ) : 7 * Nat.log 2 (Fintype.card (Code m)) = m * 7 ^ m ∧ Fintype.card (Code m) = 2 ^ Nat.log 2 (Fintype.card (Code m)) := by
  induction m with
  | zero =>
    have : Fintype.card (Code 0) = 1 := rfl
    rw [this]; simp
  | succ m ih =>
    have e : Fintype.card (Code (m+1)) = Fintype.card (Code m) ^ 7 * 2 ^ (7 ^ m) := by
      classical
      have : Fintype.card (Code (m+1)) = Fintype.card ((Fin 7 → Code m) × (Fin (7 ^ m) → Bool)) := Fintype.card_congr (Equiv.refl _)
      rw [this, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun]
      simp
    set k := Nat.log 2 (Fintype.card (Code m)) with hk
    have e2 : Fintype.card (Code (m+1)) = 2 ^ (7 * k + 7 ^ m) := by
      rw [e, ih.2, ← pow_mul, ← pow_add, mul_comm k 7]
    have e3 : Nat.log 2 (Fintype.card (Code (m+1))) = 7 * k + 7 ^ m := by rw [e2, Nat.log_pow (by norm_num)]
    rw [e3]
    refine ⟨?_, e2⟩
    rw [pow_succ]
    have := ih.1
    nlinarith

def word (n m : ℕ) (c : Code m) (x : ℕ) : ℕ := if x < 7 ^ m then ev m c x + (n - 7 ^ m) else n - 1 - x

lemma word_lt (n m : ℕ) (c : Code m) (hn : 7 ^ m ≤ n) (x : ℕ) (hx : x < n) : word n m c x < n := by
  unfold word
  split_ifs with h
  · have := ev_lt m c x h; omega
  · omega

lemma word_inj (n m : ℕ) (c : Code m) (hn : 7 ^ m ≤ n) (x y : ℕ) (hx : x < n) (hy : y < n) (h : word n m c x = word n m c y) : x = y := by
  unfold word at h
  split_ifs at h with h1 h2 h2
  · exact ev_inj m c x y h1 h2 (by omega)
  · omega
  · omega
  · omega

noncomputable def perm (n m : ℕ) (c : Code m) (hn : 7 ^ m ≤ n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun x => ⟨word n m c x, word_lt n m c hn x x.2⟩)
    (Finite.injective_iff_bijective.1 fun x y h => Fin.ext (word_inj n m c hn x y x.2 y.2 (congrArg Fin.val h)))

lemma perm_val (n m : ℕ) (c : Code m) (hn : 7 ^ m ≤ n) (x : Fin n) : ((perm n m c hn x : Fin n) : ℕ) = word n m c x := rfl

lemma perm_avoid (n m : ℕ) (c : Code m) (hn : 7 ^ m ≤ n) : ¬ OMA.S_arxiv_2609_13764.HasBoxed2143 (perm n m c hn) := by
  rintro ⟨p, hp, h1, h2, h3, h4⟩
  have s01 : (p 0 : ℕ) < p 1 := Fin.lt_def.1 (hp (by decide))
  have s12 : (p 1 : ℕ) < p 2 := Fin.lt_def.1 (hp (by decide))
  have s23 : (p 2 : ℕ) < p 3 := Fin.lt_def.1 (hp (by decide))
  have k1 := Fin.lt_def.1 h1
  have k2 := Fin.lt_def.1 h2
  have k3 := Fin.lt_def.1 h3
  rw [perm_val, perm_val] at k1 k2 k3
  have hp3 : (p 3 : ℕ) < 7 ^ m := by
    by_contra hge
    have b3 := (p 3).2
    have e3 : word n m c (p 3) = n - 1 - p 3 := by unfold word; rw [if_neg hge]
    by_cases hl : (p 1 : ℕ) < 7 ^ m
    · have e1 : word n m c (p 1) = ev m c (p 1) + (n - 7 ^ m) := by unfold word; rw [if_pos hl]
      omega
    · have e1 : word n m c (p 1) = n - 1 - p 1 := by unfold word; rw [if_neg hl]
      omega
  have ew : ∀ x, x < 7 ^ m → word n m c x = ev m c x + (n - 7 ^ m) := fun x hx => by unfold word; rw [if_pos hx]
  rw [ew _ (by omega), ew _ (by omega)] at k1 k2 k3
  obtain ⟨x, hx, x1, x2, x3, x4⟩ := avoid m c (p 0) (p 1) (p 2) (p 3) s01 s12 s23 hp3 (by omega) (by omega) (by omega)
  have hxn : x < n := by omega
  obtain ⟨i, hi⟩ := h4 ⟨x, hxn⟩ (Fin.le_def.2 x1.le) (Fin.le_def.2 x2.le)
    (Fin.le_def.2 (by
      rw [perm_val, perm_val]
      change word n m c (p 1) ≤ word n m c x
      rw [ew x hx, ew _ (by omega)]; omega))
    (Fin.le_def.2 (by
      rw [perm_val, perm_val]
      change word n m c x ≤ word n m c (p 2)
      rw [ew x hx, ew _ (by omega)]; omega))
  have hv : (p i : ℕ) = x := congrArg Fin.val hi
  fin_cases i
  · simp at hv; omega
  · simp at hv; rw [← hv] at x3; omega
  · simp at hv; rw [← hv] at x4; omega
  · simp at hv; omega

lemma count_ge (n m : ℕ) (hn : 7 ^ m ≤ n) : Fintype.card (Code m) ≤ OMA.S_arxiv_2609_13764.avoidanceCount n := by
  classical
  unfold OMA.S_arxiv_2609_13764.avoidanceCount
  rw [← Finset.card_univ]
  refine Finset.card_le_card_of_injOn (fun c => perm n m c hn) ?_ ?_
  · intro c _
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    exact perm_avoid n m c hn
  · intro c _ c' _ h
    refine code_inj m c c' fun x hx => ?_
    have h2 := congrArg (fun e : Equiv.Perm (Fin n) => ((e ⟨x, by omega⟩ : Fin n) : ℕ)) h
    simp only [perm_val] at h2
    unfold word at h2
    rw [if_pos hx, if_pos hx] at h2
    omega
end BXM

open BXM in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_13764.main := by
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have l7 : 0 < Real.log 7 := Real.log_pos (by norm_num)
  refine ⟨Real.log 2 / (98 * Real.log 7), 1, by positivity, one_pos, 7, fun n hn => ⟨?_, ?_⟩⟩
  · set m := Nat.log 7 n with hm
    have hm1 : 1 ≤ m := Nat.log_pos (by norm_num) hn
    have h1 : 7 ^ m ≤ n := Nat.pow_log_le_self 7 (by omega)
    have h2 : n < 7 ^ (m+1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have hc := count_ge n m h1
    obtain ⟨c1, c2⟩ := card_code m
    set k := Nat.log 2 (Fintype.card (Code m)) with hk
    rw [c2] at hc
    have hlog : (k:ℝ) * Real.log 2 ≤ Real.log (OMA.S_arxiv_2609_13764.avoidanceCount n : ℝ) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast hc)
    refine le_trans ?_ hlog
    have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hnl : Real.log n ≤ 2 * m * Real.log 7 := by
      have : Real.log n ≤ Real.log ((7:ℝ) ^ (m+1)) := Real.log_le_log hn0 (by exact_mod_cast h2.le)
      rw [Real.log_pow] at this
      push_cast at this
      have hmr : (1:ℝ) ≤ m := by exact_mod_cast hm1
      nlinarith
    have hnn : (n:ℝ) ≤ 7 * 7 ^ m := by
      have : n ≤ 7 * 7 ^ m := by rw [← pow_succ']; exact h2.le
      exact_mod_cast this
    have c1' : (7:ℝ) * k = m * 7 ^ m := by exact_mod_cast c1
    have hmul : (n:ℝ) * Real.log n ≤ (7 * 7 ^ m) * (2 * m * Real.log 7) :=
      mul_le_mul hnn hnl (Real.log_natCast_nonneg n) (by positivity)
    have e : (7 * (7:ℝ) ^ m) * (2 * m * Real.log 7) = 98 * Real.log 7 * k := by
      have : (7 * (7:ℝ) ^ m) * (2 * m * Real.log 7) = 14 * Real.log 7 * (m * 7 ^ m) := by ring
      rw [this, ← c1']; ring
    rw [e] at hmul
    calc Real.log 2 / (98 * Real.log 7) * n * Real.log n = Real.log 2 / (98 * Real.log 7) * (n * Real.log n) := by ring
      _ ≤ Real.log 2 / (98 * Real.log 7) * (98 * Real.log 7 * k) := by gcongr
      _ = k * Real.log 2 := by field_simp
  · classical
    have hle : OMA.S_arxiv_2609_13764.avoidanceCount n ≤ n.factorial := by
      unfold OMA.S_arxiv_2609_13764.avoidanceCount
      refine (Finset.card_le_univ _).trans (le_of_eq ?_)
      rw [Fintype.card_perm, Fintype.card_fin]
    have hpos : 0 < OMA.S_arxiv_2609_13764.avoidanceCount n := by
      have := count_ge n 0 (by simp; omega)
      have h1 : Fintype.card (Code 0) = 1 := rfl
      omega
    have h2 : (OMA.S_arxiv_2609_13764.avoidanceCount n : ℝ) ≤ (n:ℝ) ^ n := by
      exact_mod_cast hle.trans (Nat.factorial_le_pow n)
    have h3 := Real.log_le_log (by exact_mod_cast hpos) h2
    rw [Real.log_pow] at h3
    rw [one_mul]
    exact h3
