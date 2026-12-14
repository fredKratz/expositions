import OMAStatements.S_arxiv_2609_05358

/-!
# Purely periodic three-move subtraction games

We prove the necessity direction of Manabe's Conjecture 52. A finite local
certificate forces a reverse recurrence in any purely periodic losing sequence.
For each angle outside the three tests, the initial losing positions violate that recurrence.
-/

/-! ## Closed formulas for the two-move game and the first interval after adding c -/

namespace OMA.ManabeFull

def base (a b x : ℕ) : Bool :=
  let r := x % (a + b)
  decide (r < b ∧ r % (2 * a) < a)

def lam (a b r : ℕ) : Bool :=
  decide (b - a ≤ r ∧ r < b) && !base a b r

def seam (a b c y : ℕ) : Bool :=
  let n := a + b
  let r := y % n
  if base a b r then false
  else if lam a b r || decide (y < n ∧ a ≤ r ∧ r < b) then !base a b (c + r - b)
  else if decide (b ≤ r) && lam a b (r - a) then base a b (c + r - n)
  else true

end OMA.ManabeFull

/-! ## The formulas satisfy the forward recurrence -/

namespace OMA.ManabeFull

private theorem row_mod_add_small {x d n : ℕ} (hn : 0 < n) (hd : d < n) :
    (x + d) % n = if x % n + d < n then x % n + d else x % n + d - n := by
  rw [Nat.add_mod, Nat.mod_eq_of_lt hd]
  have h := Nat.mod_lt x hn
  split
  · exact Nat.mod_eq_of_lt (by assumption)
  · rw [Nat.mod_eq_sub_mod (by omega)]
    exact Nat.mod_eq_of_lt (by omega)

private theorem row_mod_sub {x d n : ℕ} (hn : 0 < n) (hd : d < n) (hx : d ≤ x) :
    (x - d) % n = if d ≤ x % n then x % n - d else x % n + (n - d) := by
  have h := row_mod_add_small (x := x - d) hn hd
  rw [Nat.sub_add_cancel hx] at h
  have hm := Nat.mod_lt (x - d) hn
  split <;> split at h <;> omega

private theorem row_alt_add {a r : ℕ} (ha : 0 < a) :
    ((r + a) % (2 * a) < a) ↔ ¬ (r % (2 * a) < a) := by
  rw [row_mod_add_small (by omega) (by omega : a < 2 * a)]
  have hm := Nat.mod_lt r (by omega : 0 < 2 * a)
  split <;> omega

private theorem row_alt_sub {a r : ℕ} (ha : 0 < a) (hr : a ≤ r) :
    ((r - a) % (2 * a) < a) ↔ ¬ (r % (2 * a) < a) := by
  have h := row_alt_add (r := r - a) ha
  rw [Nat.sub_add_cancel hr] at h
  tauto

private theorem row_base_mod (a b x : ℕ) : base a b (x % (a + b)) = base a b x := by
  simp [base]

private theorem row_base_true {a b x : ℕ} :
    base a b x = true ↔ x % (a + b) < b ∧ (x % (a + b)) % (2 * a) < a := by
  simp [base]

private theorem row_base_false {a b x : ℕ} :
    base a b x = false ↔ ¬ (x % (a + b) < b ∧ (x % (a + b)) % (2 * a) < a) := by
  rw [← Bool.not_eq_true, row_base_true]

def RowRecurrence (face : ℕ → Bool) (a b c : ℕ) : Prop :=
  ∀ x, face x =
    !((decide (a ≤ x) && face (x - a)) ||
      (decide (b ≤ x) && face (x - b)) ||
      (decide (c ≤ x) && face (x - c)))

private theorem row_base_b {a b x : ℕ} (ha : 0 < a) (hab : a < b) (hx : b ≤ x) :
    base a b (x - b) = true ↔
      b ≤ x % (a + b) ∨
        (x % (a + b) + a < b ∧ ¬ (x % (a + b)) % (2 * a) < a) := by
  rw [row_base_true, row_mod_sub (by omega) (by omega : b < a + b) hx]
  split
  · have hr := Nat.mod_lt x (by omega : 0 < a + b)
    rw [Nat.mod_eq_of_lt (by omega : x % (a + b) - b < 2 * a)]
    omega
  · rw [show a + b - b = a by omega, row_alt_add ha]
    omega

private theorem row_base_a {a b x : ℕ} (ha : 0 < a) (hab : a < b) (hx : a ≤ x) :
    base a b (x - a) = true ↔
      a ≤ x % (a + b) ∧ x % (a + b) - a < b ∧
        ¬ (x % (a + b)) % (2 * a) < a := by
  rw [row_base_true, row_mod_sub (by omega) (by omega : a < a + b) hx]
  split
  · rename_i h
    rw [row_alt_sub ha h]
    tauto
  · rw [show a + b - a = b by omega]
    omega

private theorem row_not_true (v : Bool) : (!v) = true ↔ v = false := by
  cases v <;> decide

theorem base_recurrence {a b : ℕ} (ha : 0 < a) (hab : a < b) (x : ℕ) :
    base a b x =
      !((decide (a ≤ x) && base a b (x - a)) ||
        (decide (b ≤ x) && base a b (x - b))) := by
  apply Bool.eq_iff_iff.mpr
  simp only [row_not_true, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
    decide_eq_false_iff_not, row_base_true]
  simp only [Bool.eq_false_iff, ne_eq]
  have hr := Nat.mod_lt x (by omega : 0 < a + b)
  have hra := Nat.mod_le x (a + b)
  by_cases hxa : a ≤ x
  · rw [row_base_a ha hab hxa]
    by_cases hxb : b ≤ x
    · rw [row_base_b ha hab hxb]
      by_cases hsmall : x % (a + b) < a
      · rw [Nat.mod_eq_of_lt (by omega : x % (a + b) < 2 * a)]
        omega
      · omega
    · by_cases hsmall : x % (a + b) < a
      · rw [Nat.mod_eq_of_lt (by omega : x % (a + b) < 2 * a)]
        omega
      · omega
  · rw [Nat.mod_eq_of_lt (by omega : x < a + b),
      Nat.mod_eq_of_lt (by omega : x < 2 * a)]
    omega

theorem prefix_eq {a b c : ℕ} (ha : 0 < a) (hab : a < b)
    {face : ℕ → Bool} (h : RowRecurrence face a b c) {x : ℕ} (hx : x < c) :
    face x = base a b x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rw [h x, base_recurrence ha hab]
    have hc : ¬ c ≤ x := by omega
    simp only [hc, decide_false, Bool.false_and, Bool.or_false]
    by_cases hxa : a ≤ x <;> by_cases hxb : b ≤ x
    · rw [ih (x - a) (by omega) (by omega), ih (x - b) (by omega) (by omega)]
    · simp [hxa, hxb, ih (x - a) (by omega) (by omega)]
    · omega
    · simp [hxa, hxb]


private theorem row_shift_formula {a b c : ℕ} (hab : a < b) (hbc : b < c)
    {face : ℕ → Bool} (h : RowRecurrence face a b c) (y : ℕ) :
    face (c + y) = !(face (c + y - a) || face (c + y - b) || face y) := by
  exact (h (c + y)).trans (by simp [show a ≤ c + y by omega,
    show b ≤ c + y by omega, show c ≤ c + y by omega])

private theorem row_blocked {a b c : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    {face : ℕ → Bool} (h : RowRecurrence face a b c) {y : ℕ} (hy : y < c)
    (hybase : base a b y = true) : face (c + y) = false := by
  rw [row_shift_formula hab hbc h, prefix_eq ha hab h hy, hybase]
  simp

private theorem row_seam_off {a b c y : ℕ} (hv : base a b (y % (a + b)) = true) :
    seam a b c y = false := by
  simp [seam, hv]

private theorem row_seam_low {a b c y : ℕ}
    (hfalse : base a b (y % (a + b)) = false)
    (_hlow : y % (a + b) < b)
    (htest : (lam a b (y % (a + b)) ||
      decide (y < a + b ∧ a ≤ y % (a + b) ∧ y % (a + b) < b)) = true) :
    seam a b c y = !base a b (c + y % (a + b) - b) := by
  simp only [seam, hfalse, Bool.false_eq_true, if_false, if_pos htest]

private theorem row_seam_high {a b c y : ℕ} (ha : 0 < a) (hb : b ≤ y % (a + b)) :
    seam a b c y =
      if lam a b (y % (a + b) - a) then base a b (c + y % (a + b) - (a + b))
      else true := by
  have hr := Nat.mod_lt y (by omega : 0 < a + b)
  have hf : base a b (y % (a + b)) = false := by
    rw [row_base_mod, row_base_false]
    omega
  have hlt : ¬ y % (a + b) < b := by omega
  simp [seam, hf, lam, hlt, hb]

private theorem row_lam_of_false {a b r : ℕ}
    (h₁ : b - a ≤ r) (h₂ : r < b) (h₃ : base a b r = false) :
    lam a b r = true := by
  simp [lam, h₁, h₂, h₃]

theorem seam_eq {a b c : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    {face : ℕ → Bool} (h : RowRecurrence face a b c) {y : ℕ} (hy : y < c) :
    face (c + y) = seam a b c y := by
  induction y using Nat.strong_induction_on with
  | h y ih =>
    have hr := Nat.mod_lt y (by omega : 0 < a + b)
    have hry := Nat.mod_le y (a + b)
    cases hbase : base a b (y % (a + b))
    case true =>
      rw [row_seam_off hbase]
      exact row_blocked ha hab hbc h hy ((row_base_mod a b y).symm.trans hbase)
    case false =>
      have hybase : base a b y = false := (row_base_mod a b y).symm.trans hbase
      rw [row_shift_formula hab hbc h, prefix_eq ha hab h hy, hybase, Bool.or_false]
      by_cases hl : y % (a + b) < b
      · have hrmod : ¬ (y % (a + b)) % (2 * a) < a := by
          have ht := row_base_false.mp hybase
          omega
        have hra : a ≤ y % (a + b) := by
          by_contra! hc
          exact hrmod (by rwa [Nat.mod_eq_of_lt (by omega)])
        have hya : a ≤ y := by omega
        have hprevA : face (c + y - a) = false := by
          rw [show c + y - a = c + (y - a) by omega]
          apply row_blocked ha hab hbc h (by omega)
          exact (row_base_a ha hab hya).mpr ⟨hra, by omega, hrmod⟩
        rw [hprevA, Bool.false_or]
        by_cases hfirst : y < a + b
        · have he := Nat.mod_eq_of_lt hfirst
          have hz : c + y - b < c := by omega
          rw [prefix_eq ha hab h hz,
            row_seam_low hbase hl (by simp [hfirst, hra, hl]), he]
        · have hyb : b ≤ y := by omega
          by_cases htail : b - a ≤ y % (a + b)
          · have hlm := row_lam_of_false htail hl hbase
            rw [row_seam_low hbase hl (by simp [hlm])]
            rw [show c + y - b = c + (y - b) by omega,
              ih (y - b) (by omega) (by omega)]
            have hres : (y - b) % (a + b) = y % (a + b) + a := by
              rw [row_mod_sub (by omega) (by omega : b < a + b) hyb,
                if_neg (by omega), show a + b - b = a by omega]
            rw [row_seam_high ha (by omega : b ≤ (y - b) % (a + b)), hres,
              Nat.add_sub_cancel, hlm, if_pos rfl]
            congr 2
            omega
          · have hprevB : face (c + y - b) = false := by
              rw [show c + y - b = c + (y - b) by omega]
              apply row_blocked ha hab hbc h (by omega)
              exact (row_base_b ha hab hyb).mpr (Or.inr ⟨by omega, hrmod⟩)
            have hlm : lam a b (y % (a + b)) = false := by simp [lam, htail]
            rw [hprevB, Bool.not_false]
            simp [seam, hbase, hlm, hfirst, not_le.mpr hl]
      · have hyb : b ≤ y := by omega
        have hya : a ≤ y := by omega
        have hprevB : face (c + y - b) = false := by
          rw [show c + y - b = c + (y - b) by omega]
          apply row_blocked ha hab hbc h (by omega)
          exact (row_base_b ha hab hyb).mpr (Or.inl (by omega))
        rw [hprevB, Bool.or_false, row_seam_high ha (by omega),
          show c + y - a = c + (y - a) by omega]
        have hres : (y - a) % (a + b) = y % (a + b) - a := by
          rw [row_mod_sub (by omega) (by omega : a < a + b) hya, if_pos (by omega)]
        have hbelow : y % (a + b) - a < b := by omega
        cases hp : base a b (y % (a + b) - a)
        case true =>
          have hz : base a b (y - a) = true := by rw [← row_base_mod a b (y - a), hres, hp]
          rw [row_blocked ha hab hbc h (by omega) hz]
          simp [lam, hp]
        case false =>
          have hlm := row_lam_of_false (by omega : b - a ≤ y % (a + b) - a) hbelow hp
          rw [hlm, if_pos rfl, ih (y - a) (by omega) (by omega)]
          have he := row_seam_low (c := c) (y := y - a) (by rwa [hres]) (by omega)
            (by simp [hres, hlm])
          rw [he, hres, Bool.not_not]
          congr 1
          omega

end OMA.ManabeFull

/-! ## The Boolean recurrence for the official Grundy sequence -/

namespace OMA.ManabeFull

open OMA.S_arxiv_2609_05358

private theorem ground_zero_iff (S : Finset ℕ) (x : ℕ) :
    grundy S x = 0 ↔ ∀ s ∈ S, 0 < s → s ≤ x → grundy S (x - s) ≠ 0 := by
  rw [grundy, mex, Nat.find_eq_zero]
  constructor
  · intro h s hs hs0 hsx h0
    exact h (Finset.mem_image.mpr ⟨⟨s, Finset.mem_filter.mpr ⟨hs, hs0, hsx⟩⟩,
      Finset.mem_attach _ _, h0⟩)
  · intro h hmem
    obtain ⟨⟨s, hs⟩, -, h0⟩ := Finset.mem_image.mp hmem
    obtain ⟨hsS, hs0, hsx⟩ := Finset.mem_filter.mp hs
    exact h s hsS hs0 hsx h0

theorem grundy_rowRecurrence {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    RowRecurrence (fun x => decide (grundy {a, b, c} x = 0)) a b c := by
  intro x
  apply Bool.eq_iff_iff.mpr
  have hmove (d : ℕ) :
      (decide (d ≤ x) && decide (grundy {a, b, c} (x - d) = 0)) = false ↔
        (d ≤ x → grundy {a, b, c} (x - d) ≠ 0) := by
    by_cases hd : d ≤ x <;> simp [hd]
  have hnot (v : Bool) : (!v) = true ↔ v = false := by cases v <;> decide
  simp only [decide_eq_true_eq, hnot, Bool.or_eq_false_iff, hmove]
  rw [ground_zero_iff]
  constructor
  · intro h
    exact ⟨⟨h a (by simp) ha, h b (by simp) hb⟩, h c (by simp) hc⟩
  · rintro ⟨⟨hfa, hfb⟩, hfc⟩ d hd -
    rcases (show d = a ∨ d = b ∨ d = c by simpa using hd) with rfl | rfl | rfl
    · exact hfa
    · exact hfb
    · exact hfc

theorem grundy_binary_periodic {S : Finset ℕ} {p : ℕ}
    (h : ∀ x, grundy S (x + p) = grundy S x) :
    ∀ x, decide (grundy S (x + p) = 0) = decide (grundy S x = 0) := by
  intro x
  rw [h]

theorem grundy_base_iff {a b : ℕ} (ha : 0 < a) (hab : a < b) (x : ℕ) :
    grundy {a, b} x = 0 ↔ base a b x = true := by
  let f : ℕ → Bool := fun x => decide (grundy {a, b} x = 0)
  have h : RowRecurrence f a b b := by
    have hs : ({a, b, b} : Finset ℕ) = {a, b} := by ext; simp
    simpa only [hs] using (grundy_rowRecurrence (a := a) (b := b) (c := b) ha (by omega) (by omega))
  have he : f x = base a b x := by
    induction x using Nat.strong_induction_on with
    | h x ih =>
      have hidem (v w : Bool) : (v || w || w) = (v || w) := by cases v <;> cases w <;> decide
      rw [h x, hidem, base_recurrence ha hab]
      by_cases hxa : a ≤ x <;> by_cases hxb : b ≤ x
      · rw [ih (x - a) (by omega), ih (x - b) (by omega)]
      · simp [hxa, hxb, ih (x - a) (by omega)]
      · omega
      · simp [hxa, hxb]
  rw [← he, show f x = decide (grundy {a, b} x = 0) by rfl, decide_eq_true_eq]

theorem row_full_step {F : ℕ → Bool} {a b c : ℕ} (hab : a < b) (hbc : b < c)
    (h : RowRecurrence F a b c) {x : ℕ} (hx : c ≤ x) :
    F x = !(F (x - a) || F (x - b) || F (x - c)) := by
  exact (h x).trans (by simp [show a ≤ x by omega, show b ≤ x by omega, hx])

theorem row_disjoint {F : ℕ → Bool} {a b c d : ℕ}
    (h : RowRecurrence F a b c) (hd : d = a ∨ d = b ∨ d = c) (x : ℕ) :
    (F x && F (x + d)) = false := by
  by_cases hx : F x = true
  · rw [hx, Bool.true_and, h (x+d)]
    rcases hd with he | he | he
    · subst d
      cases F (x + a - b) <;> cases F (x + a - c) <;> simp [hx]
    · subst d
      cases F (x + b - a) <;> cases F (x + b - c) <;> simp [hx]
    · subst d
      cases F (x + c - a) <;> cases F (x + c - b) <;> simp [hx]
  · rw [Bool.eq_false_iff.mpr hx, Bool.false_and]


end OMA.ManabeFull

/-! ## A finite certificate for the reverse recurrence under pure periodicity -/

namespace SubtractionReverse

abbrev Tile := Fin 12 → Bool

def one (v : Bool) : ℤ := if v then 1 else 0

def edges : List (Fin 12 × Fin 12) :=
  [(0,6),(1,7),(2,8),(3,9),(4,10),(5,11),
    (0,3),(1,4),(2,5),(6,9),(7,10),(8,11),
    (0,1),(1,2),(3,4),(4,5),(6,7),(7,8),(9,10),(10,11)]

def legal (v : Tile) : Bool :=
  edges.all (fun (i,j) => !(v i && v j)) &&
    (v 10 == !(v 4 || v 7 || v 9)) &&
    (v 11 == !(v 5 || v 8 || v 10))

def potentialA (v : Tile) : ℤ :=
  let n := one ∘ v
  n 2 + n 3 + 2 * n 4 + n 0 * n 4 - n 1 * n 3 + n 1 * n 3 * n 5

def potentialB (v : Tile) : ℤ :=
  let n := one ∘ v
  2 * n 1 + n 6 + n 8 + n 0 * n 2 + n 0 * n 7 - n 1 * n 6 - n 6 * n 8 +
    n 1 * n 6 * n 8

def potentialC (v : Tile) : ℤ :=
  let n := one ∘ v
  n 3 + n 6 + n 0 * n 9 + n 1 * n 10 - n 3 * n 6 + n 1 * n 3 * n 6

def divergence (v : Tile) : ℤ :=
  (potentialA (fun i => v (i + 6)) - potentialA v) +
  (potentialB (fun i => v (i + 3)) - potentialB v) +
  (potentialC (fun i => v (i + 1)) - potentialC v)

def holes (v : Tile) : ℤ :=
  one (!(v 0 || v 1 || v 3 || v 6)) + one (!(v 1 || v 2 || v 4 || v 7))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem certificate : ∀ v : Tile, legal v = true → holes v ≤ divergence v := by
  decide


def offset (a b c : ℕ) (i : Fin 12) : ℕ :=
  (i.1 / 6) * a + ((i.1 / 3) % 2) * b + (i.1 % 3) * c

def tile (f : ℕ → Bool) (a b c x : ℕ) : Tile :=
  fun i => f (x + offset a b c i)

private theorem edgeIndependence {f : ℕ → Bool} {a b c : ℕ}
    (hnor : ∀ n, max (max a b) c ≤ n →
      f n = !(f (n - a) || f (n - b) || f (n - c)))
    (hwall : ∀ n s, s ∈ ({a,b,c} : Finset ℕ) → !(f n && f (n + s)) = true)
    (x : ℕ) : legal (tile f a b c x) = true := by
  have hA (n : ℕ) := hwall n a (by simp)
  have hB (n : ℕ) := hwall n b (by simp)
  have hC (n : ℕ) := hwall n c (by simp)
  have hn10 := hnor (x + a + b + c) (by omega)
  have hn11 := hnor (x + a + b + 2*c) (by omega)
  have h10a : x + a + b + c - a = x + b + c := by omega
  have h10b : x + a + b + c - b = x + a + c := by omega
  have h10c : x + a + b + c - c = x + a + b := by omega
  have h11a : x + a + b + 2*c - a = x + b + 2*c := by omega
  have h11b : x + a + b + 2*c - b = x + a + 2*c := by omega
  have h11c : x + a + b + 2*c - c = x + a + b + c := by omega
  rw [h10a, h10b, h10c] at hn10
  rw [h11a, h11b, h11c] at hn11
  simp only [legal, Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [edges, List.all_cons, List.all_nil, Bool.and_eq_true]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩
    all_goals
      norm_num [tile, offset]
      first
      | simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, two_mul] using hA x
      | simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, two_mul] using hA (x+c)
      | simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, two_mul] using hA (x+2*c)
      | simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, two_mul] using hA (x+b)
      | simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, two_mul] using hA (x+b+c)
      | simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, two_mul] using hA (x+b+2*c)
      | simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, two_mul] using hB x
      | simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, two_mul] using hB (x+c)
      | simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, two_mul] using hB (x+2*c)
      | simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, two_mul] using hB (x+a)
      | simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, two_mul] using hB (x+a+c)
      | simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, two_mul] using hB (x+a+2*c)
      | simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, two_mul] using hC x
      | simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, two_mul] using hC (x+c)
      | simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, two_mul] using hC (x+b)
      | simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, two_mul] using hC (x+b+c)
      | simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, two_mul] using hC (x+a)
      | simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, two_mul] using hC (x+a+c)
      | simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, two_mul] using hC (x+a+b)
      | simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, two_mul] using hC (x+a+b+c)
  · simpa [tile, offset, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hn10
  · simpa [tile, offset, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hn11

private lemma div_translate (f : ℕ → Bool) (a b c x : ℕ) :
    divergence (tile f a b c x) =
      (potentialA (tile f a b c (x + a)) - potentialA (tile f a b c x)) +
      (potentialB (tile f a b c (x + b)) - potentialB (tile f a b c x)) +
      (potentialC (tile f a b c (x + c)) - potentialC (tile f a b c x)) := by
  simp only [divergence, potentialA, potentialB, potentialC, Function.comp_apply, tile, offset]
  norm_num [Fin.val_add, two_mul]
  simp only [Nat.add_left_comm, Nat.add_comm]

open scoped BigOperators

def window (f : ℕ → ℤ) (x w : ℕ) : ℤ :=
  ∑ i ∈ Finset.range w, f (x + i)

private lemma window_change (f : ℕ → ℤ) (x w : ℕ) :
    window f (x + 1) w - window f x w = f (x + w) - f x := by
  have h (i : ℕ) : f (x + 1 + i) = f (x + (i+1)) := by congr 1; omega
  have e : f x + window f (x+1) w = window f x w + f (x+w) := by
    unfold window
    calc
      f x + ∑ i ∈ Finset.range w, f (x+1+i) = ∑ i ∈ Finset.range (w+1), f (x+i) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.add_zero, h]
        ac_rfl
      _ = _ := Finset.sum_range_succ (fun i => f (x+i)) w
  omega

def energy (f : ℕ → Bool) (a b c x : ℕ) : ℤ :=
  window (fun y => potentialA (tile f a b c y)) x a +
  window (fun y => potentialB (tile f a b c y)) x b +
  window (fun y => potentialC (tile f a b c y)) x c

theorem energy_change (f : ℕ → Bool) (a b c x : ℕ) :
    energy f a b c (x+1) - energy f a b c x = divergence (tile f a b c x) := by
  rw [div_translate]
  have h1 := window_change (fun y => potentialA (tile f a b c y)) x a
  have h2 := window_change (fun y => potentialB (tile f a b c y)) x b
  have h3 := window_change (fun y => potentialC (tile f a b c y)) x c
  unfold energy
  omega

private lemma tile_period {f : ℕ → Bool} {p : ℕ}
    (hp : ∀ n, f (n+p) = f n) (a b c x : ℕ) :
    tile f a b c (x + p) = tile f a b c x := by
  funext i
  unfold tile
  rw [Nat.add_right_comm x p, hp]

theorem pure_divergence_zero {f : ℕ → Bool} {a b c p : ℕ} (hp : 0 < p)
    (hnor : ∀ n, max (max a b) c ≤ n →
      f n = !(f (n - a) || f (n - b) || f (n - c)))
    (hwall : ∀ n s, s ∈ ({a,b,c} : Finset ℕ) → !(f n && f (n + s)) = true)
    (hperiod : ∀ n, f (n+p) = f n)
    (x : ℕ) : divergence (tile f a b c x) = 0 := by
  have hlower (y : ℕ) : 0 ≤ divergence (tile f a b c y) :=
    le_trans (by unfold holes one; split_ifs <;> omega)
      (certificate _ (edgeIndependence hnor hwall y))
  have hmono : Monotone (energy f a b c) := by
    apply monotone_nat_of_le_succ
    intro y
    have := hlower y
    rw [← energy_change] at this
    omega
  have hrepeat : energy f a b c (x+p) = energy f a b c x := by
    unfold energy window
    simp only [Nat.add_right_comm x p, tile_period hperiod]
  have h := hmono (show x+1 ≤ x+p by omega)
  rw [hrepeat] at h
  have hd := energy_change f a b c x
  have := hlower x
  omega

theorem periodic_reverse_nor {f : ℕ → Bool} {a b c p : ℕ} (hp : 0 < p)
    (hnor : ∀ n, max (max a b) c ≤ n →
      f n = !(f (n - a) || f (n - b) || f (n - c)))
    (hwall : ∀ n s, s ∈ ({a,b,c} : Finset ℕ) → !(f n && f (n + s)) = true)
    (hperiod : ∀ n, f (n+p) = f n)
    (x : ℕ) : f x = !(f (x+a) || f (x+b) || f (x+c)) := by
  have hz := pure_divergence_zero hp hnor hwall hperiod x
  have hhole := certificate _ (edgeIndependence hnor hwall x)
  rw [hz] at hhole
  have ha := hwall x a (by simp)
  have hb := hwall x b (by simp)
  have hc := hwall x c (by simp)
  simp only [holes, one, tile, offset] at hhole
  norm_num at hhole
  cases h0 : f x <;> cases h1 : f (x+a) <;> cases h2 : f (x+b) <;>
    cases h3 : f (x+c) <;> simp_all
  split_ifs at hhole <;> omega

end SubtractionReverse

/-! ## Reverse holes for b ≤ 2a and for c < a + b -/

namespace OMA.ManabeFull

private lemma short_base_band {a b j r : ℕ} (hr : r < a) (hn : j * a + r < a + b) :
    base a b (j * a + r) = decide (j * a + r < b ∧ j % 2 = 0) := by
  have hm : j % 2 < 2 := Nat.mod_lt _ (by decide)
  have hmod : (j*a+r) % (2*a) = j % 2 * a + r := by
    rw [Nat.add_mod, Nat.mul_mod_mul_right, Nat.mod_eq_of_lt (show r < 2*a by omega)]
    apply Nat.mod_eq_of_lt
    rcases (show j % 2 = 0 ∨ j % 2 = 1 by omega) with h | h
    · simp [h]; omega
    · simp [h]; omega
  simp only [base, Nat.mod_eq_of_lt hn, hmod]
  rcases (show j % 2 = 0 ∨ j % 2 = 1 by omega) with h | h
  · simp [h, hr]
  · simp [h]

private lemma short_base_small {a b x : ℕ} (hab : a < b) (hx : x < a) :
    base a b x = true := by
  have h := short_base_band (a := a) (b := b) (j := 0) (r := x) hx (by simp; omega)
  simpa [show x < b by omega] using h

private lemma short_base_mid {a b x : ℕ} (hax : a ≤ x) (hx : x < 2*a) (hn : x < a+b) :
    base a b x = false := by
  have h := short_base_band (a := a) (b := b) (j := 1) (r := x-a) (by omega) (by omega)
  simpa [show a + (x-a) = x by omega] using h

private lemma short_base_second {a b x : ℕ} (hax : 2*a ≤ x) (hx : x < 3*a) (hb : x < b) :
    base a b x = true := by
  have h := short_base_band (a := a) (b := b) (j := 2) (r := x-2*a) (by omega) (by omega)
  simpa [show 2*a + (x-2*a) = x by omega, hb] using h

private lemma short_base_high {a b x : ℕ} (hb : b ≤ x) (hn : x < a + b) :
    base a b x = false := by
  simp [base, Nat.mod_eq_of_lt hn, Nat.not_lt.mpr hb]

private lemma short_base_mod (a b x : ℕ) :
    base a b (x % (a+b)) = base a b x := by simp [base]

private lemma short_base_period (a b x : ℕ) : base a b (x + (a+b)) = base a b x := by
  simp [base]

private lemma short_seam_p {a b c y : ℕ} (hp : base a b y = true) :
    seam a b c y = false := by
  simp [seam, short_base_mod, hp]

private lemma short_seam_below_b {a b c y : ℕ} (hab : a < b) (hy : y < b)
    (hby : base a b y = false) :
    seam a b c y = !base a b (c+y-b) := by
  have hay : a ≤ y := by
    by_contra hn
    have := short_base_small hab (Nat.lt_of_not_ge hn)
    simp_all
  simp [seam, Nat.mod_eq_of_lt (show y < a+b by omega), hby, hay, hy,
    show y < a+b by omega]

private lemma short_seam_upper {a b c y : ℕ} (hy : b ≤ y) (hn : y < a+b)
    (hlam : lam a b (y-a) = true) :
    seam a b c y = base a b (c+y-(a+b)) := by
  have hfalse : lam a b y = false := by simp [lam, Nat.not_lt.mpr hy]
  simp [seam, Nat.mod_eq_of_lt hn, short_base_high hy hn, hfalse, Nat.not_lt.mpr hy, hy, hlam]

private lemma short_seam_upper_isolated {a b c y : ℕ} (hy : b ≤ y) (hn : y < a+b)
    (hlam : lam a b (y-a) = false) :
    seam a b c y = true := by
  have hfalse : lam a b y = false := by simp [lam, Nat.not_lt.mpr hy]
  simp [seam, Nat.mod_eq_of_lt hn, short_base_high hy hn, hfalse, Nat.not_lt.mpr hy, hlam]

private lemma short_seam_lambda {a b c y r : ℕ}
    (hy : y % (a+b) = r) (hlam : lam a b r = true) (hbase : base a b r = false) :
    seam a b c y = !base a b (c+r-b) := by
  simp [seam, hy, hlam, hbase]

private lemma no_four_wins {F : ℕ → Bool} {a b c x : ℕ}
    (hrev : ∀ n, F n = !(F (n+a) || F (n+b) || F (n+c)))
    (hx : F x = false) (ha : F (x+a) = false) (hb : F (x+b) = false)
    (hc : F (x+c) = false) : False := by
  simpa [hx, ha, hb, hc] using hrev x

private lemma child_a_forces_win {F : ℕ → Bool} {a b c x : ℕ} (hx : c ≤ x)
    (_hc : a ≤ c)
    (hstep : ∀ n, c ≤ n → F n = !(F (n-a) || F (n-b) || F (n-c)))
    (hchild : F (x-a) = true) : F x = false := by
  rw [hstep x hx, hchild]
  rfl

private lemma child_b_forces_win {F : ℕ → Bool} {a b c x : ℕ} (hx : c ≤ x)
    (hstep : ∀ n, c ≤ n → F n = !(F (n-a) || F (n-b) || F (n-c)))
    (hchild : F (x-b) = true) : F x = false := by
  rw [hstep x hx, hchild]
  cases F (x-a) <;> rfl

private lemma short_post_hole {F : ℕ → Bool} {a b c y : ℕ}
    (hab : 2*a < b) (hbc : b < c) (hcn : c < a+b) (hy : y < a)
    (hwrap : a+b ≤ c+y)
    (hseam : ∀ y, y < c → F (c+y) = seam a b c y)
    (hstep : ∀ n, c ≤ n → F n = !(F (n-a) || F (n-b) || F (n-c)))
    (hrev : ∀ x, F x = !(F (x+a) || F (x+b) || F (x+c)))
    (alam : lam a b (b-a+y) = true)
    (h2 : base a b (c+y+a-b) = true)
    (ht : seam a b c (c+y-a) = true ∨ seam a b c (c+y-b) = true) :
    False := by
  have hs : a < b := by omega
  have hfirst : F (c+y) = false := by
    rw [hseam y (by omega), short_seam_p (short_base_small hs hy)]
  have ha : F (c+y+a) = false := by
    rw [Nat.add_assoc, hseam (y+a) (by omega), short_seam_below_b hs (by omega)
      (short_base_mid (by omega) (by omega) (by omega))]
    have he : c + (y+a) - b = c+y+a-b := by omega
    simp [he, h2]
  have hb : F (c+y+b) = false := by
    by_cases hsmall : y+b < c
    · have he : y+b-a = b-a+y := by omega
      rw [Nat.add_assoc, hseam (y+b) hsmall, short_seam_upper (by omega) (by omega)
        (by simpa [he] using alam)]
      have heq : c+(y+b)-(a+b) = c+y-a := by omega
      rw [heq]
      exact short_base_high (by omega) (by omega)
    · apply child_a_forces_win (by omega) (by omega : a ≤ c) hstep
      have hl : c+y+b-a = c+(b-a+y) := by omega
      rw [hl, hseam _ (by omega)]
      have hn : b-a+y < a+b := by omega
      have hbl : base a b (b-a+y) = false := by
        exact (show b-a+y < b ∧ base a b (b-a+y) = false by simpa [lam] using alam).2
      rw [short_seam_lambda (Nat.mod_eq_of_lt hn) alam hbl]
      have he : c+(b-a+y)-b = c+y-a := by omega
      simp [he, short_base_high (a := a) (b := b) (x := c+y-a) (by omega) (by omega)]
  have hc : F (c+y+c) = false := by
    rcases ht with ht | ht
    · apply child_a_forces_win (by omega) (by omega : a ≤ c) hstep
      have he : c+y+c-a = c+(c+y-a) := by omega
      rw [he, hseam _ (by omega), ht]
    · apply child_b_forces_win (by omega) hstep
      have he : c+y+c-b = c+(c+y-b) := by omega
      rw [he, hseam _ (by omega), ht]
  exact no_four_wins hrev hfirst ha hb hc


section Short

variable {F : ℕ → Bool} {a b c : ℕ}
variable (hap : 0 < a) (hbc : b < c)
variable (hprefix : ∀ x, x < c → F x = base a b x)
variable (hseam : ∀ y, y < c → F (c+y) = seam a b c y)
variable (hstep : ∀ n, c ≤ n → F n = !(F (n-a) || F (n-b) || F (n-c)))
variable (hrev : ∀ x, F x = !(F (x+a) || F (x+b) || F (x+c)))

include hbc hseam hstep hrev in
theorem short_odd_hole {k e h : ℕ} (hk : 3 ≤ k) (hodd : k % 2 = 1)
    (he : 0 < e) (hea : e ≤ a) (hh : 0 < h ∧ h < a)
    (hb : b = k*a+e) (hc : c=b+h) : False := by
  have hb3 : 3*a ≤ b := by
    have := Nat.mul_le_mul_right a hk
    omega
  have ha2 : 2*a < b := by omega
  let y := max (a-h) (a-e)
  let r := h+y-a
  have hy : y < a := by dsimp [y]; omega
  have hyh : a ≤ h+y := by dsimp [y]; omega
  have hye : a ≤ e+y := by dsimp [y]; omega
  have hr : r < a := by dsimp [r]; omega
  have hl : b-a+y = k*a+(e+y-a) := by omega
  have hlam : lam a b (b-a+y) = true := by
    have hd : b-a+y < b := by omega
    have hB : base a b (b-a+y) = false := by
      rw [hl, short_base_band (by omega : e+y-a<a) (by omega)]
      simp [hodd]
    simp [lam, hB, hd]
  have h2 : base a b (c+y+a-b) = true := by
    have heq : c+y+a-b = 2*a+r := by dsimp [r]; omega
    rw [heq]
    exact short_base_second (by omega) (by omega) (by omega)
  have ht : seam a b c (c+y-a) = true ∨ seam a b c (c+y-b) = true := by
    by_cases hEa : e=a
    · right
      have heq : c+y-b = a := by dsimp [y]; omega
      rw [heq, short_seam_below_b (by omega) (by omega)
        (short_base_mid (by omega) (by omega) (by omega))]
      have hv : c+a-b = a+h := by omega
      simp [hv, short_base_mid (a := a) (b := b) (x := a+h) (by omega) (by omega) (by omega)]
    · left
      have hrE : e+r<a := by
        dsimp [r, y]
        omega
      have heq : c+y-a=b+r := by dsimp [r]; omega
      rw [heq]
      apply short_seam_upper_isolated (by omega) (by omega)
      have hdecomp : b+r-a=(k-1)*a+(e+r) := by
        have hmul : (k-1)*a+a=k*a := by
          rw [← Nat.succ_mul, show (k-1).succ=k by omega]
        omega
      have hB : base a b (b+r-a) = true := by
        have hlt : b+r-a < b := by omega
        rw [hdecomp, short_base_band hrE (by omega)]
        have hkEven : (k-1)%2=0 := by omega
        simp [hkEven, ← hdecomp, hlt]
      simp [lam, hB]
  exact short_post_hole ha2 hbc (by omega) hy (by omega) hseam hstep hrev hlam h2 ht

include hbc hseam hstep hrev in
theorem short_even_high_hole {k e h : ℕ} (hkb : 2 ≤ k) (heven : k % 2 = 0)
    (ha2 : 2*a < b) (hh : e < h ∧ 0 < h ∧ h < a)
    (hb : b=k*a+e) (hc : c=b+h) : False := by
  let y := a-h
  have hy : y < a := by dsimp [y]; omega
  have hmul : (k-1)*a+a=k*a := by
    rw [← Nat.succ_mul, show (k-1).succ=k by omega]
  have hlam : lam a b (b-a+y) = true := by
    have hlt : b-a+y < b := by omega
    have heq : b-a+y=(k-1)*a+(e+y) := by omega
    have hB : base a b (b-a+y) = false := by
      rw [heq, short_base_band (by dsimp [y]; omega) (by omega)]
      have hkOdd : (k-1)%2=1 := by omega
      simp [hkOdd]
    simp [lam, hB, hlt]
  have h2 : base a b (c+y+a-b) = true := by
    have heq : c+y+a-b=2*a := by dsimp [y]; omega
    rw [heq]
    exact short_base_second (by omega) (by omega) ha2
  have ht : seam a b c (c+y-b) = true := by
    have heq : c+y-b=a := by dsimp [y]; omega
    rw [heq, short_seam_below_b (by omega) (by omega)
      (short_base_mid (by omega) (by omega) (by omega))]
    have hv : c+a-b = a+h := by omega
    simp [hv, short_base_mid (a := a) (b := b) (x := a+h) (by omega) (by omega) (by omega)]
  exact short_post_hole ha2 hbc (by omega) hy (by dsimp [y]; omega)
    hseam hstep hrev hlam h2 (Or.inr ht)

include hprefix hseam hrev in
theorem short_even_low_hole {k e h : ℕ} (hkb : 2 ≤ k) (heven : k % 2 = 0)
    (ha2 : 2*a < b) (hh : 0 < h ∧ h ≤ e ∧ h+e < a)
    (hb : b=k*a+e) (hc : c=b+h) : False := by
  have hn : b < a+b := by omega
  have h0 : F b = false := by
    rw [hprefix b (by omega)]
    exact short_base_high le_rfl hn
  have h1 : F (b+a) = false := by
    rw [show b+a=c+(a-h) by omega, hseam _ (by omega)]
    exact short_seam_p (short_base_small (by omega) (by omega))
  have h2 : F (b+b) = false := by
    rw [show b+b=c+(b-h) by omega, hseam _ (by omega)]
    apply short_seam_p
    rw [show b-h=k*a+(e-h) by omega, short_base_band (by omega) (by omega)]
    simp [heven, show k*a+(e-h)<b by omega]
  have hmul : (k-1)*a+a=k*a := by
    rw [← Nat.succ_mul, show (k-1).succ=k by omega]
  have hkOdd : (k-1)%2=1 := by omega
  have hB (v : ℕ) (hv : v+e<a) : base a b (b+v-a) = false := by
    have heq : b+v-a=(k-1)*a+(e+v) := by omega
    rw [heq, short_base_band (by omega) (by omega)]
    simp [hkOdd]
  have hla : lam a b (b-a)=true := by
    have hb0 : base a b (b-a) = false := by simpa only [Nat.add_zero] using hB 0 (by omega)
    simp [lam, hb0, show b-a<b by omega]
  have h3 : F (b+c) = false := by
    rw [Nat.add_comm b c, hseam b (by omega), short_seam_upper le_rfl hn hla]
    rw [show c+b-(a+b) = b+h-a by omega]
    exact hB h (by omega)
  exact no_four_wins hrev h0 h1 h2 h3

private lemma short_residue_decomposition {a b c : ℕ}
    (ha : 0 < a) (hc : a+b ≤ c) : c = (c/(a+b)-1)*(a+b) + (a+b) + c%(a+b) := by
  have hm := Nat.mod_add_div c (a+b)
  have hk : 1 ≤ c/(a+b) := Nat.div_pos hc (by omega)
  have hh : (c/(a+b)-1)*(a+b)+(a+b)= (a+b)*(c/(a+b)) := by
    rw [← Nat.succ_mul, show (c/(a+b)-1).succ=c/(a+b) by omega]
    exact Nat.mul_comm _ _
  omega

private lemma earlier_base_mod_add (a b x y : ℕ) :
    base a b (x+y) = base a b (x%(a+b)+y) := by
  unfold base
  rw [Nat.add_mod x y, Nat.add_mod (x%(a+b)) y, Nat.mod_mod]

include hap hbc hprefix hseam hrev in
theorem small_middle_angle_hole (hab : a < b) (hb2 : b ≤ 2*a)
    (hinad : 0 < c%(a+b) ∧ c%(a+b)<b-a) : False := by
  let rho := c%(a+b)
  let y := b-a-2*rho
  let x := c-b+y
  let r := a+rho+y
  have hc : a+b ≤ c := by
    by_contra h
    have hp := Nat.mod_eq_of_lt (show c<a+b by omega)
    omega
  have hy1 : rho+y<b-a := by dsimp [rho, y] at *; omega
  have hy2 : b-a≤2*rho+y := by dsimp [y]; omega
  have hn : r<a+b := by dsimp [r]; omega
  let m := c/(a+b)-1
  have he : c=m*(a+b)+(a+b)+rho := short_residue_decomposition hap hc
  have hxmod : x%(a+b)=r := by
    have hex : x=r+m*(a+b) := by dsimp [x, r]; omega
    rw [hex, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hn]
  have hrB : base a b r = false := by
    exact short_base_mid (by dsimp [r]; omega) (by dsimp [r]; omega) hn
  have hla : lam a b r=true := by
    simp [lam, hrB, show b-a≤r by dsimp [r]; omega, show r<b by dsimp [r]; omega]
  have h0 : F x=false := by
    rw [hprefix x (by dsimp [x]; omega), ← short_base_mod, hxmod]
    exact hrB
  have h1 : F (x+a) = false := by
    rw [hprefix _ (by dsimp [x]; omega), earlier_base_mod_add, hxmod]
    exact short_base_high (by dsimp [r]; omega) (by dsimp [r]; omega)
  have h2 : F (x+b) = false := by
    rw [show x+b=c+y by dsimp [x]; omega, hseam _ (by omega)]
    exact short_seam_p (short_base_small hab (by omega))
  have h3 : F (x+c) = false := by
    rw [Nat.add_comm x c, hseam x (by dsimp [x]; omega), short_seam_lambda hxmod hla hrB]
    let v := 2*rho+y-(b-a)
    have hv : v<a := by dsimp [v]; omega
    have hvmod : (c+r-b) % (a+b) = v := by
      have hex : c+r-b = v+(m+1)*(a+b) := by
        rw [Nat.add_mul, one_mul]
        dsimp [v, r]
        omega
      rw [hex, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : v<a+b)]
    rw [← short_base_mod, hvmod, short_base_small hab hv]
    rfl
  exact no_four_wins hrev h0 h1 h2 h3

end Short

end OMA.ManabeFull

/-! ## Sufficient angle tests -/

/-!
Sufficient angle conditions from Manabe's Theorems 27 and 30 and Table 1.
The calculations use the two possible representatives of a residue sum.
-/

namespace OMA.ManabeFull

open OMA.S_arxiv_2609_05358

private theorem angle_mod_at_block {a t r : ℕ} (hr : r < 2 * a) :
    ((2 * a) * t + r) % (2 * a) = r := by
  rw [Nat.add_mod, Nat.mul_mod]
  simp [Nat.mod_eq_of_lt hr]

private theorem angle_mod_near_block {a t x : ℕ}
    (hl : (2 * a) * t ≤ x) (hu : x < (2 * a) * t + 2 * a) :
    x % (2 * a) = x - (2 * a) * t := by
  have h : x = (2 * a) * t + (x - (2 * a) * t) := by omega
  conv_lhs => rw [h]
  exact angle_mod_at_block (by omega)

private theorem angle_add_cases {n r u z : ℕ}
    (hr : r < n) (hu : u < n) (_hz : z < n)
    (h : (r + u) % n = z) : r + u = z ∨ r + u = z + n := by
  by_cases hn : r + u < n
  · left
    simpa only [Nat.mod_eq_of_lt hn] using h
  · right
    have he : (r + u) % n = (r + u - n) % n := Nat.mod_eq_sub_mod (by omega)
    rw [he, Nat.mod_eq_of_lt (by omega : r + u - n < n)] at h
    omega

private theorem angle_odd_lam {a b t e x : ℕ}
    (hb : b = (2 * a) * t + a + e) (he : e < a)
    (hl : b - a ≤ x) (hu : x < b) (hx : a ≤ x % (2 * a)) :
    b - e ≤ x ∧ x % (2 * a) = a + (x - (b - e)) := by
  have hm := angle_mod_near_block (a := a) (t := t) (x := x) (by omega) (by omega)
  omega

private theorem angle_even_lam {a b t e x : ℕ}
    (hb : b = (2 * a) * t + e) (ht : 1 ≤ t) (he : e < a)
    (hl : b - a ≤ x) (hu : x < b) (hx : a ≤ x % (2 * a)) :
    x < b - e ∧ a + e ≤ x % (2 * a) := by
  have hupper : x < (2 * a) * t := by
    by_contra! h
    have hm := angle_mod_near_block (a := a) (t := t) (x := x) h (by omega)
    omega
  have ht' : (2 * a) * t = (2 * a) * (t - 1) + 2 * a := by
    conv_lhs => rw [show t = (t - 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
  have hm := angle_mod_near_block (a := a) (t := t - 1) (x := x) (by omega) (by omega)
  omega

private theorem angle_even_D_lt {a b t e x : ℕ}
    (hb : b = (2 * a) * t + e) (he : e < a)
    (hu : x < b) (hx : a ≤ x % (2 * a)) : x < b - e := by
  by_contra! h
  have hm := angle_mod_near_block (a := a) (t := t) (x := x) (by omega) (by omega)
  omega

private theorem angle_odd_first {a b t e r u z : ℕ}
    (hb : b = (2 * a) * t + a + e) (he : e < a)
    (hlo : e ≤ r % (2 * a)) (hhi : r % (2 * a) ≤ a)
    (hr : r < a + b) (hul : b - a ≤ u) (hu : u < b) (hum : a ≤ u % (2 * a))
    (hz : z < b) (hzm : z % (2 * a) < a)
    (heq : (r + u) % (a + b) = z) : False := by
  rcases angle_odd_lam hb he hul hu hum with ⟨hue, hm⟩
  have hur : u - (b - e) < e := by omega
  rcases angle_add_cases hr (by omega : u < a + b) (by omega : z < a + b) heq with h | h
  · have := Nat.mod_le r (2 * a)
    omega
  · have hnformula : a + b = (2 * a) * (t+1) + e := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have hnm : (a + b) % (2 * a) = e := by
      rw [hnformula]
      exact angle_mod_at_block (by omega)
    have hh := congrArg (fun x : ℕ => x % (2 * a)) h
    rw [Nat.add_mod r u, Nat.add_mod z (a + b), hm, hnm] at hh
    have hsmall : z % (2 * a) + e < 2 * a := by omega
    rw [Nat.mod_eq_of_lt hsmall] at hh
    by_cases hv : r % (2*a) + (a + (u - (b-e))) < 2*a
    · rw [Nat.mod_eq_of_lt hv] at hh
      omega
    · rw [Nat.mod_eq_sub_mod (by omega : 2*a ≤ r%(2*a)+(a+(u-(b-e)))),
          Nat.mod_eq_of_lt (by omega : r%(2*a)+(a+(u-(b-e)))-2*a < 2*a)] at hh
      omega

private theorem angle_odd_second {a b t e r u z : ℕ}
    (hb : b = (2 * a) * t + a + e) (he : e < a)
    (hlo : e ≤ r % (2 * a)) (hhi : r % (2 * a) ≤ a)
    (hr : r < a + b) (hu : u < b) (hum : a ≤ u % (2 * a))
    (hzl : b - a ≤ z) (hz : z < b) (hzm : a ≤ z % (2 * a))
    (heq : (r + u) % (a + b) = z) : False := by
  rcases angle_odd_lam hb he hzl hz hzm with ⟨hze, hm⟩
  have ha : 0 < 2 * a := by omega
  have hu2 := Nat.mod_lt u ha
  rcases angle_add_cases hr (by omega : u < a + b) (by omega : z < a + b) heq with h | h
  · have hh := congrArg (fun x : ℕ => x % (2 * a)) h
    rw [Nat.add_mod r u, hm] at hh
    by_cases hv : r % (2*a) + u % (2*a) < 2*a
    · rw [Nat.mod_eq_of_lt hv] at hh
      omega
    · rw [Nat.mod_eq_sub_mod (by omega : 2*a ≤ r%(2*a)+u%(2*a)),
          Nat.mod_eq_of_lt (by omega : r%(2*a)+u%(2*a)-2*a < 2*a)] at hh
      omega
  · have hnformula : a + b = (2 * a) * (t+1) + e := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have hh := angle_mod_near_block (a := a) (t := t+1) (x := r) (by omega) (by omega)
    omega

private theorem angle_even_first {a b t e r u z : ℕ}
    (hb : b = (2 * a) * t + e) (ht : 1 ≤ t) (he : e < a)
    (hlo : a ≤ r % (2 * a)) (hhi : r % (2 * a) ≤ a + e)
    (hr : r < a + b) (hul : b - a ≤ u) (hu : u < b) (hum : a ≤ u % (2 * a))
    (hz : z < b) (hzm : z % (2 * a) < a)
    (heq : (r + u) % (a + b) = z) : False := by
  rcases angle_even_lam hb ht he hul hu hum with ⟨_, hm⟩
  have ha : 0 < 2 * a := by omega
  have hu2 := Nat.mod_lt u ha
  rcases angle_add_cases hr (by omega : u < a + b) (by omega : z < a + b) heq with h | h
  · have := Nat.mod_le r (2 * a)
    omega
  · have hnformula : a + b = (2 * a) * t + (a + e) := by omega
    have hnm : (a + b) % (2 * a) = a + e := by
      rw [hnformula]
      exact angle_mod_at_block (by omega)
    have hh := congrArg (fun x : ℕ => x % (2 * a)) h
    rw [Nat.add_mod r u, Nat.add_mod z (a + b), hnm] at hh
    have hleft : 2*a ≤ r%(2*a)+u%(2*a) := by omega
    rw [Nat.mod_eq_sub_mod hleft,
        Nat.mod_eq_of_lt (by omega : r%(2*a)+u%(2*a)-2*a < 2*a)] at hh
    by_cases hv : z % (2*a) + (a+e) < 2*a
    · rw [Nat.mod_eq_of_lt hv] at hh
      omega
    · rw [Nat.mod_eq_sub_mod (by omega : 2*a ≤ z%(2*a)+(a+e)),
          Nat.mod_eq_of_lt (by omega : z%(2*a)+(a+e)-2*a < 2*a)] at hh
      omega

private theorem angle_even_second {a b t e r u z : ℕ}
    (hb : b = (2 * a) * t + e) (ht : 1 ≤ t) (he : e < a)
    (hlo : a ≤ r % (2 * a)) (hhi : r % (2 * a) ≤ a + e)
    (hr : r < a + b) (hrb : r ≤ b + e) (hu : u < b) (hum : a ≤ u % (2 * a))
    (hzl : b - a ≤ z) (hz : z < b) (hzm : a ≤ z % (2 * a))
    (heq : (r + u) % (a + b) = z) : False := by
  rcases angle_even_lam hb ht he hzl hz hzm with ⟨_, hm⟩
  have hue := angle_even_D_lt hb he hu hum
  have ha : 0 < 2 * a := by omega
  have hu2 := Nat.mod_lt u ha
  rcases angle_add_cases hr (by omega : u < a + b) (by omega : z < a + b) heq with h | h
  · have hh := congrArg (fun x : ℕ => x % (2 * a)) h
    rw [Nat.add_mod r u] at hh
    have hleft : 2*a ≤ r%(2*a)+u%(2*a) := by omega
    rw [Nat.mod_eq_sub_mod hleft,
        Nat.mod_eq_of_lt (by omega : r%(2*a)+u%(2*a)-2*a < 2*a)] at hh
    omega
  · omega


private theorem angle_mem_Z {a b : ℕ}
    (hbase : ∀ n, grundy {a,b} n = 0 ↔ base a b n = true)
    {z : ZMod (a + b)} (hz : z ∈ Zset a b) :
    z.val < b ∧ z.val % (2*a) < a := by
  rcases Finset.mem_image.mp hz with ⟨x,hx,rfl⟩
  obtain ⟨hx', hx0⟩ := Finset.mem_filter.mp hx
  have hb := Finset.mem_range.mp hx'
  have h := (hbase x).mp hx0
  simpa [base, ZMod.val_natCast, Nat.mod_eq_of_lt hb] using h

private theorem angle_mem_Lam {a b : ℕ}
    (hbase : ∀ n, grundy {a,b} n = 0 ↔ base a b n = true)
    {z : ZMod (a + b)} (hz : z ∈ Lam a b) :
    b-a ≤ z.val ∧ z.val < b ∧ a ≤ z.val % (2*a) := by
  rcases Finset.mem_image.mp hz with ⟨x,hx,rfl⟩
  obtain ⟨hx', hx0⟩ := Finset.mem_filter.mp hx
  obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hx'
  have hb : x < a+b := by omega
  have h : ¬ base a b x = true := fun q => hx0 ((hbase x).mpr q)
  simpa [base, ZMod.val_natCast, Nat.mod_eq_of_lt hb, hu, Nat.not_lt, hl] using h

private theorem angle_mem_D {a b : ℕ}
    (hbase : ∀ n, grundy {a,b} n = 0 ↔ base a b n = true)
    {z : ZMod (a + b)} (hz : z ∈ Dset a b) :
    a ≤ z.val ∧ z.val < b ∧ a ≤ z.val % (2*a) := by
  rcases Finset.mem_image.mp hz with ⟨x,hx,rfl⟩
  obtain ⟨hx', hx0⟩ := Finset.mem_filter.mp hx
  obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hx'
  have hb : x < a+b := by omega
  have h : ¬ base a b x = true := fun q => hx0 ((hbase x).mpr q)
  simpa [base, ZMod.val_natCast, Nat.mod_eq_of_lt hb, hu, Nat.not_lt, hl] using h

private theorem angle_add_val {a b c : ℕ} [NeZero (a+b)] (x : ZMod (a+b)) :
    (x + (c : ZMod (a+b))).val = (c % (a+b) + x.val) % (a+b) := by
  rw [ZMod.val_add, ZMod.val_natCast, Nat.add_comm]

private theorem angle_to_T2 {a b c : ℕ} (ha : 0 < a)
    (hbase : ∀ n, grundy {a,b} n = 0 ↔ base a b n = true)
    (hfirst : ∀ u z : ℕ, b-a ≤ u → u < b → a ≤ u % (2*a) →
      z < b → z % (2*a) < a → (c % (a+b) + u) % (a+b) = z → False)
    (hsecond : ∀ u z : ℕ, a ≤ u → u < b → a ≤ u % (2*a) →
      b-a ≤ z → z < b → a ≤ z % (2*a) → (c % (a+b) + u) % (a+b) = z → False) :
    T2 a b c := by
  let _ : NeZero (a+b) := ⟨by omega⟩
  rw [T2, Finset.disjoint_left, Finset.disjoint_left]
  constructor
  · intro z hz hZ
    rcases Finset.mem_image.mp hz with ⟨x,hx,rfl⟩
    obtain ⟨hl, hu, hm⟩ := angle_mem_Lam hbase hx
    obtain ⟨hz, hzm⟩ := angle_mem_Z hbase hZ
    exact hfirst _ _ hl hu hm hz hzm (angle_add_val x).symm
  · intro z hz hZ
    rcases Finset.mem_image.mp hz with ⟨x,hx,rfl⟩
    obtain ⟨hl, hu, hm⟩ := angle_mem_D hbase hx
    obtain ⟨hzl, hzu, hzm⟩ := angle_mem_Lam hbase hZ
    exact hsecond _ _ hl hu hm hzl hzu hzm (angle_add_val x).symm

theorem angleOdd {a b c t e : ℕ}
    (hbase : ∀ n, grundy {a,b} n = 0 ↔ base a b n = true)
    (hb : b = (2*a)*t + a + e) (he : e < a)
    (hlo : e ≤ c % (a+b) % (2*a)) (hhi : c % (a+b) % (2*a) ≤ a) :
    T2 a b c := by
  have ha : 0 < a := by omega
  have hr := Nat.mod_lt c (by omega : 0 < a+b)
  apply angle_to_T2 ha hbase
  · intro u z hul hu hum hz hzm heq
    exact angle_odd_first hb he hlo hhi hr hul hu hum hz hzm heq
  · intro u z _ hu hum hzl hz hzm heq
    exact angle_odd_second hb he hlo hhi hr hu hum hzl hz hzm heq

theorem angleEven {a b c t e : ℕ}
    (hbase : ∀ n, grundy {a,b} n = 0 ↔ base a b n = true)
    (hb : b = (2*a)*t + e) (ht : 1 ≤ t) (he : e < a)
    (hlo : a ≤ c % (a+b) % (2*a)) (hhi : c % (a+b) % (2*a) ≤ a+e)
    (hrb : c % (a+b) ≤ b+e) : T2 a b c := by
  have ha : 0 < a := by omega
  have hr := Nat.mod_lt c (by omega : 0 < a+b)
  apply angle_to_T2 ha hbase
  · intro u z hul hu hum hz hzm heq
    exact angle_even_first hb ht he hlo hhi hr hul hu hum hz hzm heq
  · intro u z _ hu hum hzl hz hzm heq
    exact angle_even_second hb ht he hlo hhi hr hrb hu hum hzl hz hzm heq

theorem angleHarmonicOdd {a b c t : ℕ} (ha : 0 < a)
    (hbase : ∀ n, grundy {a,b} n = 0 ↔ base a b n = true)
    (hb : b = (2*a)*t + a) : T2 a b c := by
  have hEmpty : Lam a b = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hl,hu,hm⟩ := angle_mem_Lam hbase hx
    obtain ⟨h,_⟩ := angle_odd_lam (e := 0) (by omega : b = (2*a)*t+a+0) ha hl hu hm
    omega
  simp [T2, hEmpty]


private theorem angle_mod_a {a u : ℕ} (ha : 0 < a) (hu : u % (2*a) < a) :
    a ≤ (u + a) % (2*a) := by
  rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : a < 2*a),
    Nat.mod_eq_of_lt (by omega : u % (2*a) + a < 2*a)]
  omega

private theorem angle_no_A {a b : ℕ} (ha : 0 < a)
    (hbase : ∀ n, grundy {a,b} n = 0 ↔ base a b n = true)
    [NeZero (a+b)] {u : ZMod (a+b)} (hu : u ∈ Zset a b) :
    u + (a : ZMod (a+b)) ∉ Zset a b := by
  intro hz
  obtain ⟨hU, hmU⟩ := angle_mem_Z hbase hu
  obtain ⟨_, hmZ⟩ := angle_mem_Z hbase hz
  have hA := angle_add_val (c := a) u
  rw [Nat.mod_eq_of_lt (by omega : a < a+b),
    Nat.mod_eq_of_lt (by omega : a+u.val < a+b)] at hA
  have hB : (u + (a : ZMod (a+b))).val = u.val + a := hA.trans (Nat.add_comm a u.val)
  rw [hB] at hmZ
  exact (Nat.not_lt.mpr (angle_mod_a ha hmU)) hmZ

private theorem angle_rho_cast {a b c r : ℕ}
    (hr : r < a+b) (hc : c % (a+b) = r) :
    (c : ZMod (a+b)) = (r : ZMod (a+b)) :=
  (ZMod.natCast_eq_natCast_iff' c r (a+b)).mpr (hc.trans (Nat.mod_eq_of_lt hr).symm)

theorem angleA {a b c : ℕ} (ha : 0 < a) (hab : a < b)
    (hbase : ∀ n, grundy {a,b} n = 0 ↔ base a b n = true)
    (hr : c % (a+b) = a) : T0 a b c := by
  let _ : NeZero (a+b) := ⟨by omega⟩
  have hc := angle_rho_cast (by omega : a < a+b) hr
  rw [T0, Finset.disjoint_left]
  intro z hz hImg
  obtain ⟨u,hu,h⟩ := Finset.mem_image.mp hImg
  change u + (c : ZMod (a+b)) = z at h
  rw [hc] at h
  exact angle_no_A ha hbase hu (h ▸ hz)

theorem angleB {a b c : ℕ} (ha : 0 < a)
    (hbase : ∀ n, grundy {a,b} n = 0 ↔ base a b n = true)
    (hr : c % (a+b) = b) : T0 a b c := by
  let _ : NeZero (a+b) := ⟨by omega⟩
  have hcast := angle_rho_cast (by omega : b < a+b) hr
  have hn : ((a+b : ℕ) : ZMod (a+b)) = 0 :=
    by simpa only [Nat.cast_zero] using (ZMod.natCast_eq_natCast_iff' (a+b) 0 (a+b)).mpr (by simp)
  have hba : (b : ZMod (a+b)) + (a : ZMod (a+b)) = 0 := by
    rw [←Nat.cast_add, Nat.add_comm b a, hn]
  rw [T0, Finset.disjoint_left]
  intro z hz hImg
  obtain ⟨u,hu,h⟩ := Finset.mem_image.mp hImg
  change u + (c : ZMod (a+b)) = z at h
  rw [hcast] at h
  have hz' : z + (a : ZMod (a+b)) = u := by
    rw [←h, add_assoc, hba, add_zero]
  exact angle_no_A ha hbase hz (hz' ▸ hu)

theorem angleBSubTwoA {a b c : ℕ} (ha : 0 < a) (hab : 2*a ≤ b)
    (hbase : ∀ n, grundy {a,b} n = 0 ↔ base a b n = true)
    (hr : c % (a+b) = b-2*a) : T1 a b c := by
  let _ : NeZero (a+b) := ⟨by omega⟩
  have hc := angle_rho_cast (by omega : b-2*a < a+b) hr
  have hShift : ((b-a : ℕ) : ZMod (a+b)) - (c : ZMod (a+b)) = (a : ZMod (a+b)) := by
    rw [hc, show b-a = a+(b-2*a) by omega, Nat.cast_add, add_sub_cancel_right]
  rw [T1, Finset.disjoint_left]
  intro z hz hImg
  obtain ⟨u,hu,h⟩ := Finset.mem_image.mp hImg
  change u + (((b-a : ℕ) : ZMod (a+b)) - (c : ZMod (a+b))) = z at h
  rw [hShift] at h
  have hz' : z ∈ Zset a b := (Finset.mem_filter.mp hz).1
  exact angle_no_A ha hbase hu (h ▸ hz')

theorem angleSmallMiddle {a b c : ℕ} (ha : 0 < a) (hb : b ≤ 2*a)
    (hbase : ∀ n, grundy {a,b} n = 0 ↔ base a b n = true)
    (hlo : a ≤ c%(a+b)) (hhi : c%(a+b) ≤ b) : T0 a b c := by
  let _ : NeZero (a+b) := ⟨by omega⟩
  rw [T0, Finset.disjoint_left]
  intro z hz hImg
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hImg
  obtain ⟨hU, hmU⟩ := angle_mem_Z hbase hu
  obtain ⟨hZ, hmZ⟩ := angle_mem_Z hbase hz
  rw [Nat.mod_eq_of_lt (by omega : u.val < 2*a)] at hmU
  rw [Nat.mod_eq_of_lt (by omega : (u + (c : ZMod (a+b))).val < 2*a)] at hmZ
  have hA := angle_add_val (c := c) u
  rw [Nat.mod_eq_of_lt (by omega : c%(a+b)+u.val < a+b)] at hA
  omega

theorem angleSmallBelowA {a b c : ℕ} (ha : 0 < a) (hb : b ≤ 2*a)
    (hbase : ∀ n, grundy {a,b} n = 0 ↔ base a b n = true)
    (hlo : b-a ≤ c%(a+b)) (hhi : c%(a+b) < a) : T2 a b c := by
  apply angle_to_T2 ha hbase
  · intro u z _ hu hum hz _ heq
    rw [Nat.mod_eq_of_lt (by omega : u < 2*a)] at hum
    rw [Nat.mod_eq_of_lt (by omega : c%(a+b)+u < a+b)] at heq
    omega
  · intro u z hul hu _ _ hz _ heq
    rw [Nat.mod_eq_of_lt (by omega : c%(a+b)+u < a+b)] at heq
    omega

theorem angleSmallOutside {a b c : ℕ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 2*a)
    (hbase : ∀ n, grundy {a,b} n = 0 ↔ base a b n = true)
    (hr : c%(a+b) = 0 ∨ b ≤ c%(a+b)) : T1 a b c := by
  let _ : NeZero (a+b) := ⟨by omega⟩
  let r := c%(a+b)
  have hrl : r < a+b := Nat.mod_lt c (by omega)
  let d := if r = 0 then b-a else (b-a)+(a+b)-r
  have hd : b-a ≤ d ∧ d ≤ b := by
    rcases hr with h | h
    · simp [d, show r = 0 from h]
    · have hh : r ≠ 0 := by change b ≤ r at h; omega
      dsimp [d]
      rw [if_neg hh]
      omega
  have hshift : ((b-a : ℕ) : ZMod (a+b)) - (c : ZMod (a+b)) = (d : ZMod (a+b)) := by
    rw [angle_rho_cast hrl (rfl : c%(a+b)=r)]
    by_cases hr0 : r = 0
    · simp [d, hr0]
    · have hn : ((a+b : ℕ) : ZMod (a+b)) = 0 :=
        by simpa only [Nat.cast_zero] using (ZMod.natCast_eq_natCast_iff' (a+b) 0 (a+b)).mpr (by simp)
      have he : d + r = (b-a)+(a+b) := by simp [d, hr0]; omega
      apply sub_eq_iff_eq_add.mpr
      rw [←Nat.cast_add, he, Nat.cast_add, hn, add_zero]
  rw [T1, Finset.disjoint_left]
  intro z hz hImg
  obtain ⟨u,hu,h⟩ := Finset.mem_image.mp hImg
  change u + (((b-a : ℕ) : ZMod (a+b)) - (c : ZMod (a+b))) = z at h
  rw [hshift] at h
  obtain ⟨hU, hmU⟩ := angle_mem_Z hbase hu
  have hzlt := (Finset.mem_filter.mp hz).2
  rw [Nat.mod_eq_of_lt (by omega : u.val < 2*a)] at hmU
  have hv := angle_add_val (c := d) u
  rw [h, Nat.mod_eq_of_lt (by omega : d < a+b),
    Nat.mod_eq_of_lt (by omega : d+u.val < a+b)] at hv
  omega


theorem angleOddInterval {a b c t e j : ℕ}
    (hbase : ∀ n, grundy {a,b} n = 0 ↔ base a b n = true)
    (hb : b = (2*a)*t + a + e) (he : e < a)
    (hlo : (2*a)*j + e ≤ c%(a+b)) (hhi : c%(a+b) ≤ (2*a)*j + a) :
    T2 a b c := by
  have hm := angle_mod_near_block (a := a) (t := j) (x := c%(a+b)) (by omega) (by omega)
  exact angleOdd hbase hb he (by omega) (by omega)

theorem angleEvenInterval {a b c t e j : ℕ}
    (hbase : ∀ n, grundy {a,b} n = 0 ↔ base a b n = true)
    (hb : b = (2*a)*t + e) (ht : 1 ≤ t) (he : e < a)
    (hlo : (2*a)*j + a ≤ c%(a+b)) (hhi : c%(a+b) ≤ (2*a)*j + a + e)
    (hrb : c%(a+b) ≤ b+e) : T2 a b c := by
  have hm := angle_mod_near_block (a := a) (t := j) (x := c%(a+b)) (by omega) (by omega)
  exact angleEven hbase hb ht he (by omega) (by omega) hrb


theorem angleOddOutside {a b c t e : ℕ} (ha : 0 < a)
    (hbase : ∀ n, grundy {a,b} n = 0 ↔ base a b n = true)
    (hb : b = (2*a)*t + a + e) (ht : 1 ≤ t) (he : e < a)
    (hT : ¬(T0 a b c ∨ T1 a b c ∨ T2 a b c)) :
    (∀ j ≤ t, ¬ ((2*a)*j+e ≤ c%(a+b) ∧ c%(a+b) ≤ (2*a)*j+a)) ∧
    c%(a+b) ≠ (2*a)*t-a+e ∧ c%(a+b) ≠ (2*a)*t+a+e := by
  have ht' : 2*a ≤ (2*a)*t := by simpa using Nat.mul_le_mul_left (2*a) ht
  refine ⟨?_, ?_, ?_⟩
  · intro j _ h
    exact hT (Or.inr (Or.inr (angleOddInterval hbase hb he h.1 h.2)))
  · intro h
    exact hT (Or.inr (Or.inl (angleBSubTwoA ha (by omega) hbase (by omega))))
  · intro h
    exact hT (Or.inl (angleB ha hbase (by omega)))

theorem angleEvenOutside {a b c t e : ℕ} (ha : 0 < a)
    (hbase : ∀ n, grundy {a,b} n = 0 ↔ base a b n = true)
    (hb : b = (2*a)*t + e) (ht : 1 ≤ t) (he : e < a)
    (hT : ¬(T0 a b c ∨ T1 a b c ∨ T2 a b c)) :
    (∀ j < t, ¬ ((2*a)*j+a ≤ c%(a+b) ∧ c%(a+b) ≤ (2*a)*j+a+e)) ∧
    ¬ ((2*a)*t+a ≤ c%(a+b) ∧ c%(a+b) ≤ (2*a)*t+2*e) ∧
    c%(a+b) ≠ (2*a)*(t-1)+e ∧ c%(a+b) ≠ (2*a)*t+e := by
  have ht' : (2*a)*t = (2*a)*(t-1) + 2*a := by
    conv_lhs => rw [show t = (t-1)+1 by omega, Nat.mul_add, Nat.mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj h
    have hle : (2*a)*j + 2*a ≤ (2*a)*t := by
      simpa [Nat.mul_add] using Nat.mul_le_mul_left (2*a) (show j+1 ≤ t by omega)
    exact hT (Or.inr (Or.inr (angleEvenInterval hbase hb ht he h.1 h.2 (by omega))))
  · intro h
    exact hT (Or.inr (Or.inr (angleEvenInterval hbase hb ht he h.1 (by omega) (by omega))))
  · intro h
    exact hT (Or.inr (Or.inl (angleBSubTwoA ha (by omega) hbase (by omega))))
  · intro h
    exact hT (Or.inl (angleB ha hbase (by omega)))

theorem angleSmallInadmissible {a b c : ℕ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 2*a)
    (hbase : ∀ n, grundy {a,b} n = 0 ↔ base a b n = true)
    (hT : ¬(T0 a b c ∨ T1 a b c ∨ T2 a b c)) :
    0 < c%(a+b) ∧ c%(a+b) < b-a := by
  by_contra! h
  by_cases h0 : c%(a+b) = 0
  · exact hT (Or.inr (Or.inl (angleSmallOutside ha hab hb hbase (Or.inl h0))))
  by_cases h1 : c%(a+b) < a
  · exact hT (Or.inr (Or.inr (angleSmallBelowA ha hb hbase (by omega) h1)))
  by_cases h2 : c%(a+b) ≤ b
  · exact hT (Or.inl (angleSmallMiddle ha hb hbase (by omega) h2))
  · exact hT (Or.inr (Or.inl (angleSmallOutside ha hab hb hbase (Or.inr (by omega)))))


theorem anglePrimitiveMod {a b c : ℕ} (ha : 2 ≤ a) (hb : a ∣ b)
    (hg : Nat.gcd (Nat.gcd a b) c = 1) : c%(a+b)%a ≠ 0 := by
  intro h
  have hr : a ∣ c%(a+b) := Nat.dvd_of_mod_eq_zero h
  have hn : a ∣ a+b := dvd_add (dvd_refl a) hb
  have hc : a ∣ c := by
    rw [←Nat.mod_add_div c (a+b)]
    exact dvd_add hr (dvd_mul_of_dvd_left hn _)
  have hgg : a ∣ Nat.gcd (Nat.gcd a b) c :=
    Nat.dvd_gcd (Nat.dvd_gcd (dvd_refl a) hb) hc
  rw [hg] at hgg
  have := Nat.dvd_one.mp hgg
  omega

end OMA.ManabeFull

/-! ## Classification of the remaining angles when the quotient is odd -/

namespace OMA.ManabeFull

private theorem oddbands_mod_add_div {n x : ℕ} : x=n*(x/n)+(x%n) := by
  have h := Nat.mod_add_div x n
  omega


def oddInterior (a t e r : ℕ) : Prop :=
  (∃ j < t, ∃ s < a, r = (2*a)*j+s) ∨
    ∃ s, e ≤ s ∧ s < a ∧ r = (2*a)*t+s

theorem outside_odd {a t e ρ : ℕ} (ha : 0 < a) (ht : 0 < t)
    (he : 0 < e) (hea : e ≤ a)
    (hrho : ρ < (2*a)*t+2*a+e)
    (hbands : ∀ j ≤ t, ¬ ((2*a)*j+e ≤ ρ ∧ ρ ≤ (2*a)*j+a))
    (hsp : ρ ≠ (2*a)*t-a+e) (hb : ρ ≠ (2*a)*t+a+e)
    (hharm : e = a → ¬ a ∣ ρ) :
    (∃ y, a-e ≤ y ∧ y < a ∧ oddInterior a t e ((ρ+y)%((2*a)*t+2*a+e))) ∨
    (∃ s, 0 < s ∧ s < e ∧ ρ = (2*a)*t-a+s) ∨
    (∃ s, e=a ∧ 0 < s ∧ s < a ∧ ρ = (2*a)*t+s) ∨
    ∃ s, 0 < s ∧ s < e ∧ ρ = (2*a)*t+a+s := by
  let j := ρ/(2*a)
  let r := ρ%(2*a)
  have hr : r < (2*a) := Nat.mod_lt _ (by omega)
  have hsplit : ρ=(2*a)*j+r := oddbands_mod_add_div
  have hmt : (2*a) ≤ (2*a)*t := by
    have := Nat.mul_le_mul_left (2*a) (show 1 ≤ t from ht)
    simpa using this
  have hmstep : (2*a)*(t+1)=(2*a)*t+(2*a) := by rw [Nat.mul_add, Nat.mul_one]
  have hmstep2 : (2*a)*(t+2)=(2*a)*t+2*(2*a) := by
    rw [Nat.mul_add]; omega
  have hju : j ≤ t+1 := by
    by_contra! h
    have hmj : (2*a)*(t+2) ≤ (2*a)*j := Nat.mul_le_mul_left (2*a) (by omega)
    rw [hmstep2] at hmj
    change (2*a)*t+(2*a)+e > ρ at hrho
    omega
  change ρ < (2*a)*t+(2*a)+e at hrho
  change (∃ y, a-e ≤ y ∧ y < a ∧ oddInterior a t e ((ρ+y)%((2*a)*t+(2*a)+e))) ∨ _ ∨ _ ∨ _
  have hIwrap : ∀ y, y < a → (2*a)*t+2*a+e ≤ ρ+y →
      oddInterior a t e ((ρ+y)%((2*a)*t+2*a+e)) := by
    intro y hy h
    have hsmall : ρ+y-((2*a)*t+2*a+e) < a := by omega
    left
    refine ⟨0, ht, ρ+y-((2*a)*t+2*a+e), hsmall, ?_⟩
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega : ρ+y-((2*a)*t+2*a+e) < (2*a)*t+2*a+e)]
    simp
  by_cases hjt : t < j
  · have hej : j=t+1 := by omega
    have hlower : (2*a)*t+(2*a) ≤ ρ := by
      calc
        (2*a)*t+(2*a) = (2*a)*(t+1) := hmstep.symm
        _ = (2*a)*j := by rw [hej]
        _ ≤ ρ := by omega
    left
    let y := max (a-e) ((2*a)*t+2*a+e-ρ)
    refine ⟨y, by dsimp [y]; omega, by dsimp [y]; omega, ?_⟩
    exact hIwrap y (by dsimp [y]; omega) (by dsimp [y]; omega)
  have hjle : j≤t := by omega
  have hjm : (2*a)*j ≤ (2*a)*t := Nat.mul_le_mul_left _ hjle
  have hnot := hbands j hjle
  change ¬ ((2*a)*j+e≤ρ ∧ ρ≤ (2*a)*j+a) at hnot
  by_cases hj : j<t
  · have hjm' : (2*a)*(j+1)≤ (2*a)*t := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add, Nat.mul_one] at hjm'
    by_cases hsmall : r<e
    · left
      refine ⟨a-e, le_rfl, by omega, ?_⟩
      left
      refine ⟨j, hj, r+(a-e), by omega, ?_⟩
      rw [Nat.mod_eq_of_lt (by omega : ρ+(a-e)< (2*a)*t+(2*a)+e)]
      omega
    have ha' : a < r := by omega
    by_cases hfar : j+1 < t
    · have hj2 : (2*a)*(j+2)≤ (2*a)*t := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_add] at hj2
      have hrew : (2*a)*(j+1)=(2*a)*j+(2*a) := by rw [Nat.mul_add, Nat.mul_one]
      let y := max (a-e) ((2*a)-r)
      left
      refine ⟨y, by dsimp [y]; omega, by dsimp only [y]; omega, ?_⟩
      left
      refine ⟨j+1,hfar,r+y-(2*a),by dsimp only [y]; omega,?_⟩
      have hy : ρ+y< (2*a)*t+(2*a)+e := by dsimp only [y]; omega
      rw [Nat.mod_eq_of_lt hy, hrew]
      dsimp [y] at *
      omega
    have hj1 : j+1=t := by omega
    have hj1m : (2*a)*j+(2*a)=(2*a)*t := by
      rw [← hj1, Nat.mul_add, Nat.mul_one]
    by_cases haa : r < a+e
    · right; left
      refine ⟨r-a, by omega, by omega, ?_⟩
      omega
    have hneq : r ≠ a+e := by
      intro h
      apply hsp
      omega
    let y := max (a-e) ((2*a)+e-r)
    left
    refine ⟨y, by dsimp [y]; omega, by dsimp only [y]; omega, ?_⟩
    right
    refine ⟨r+y-(2*a), by dsimp [y]; omega, by dsimp only [y]; omega, ?_⟩
    have hy : ρ+y< (2*a)*t+(2*a)+e := by dsimp only [y]; omega
    rw [Nat.mod_eq_of_lt hy]
    dsimp [y] at *
    omega
  have hjet : j=t := by omega
  rw [hjet] at hsplit hnot
  by_cases hsmall : r<e
  · by_cases heq : e=a
    · have hr0 : r ≠ 0 := by
        intro hr0
        apply hharm heq
        refine ⟨2*t,?_⟩
        rw [hsplit, hr0]
        ring
      right; right; left
      exact ⟨r,heq,by omega,by omega,hsplit⟩
    · let y := max (a-e) (e-r)
      left
      refine ⟨y, by dsimp [y]; omega, by dsimp [y]; omega, ?_⟩
      right
      refine ⟨r+y, by dsimp [y]; omega, by dsimp [y]; omega, ?_⟩
      have hy : ρ+y< (2*a)*t+(2*a)+e := by dsimp only [y]; omega
      rw [Nat.mod_eq_of_lt hy]
      omega
  have ha' : a<r := by omega
  by_cases haa : r<a+e
  · right; right; right
    exact ⟨r-a,by omega,by omega,by omega⟩
  have hneq : r ≠ a+e := by
    intro h
    apply hb
    omega
  left
  let y := max (a-e) ((2*a)*t+2*a+e-ρ)
  refine ⟨y, by dsimp [y]; omega, by dsimp [y]; omega, ?_⟩
  exact hIwrap y (by dsimp [y]; omega) (by dsimp [y]; omega)



end OMA.ManabeFull

/-! ## Interior witnesses when the quotient is odd -/

namespace OMA.ManabeFull

private theorem oddInterior_is_even {a b x j u : ℕ}
    (h : x % (a+b) = (2*a)*j+u) (hu : u < a) (hb : (2*a)*j+u < b) :
    base a b x = true := by
  simp [base, h, hb, Nat.mul_add_mod_self_left,
    Nat.mod_eq_of_lt (show u < 2*a by omega), hu]

private theorem oddInterior_is_odd {a b x j u : ℕ}
    (h : x % (a+b) = (2*a)*j+a+u) (hu : u < a) :
    base a b x = false := by
  rw [base, h, Nat.add_assoc, Nat.mul_add_mod_self_left,
    Nat.mod_eq_of_lt (show a+u < 2*a by omega)]
  simp

private def oddInteriorRegion (a t e r : ℕ) : Prop :=
  (∃ j < t, ∃ u < a, r = (2*a)*j+u) ∨
  (∃ u, e ≤ u ∧ u < a ∧ r = (2*a)*t+u)

private theorem oddInterior_core {a b c t e y : ℕ}
    (ha : 0 < a) (ht : 1 ≤ t) (he : e ≤ a)
    (hb : b = (2*a)*t+a+e) (hylo : a-e ≤ y) (hy : y < a)
    (hr : oddInteriorRegion a t e ((c+y)%(a+b))) :
    lam a b (b-a+y) = true ∧ base a b (c+y) = true ∧
      base a b (c+y+2*a) = true := by
  have ht' := Nat.le_mul_of_pos_right (2*a) (show 0<t by omega)
  refine ⟨?_, ?_⟩
  · have hfalse : base a b (b-a+y) = false := by
      have hrho : (b-a+y) % (a+b) = (2*a)*t+a+(e+y-a) := by
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      exact oddInterior_is_odd hrho (by omega)
    simp [lam, show b-a≤b-a+y by omega, show b-a+y<b by omega, hfalse]
  rcases hr with ⟨j, hj, u, hu, hres⟩ | ⟨u, hule, hu, hres⟩
  · have hjb : (2*a)*j ≤ (2*a)*t := Nat.mul_le_mul_left _ (by omega)
    have hjb' : (2*a)*(j+1) ≤ (2*a)*t := Nat.mul_le_mul_left _ (by omega)
    have hmul : (2*a)*(j+1) = (2*a)*j+2*a := by rw [Nat.mul_add, Nat.mul_one]
    refine ⟨oddInterior_is_even hres hu (by omega), ?_⟩
    have hm : (c+y+2*a)%(a+b) = (2*a)*(j+1)+u := by
      rw [← Nat.mod_add_mod (c+y), hres, Nat.mod_eq_of_lt (by omega)]
      omega
    exact oddInterior_is_even hm hu (by omega)
  · refine ⟨oddInterior_is_even hres hu (by omega), ?_⟩
    have hm : (c+y+2*a)%(a+b) = (2*a)*0+(u-e) := by
      rw [← Nat.mod_add_mod (c+y), hres, Nat.mod_eq_sub_mod (by omega),
        Nat.mod_eq_of_lt (by omega)]
      simp
      omega
    exact oddInterior_is_even hm (by omega) (by simp; omega)

private theorem oddInterior_base_prev {a b x j u : ℕ}
    (ha : 0 < a) (hj : 0 < j) (hu : u < a)
    (hr : x % (a+b) = (2*a)*j+u) :
    base a b (x-2*a) = true := by
  have hv := Nat.mod_lt x (by omega : 0 < a+b)
  have hdiv := Nat.mod_add_div x (a+b)
  rw [hr] at hdiv
  have hjm : (2*a)*j = (2*a)*(j-1)+2*a := by
    conv_lhs => rw [← Nat.sub_add_cancel (show 1≤j by omega)]
    rw [Nat.mul_add, Nat.mul_one]
  have hm : (x-2*a)%(a+b) = (2*a)*(j-1)+u := by
    have hdecomp : x-2*a = ((2*a)*(j-1)+u)+(a+b)*(x/(a+b)) := by omega
    rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  exact oddInterior_is_even hm hu (by omega)

theorem long_odd_interior_witness {a b c t e : ℕ}
    (ha : 0 < a) (ht : 1 ≤ t) (he : 0 < e) (hea : e ≤ a)
    (hb : b = (2*a)*t+a+e) (hcn : a+b ≤ c) (hneq : c ≠ a+b)
    (hI : ∃ y, a-e ≤ y ∧ y < a ∧
      ((∃ j < t, ∃ u < a, ((c%(a+b)+y)%(a+b)) = (2*a)*j+u) ∨
       ∃ u, e ≤ u ∧ u < a ∧ ((c%(a+b)+y)%(a+b)) = (2*a)*t+u)) :
    ∃ y < a, lam a b (b-a+y) = true ∧ base a b (c+y) = true ∧
      base a b (c+y+2*a) = true ∧
      (b ≤ c+y-b ∨ base a b (c+y-2*a) = true ∨ base a b (2*c+y-2*b) = false) := by
  obtain ⟨y, hylo, hy, hI⟩ := hI
  let n := a+b
  let ρ := c%n
  have hn : n = a+b := rfl
  have hrho : ρ = c%n := rfl
  have htr : 2*a ≤ (2*a)*t := Nat.le_mul_of_pos_right _ (by omega)
  have hI' : oddInteriorRegion a t e ((c+y)%n) := by
    rw [← Nat.mod_add_mod c n y]
    exact hI
  clear hI
  obtain ⟨h1, h2, h3⟩ := oddInterior_core ha ht hea hb hylo hy hI'
  have hchoose (h : b ≤ c+y-b ∨ base a b (c+y-2*a) = true ∨
      base a b (2*c+y-2*b) = false) :
      ∃ y < a, lam a b (b-a+y) = true ∧ base a b (c+y) = true ∧
        base a b (c+y+2*a) = true ∧
        (b ≤ c+y-b ∨ base a b (c+y-2*a) = true ∨ base a b (2*c+y-2*b) = false) :=
    ⟨y, hy, h1, h2, h3, h⟩
  by_cases hbig : b ≤ c+y-b
  · exact hchoose (Or.inl hbig)
  have hc2 : c < 2*n := by omega
  have hd : c/n = 1 := by
    have hnpos : 0 < n := by omega
    have hl : 1 ≤ c/n := (Nat.le_div_iff_mul_le hnpos).mpr (by simpa only [Nat.one_mul, hn] using hcn)
    have hh : c/n < 2 := (Nat.div_lt_iff_lt_mul hnpos).mpr hc2
    omega
  have hcEq : c = n+ρ := by
    have hm := Nat.mod_add_div c n
    rw [hd, Nat.mul_one, ← hrho] at hm
    omega
  have hthin : ρ+y < n := by omega
  rcases hI' with ⟨j, hj, u, hu, hres⟩ | ⟨u, _, hu, hres⟩
  · by_cases hjpos : 0 < j
    · exact hchoose (Or.inr (Or.inl (oddInterior_base_prev ha hjpos hu hres)))
    have hj0 : j = 0 := by omega
    rw [hj0, Nat.mul_zero, Nat.zero_add, ← Nat.mod_add_mod c n y, ← hrho,
      Nat.mod_eq_of_lt hthin] at hres
    have hρ : 0 < ρ := Nat.pos_of_ne_zero (fun heq => hneq (by simpa only [heq, Nat.add_zero, hn] using hcEq))
    have hρe : ρ < e := by omega
    let z := a-ρ-1
    have hz : z = a-ρ-1 := rfl
    have hresz : (c+z)%n = (2*a)*0+(a-1) := by
      rw [← Nat.mod_add_mod c n z, ← hrho,
        Nat.mod_eq_of_lt (show ρ+z<n by omega)]
      simp
      omega
    have hIz : oddInteriorRegion a t e ((c+z)%n) := Or.inl ⟨0, by omega, a-1, by omega, hresz⟩
    obtain ⟨hz1, hz2, hz3⟩ := oddInterior_core ha ht hea hb (y:=z) (by omega) (by omega) hIz
    refine ⟨z, by omega, hz1, hz2, hz3, Or.inr (Or.inr ?_)⟩
    have hf : (2*c+z-2*b)%(a+b) = (2*a)*1+a+(ρ-1) := by
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    exact oddInterior_is_odd hf (by omega)
  · exact hchoose (Or.inr (Or.inl (oddInterior_base_prev ha (by omega) hu hres)))


end OMA.ManabeFull

/-! ## Terminal witnesses when the quotient is odd -/

namespace OMA.ManabeFull

private theorem terminal_base_mod (a b x : ℕ) :
    base a b (x % (a + b)) = base a b x := by simp [base]

private theorem terminal_base_initial {a b x : ℕ} (hab : a < b) (hx : x < a) :
    base a b x = true := by
  simp [base, Nat.mod_eq_of_lt (show x < a + b by omega),
    Nat.mod_eq_of_lt (show x < 2 * a by omega), show x < b by omega, hx]

private theorem terminal_base_even {a b j u : ℕ} (hu : u < a)
    (hb : (2*a)*j + u < b) :
    base a b ((2*a)*j + u) = true := by
  simp [base, Nat.mod_eq_of_lt (show (2*a)*j + u < a + b by omega),
    Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (show u < 2*a by omega), hb, hu]

private theorem terminal_base_odd {a b j u : ℕ} (hu : u < a)
    (hn : (2*a)*j + a + u < a+b) :
    base a b ((2*a)*j + a + u) = false := by
  rw [base, Nat.mod_eq_of_lt hn, Nat.add_assoc, Nat.mul_add_mod_self_left,
    Nat.mod_eq_of_lt (show a+u < 2*a by omega)]
  simp

private theorem terminal_residue {c y d n q : ℕ} (hc : c % n = q)
    (hlo : d ≤ q+y) (hhi : q+y-d < n) :
    (c+y-d) % n = q+y-d := by
  have h := Nat.mod_add_div c n
  rw [hc] at h
  have he : c+y-d = (q+y-d) + n * (c/n) := by omega
  rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hhi]

private theorem terminal_residue_wrap {c y d n q : ℕ} (hcn : n ≤ c)
    (hc : c % n = q) (hlo : d ≤ n+q+y) (hhi : n+q+y-d < n) :
    (c+y-d) % n = n+q+y-d := by
  have hn : 0 < n := by omega
  have hd : 1 ≤ c/n := (Nat.le_div_iff_mul_le hn).mpr (by simpa using hcn)
  have h := Nat.mod_add_div c n
  rw [hc, ← Nat.sub_add_cancel hd, Nat.mul_add] at h
  have he : c+y-d = (n+q+y-d) + n * (c/n-1) := by omega
  rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hhi]

private theorem terminal_seam_zero {a b c z : ℕ} (h : base a b z = true) :
    seam a b c z = false := by simp [seam, terminal_base_mod, h]

private theorem terminal_seam_first {a b c z : ℕ} (ha : a ≤ z) (hb : z < b)
    (h : base a b z = false) :
    seam a b c z = !base a b (c+z-b) := by
  simp [seam, Nat.mod_eq_of_lt (show z < a+b by omega), h, ha, hb,
    show z < a+b by omega]

private theorem terminal_seam_upper {a b c z r : ℕ} (hz : z % (a+b) = r)
    (hr : r < a+b) (hb : b ≤ r) (hl : lam a b (r-a) = true) :
    seam a b c z = base a b (c+r-(a+b)) := by
  have hbase : base a b r = false := by simp [base, Nat.mod_eq_of_lt hr, not_lt.mpr hb]
  have hlam : lam a b r = false := by simp [lam, not_lt.mpr hb]
  simp [seam, hz, hbase, hlam, hl, hb, not_lt.mpr hb]

theorem long_odd_terminal_hole {F : ℕ → Bool} {a b c t e s : ℕ}
    (ha : 0 < a) (ht : 1 ≤ t) (he : e ≤ a) (hs : 0 < s) (hse : s < e)
    (hb : b = (2*a)*t + a + e) (hcn : a+b ≤ c)
    (hc : c % (a+b) = (2*a)*t + a + s)
    (hseam : ∀ y, y < c → F (c+y) = seam a b c y)
    (hstep : ∀ x, c ≤ x → F x = !(F (x-a) || F (x-b) || F (x-c)))
    (hreverse : ∀ x, F x = !(F (x+a) || F (x+b) || F (x+c))) : False := by
  let k := (2*a)*t+a
  let n := a+b
  let rho := k+s
  let v := e-2*s
  let y := a+v
  have hk : k = (2*a)*t+a := rfl
  have hn : n = a+b := rfl
  have hrho : rho = k+s := rfl
  have hv : v = e-2*s := rfl
  have hy : y = a+v := rfl
  change b = k+e at hb
  change n ≤ c at hcn
  change c % n = rho at hc
  have hk3 : 3*a ≤ k := by
    have h := Nat.le_mul_of_pos_right (2*a) (show 0 < t by omega)
    omega
  have hab : a < b := by omega
  have hbc : b < c := by omega
  have hcr : n+rho ≤ c := by
    have hq : 1 ≤ c/n := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using hcn)
    have hmul := Nat.mul_le_mul_left n hq
    have h := Nat.mod_add_div c n
    rw [hc] at h
    simp only [Nat.mul_one] at hmul
    omega
  have hvse : s+v < e := by omega
  have hva : v < a := by omega
  have hyb : y < b := by omega
  have hB_y : base a b y = false := by
    simpa only [Nat.mul_zero, Nat.zero_add, hy] using
      (terminal_base_odd (a := a) (b := b) (j := 0) hva (by omega))
  have hzB : base a b (c+y-b) = true := by
    have hz := terminal_residue hc (y := y) (d := b) (by omega) (by omega)
    rw [← terminal_base_mod a b (c+y-b), ← hn, hz]
    exact terminal_base_initial hab (by omega)
  have hFy : F (c+y) = false := by
    rw [hseam y (by omega), terminal_seam_first (by omega) hyb hB_y, hzB]
    rfl
  have hFa : F (c+y+a) = false := by
    rw [Nat.add_assoc, hseam _ (by omega), terminal_seam_zero]
    rw [show y+a = (2*a)*1+v by omega]
    exact terminal_base_even hva (by omega)
  have hFb : F (c+y+b) = false := by
    rw [Nat.add_assoc, hseam _ (by omega), terminal_seam_zero]
    rw [show y+b = v+(a+b) by omega]
    simpa [base] using terminal_base_initial hab hva
  have hFv : F (c+v) = false :=
    (hseam v (by omega)).trans (terminal_seam_zero (terminal_base_initial hab hva))
  have hFva : F (c+(c+v-a)) = false := by
    have hz := terminal_residue hc (y := v) (d := a) (by omega) (by omega)
    rw [hseam _ (by omega)]
    apply terminal_seam_zero
    rw [← terminal_base_mod a b (c+v-a),
      ← hn, hz, show rho+v-a = (2*a)*t + (s+v) by omega]
    exact terminal_base_even (by omega) (by omega)
  have hFvb : F (c+(c+v-b)) = false := by
    have hz := terminal_residue_wrap hcn hc (y := v) (d := b) (by omega) (by omega)
    let r := rho+v+a
    have hr : r = rho+v+a := rfl
    rw [show n+rho+v-b = r by omega] at hz
    have hlam : lam a b (r-a) = true := by
      have hb' : base a b (r-a) = false := by
        rw [show r-a = (2*a)*t+a+(s+v) by omega]
        exact terminal_base_odd (by omega) (by omega)
      simp [lam, show b-a ≤ r-a by omega, show r-a < b by omega, hb']
    rw [hseam _ (by omega), terminal_seam_upper (by simpa only [← hn] using hz)
      (by omega) (by omega) hlam]
    have hz' := terminal_residue hc (y := r) (d := n) (by omega) (by omega)
    rw [← hn, ← terminal_base_mod a b (c+r-n), ← hn, hz',
      show rho+r-n = (2*a)*t+a+(2*s+v-e) by omega]
    exact terminal_base_odd (by omega) (by omega)
  have hTv : F (2*c+v) = true := by
    rw [hstep _ (by omega),
      show 2*c+v-a = c+(c+v-a) by omega,
      show 2*c+v-b = c+(c+v-b) by omega,
      show 2*c+v-c = c+v by omega, hFva, hFvb, hFv]
    rfl
  have hTy : F (c+y+c) = false := by
    rw [hstep _ (by omega), show c+y+c-a = 2*c+v by omega, hTv]
    rfl
  have hbad := hreverse (c+y)
  rw [hFy, hFa, hFb, hTy] at hbad
  exact Bool.noConfusion hbad



end OMA.ManabeFull

/-! ## Reverse holes for c > a + b -/

namespace OMA.ManabeFull


set_option maxHeartbeats 1000000 in
private theorem long_base_eq_mod (a b x : ℕ) :
    base a b (x % (a + b)) = base a b x := by
  simp [base]

set_option maxHeartbeats 1000000 in
private theorem long_base_shift (a b x : ℕ) :
    base a b (x + (a + b)) = base a b x := by
  simp [base]

set_option maxHeartbeats 1000000 in
private theorem long_base_add_residue (a b x t : ℕ) :
    base a b (x + t) = base a b (x % (a + b) + t) := by
  unfold base
  rw [Nat.add_mod x t (a+b), Nat.add_mod (x % (a+b)) t (a+b), Nat.mod_mod]

set_option maxHeartbeats 1000000 in
private theorem long_base_true {a b x : ℕ} :
    base a b x = true ↔ x % (a+b) < b ∧ x % (a+b) % (2*a) < a := by
  simp [base]

set_option maxHeartbeats 1000000 in
private theorem long_base_false {a b x : ℕ} :
    base a b x = false ↔ ¬ (x % (a+b) < b ∧ x % (a+b) % (2*a) < a) := by
  simp [base]

set_option maxHeartbeats 1000000 in
private theorem long_base_a_independent {a b x : ℕ} (hx : base a b x = true) :
    base a b (x+a) = false := by
  rcases long_base_true.mp hx with ⟨hrb, hra⟩
  rw [long_base_add_residue, long_base_false, Nat.mod_eq_of_lt (by omega : x % (a+b) + a < a+b)]
  intro ⟨_, he⟩
  rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : a < 2*a),
    Nat.mod_eq_of_lt (by omega : x % (a+b) % (2*a) + a < 2*a)] at he
  omega

set_option maxHeartbeats 1000000 in
private theorem long_lam_true {a b r : ℕ} :
    lam a b r = true ↔ b-a ≤ r ∧ r < b ∧ base a b r = false := by
  simp [lam, and_assoc]

set_option maxHeartbeats 1000000 in
private theorem long_s_zero {a b c y : ℕ} (h : base a b y = true) :
    seam a b c y = false := by
  simp [seam, long_base_eq_mod, h]

set_option maxHeartbeats 1000000 in
private theorem long_s_first {a b c y : ℕ} (hy1 : a ≤ y) (hy2 : y < b)
    (h : base a b y = false) :
    seam a b c y = !base a b (c+y-b) := by
  simp [seam, Nat.mod_eq_of_lt (show y < a+b by omega), h, hy1, hy2,
    show y < a+b by omega]

set_option maxHeartbeats 1000000 in
private theorem long_s_lam {a b c y : ℕ}
    (h : lam a b (y % (a+b)) = true) :
    seam a b c y = !base a b (c + y % (a+b) - b) := by
  simp [seam, (long_lam_true.mp h).2.2, h]

set_option maxHeartbeats 1000000 in
private theorem long_s_upper {a b c y : ℕ} (hb : b ≤ y % (a+b))
    (h : lam a b (y % (a+b)-a) = true) :
    seam a b c y = base a b (c + y % (a+b) - (a+b)) := by
  set r := y % (a+b)
  have hbase : base a b r = false := by
    rw [long_base_false, Nat.mod_eq_of_lt]
    · rintro ⟨h', _⟩
      omega
    · have : 0 < a+b := by
        have h' := (long_lam_true.mp h).2.1
        omega
      exact Nat.mod_lt _ this
  have hlam : lam a b r = false := by
    unfold lam
    simp [show ¬ r < b by omega]
  unfold seam
  change (if base a b r then false else if lam a b r || decide (y < a+b ∧ a ≤ r ∧ r < b)
    then !base a b (c+r-b) else if decide (b ≤ r) && lam a b (r-a)
    then base a b (c+r-(a+b)) else true) = _
  simp [hbase, hlam, h, hb, show ¬r < b by omega]

set_option maxHeartbeats 1000000 in
private theorem long_s_isolated {a b c z : ℕ} (ha : 0 < a) (hab : a < b) (hz : b ≤ z)
    (hm : base a b (z-a) = true) (hp : base a b (z+a) = true) :
    seam a b c z = true := by
  set r := z % (a+b)
  have hrlt : r < a+b := Nat.mod_lt _ (by omega)
  have hbase : base a b r = false := by
    have h' : base a b z = false := by
      cases hv : base a b z
      · rfl
      · have hc := long_base_a_independent hv
        simp [hp] at hc
    rw [long_base_eq_mod]
    exact h'
  have hlam : lam a b r = false := by
    cases hv : lam a b r
    · rfl
    · obtain ⟨hl, hu, _⟩ := long_lam_true.mp hv
      have hfalse : base a b (r+a) = false := by
        rw [long_base_false, Nat.mod_eq_of_lt (by omega : r+a < a+b)]
        omega
      rw [long_base_add_residue] at hp
      simp [r, hp] at hfalse
  have hnoFirst : ¬ (z < a+b ∧ a ≤ r ∧ r < b) := by
    intro ⟨hz', _, hr⟩
    have heq : r = z := Nat.mod_eq_of_lt hz'
    omega
  have hnopair : ¬ (b ≤ r ∧ lam a b (r-a) = true) := by
    intro ⟨hr, hl⟩
    have heq : z-a = (a+b) * (z/(a+b)) + (r-a) := by
      have h := Nat.mod_add_div z (a+b)
      change r + (a+b) * (z/(a+b)) = z at h
      omega
    have hzmod : (z-a) % (a+b) = r-a := by
      rw [heq, Nat.add_mod]
      simp [Nat.mod_eq_of_lt (show r-a < a+b by omega)]
    have h' : base a b (z-a) = false := by
      rw [← long_base_eq_mod a b (z-a), hzmod]
      exact (long_lam_true.mp hl).2.2
    simp [hm] at h'
  unfold seam
  change (if base a b r then false else if lam a b r || decide (z < a+b ∧ a ≤ r ∧ r < b)
    then !base a b (c + r - b) else if decide (b≤r) && lam a b (r-a)
    then base a b (c + r - (a+b)) else true) = _
  simp [hbase, hlam, hnoFirst, hnopair]

section Witnesses

variable {a b c : ℕ} {F : ℕ → Bool}
variable (ha : 0 < a) (hab : a < b) (hbc : b < c)
variable (hprefix : ∀ x < c, F x = base a b x)
variable (hseam : ∀ y < c, F (c+y) = seam a b c y)
variable (hstep : ∀ x, c ≤ x → F x = !(F (x-a) || F (x-b) || F (x-c)))
variable (hreverse : ∀ x, F x = !(F (x+a) || F (x+b) || F (x+c)))

set_option maxHeartbeats 1000000 in
include hab hbc hprefix hseam hreverse in
theorem long_earlier_hole {y r : ℕ} (hy : y < b-a)
    (hr : (c-b+y) % (a+b) = r) (hlam : lam a b r = true)
    (hyB : base a b y = true) (haB : base a b (r+a) = false)
    (hcB : base a b (c+r-b) = true) : False := by
  let x := c-b+y
  have hx : x < c := by dsimp [x]; omega
  have hxa : x+a < c := by dsimp [x]; omega
  have hxb : x+b = c+y := by dsimp [x]; omega
  have hxc : x+c = c+x := Nat.add_comm _ _
  have h0 : F x = false := by
    rw [hprefix x hx, ← long_base_eq_mod a b x, show x % (a+b)=r from hr]
    exact (long_lam_true.mp hlam).2.2
  have h1 : F (x+a) = false := by
    rw [hprefix _ hxa, long_base_add_residue, show x % (a+b)=r from hr, haB]
  have h2 : F (x+b) = false := by
    rw [hxb, hseam y (by omega)]
    exact long_s_zero hyB
  have h3 : F (x+c) = false := by
    rw [hxc, hseam x hx,
      long_s_lam (by rw [show x % (a+b)=r from hr]; exact hlam),
      show x % (a+b)=r from hr, hcB]
    rfl
  have hc := hreverse x
  simp [h0, h1, h2, h3] at hc

set_option maxHeartbeats 1000000 in
include ha hab hbc hseam hstep hreverse in
theorem long_after_seam_hole (hcn : a+b ≤ c) (hb2 : 2*a < b)
    {y : ℕ} (hy : y < a) (hlam : lam a b (b-a+y) = true)
    (hshift : base a b (c+y+a-b) = true)
    (hminus : base a b (c+y-a) = false)
    (hchild : seam a b c (c+y-a) = true ∨ seam a b c (c+y-b) = true) :
    False := by
  let x := c+y
  have h0 : F x = false := by
    rw [hseam _ (by omega)]
    refine long_s_zero (long_base_true.mpr ?_)
    rw [Nat.mod_eq_of_lt (by omega : y < a+b), Nat.mod_eq_of_lt (by omega : y < 2*a)]
    omega
  have h1 : F (x+a) = false := by
    change F (c+y+a) = false
    rw [Nat.add_assoc, hseam _ (by omega)]
    have hba : base a b (y+a) = false := by
      rw [long_base_false, Nat.mod_eq_of_lt (by omega : y+a < a+b),
        Nat.mod_eq_of_lt (by omega : y+a < 2*a)]
      omega
    rw [long_s_first (by omega) (by omega) hba, show c+(y+a)-b=c+y+a-b by omega, hshift]
    rfl
  have h2 : F (x+b) = false := by
    change F (c+y+b) = false
    rw [Nat.add_assoc, hseam _ (by omega)]
    rw [long_s_upper (by rw [Nat.mod_eq_of_lt (by omega : y+b < a+b)]; omega)
      (by rw [Nat.mod_eq_of_lt (by omega : y+b < a+b), show y+b-a=b-a+y by omega]; exact hlam),
      Nat.mod_eq_of_lt (by omega : y+b < a+b), show c+(y+b)-(a+b)=c+y-a by omega]
    exact hminus
  have h3 : F (x+c) = false := by
    rw [hstep _ (by dsimp [x]; omega)]
    have hh1 : F (x+c-a) = seam a b c (c+y-a) := by
      rw [show x+c-a=c+(c+y-a) by dsimp [x]; omega, hseam _ (by omega)]
    have hh2 : F (x+c-b) = seam a b c (c+y-b) := by
      rw [show x+c-b=c+(c+y-b) by dsimp [x]; omega, hseam _ (by omega)]
    rw [hh1, hh2]
    rcases hchild with h | h <;> simp [h]
  have hc := hreverse x
  simp [h0, h1, h2, h3] at hc

set_option maxHeartbeats 1000000 in
private theorem long_base_before_a_of_losing {a b x : ℕ} (hax : a ≤ x)
    (hx : base a b x = true) : base a b (x-a) = false := by
  cases h : base a b (x-a)
  · rfl
  · have h' := long_base_a_independent h
    rw [show x-a+a=x by omega, hx] at h'
    contradiction

set_option maxHeartbeats 1000000 in
include ha hab hbc hseam hstep hreverse in
theorem long_after_from_base (hcn : a+b ≤ c) (hb2 : 2*a < b)
    {y : ℕ} (hy : y < a) (hlam : lam a b (b-a+y) = true)
    (hr : base a b (c+y) = true) (hrp : base a b (c+y+2*a) = true)
    (hchild : b ≤ c+y-b ∨ base a b (c+y-2*a) = true ∨
      base a b (2*c+y-2*b) = false) : False := by
  have hprev := long_base_before_a_of_losing (show a ≤ c+y by omega) hr
  have hforw : base a b (c+y+a-b) = true := by
    rw [← long_base_shift a b (c+y+a-b),show c+y+a-b+(a+b)=c+y+2*a by omega]
    exact hrp
  apply long_after_seam_hole ha hab hbc hseam hstep hreverse hcn hb2 hy hlam hforw hprev
  have hZ : base a b (c+y-b-a) = true := by
    rw [← long_base_shift a b (c+y-b-a), show c+y-b-a+(a+b)=c+y by omega]
    exact hr
  rcases hchild with h | h | h
  · exact Or.inr (long_s_isolated (z:=c+y-b) ha hab h hZ
      (by rw [show c+y-b+a=c+y+a-b by omega]; exact hforw))
  · exact Or.inl (long_s_isolated (z:=c+y-a) ha hab (by omega)
      (by rw [show c+y-a-a=c+y-2*a by omega]; exact h)
      (by rw [show c+y-a+a=c+y by omega]; exact hr))
  · right
    by_cases hz : b ≤ c+y-b
    · exact long_s_isolated (z:=c+y-b) ha hab hz hZ
        (by rw [show c+y-b+a=c+y+a-b by omega]; exact hforw)
    · have hh := long_base_a_independent hZ
      rw [show c+y-b-a+a=c+y-b by omega] at hh
      rw [long_s_first (by omega) (by omega) hh,
        show c+(c+y-b)-b=2*c+y-2*b by omega, h]
      rfl


end Witnesses

set_option maxHeartbeats 1000000 in
private theorem long_residue {x n q r : ℕ} (hx : x=n*q+r) (hr : r<n) :
    x%n = r := by
  rw [hx, Nat.add_mod, Nat.mul_mod_right, Nat.mod_eq_of_lt hr, Nat.zero_add,
    Nat.mod_eq_of_lt hr]

set_option maxHeartbeats 1000000 in
private theorem long_equal_base {a b x z : ℕ} (h : x%(a+b)=z%(a+b)) :
    base a b x = base a b z := by
  simp [base,h]

set_option maxHeartbeats 1000000 in
private theorem long_base_is_z {a b x q r : ℕ}
    (h : x%(a+b)=(2*a)*q+r) (hr : r<a) (hb : (2*a)*q+r<b) :
    base a b x = true := by
  rw [long_base_true, h]
  exact ⟨hb, by rw [long_residue rfl (by omega : r<2*a)]; exact hr⟩

set_option maxHeartbeats 1000000 in
private theorem long_base_is_odd {a b x q r : ℕ}
    (h : x%(a+b)=(2*a)*q+a+r) (hr : r<a) :
    base a b x = false := by
  rw [long_base_false, h]
  intro ⟨_, hz⟩
  rw [show (2*a)*q+a+r=(2*a)*q+(a+r) by omega,
    long_residue rfl (by omega : a+r<2*a)] at hz
  omega

set_option maxHeartbeats 1000000 in
private theorem long_base_is_past {a b x : ℕ} (h : b≤x%(a+b)) :
    base a b x = false := by
  rw [long_base_false]
  omega

set_option maxHeartbeats 1000000 in
private theorem long_mod_add_div {n x : ℕ} : x=n*(x/n)+(x%n) := by
  have h := Nat.mod_add_div x n
  omega


set_option maxHeartbeats 1000000 in
private def evenInterior (a t e r : ℕ) : Prop :=
  (∃ j, j+1 < t ∧ ∃ s < a, r = (2*a)*j+s) ∨
    (∃ s < e, r = (2*a)*(t-1)+s) ∨
    ∃ s < e, r = (2*a)*t+s

set_option maxHeartbeats 1000000 in
private theorem outside_even {a t e ρ : ℕ} (ha : 0 < a) (ht : 0 < t)
    (he : 0 < e) (hea : e < a)
    (hrho : ρ < (2*a)*t+a+e)
    (hbands : ∀ j < t, ¬ ((2*a)*j+a ≤ ρ ∧ ρ ≤ (2*a)*j+a+e))
    (hterm : ¬ ((2*a)*t+a ≤ ρ ∧ ρ ≤ (2*a)*t+2*e))
    (hsp : ρ ≠ (2*a)*(t-1)+e) (hb : ρ ≠ (2*a)*t+e) :
    (∃ y < a-e, evenInterior a t e ((ρ+y)%((2*a)*t+a+e))) ∨
    (∃ s, 0 < s ∧ s < a-e ∧ ρ = (2*a)*(t-1)+e+s) ∨
    ∃ s, 0 < s ∧ s < a-e ∧ s ≤ e ∧ ρ = (2*a)*t+e+s := by
  let m := 2*a
  have hm_is : m = 2*a := rfl
  let j := ρ/m
  let r := ρ%m
  have hr : r < m := Nat.mod_lt _ (by dsimp [m]; omega)
  have hsplit : ρ=m*j+r := long_mod_add_div
  have hmstep : m*(t+1)=m*t+m := by rw [Nat.mul_add, Nat.mul_one]
  have hju : j ≤ t := by
    by_contra! h
    have hmj : m*(t+1) ≤ m*j := Nat.mul_le_mul_left m h
    rw [hmstep] at hmj
    change ρ< m*t+a+e at hrho
    omega
  change ρ< m*t+a+e at hrho
  change (∃ y<a-e, evenInterior a t e ((ρ+y)%(m*t+a+e))) ∨ _ ∨ _
  by_cases hj : j<t
  · have hjm : m*j ≤ m*t := Nat.mul_le_mul_left _ (by omega)
    have hjm' : m*(j+1) ≤ m*t := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add, Nat.mul_one] at hjm'
    have hnot := hbands j hj
    change ¬ (m*j+a≤ρ ∧ ρ≤ m*j+a+e) at hnot
    by_cases hsmall : r<a
    · by_cases hd : j+1<t
      · left
        refine ⟨0,by omega,?_⟩
        rw [Nat.add_zero,Nat.mod_eq_of_lt hrho]
        left
        exact ⟨j,hd,r,hsmall,hsplit⟩
      have hej : j=t-1 := by omega
      rw [hej] at hsplit
      by_cases hye : r<e
      · left
        refine ⟨0,by omega,?_⟩
        rw [Nat.add_zero,Nat.mod_eq_of_lt hrho]
        exact Or.inr (Or.inl ⟨r,hye,hsplit⟩)
      have hneq : r≠e := by
        intro hr'
        apply hsp
        change ρ=m*(t-1)+e
        omega
      right; left
      exact ⟨r-e,by omega,by omega,by change ρ=m*(t-1)+e+(r-e); omega⟩
    have hr' : a+e<r := by omega
    let y := m-r
    have hyy : ρ+y=m*(j+1) := by dsimp [y]; rw [Nat.mul_add, Nat.mul_one]; omega
    left
    refine ⟨y,by dsimp [y]; omega,?_⟩
    have hy : ρ+y< m*t+a+e := by
      rw [hyy, Nat.mul_add, Nat.mul_one]
      omega
    rw [Nat.mod_eq_of_lt hy, hyy]
    by_cases hd : j+1=t
    · right; right
      exact ⟨0,he,by simp [hd,hm_is]⟩
    by_cases hd' : j+2=t
    · right; left
      have hj' : j+1=t-1 := by omega
      exact ⟨0,he,by simp [hj',hm_is]⟩
    left
    exact ⟨j+1,by omega,0,ha,by simp [hm_is]⟩
  have hjet : j=t := by omega
  rw [hjet] at hsplit
  by_cases hsmall : r<e
  · left
    refine ⟨0,by omega,?_⟩
    rw [Nat.add_zero,Nat.mod_eq_of_lt hrho]
    exact Or.inr (Or.inr ⟨r,hsmall,hsplit⟩)
  have hneq : r≠e := by
    intro h
    apply hb
    change ρ=m*t+e
    omega
  by_cases hr2 : r≤2*e
  · have hra : r<a := by
      have : ¬ (m*t+a≤ρ ∧ ρ≤ m*t+2*e) := hterm
      omega
    right;right
    exact ⟨r-e,by omega,by omega,by omega,by change ρ=m*t+e+(r-e); omega⟩
  left
  let y := m*t+a+e-ρ
  refine ⟨y,by dsimp [y]; omega,?_⟩
  have huh : ρ+y=m*t+a+e := by dsimp [y]; omega
  rw [huh,Nat.mod_self]
  by_cases ht' : t=1
  · exact Or.inr (Or.inl ⟨0,he,by simp [ht']⟩)
  left
  exact ⟨0,by omega,0,ha,by simp⟩


set_option maxHeartbeats 1000000 in
private theorem long_one_period {n q : ℕ} (hq : 0 < q) :
    n*(q-1)+n = n*q := by
  rw [Nat.mul_sub, Nat.mul_one]
  have h := Nat.mul_le_mul_left n (show 1 ≤ q by omega)
  rw [Nat.mul_one] at h
  omega

set_option maxHeartbeats 1000000 in
private theorem long_first_block {a b y : ℕ} (hab : a < b) (hy : y<a) :
    base a b y = true := by
  apply long_base_is_z (q:=0) (r:=y)
  · rw [Nat.mod_eq_of_lt (by omega : y<a+b)]; simp
  · exact hy
  · simp; omega

section ResidualWitnesses

variable {a b c e t s : ℕ} {F : ℕ → Bool}
variable (ha : 0 < a) (hab : a < b) (hbc : b < c)
variable (hprefix : ∀ x < c, F x = base a b x)
variable (hseam : ∀ y < c, F (c+y) = seam a b c y)
variable (hreverse : ∀ x, F x = !(F (x+a) || F (x+b) || F (x+c)))

set_option maxHeartbeats 1000000 in
include ha hab hbc hprefix hseam hreverse in
private theorem earlier_odd (hcn : a+b ≤ c) (ht : 0<t)
    (hb : b=(2*a)*t+a+e) (hea : e≤a) (hs : 0<s) (hse : s<e)
    (hρ : c%(a+b)=(2*a)*t-a+s) : False := by
  let n := a+b
  let q := c/n
  let m := 2*a
  let u := m*t
  let r := u+a
  let y := a-s
  have hn : n=u+2*a+e := by dsimp [n,u,m]; omega
  have hc : c=n*q+(u-a+s) := by
    have h : c=n*q+c%n := long_mod_add_div
    change c%n=u-a+s at hρ
    rw [hρ] at h
    exact h
  have hq : 0<q := Nat.div_pos hcn (by omega)
  have hq1 := long_one_period (n:=n) hq
  have hm : m*(t-1)+m=u := long_one_period (n:=m) ht
  have hm2 : m≤u := by omega
  change b=u+a+e at hb
  apply long_earlier_hole hab hbc hprefix hseam hreverse (y:=y) (r:=r)
  · dsimp only [y]; omega
  · apply long_residue (q:=q-1)
    · change c-b+y=n*(q-1)+r
      dsimp only [y,r,m] at *
      omega
    · change r<n
      dsimp only [r]
      omega
  · apply long_lam_true.mpr
    refine ⟨by dsimp only [r]; omega, by dsimp only [r]; omega, ?_⟩
    apply long_base_is_odd (q:=t) (r:=0)
    · dsimp only [r]; rw [Nat.mod_eq_of_lt (show u+a<n by omega)]
      simp [u,m]
    · exact ha
  · exact long_first_block hab (by dsimp only [y]; omega)
  · apply long_base_is_past
    change b≤(r+a)%n
    rw [Nat.mod_eq_of_lt (by dsimp only [r]; omega : r+a<n)]
    dsimp only [r]
    omega
  · apply long_base_is_z (q:=t-1) (r:=a+s-e)
    · apply long_residue (q:=q)
      · change c+r-b=n*q + (m*(t-1)+(a+s-e))
        dsimp only [r,m] at *
        omega
      · change m*(t-1)+(a+s-e)<n
        dsimp only [m] at *
        omega
    · omega
    · change m*(t-1)+(a+s-e)<b
      dsimp only [m] at *
      omega

set_option maxHeartbeats 1000000 in
include ha hab hbc hprefix hseam hreverse in
private theorem earlier_even_harmonic (hcn : a+b ≤ c)
    (hb : b=(2*a)*t+2*a) (hs : 0<s) (hsa : s<a)
    (hρ : c%(a+b)=(2*a)*t+s) : False := by
  let n := a+b
  let q := c/n
  let m := 2*a
  let u := m*t
  let r := u+2*a-1
  let y := a-1-s
  have hn : n=u+3*a := by dsimp [n,u,m]; omega
  have hc : c=n*q+(u+s) := by
    have h : c=n*q+c%n := long_mod_add_div
    change c%n=u+s at hρ
    rw [hρ] at h
    exact h
  have hq : 0<q := Nat.div_pos hcn (by omega)
  have hq1 := long_one_period (n:=n) hq
  change b=u+2*a at hb
  apply long_earlier_hole hab hbc hprefix hseam hreverse (r:=r) (y:=y)
  · dsimp only [y]; omega
  · apply long_residue (q:=q-1)
    · change c-b+y=n*(q-1)+r
      dsimp only [y,r]; omega
    · change r<n; dsimp only [r]; omega
  · apply long_lam_true.mpr
    refine ⟨by dsimp only [r]; omega,by dsimp only [r]; omega,?_⟩
    apply long_base_is_odd (q:=t) (r:=a-1)
    · change r%n=u+a+(a-1)
      rw [Nat.mod_eq_of_lt (by dsimp only [r]; omega : r<n)]
      dsimp only [r]; omega
    · omega
  · exact long_first_block hab (by dsimp only [y]; omega)
  · apply long_base_is_past
    change b≤(r+a)%n
    rw [Nat.mod_eq_of_lt (by dsimp only [r]; omega : r+a<n)]
    dsimp only [r]; omega
  · apply long_base_is_z (q:=t) (r:=s-1)
    · apply long_residue (q:=q)
      · change c+r-b=n*q+(u+(s-1))
        dsimp only [r]; omega
      · change u+(s-1)<n; omega
    · omega
    · change u+(s-1)<b; omega

set_option maxHeartbeats 1000000 in
include ha hab hbc hprefix hseam hreverse in
private theorem earlier_even (hcn : a+b ≤ c) (ht : 0<t)
    (hb : b=(2*a)*t+e) (he : 0<e) (hea : e<a) (hs : 0<s) (hse : s<a-e)
    (hρ : c%(a+b)=(2*a)*(t-1)+e+s) : False := by
  let n := a+b
  let q := c/n
  let m := 2*a
  let u := m*t
  let r := u-1
  let y := a-e-1-s
  have hn : n=u+a+e := by dsimp [n,u,m]; omega
  have hc : c=n*q+(m*(t-1)+e+s) := by
    have h : c=n*q+c%n := long_mod_add_div
    change c%n=m*(t-1)+e+s at hρ
    rw [hρ] at h
    exact h
  have hq : 0<q := Nat.div_pos hcn (by omega)
  have hq1 := long_one_period (n:=n) hq
  have hm : m*(t-1)+m=u := long_one_period (n:=m) ht
  have hm2 : m≤u := by omega
  have hm3 : m=2*a := rfl
  change b=u+e at hb
  apply long_earlier_hole hab hbc hprefix hseam hreverse (y:=y) (r:=r)
  · dsimp only [y]; omega
  · apply long_residue (q:=q-1)
    · change c-b+y=n*(q-1)+r
      dsimp only [y,r]; omega
    · change r<n
      dsimp only [r]; omega
  · apply long_lam_true.mpr
    refine ⟨by dsimp only [r]; omega,by dsimp only [r]; omega,?_⟩
    apply long_base_is_odd (q:=t-1) (r:=a-1)
    · change r%n=m*(t-1)+a+(a-1)
      rw [Nat.mod_eq_of_lt (by dsimp only [r]; omega : r<n)]
      dsimp only [r]; omega
    · omega
  · exact long_first_block hab (by dsimp only [y]; omega)
  · apply long_base_is_past
    change b≤(r+a)%n
    rw [Nat.mod_eq_of_lt (by dsimp only [r]; omega : r+a<n)]
    dsimp only [r]; omega
  · apply long_base_is_z (q:=t-1) (r:=s-1)
    · apply long_residue (q:=q)
      · change c+r-b=n*q + (m*(t-1)+(s-1))
        dsimp only [r]; omega
      · change m*(t-1)+(s-1)<n
        omega
    · omega
    · change m*(t-1)+(s-1)<b
      omega

set_option maxHeartbeats 1000000 in
include ha hab hbc hprefix hseam hreverse in
theorem even_upper_hole (ht : 0<t)
    (hb : b=(2*a)*t+e) (he : e<a) (hs : 0<s) (hse : s≤e) (hsa : s<a-e)
    (hρ : c%(a+b)=b+s) : False := by
  let n := a+b
  let q := c/n
  let m := 2*a
  let u := m*t
  let x := c-s
  have hn : n=u+a+e := by dsimp [n,u,m]; omega
  have hc : c=n*q+(b+s) := by
    have h : c=n*q+c%n := long_mod_add_div
    change c%n=b+s at hρ
    rw [hρ] at h
    exact h
  have hm : m*(t-1)+m=u := long_one_period (n:=m) ht
  have hm2 : m≤u := by omega
  have hm3 : m=2*a := rfl
  change b=u+e at hb
  have hx : x<c := by dsimp [x]; omega
  have hxm : x%n=b := long_residue (q:=q) (by dsimp [x]; omega) (by omega)
  have hlam : lam a b (b-a) = true := by
    apply long_lam_true.mpr
    refine ⟨le_rfl, by omega,?_⟩
    apply long_base_is_odd (q:=t-1) (r:=e)
    · change (b-a)%n=m*(t-1)+a+e
      rw [Nat.mod_eq_of_lt (by omega : b-a<n)]
      omega
    · exact he
  have h0 : F x = false := by
    rw [hprefix _ hx]
    exact long_base_is_past (by change b≤x%n; rw [hxm])
  have h1 : F (x+a) = false := by
    rw [show x+a=c+(a-s) by dsimp [x]; omega, hseam _ (by omega)]
    exact long_s_zero (long_first_block hab (by omega))
  have h2 : F (x+b) = false := by
    rw [show x+b=c+(b-s) by dsimp [x]; omega, hseam _ (by omega)]
    apply long_s_zero
    apply long_base_is_z (q:=t) (r:=e-s)
    · change (b-s)%n=u+(e-s)
      rw [Nat.mod_eq_of_lt (by omega : b-s<n)]
      omega
    · omega
    · change u+(e-s)<b
      omega
  have h3 : F (x+c) = false := by
    rw [Nat.add_comm x c,hseam _ hx,
      long_s_upper (by change b≤x%n; rw [hxm])
        (by change lam a b (x%n-a)=true; rw [hxm]; exact hlam)]
    change base a b (c+x%n-n)=false
    rw [hxm,show c+b-n=c-a by dsimp [n]; omega]
    apply long_base_is_odd (q:=t-1) (r:=e+s)
    · apply long_residue (q:=q)
      · change c-a=n*q+(m*(t-1)+a+(e+s))
        omega
      · change m*(t-1)+a+(e+s)<n
        omega
    · omega
  have h := hreverse x
  simp [h0,h1,h2,h3] at h

end ResidualWitnesses


set_option maxHeartbeats 1000000 in
private theorem even_interior_inputs {a b c t e : ℕ} (ha : 0<a) (ht : 0<t)
    (he : 0<e) (hea : e<a) (hb : b=(2*a)*t+e) (hcn : a+b≤c)
    (hne : c≠a+b)
    (hI : ∃ y<a-e, evenInterior a t e ((c%(a+b)+y)%(a+b))) :
    ∃ y<a, lam a b (b-a+y) = true ∧ base a b (c+y) = true ∧
      base a b (c+y+2*a) = true ∧
      (b ≤ c+y-b ∨ base a b (c+y-2*a) = true ∨
        base a b (2*c+y-2*b) = false) := by
  let n := a+b
  let ρ := c%n
  let q := c/n
  have hnpos : 0<n := by dsimp [n]; omega
  have hn : n=(2*a)*t+a+e := by dsimp [n]; omega
  have hc : c=n*q+ρ := long_mod_add_div
  have hrlt : ρ<n := Nat.mod_lt _ hnpos
  have ht1 : (2*a)*(t-1)+2*a=(2*a)*t := long_one_period ht
  have ht2 : 2*a ≤ (2*a)*t := by omega
  have hq : 0<q := Nat.div_pos hcn hnpos
  have hqmul : n ≤ n*q := by
    have h := Nat.mul_le_mul_left n (show 1≤q by omega)
    simpa using h
  have hlam : ∀ y<a-e, lam a b (b-a+y)=true := by
    intro y hy
    apply long_lam_true.mpr
    refine ⟨by omega, by omega, ?_⟩
    apply long_base_is_odd (q:=t-1) (r:=e+y)
    · change (b-a+y)%n=(2*a)*(t-1)+a+(e+y)
      rw [Nat.mod_eq_of_lt (by omega : b-a+y<n)]
      omega
    · omega
  have hres : ∀ y, (c+y)%n=(ρ+y)%n := by
    intro y
    rw [hc, Nat.add_assoc, Nat.mul_add_mod]
  have hbas : ∀ y, evenInterior a t e ((ρ+y)%n) →
      base a b (c+y)=true ∧ base a b (c+y+2*a)=true := by
    intro y h
    generalize hr : (ρ+y)%n = r at h
    have hrr : (c+y)%n=r := (hres y).trans hr
    have hnext : (c+y+2*a)%n=(r+2*a)%n := by
      have hlt : r<n := by rw [← hr]; exact Nat.mod_lt _ hnpos
      rw [Nat.add_mod (c+y) (2*a), Nat.add_mod r (2*a), hrr, Nat.mod_eq_of_lt hlt]
    rcases h with ⟨j,hj,s,hs,heq⟩ | ⟨s,hs,heq⟩ | ⟨s,hs,heq⟩
    · have hjt : (2*a)*(j+1) ≤ (2*a)*(t-1) :=
        Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_add,Nat.mul_one] at hjt
      constructor
      · exact long_base_is_z (hrr.trans heq) hs (by omega)
      · apply long_base_is_z (q:=j+1) (r:=s)
        · change (c+y+2*a)%n=(2*a)*(j+1)+s
          rw [hnext, heq, Nat.mul_add,Nat.mul_one]
          rw [Nat.mod_eq_of_lt (by omega : (2*a)*j+s+2*a<n)]
          omega
        · exact hs
        · rw [Nat.mul_add,Nat.mul_one]
          omega
    · constructor
      · exact long_base_is_z (hrr.trans heq) (by omega) (by omega)
      · apply long_base_is_z (q:=t) (r:=s)
        · change (c+y+2*a)%n=(2*a)*t+s
          rw [hnext, heq,Nat.mod_eq_of_lt (by omega : (2*a)*(t-1)+s+2*a<n)]
          omega
        · omega
        · omega
    · constructor
      · exact long_base_is_z (hrr.trans heq) (by omega) (by omega)
      · apply long_base_is_z (q:=0) (r:=a+s-e)
        · change (c+y+2*a)%n=(2*a)*0+(a+s-e)
          rw [hnext, heq]
          simpa using (long_residue (q:=1) (by omega : (2*a)*t+s+2*a=n*1+(a+s-e))
            (by omega : a+s-e<n))
        · omega
        · simp; omega
  have hexact : ∀ y<a-e, evenInterior a t e ((ρ+y)%n) →
      (b≤c+y-b ∨ base a b (c+y-2*a)=true ∨ base a b (2*c+y-2*b)=false) →
      ∃ y<a, lam a b (b-a+y)=true ∧ base a b (c+y)=true ∧
        base a b (c+y+2*a)=true ∧
        (b ≤ c+y-b ∨ base a b (c+y-2*a) = true ∨
          base a b (2*c+y-2*b) = false) := by
    intro y hy hI hg
    exact ⟨y,by omega,hlam y hy,(hbas y hI).1,(hbas y hI).2,hg⟩
  obtain ⟨y,hy,hIy⟩ := hI
  change evenInterior a t e ((ρ+y)%n) at hIy
  by_cases hw : n ≤ ρ+y
  · exact hexact y hy hIy (Or.inl (by omega))
  have hresy : (c+y)%n=ρ+y := (hres y).trans (Nat.mod_eq_of_lt (by omega))
  by_cases hhigh : a ≤ ρ+y
  · have hB := (hbas y hIy).1
    rcases long_base_true.mp hB with ⟨hbb,hba⟩
    change (c+y)%n<b at hbb
    change (c+y)%n%(2*a)<a at hba
    rw [hresy] at hbb hba
    have hrr : 2*a ≤ ρ+y := by
      by_contra! hh
      rw [Nat.mod_eq_of_lt hh] at hba
      omega
    apply hexact y hy hIy
    right; left
    rw [long_base_true]
    have hrr' : (c+y-2*a)%n=ρ+y-2*a := by
      apply long_residue (q:=q)
      · omega
      · omega
    change (c+y-2*a)%n<b ∧ (c+y-2*a)%n%(2*a)<a
    rw [hrr']
    exact ⟨by omega, (Nat.mod_eq_sub_mod hrr) ▸ hba⟩
  by_cases hlarge : 2*n ≤ c
  · exact hexact y hy hIy (Or.inl (by omega))
  have hq1 : q=1 := by
    by_contra! h
    have hq2 : 2≤q := by omega
    have hm := Nat.mul_le_mul_left n hq2
    omega
  have hc1 : c=n+ρ := by rw [hc,hq1,Nat.mul_one]
  have hρpos : 0<ρ := by omega
  have hprev : ∀ v, a-e≤ρ+v → ρ+v<a → base a b (c+v-2*a)=true := by
    intro v hlo hhi
    apply long_base_is_z (q:=t) (r:=e+(ρ+v)-a)
    · change (c+v-2*a)%n=(2*a)*t+(e+(ρ+v)-a)
      have hlt : c+v-2*a<n := by omega
      rw [Nat.mod_eq_of_lt hlt]
      omega
    · omega
    · omega
  by_cases ht' : t=1
  · have hye : ρ+y<e := by
      rw [Nat.mod_eq_of_lt (by omega : ρ+y<n)] at hIy
      rcases hIy with ⟨j,hj,s,hs,heq⟩ | ⟨s,hs,heq⟩ | ⟨s,hs,heq⟩
      · omega
      · simpa [ht',heq] using hs
      · omega
    have hρe : ρ<e := by omega
    by_cases hu : e-1-ρ<a-e
    · let v := e-1-ρ
      have hv : ρ+v=e-1 := by dsimp [v]; omega
      apply hexact v hu
      · rw [Nat.mod_eq_of_lt (by omega : ρ+v<n)]
        right;left
        exact ⟨e-1,by omega,by simpa [ht'] using hv⟩
      right;right
      apply long_base_is_past
      have harg : 2*c+v-2*b=2*a+ρ+(e-1) := by omega
      change b ≤ (2*c+v-2*b)%n
      rw [harg,Nat.mod_eq_of_lt (by omega : 2*a+ρ+(e-1)<n)]
      have hb1 : b=2*a+e := by simpa [ht'] using hb
      omega
    · let v := a-e-1
      have hv : v<a-e := by dsimp [v]; omega
      have hve : ρ+v<e := by dsimp [v]; omega
      have hvlo : a-e≤ρ+v := by dsimp [v]; omega
      apply hexact v hv
      · rw [Nat.mod_eq_of_lt (by omega : ρ+v<n)]
        right;left
        exact ⟨ρ+v,hve,by simp [ht']⟩
      exact Or.inr (Or.inl (hprev v hvlo (by omega)))
  · let v := min (a-1-ρ) (a-e-1)
    have hv : v<a-e := by dsimp [v]; omega
    have hv2 : ρ+v<a := by dsimp [v]; omega
    have hvlo : a-e≤ρ+v := by dsimp [v]; omega
    apply hexact v hv
    · rw [Nat.mod_eq_of_lt (by omega : ρ+v<n)]
      left
      exact ⟨0,by omega,ρ+v,hv2,by simp⟩
    exact Or.inr (Or.inl (hprev v hvlo hv2))


section LongBranches

variable {a b c t e : ℕ} {F : ℕ → Bool}
variable (ha : 0 < a) (hab : a < b) (hbc : b < c)
variable (hprefix : ∀ x < c, F x = base a b x)
variable (hseam : ∀ y < c, F (c+y) = seam a b c y)
variable (hstep : ∀ x, c ≤ x → F x = !(F (x-a) || F (x-b) || F (x-c)))
variable (hreverse : ∀ x, F x = !(F (x+a) || F (x+b) || F (x+c)))

set_option maxHeartbeats 1000000 in
include ha hab hbc hprefix hseam hstep hreverse in
theorem long_odd (hcn : a+b ≤ c) (hne : c≠a+b) (ht : 0<t) (he : 0<e) (hea : e≤a)
    (hb : b=(2*a)*t+a+e)
    (hbands : ∀ j ≤ t, ¬ ((2*a)*j+e ≤ c%(a+b) ∧ c%(a+b) ≤ (2*a)*j+a))
    (hsp : c%(a+b) ≠ (2*a)*t-a+e) (hbAngle : c%(a+b) ≠ (2*a)*t+a+e)
    (hharm : e=a → ¬ a ∣ c%(a+b)) : False := by
  have hn : a+b=(2*a)*t+2*a+e := by omega
  have ht2 : 2*a ≤ (2*a)*t := by
    simpa using Nat.mul_le_mul_left (2*a) (show 1≤t by omega)
  have hb2 : 2*a<b := by omega
  have hρ : c%(a+b)<(2*a)*t+2*a+e := by
    rw [← hn]
    exact Nat.mod_lt _ (by omega)
  rcases outside_odd ha ht he hea hρ hbands hsp hbAngle hharm with hI|h1|h2|h3
  · have hI' : ∃ y, a-e≤y ∧ y<a ∧ oddInterior a t e ((c%(a+b)+y)%(a+b)) := by
      simpa only [← hn] using hI
    obtain ⟨y,hy,hl,hr,hrp,hk⟩ :=
      long_odd_interior_witness ha ht he hea hb hcn hne (by simpa only [oddInterior] using hI')
    exact long_after_from_base ha hab hbc hseam hstep hreverse hcn hb2 hy hl hr hrp hk
  · obtain ⟨s,hs,hse,hρ⟩ := h1
    exact earlier_odd ha hab hbc hprefix hseam hreverse hcn ht hb hea hs hse hρ
  · obtain ⟨s,hee,hs,hsa,hρ⟩ := h2
    exact earlier_even_harmonic ha hab hbc hprefix hseam hreverse hcn (by omega) hs hsa hρ
  · obtain ⟨s,hs,hse,hρ⟩ := h3
    exact long_odd_terminal_hole ha ht hea hs hse hb hcn hρ hseam hstep hreverse

set_option maxHeartbeats 1000000 in
include ha hab hbc hprefix hseam hstep hreverse in
theorem long_even (hcn : a+b ≤ c) (hne : c≠a+b) (ht : 0<t) (he : 0<e) (hea : e<a)
    (hb : b=(2*a)*t+e)
    (hbands : ∀ j < t, ¬ ((2*a)*j+a ≤ c%(a+b) ∧ c%(a+b) ≤ (2*a)*j+a+e))
    (hterm : ¬ ((2*a)*t+a ≤ c%(a+b) ∧ c%(a+b) ≤ (2*a)*t+2*e))
    (hsp : c%(a+b) ≠ (2*a)*(t-1)+e) (hbAngle : c%(a+b) ≠ (2*a)*t+e) : False := by
  have hn : a+b=(2*a)*t+a+e := by omega
  have ht2 : 2*a ≤ (2*a)*t := by
    simpa using Nat.mul_le_mul_left (2*a) (show 1≤t by omega)
  have hb2 : 2*a<b := by omega
  have hρ : c%(a+b)<(2*a)*t+a+e := by
    rw [← hn]
    exact Nat.mod_lt _ (by omega)
  rcases outside_even ha ht he hea hρ hbands hterm hsp hbAngle with hI|h1|h2
  · have hI' : ∃ y<a-e, evenInterior a t e ((c%(a+b)+y)%(a+b)) := by
      simpa only [← hn] using hI
    obtain ⟨y,hy,hl,hr,hrp,hk⟩ := even_interior_inputs ha ht he hea hb hcn hne hI'
    exact long_after_from_base ha hab hbc hseam hstep hreverse hcn hb2 hy hl hr hrp hk
  · obtain ⟨s,hs,hse,hρ⟩ := h1
    exact earlier_even ha hab hbc hprefix hseam hreverse hcn ht hb he hea hs hse hρ
  · obtain ⟨s,hs,hse,hsee,hρ⟩ := h2
    exact even_upper_hole ha hab hbc hprefix hseam hreverse ht hb hea hs hsee hse (by omega)

end LongBranches

end OMA.ManabeFull

/-! ## Reduction of the necessity theorem by the order of the moves -/

namespace OMA.ManabeFull

open OMA.S_arxiv_2609_05358

private theorem conclude_small {F : ℕ → Bool} {a b c : ℕ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hb : b ≤ 2*a)
    (hbase : ∀ x, grundy {a,b} x = 0 ↔ base a b x = true)
    (hpref : ∀ x < c, F x = base a b x)
    (hseam : ∀ y < c, F (c+y) = seam a b c y)
    (hrev : ∀ x, F x = !(F (x+a) || F (x+b) || F (x+c))) :
    T0 a b c ∨ T1 a b c ∨ T2 a b c := by
  by_cases h0 : c % (a+b) = 0 ∨ b ≤ c % (a+b)
  · exact Or.inr (Or.inl (angleSmallOutside ha hab hb hbase h0))
  by_cases h1 : a ≤ c % (a+b)
  · exact Or.inl (angleSmallMiddle ha hb hbase h1 (by omega))
  by_cases h2 : b-a ≤ c % (a+b)
  · exact Or.inr (Or.inr (angleSmallBelowA ha hb hbase h2 (by omega)))
  exact False.elim (small_middle_angle_hole ha hbc hpref hseam hrev hab hb (by omega))

private theorem conclude_short {F : ℕ → Bool} {a b c : ℕ}
    (ha : 0 < a) (hb2 : 2*a < b) (hbc : b < c) (hcn : c < a+b)
    (hbase : ∀ x, grundy {a,b} x = 0 ↔ base a b x = true)
    (hpref : ∀ x < c, F x = base a b x)
    (hseam : ∀ y < c, F (c+y) = seam a b c y)
    (hstep : ∀ n, c ≤ n → F n = !(F (n-a) || F (n-b) || F (n-c)))
    (hrev : ∀ x, F x = !(F (x+a) || F (x+b) || F (x+c))) :
    T0 a b c ∨ T1 a b c ∨ T2 a b c := by
  let k := b/a
  let e := b%a
  let h := c-b
  have hC : c=b+h := by dsimp [h]; omega
  have hh : 0 < h ∧ h<a := by dsimp [h]; omega
  have he : e<a := Nat.mod_lt b ha
  have hB : b=k*a+e := by
    simpa only [k, e, Nat.add_comm, Nat.mul_comm] using (Nat.mod_add_div b a).symm
  have hk : 2 ≤ k := (Nat.le_div_iff_mul_le ha).mpr (by omega)
  let t := k/2
  by_cases hke : k%2=0
  · have hk2 : k=2*t := by dsimp [t]; omega
    have hBe : b=(2*a)*t+e := by
      calc
        b = k*a+e := hB
        _ = (2*a)*t+e := by rw [hk2]; ring
    by_cases h1 : e<h
    · exact False.elim (short_even_high_hole hbc hseam hstep hrev hk hke hb2
        ⟨h1, hh.1, hh.2⟩ hB hC)
    by_cases h2 : h+e<a
    · exact False.elim (short_even_low_hole hpref hseam hrev hk hke hb2
        ⟨hh.1, by omega, h2⟩ hB hC)
    have hr : c%(a+b)=c := Nat.mod_eq_of_lt hcn
    have hs : c% (2*a)=e+h := by
      have heq : c=e+h+(2*a)*t := by omega
      rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : e+h<2*a)]
    have ht : 1 ≤ t := by omega
    exact Or.inr (Or.inr (angleEven hbase hBe ht he
      (by rw [hr, hs]; omega) (by rw [hr, hs]; omega) (by rw [hr]; omega)))
  · have hko : k%2=1 := by omega
    have hk2 : k=2*t+1 := by dsimp [t]; omega
    by_cases h1 : e=0
    · have hBo : b=(2*a)*t+a := by
        calc
          b = k*a+e := hB
          _ = (2*a)*t+a := by rw [h1, hk2]; ring
      exact Or.inr (Or.inr (angleHarmonicOdd ha hbase hBo))
    · exact False.elim (short_odd_hole hbc hseam hstep hrev (by omega) hko
        (by omega) (by omega) hh hB hC)

def LongConclusion : Prop :=
  ∀ (a b c : ℕ) (F : ℕ → Bool), 2 ≤ a → 2*a < b → b < c → a+b < c →
    Nat.gcd (Nat.gcd a b) c = 1 →
    (∀ x, grundy {a,b} x = 0 ↔ base a b x = true) →
    (∀ x < c, F x = base a b x) →
    (∀ y < c, F (c+y) = seam a b c y) →
    (∀ n, c ≤ n → F n = !(F (n-a) || F (n-b) || F (n-c))) →
    (∀ x, F x = !(F (x+a) || F (x+b) || F (x+c))) →
    T0 a b c ∨ T1 a b c ∨ T2 a b c

theorem main_from_long (hLong : LongConclusion) : type_of% @OMA.S_arxiv_2609_05358.main := by
  intro a b c ha hab hbc hgcd hcn hperiod
  obtain ⟨p, hp, hper⟩ := hperiod
  let F : ℕ → Bool := fun x => decide (grundy {a,b,c} x = 0)
  have hPos : 0 < a := by omega
  have hRow : RowRecurrence F a b c := grundy_rowRecurrence hPos (by omega) (by omega)
  have hWall (x s : ℕ) (hs : s ∈ ({a,b,c} : Finset ℕ)) : !(F x && F (x+s)) = true := by
    rw [row_disjoint hRow (by simpa using hs) x]
    rfl
  have hFper (x : ℕ) : F (x+p) = F x := grundy_binary_periodic hper x
  have hBase : ∀ x, grundy {a,b} x = 0 ↔ base a b x = true := grundy_base_iff hPos hab
  have hPref : ∀ x < c, F x = base a b x := fun _ hx => prefix_eq hPos hab hRow hx
  have hSeam : ∀ y < c, F (c+y) = seam a b c y := fun _ hy => seam_eq hPos hab hbc hRow hy
  have hStep : ∀ n, c ≤ n → F n = !(F (n-a) || F (n-b) || F (n-c)) :=
    fun _ hx => row_full_step hab hbc hRow hx
  have hRev : ∀ x, F x = !(F (x+a) || F (x+b) || F (x+c)) := by
    apply SubtractionReverse.periodic_reverse_nor (show 0<p by omega) _ hWall hFper
    intro n hn
    exact hStep n (by omega)
  by_cases hb2 : b ≤ 2*a
  · exact conclude_small hPos hab hbc hb2 hBase hPref hSeam hRev
  by_cases hC : c<a+b
  · exact conclude_short hPos (by omega) hbc hC hBase hPref hSeam hStep hRev
  exact hLong a b c F ha (by omega) hbc (by omega) hgcd hBase hPref hSeam hStep hRev

end OMA.ManabeFull

/-! ## Combining the angle classification with the reverse-hole witnesses -/

namespace OMA.ManabeFull
open OMA.S_arxiv_2609_05358

def OddAngleHole : Prop :=
  ∀ (a b c t e : ℕ) (F : ℕ → Bool), 0 < a → 0 < t → 0 < e → e ≤ a →
    2*a < b → a+b < c → b=(2*a)*t+a+e →
    (∀ j ≤ t, ¬ ((2*a)*j+e ≤ c%(a+b) ∧ c%(a+b) ≤ (2*a)*j+a)) →
    c%(a+b) ≠ (2*a)*t-a+e → c%(a+b) ≠ b →
    (e=a → ¬ a ∣ c%(a+b)) →
    (∀ x < c, F x = base a b x) →
    (∀ y < c, F (c+y) = seam a b c y) →
    (∀ n, c ≤ n → F n = !(F (n-a) || F (n-b) || F (n-c))) →
    (∀ x, F x = !(F (x+a) || F (x+b) || F (x+c))) → False

def EvenAngleHole : Prop :=
  ∀ (a b c t e : ℕ) (F : ℕ → Bool), 0 < a → 0 < t → 0 < e → e < a →
    2*a < b → a+b < c → b=(2*a)*t+e →
    (∀ j < t, ¬ ((2*a)*j+a ≤ c%(a+b) ∧ c%(a+b) ≤ (2*a)*j+a+e)) →
    ¬ ((2*a)*t+a ≤ c%(a+b) ∧ c%(a+b) ≤ (2*a)*t+2*e) →
    c%(a+b) ≠ (2*a)*(t-1)+e → c%(a+b) ≠ b →
    (∀ x < c, F x = base a b x) →
    (∀ y < c, F (c+y) = seam a b c y) →
    (∀ n, c ≤ n → F n = !(F (n-a) || F (n-b) || F (n-c))) →
    (∀ x, F x = !(F (x+a) || F (x+b) || F (x+c))) → False

theorem long_from_bands (hOdd : OddAngleHole) (hEven : EvenAngleHole) : LongConclusion := by
  intro a b c F ha hb hbc hcn hgcd hbase hpref hseam hstep hrev
  by_contra hT
  have hPos : 0<a := by omega
  let k := b/a
  let e := b%a
  let t := k/2
  have he : e<a := Nat.mod_lt b hPos
  have hk : 2≤k := (Nat.le_div_iff_mul_le hPos).mpr (by omega)
  have ht : 0<t := by dsimp [t]; omega
  have hB : b=k*a+e := by
    simpa only [k,e,Nat.mul_comm,Nat.add_comm] using (Nat.mod_add_div b a).symm
  by_cases hKe : k%2=0
  · have hk2 : k=2*t := by dsimp [t]; omega
    have hBe : b=(2*a)*t+e := by
      calc
        b = k*a+e := hB
        _ = (2*a)*t+e := by rw [hk2]; ring
    by_cases hE : e=0
    · have ht2 : 2≤t := by
        by_contra hne
        have hEq : t=1 := by omega
        simp [hEq,hE] at hBe
        omega
      let u := t-1
      have htu : t=u+1 := by dsimp [u]; omega
      have hBo : b=(2*a)*u+a+a := by
        rw [hBe,hE,htu,Nat.mul_add,Nat.mul_one,Nat.add_zero]
        omega
      have hdvd : a ∣ b := ⟨k, by rw [hB,hE,Nat.add_zero,Nat.mul_comm]⟩
      have hNotDvd : ¬ a ∣ c%(a+b) :=
        fun hd => anglePrimitiveMod ha hdvd hgcd (Nat.mod_eq_zero_of_dvd hd)
      have hBands (j : ℕ) (_ : j≤u) :
          ¬ ((2*a)*j+a ≤ c%(a+b) ∧ c%(a+b) ≤ (2*a)*j+a) := by
        rintro ⟨hl,hr⟩
        have hEq : c%(a+b)=(2*a)*j+a := by omega
        have hd : a ∣ c%(a+b) := ⟨2*j+1, by rw [hEq]; ring⟩
        exact hNotDvd hd
      have hSp : c%(a+b)≠(2*a)*u-a+a := by
        intro hEq
        have hm : a≤(2*a)*u := by
          have := Nat.mul_le_mul_left (2*a) (show 1≤u by dsimp [u]; omega)
          simp at this
          omega
        rw [Nat.sub_add_cancel hm] at hEq
        exact hNotDvd ⟨2*u, by rw [hEq]; ring⟩
      have hEnd : c%(a+b)≠b := fun hEq => hT (Or.inl (angleB hPos hbase hEq))
      exact hOdd a b c u a F hPos (by dsimp [u]; omega) hPos le_rfl hb hcn hBo
        hBands hSp hEnd (fun _ => hNotDvd) hpref hseam hstep hrev
    · obtain ⟨hBands,hTerm,hSp,hEnd⟩ := angleEvenOutside hPos hbase hBe ht he hT
      exact hEven a b c t e F hPos ht (by omega) he hb hcn hBe hBands hTerm hSp
        (by omega) hpref hseam hstep hrev
  · have hk2 : k=2*t+1 := by dsimp [t]; omega
    have hBo : b=(2*a)*t+a+e := by
      calc
        b = k*a+e := hB
        _ = (2*a)*t+a+e := by rw [hk2]; ring
    by_cases hE : e=0
    · have hBo0 : b=(2*a)*t+a := by omega
      exact hT (Or.inr (Or.inr (angleHarmonicOdd hPos hbase hBo0)))
    · obtain ⟨hBands,hSp,hEnd⟩ := angleOddOutside hPos hbase hBo ht he hT
      exact hOdd a b c t e F hPos ht (by omega) (by omega) hb hcn hBo hBands hSp
        (by omega) (by omega) hpref hseam hstep hrev

end OMA.ManabeFull

/-! ## Main theorem -/

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_05358.main := by
  apply OMA.ManabeFull.main_from_long
  apply OMA.ManabeFull.long_from_bands
  · intro a b c t e F ha ht he hea hba hcn hb hbands hsp hbAngle hharm hpref hseam hstep hrev
    exact OMA.ManabeFull.long_odd ha (by omega) (by omega) hpref hseam hstep hrev
      (by omega) (by omega) ht he hea hb hbands hsp (by omega) hharm
  · intro a b c t e F ha ht he hea hba hcn hb hbands hterm hsp hbAngle hpref hseam hstep hrev
    exact OMA.ManabeFull.long_even ha (by omega) (by omega) hpref hseam hstep hrev
      (by omega) (by omega) ht he hea hb hbands hterm hsp (by omega)
