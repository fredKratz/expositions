import OMAStatements.S_oeis_a242448

/-! The recurrence for OEIS A242448, https://oeis.org/A242448.
After the last doubling, each line has one of three distance profiles.
Counting points at each distance gives the sizes of the official rows. -/

namespace A242448Distance

inductive Shape where
  | A | B | C

open Shape

def magnitude (x : ℤ) : ℤ := max x (-x)

def profile : Shape → ℤ → ℤ
  | A, t => magnitude t
  | B, t => min (magnitude (t + 3)) (1 + magnitude t)
  | C, t => min (magnitude (t + 2)) (1 + magnitude (t + 5))

def child : Shape → Bool → Shape
  | A, false => A
  | A, true => B
  | B, false => B
  | B, true => C
  | C, false => B
  | C, true => C

def extra : Shape → Bool → ℤ
  | A, false => 0
  | A, true => 1
  | B, false => 0
  | B, true => 1
  | C, false => 1
  | C, true => 0

def departure (bit : Bool) (u : ℤ) : ℤ :=
  2 * u + (if bit then 2 else 0) + 3 * (u % 2)

-- Every possible landing coordinate gives the lower bound in the table.
set_option maxHeartbeats 5000000 in
theorem departure_bound (p : Shape) (j : Bool) (u : ℤ) :
    extra p j + profile (child p j) u ≤ profile p (departure j u) := by
  have hlo : 0 ≤ u % 2 := Int.emod_nonneg _ (by decide)
  have hhi : u % 2 < 2 := Int.emod_lt_of_pos _ (by decide)
  have hpar : u % 2 = 0 ∨ u % 2 = 1 := by omega
  rcases hpar with h | h <;> cases p <;> cases j <;>
    simp [child, extra, departure, profile, magnitude, h] <;> omega

set_option maxHeartbeats 5000000 in
theorem profile_lipschitz (p : Shape) (t u : ℤ) :
    profile p t ≤ profile p u + magnitude (t - u) := by
  cases p <;> simp only [profile, magnitude] <;> omega

def firstCenter : Shape → ℤ
  | A => 0
  | B => -3
  | C => -2

def secondCenter : Shape → ℤ
  | A => 0
  | B => 0
  | C => -5

def secondCost : Shape → ℤ
  | A => 0
  | B => 1
  | C => 1

theorem profile_centers (q : Shape) (t : ℤ) :
    profile q t = min (magnitude (t - firstCenter q))
      (secondCost q + magnitude (t - secondCenter q)) := by
  cases q <;> simp [profile, firstCenter, secondCenter, secondCost, sub_neg_eq_add]

theorem departure_centers (p : Shape) (j : Bool) :
    profile p (departure j (firstCenter (child p j))) = extra p j ∧
    profile p (departure j (secondCenter (child p j))) = extra p j + secondCost (child p j) := by
  cases p <;> cases j <;> decide

theorem distance_transition (p : Shape) (j : Bool) (t : ℤ) :
    (∀ u : ℤ, extra p j + profile (child p j) t ≤
      profile p (departure j u) + magnitude (t - u)) ∧
    ∃ u : ℤ, extra p j + profile (child p j) t =
      profile p (departure j u) + magnitude (t - u) := by
  constructor
  · intro u
    have h := departure_bound p j u
    have h' := profile_lipschitz (child p j) t u
    omega
  · obtain ⟨hfirst, hsecond⟩ := departure_centers p j
    by_cases h : magnitude (t - firstCenter (child p j)) ≤
        secondCost (child p j) + magnitude (t - secondCenter (child p j))
    · refine ⟨firstCenter (child p j), ?_⟩
      rw [profile_centers (child p j) t, min_eq_left h, hfirst]
    · refine ⟨secondCenter (child p j), ?_⟩
      rw [profile_centers (child p j) t, min_eq_right (le_of_not_ge h), hsecond]
      omega

end A242448Distance

namespace A242448Distance

open OMA.S_oeis_a242448

inductive Letter where
  | double | one | two

def onLeft : Letter → Poly → Poly
  | .double, p => f1 p
  | .one, p => f2 p
  | .two, p => f3 p

def onRight : Letter → Poly → Poly
  | .double, p => (p.1, 2 * p.2)
  | .one, p => (p.1 + p.2, -p.2)
  | .two, p => (p.1 + 2 * p.2, -p.2)

def evalL : List Letter → Poly
  | [] => (0, 1)
  | s :: w => onLeft s (evalL w)

def evalR : List Letter → Poly
  | [] => (0, 1)
  | s :: w => onRight s (evalR w)

theorem commuting (s j : Letter) (p : Poly) :
    onLeft s (onRight j p) = onRight j (onLeft s p) := by
  cases s <;> cases j <;> apply Prod.ext <;> simp [onLeft, onRight, f1, f2, f3] <;> ring

theorem evalL_snoc (w : List Letter) (s : Letter) :
    evalL (w ++ [s]) = onRight s (evalL w) := by
  induction w with
  | nil => cases s <;> decide
  | cons j w ih => exact (congrArg (onLeft j) ih).trans (commuting j s (evalL w))

theorem reverse_eval (w : List Letter) : evalL w.reverse = evalR w := by
  induction w with
  | nil => rfl
  | cons s w ih => simp [List.reverse_cons, evalL_snoc, ih, evalR]

def Within (n : ℕ) (p : Poly) : Prop :=
  ∃ w : List Letter, evalL w = p ∧ w.length ≤ n

def ExactLength (n : ℕ) (p : Poly) : Prop :=
  (∃ w : List Letter, evalL w = p ∧ w.length = n) ∧
  ∀ v : List Letter, evalL v = p → n ≤ v.length

theorem within_succ (n : ℕ) (p : Poly) :
    Within (n + 1) p ↔ ExactLength (n + 1) p ∨ Within n p := by
  constructor
  · rintro ⟨w, hw, hlen⟩
    by_cases h : Within n p
    · exact Or.inr h
    · left
      have hlo (v : List Letter) (hv : evalL v = p) : n + 1 ≤ v.length := by
        by_contra! h'
        exact h ⟨v, hv, by omega⟩
      exact ⟨⟨w, hw, le_antisymm hlen (hlo w hw)⟩, hlo⟩
  · rintro (⟨⟨w, hw, hl⟩, _⟩ | ⟨w, hw, hl⟩) <;> exact ⟨w, hw, by omega⟩

theorem exact_succ (n : ℕ) (p : Poly) :
    ExactLength (n + 1) p ↔
      (∃ (s : Letter) (q : Poly), ExactLength n q ∧ onLeft s q = p) ∧ ¬Within n p := by
  constructor
  · rintro ⟨⟨w, he, hl⟩, hm⟩
    constructor
    · cases w with
      | nil => simp at hl
      | cons s v =>
        have hlen : v.length = n := by simpa using hl
        refine ⟨s, evalL v, ⟨⟨v, rfl, hlen⟩, ?_⟩, he⟩
        intro u hu
        have hmin := hm (s :: u) (by simpa [evalL, hu] using he)
        simpa using hmin
    · rintro ⟨u, hu, hlen⟩
      have := hm u hu
      omega
  · rintro ⟨⟨s, q, ⟨⟨v, hv, hl⟩, _⟩, he⟩, h⟩
    refine ⟨⟨s :: v, by simpa [evalL, hv] using he, by simp [hl]⟩, ?_⟩
    intro u hu
    by_contra! hlen
    exact h ⟨u, hu, by omega⟩

theorem image_letters (g : Finset Poly) (p : Poly) :
    p ∈ (g.image f1 ∪ g.image f2 ∪ g.image f3) ↔
      ∃ (s : Letter) (q : Poly), q ∈ g ∧ onLeft s q = p := by
  simp only [Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ((h | h) | h)
    · exact ⟨.double, h⟩
    · exact ⟨.one, h⟩
    · exact ⟨.two, h⟩
  · rintro ⟨s, h⟩
    cases s with
    | double => exact Or.inl (Or.inl h)
    | one => exact Or.inl (Or.inr h)
    | two => exact Or.inr h

theorem zero_word (p : Poly) : Within 0 p ↔ (0, 1) = p := by
  constructor
  · rintro ⟨w, hw, hl⟩
    have hz : w = [] := List.length_eq_zero_iff.mp (by omega)
    simpa [hz, evalL] using hw
  · intro hp
    exact ⟨[], hp, le_rfl⟩

theorem zero_exact (p : Poly) : ExactLength 0 p ↔ (0, 1) = p := by
  constructor
  · rintro ⟨⟨w, hw, hl⟩, _⟩
    exact (zero_word p).mp ⟨w, hw, by omega⟩
  · intro hp
    exact ⟨⟨[], hp, rfl⟩, fun _ _ => Nat.zero_le _⟩

theorem frontier_spec (n : ℕ) :
    (∀ p, p ∈ (iterateStep n).1 ↔ ExactLength n p) ∧
    (∀ p, p ∈ (iterateStep n).2 ∪ (iterateStep n).1 ↔ Within n p) := by
  induction n with
  | zero =>
    constructor
    · intro p
      simp [iterateStep, init, zero_exact, eq_comm]
    · intro p
      simp [iterateStep, init, zero_word, eq_comm]
  | succ n ih =>
    have hf (p : Poly) : p ∈ (iterateStep (n + 1)).1 ↔ ExactLength (n + 1) p := by
      change p ∈ ((_ ∪ _ ∪ _) \ ((iterateStep n).2 ∪ (iterateStep n).1)) ↔ _
      rw [Finset.mem_sdiff, image_letters, ih.2, exact_succ]
      simp only [ih.1]
    refine ⟨hf, ?_⟩
    intro p
    rw [Finset.mem_union, hf, within_succ, or_comm]
    exact or_congr_right (ih.2 p)

end A242448Distance

namespace A242448Distance

open OMA.S_oeis_a242448

-- Bits are stored highest first. Adding a bit appends a doubling to the word.
def scale : List Bool → ℤ
  | [] => 1
  | _ :: w => 2 * scale w

def residue : List Bool → ℤ
  | [] => 0
  | j :: w => residue w + (if j then scale w else 0)

theorem scale_pos (w : List Bool) : 0 < scale w := by
  induction w with
  | nil => decide
  | cons j w ih => dsimp [scale]; omega

theorem residue_range (w : List Bool) : 0 ≤ residue w ∧ residue w < scale w := by
  induction w with
  | nil => decide
  | cons j w ih => have := scale_pos w; cases j <;> simp [scale, residue] <;> omega

theorem scale_eq_pow (w : List Bool) : scale w = (2 : ℤ) ^ w.length := by
  induction w with
  | nil => simp [scale]
  | cons j w ih => simp [scale, ih, pow_succ, mul_comm]

theorem residue_inj {w v : List Bool} (hl : w.length = v.length)
    (hr : residue w = residue v) : w = v := by
  induction w generalizing v with
  | nil => simpa using hl.symm
  | cons i w ih =>
    cases v with
    | nil => simp at hl
    | cons j v =>
      have hl' : w.length = v.length := by simpa using hl
      have hs : scale w = scale v := by simp [scale_eq_pow, hl']
      have hwr := residue_range w
      have hvr := residue_range v
      cases i <;> cases j <;> simp [residue] at hr <;> first
      | exact congrArg _ (ih hl' (by omega))
      | exfalso; omega

def quotient (t : ℤ) : ℤ := (t + 3 * (t % 2)) / 2

def orientation (t : ℤ) : ℤ := if t % 2 = 0 then 1 else -1

def vertex (w : List Bool) (t : ℤ) : Poly :=
  (residue w + scale w * quotient t, scale w * orientation t)

theorem parity (t : ℤ) : t % 2 = 0 ∨ t % 2 = 1 := by omega

theorem vertex_injective {w v : List Bool} {t u : ℤ} (h : vertex w t = vertex v u) :
    w = v ∧ t = u := by
  have hb := congrArg Prod.fst h
  have hc := congrArg Prod.snd h
  change residue w + scale w * quotient t = residue v + scale v * quotient u at hb
  change scale w * orientation t = scale v * orientation u at hc
  have sw := scale_pos w
  have sv := scale_pos v
  have ho : orientation t = orientation u ∧ scale w = scale v := by
    rcases parity t with ht | ht <;> rcases parity u with hu | hu <;>
      simp [orientation, ht, hu] at * <;> omega
  have hl : w.length = v.length := by
    apply (Int.pow_right_injective (a := (2 : ℤ)) (by decide))
    simpa [scale_eq_pow] using ho.2
  have rw' := residue_range w
  have rv' := residue_range v
  rw [← ho.2] at hb rv'
  have eqQ : quotient t = quotient u := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmul := mul_le_mul_of_nonneg_left (show quotient t + 1 ≤ quotient u by omega) sw.le
      rw [mul_add, mul_one] at hmul
      omega
    · have hmul := mul_le_mul_of_nonneg_left (show quotient u + 1 ≤ quotient t by omega) sw.le
      rw [mul_add, mul_one] at hmul
      omega
  rw [eqQ] at hb
  refine ⟨residue_inj hl (by omega), ?_⟩
  rcases parity t with ht | ht <;> rcases parity u with hu | hu <;>
    simp [quotient, orientation, ht, hu] at eqQ ho <;> omega

theorem reflect_evens (w : List Bool) (u : ℤ) (h : u % 2 = 0) :
    onRight .one (vertex w u) = vertex w (u - 1) ∧
    onRight .two (vertex w u) = vertex w (u + 1) := by
  have hm : (u - 1) % 2 = 1 := by omega
  have hp : (u + 1) % 2 = 1 := by omega
  have hqm : quotient (u - 1) = quotient u + 1 := by unfold quotient; omega
  have hqp : quotient (u + 1) = quotient u + 2 := by unfold quotient; omega
  constructor <;> apply Prod.ext <;> simp [onRight, vertex, orientation, h, hm, hp, hqm, hqp] <;> ring

theorem reflect_odds (w : List Bool) (u : ℤ) (h : u % 2 = 1) :
    onRight .one (vertex w u) = vertex w (u + 1) ∧
    onRight .two (vertex w u) = vertex w (u - 1) := by
  have hm : (u - 1) % 2 = 0 := by omega
  have hp : (u + 1) % 2 = 0 := by omega
  have hqm : quotient (u - 1) = quotient u - 2 := by unfold quotient; omega
  have hqp : quotient (u + 1) = quotient u - 1 := by unfold quotient; omega
  constructor <;> apply Prod.ext <;> simp [onRight, vertex, orientation, h, hm, hp, hqm, hqp] <;> ring

theorem double_edge (j : Bool) (w : List Bool) (u : ℤ) :
    onRight .double (vertex w (departure j u)) = vertex (j :: w) u := by
  have hp : departure j u % 2 = u % 2 := by
    cases j <;> simp [departure] <;> omega
  have hq : quotient (departure j u) = 2 * quotient u + (if j then 1 else 0) := by
    cases j <;> simp [quotient, departure] <;> omega
  cases j <;> apply Prod.ext <;>
    simp [onRight, vertex, scale, residue, orientation, hq, hp] <;> ring

theorem find_child (t : ℤ) : ∃ (j : Bool) (u : ℤ), t = departure j u := by
  rcases parity t with h | h
  · by_cases h' : t % 4 = 0
    · exact ⟨false, t / 2, by simp [departure]; omega⟩
    · exact ⟨true, (t - 2) / 2, by simp [departure]; omega⟩
  · by_cases h' : t % 4 = 1
    · exact ⟨false, (t - 3) / 2, by simp [departure]; omega⟩
    · exact ⟨true, (t - 5) / 2, by simp [departure]; omega⟩

def shapeAt : List Bool → Shape
  | [] => .A
  | j :: w => child (shapeAt w) j

def baseCost : List Bool → ℤ
  | [] => 0
  | j :: w => baseCost w + 1 + extra (shapeAt w) j

def grade (w : List Bool) (u : ℤ) : ℤ := baseCost w + profile (shapeAt w) u

theorem grade_origin : grade [] 0 = 0 := by decide

theorem grade_adjacent (w : List Bool) (u : ℤ) :
    grade w (u - 1) ≤ grade w u + 1 ∧ grade w (u + 1) ≤ grade w u + 1 := by
  have hm := profile_lipschitz (shapeAt w) (u - 1) u
  have hp := profile_lipschitz (shapeAt w) (u + 1) u
  have hm' : magnitude (u - 1 - u) = 1 := by unfold magnitude; omega
  have hp' : magnitude (u + 1 - u) = 1 := by unfold magnitude; omega
  rw [hm'] at hm
  rw [hp'] at hp
  unfold grade
  omega

theorem grade_double (w : List Bool) (j : Bool) (u : ℤ) :
    grade (j :: w) u ≤ grade w (departure j u) + 1 := by
  have h := departure_bound (shapeAt w) j u
  simp only [grade, baseCost, shapeAt]
  omega

theorem word_lower (v : List Letter) : ∃ (w : List Bool) (u : ℤ),
    evalR v = vertex w u ∧ grade w u ≤ (v.length : ℤ) := by
  induction v with
  | nil => exact ⟨[], 0, by decide, by decide⟩
  | cons s v ih =>
    rcases ih with ⟨w, t, he, hl⟩
    simp only [evalR, he, List.length_cons, Nat.cast_add, Nat.cast_one]
    cases s with
    | double =>
      obtain ⟨j, u, ht⟩ := find_child t
      subst t
      exact ⟨j :: w, u, double_edge j w u, by have := grade_double w j u; omega⟩
    | one =>
      rcases parity t with hp | hp
      · exact ⟨w, t - 1, (reflect_evens w t hp).1, by have := (grade_adjacent w t).1; omega⟩
      · exact ⟨w, t + 1, (reflect_odds w t hp).1, by have := (grade_adjacent w t).2; omega⟩
    | two =>
      rcases parity t with hp | hp
      · exact ⟨w, t + 1, (reflect_evens w t hp).2, by have := (grade_adjacent w t).2; omega⟩
      · exact ⟨w, t - 1, (reflect_odds w t hp).2, by have := (grade_adjacent w t).1; omega⟩

theorem extend_reflect (w : List Bool) (t : ℤ) (v : List Letter) (h : evalR v = vertex w t)
    (b : Bool) : ∃ v' : List Letter, evalR v' = vertex w (t + if b then 1 else -1) ∧
      v'.length = v.length + 1 := by
  rcases parity t with hp | hp
  · obtain ⟨h1, h2⟩ := reflect_evens w t hp
    cases b
    · exact ⟨.one :: v, by simpa [evalR, h, sub_eq_add_neg] using h1, rfl⟩
    · exact ⟨.two :: v, by simpa [evalR, h] using h2, rfl⟩
  · obtain ⟨h1, h2⟩ := reflect_odds w t hp
    cases b
    · exact ⟨.two :: v, by simpa [evalR, h, sub_eq_add_neg] using h2, rfl⟩
    · exact ⟨.one :: v, by simpa [evalR, h] using h1, rfl⟩

theorem walk_length (w : List Bool) (u : ℤ) (v : List Letter) (hv : evalR v = vertex w u)
    (b : Bool) (n : ℕ) : ∃ v' : List Letter,
    evalR v' = vertex w (u + (if b then (n : ℤ) else -(n : ℤ))) ∧ v'.length = v.length + n := by
  induction n with
  | zero => exact ⟨v, by simpa using hv, by simp⟩
  | succ n ih =>
    obtain ⟨v₀, he, hl⟩ := ih
    obtain ⟨v', he', hl'⟩ := extend_reflect w _ v₀ he b
    refine ⟨v', ?_, by omega⟩
    cases b <;> simp at he' ⊢ <;> convert he' using 2 <;> ring

theorem walk_to (w : List Bool) (u t : ℤ) (v : List Letter) (hv : evalR v = vertex w u) :
    ∃ v' : List Letter, evalR v' = vertex w t ∧ (v'.length : ℤ) = v.length + magnitude (t-u) := by
  by_cases h : u ≤ t
  · obtain ⟨v', he, hl⟩ := walk_length w u v hv true (t-u).toNat
    have hz : ((t-u).toNat : ℤ) = t-u := by omega
    refine ⟨v', ?_, ?_⟩
    · simpa [hz] using he
    · dsimp [magnitude]; omega
  · obtain ⟨v', he, hl⟩ := walk_length w u v hv false (u-t).toNat
    have hz : ((u-t).toNat : ℤ) = u-t := by omega
    refine ⟨v', ?_, ?_⟩
    · simpa [hz] using he
    · dsimp [magnitude]; omega

theorem word_upper (w : List Bool) (t : ℤ) :
    ∃ v : List Letter, evalR v = vertex w t ∧ (v.length : ℤ) = grade w t := by
  induction w generalizing t with
  | nil =>
    obtain ⟨v, he, hl⟩ := walk_to [] 0 t [] (by decide)
    exact ⟨v, he, by simpa [grade, baseCost, shapeAt, profile] using hl⟩
  | cons j w ih =>
    obtain ⟨u, hc⟩ := (distance_transition (shapeAt w) j t).2
    obtain ⟨v, he, hl⟩ := ih (departure j u)
    have hchild : evalR (.double :: v) = vertex (j :: w) u := by
      simpa [evalR, he] using double_edge j w u
    obtain ⟨v', he', hl'⟩ := walk_to (j :: w) u t (.double :: v) hchild
    refine ⟨v', he', ?_⟩
    simp only [grade, shapeAt, baseCost, List.length_cons, Nat.cast_add, Nat.cast_one] at *
    omega

theorem exact_coordinate (d : ℕ) (p : Poly) : ExactLength d p ↔
    ∃ (w : List Bool) (t : ℤ), vertex w t = p ∧ grade w t = (d : ℤ) := by
  constructor
  · rintro ⟨⟨v, he, hl⟩, hmin⟩
    obtain ⟨w, t, hw, hc⟩ := word_lower v.reverse
    have hs : evalR v.reverse = p := by simpa using (reverse_eval v.reverse).symm.trans (by simpa using he)
    have hv : vertex w t = p := hw.symm.trans hs
    obtain ⟨v', he', hl'⟩ := word_upper w t
    have hh := hmin v'.reverse ((reverse_eval v').trans (he'.trans hv))
    simp only [List.length_reverse] at hc hh
    exact ⟨w, t, hv, by omega⟩
  · rintro ⟨w, t, rfl, hg⟩
    obtain ⟨v, he, hl⟩ := word_upper w t
    refine ⟨⟨v.reverse, (reverse_eval v).trans he, by simp; omega⟩, ?_⟩
    intro v' he'
    obtain ⟨w', t', he'', hbound⟩ := word_lower v'.reverse
    have hsame : vertex w' t' = vertex w t := by
      rw [← he'', ← reverse_eval, List.reverse_reverse, he']
    obtain ⟨rfl, rfl⟩ := vertex_injective hsame
    simp only [List.length_reverse] at hbound
    omega

end A242448Distance

namespace A242448Distance

open OMA.S_oeis_a242448

def weight (p : Shape) (j : Bool) : ℕ := (1 + extra p j).toNat

theorem weight_cast (p : Shape) (j : Bool) : (weight p j : ℤ) = 1 + extra p j := by
  cases p <;> cases j <;> decide

theorem weight_pos (p : Shape) (j : Bool) : 0 < weight p j := by
  cases p <;> cases j <;> decide

-- Here the list is in order of generation, lowest bit first.
def travel : Shape → List Bool → ℤ → ℤ
  | p, [], t => profile p t
  | p, j :: v, t => (weight p j : ℤ) + travel (child p j) v t

theorem profile_nonneg (p : Shape) (t : ℤ) : 0 ≤ profile p t := by
  cases p <;> simp only [profile, magnitude] <;> omega

theorem travel_nonneg (p : Shape) (v : List Bool) (t : ℤ) : 0 ≤ travel p v t := by
  induction v generalizing p with
  | nil => exact profile_nonneg p t
  | cons j v ih => exact add_nonneg (by positivity) (ih _)

theorem travel_append (p : Shape) (u v : List Bool) (t : ℤ)
    (h : p = shapeAt u) : baseCost u + travel p v t = grade (v.reverse ++ u) t := by
  induction v generalizing p u with
  | nil => simp [grade, travel, h]
  | cons j v ih =>
    specialize ih (child p j) (j :: u) (by simp [shapeAt, h])
    rw [List.reverse_cons, List.append_assoc] ; simp only [List.singleton_append]
    rw [← ih]
    simp only [travel, baseCost, weight_cast, h]
    ring

theorem travel_grade (v : List Bool) (t : ℤ) : travel .A v t = grade v.reverse t := by
  simpa [baseCost] using travel_append .A [] v t rfl

-- Enumerate exactly the integer coordinates at a given distance from a line's base cost.
def pointsB (d : ℕ) : Finset ℤ :=
  match d with
  | 0 => {-3}
  | 1 => {-4, -2, 0}
  | 2 => {-5, -1, 1}
  | n + 3 => {-(n : ℤ) - 6, (n : ℤ) + 2}

def points : Shape → ℕ → Finset ℤ
  | .A, 0 => {0}
  | .A, n + 1 => {-(n : ℤ) - 1, (n : ℤ) + 1}
  | .B, d => pointsB d
  | .C, d => (pointsB d).image (fun u => -5 - u)

theorem pointsB_spec (d : ℕ) (t : ℤ) : t ∈ pointsB d ↔ profile .B t = (d : ℤ) := by
  cases d with
  | zero => simp [pointsB, profile, magnitude]; omega
  | succ d => cases d with
    | zero => simp [pointsB, profile, magnitude]; omega
    | succ d => cases d with
      | zero => simp [pointsB, profile, magnitude]; omega
      | succ n => simp [pointsB, profile, magnitude]; omega

theorem profile_mirror (t : ℤ) : profile .C t = profile .B (-5-t) := by
  dsimp [profile, magnitude]; omega

theorem points_spec (p : Shape) (d : ℕ) (t : ℤ) : t ∈ points p d ↔ profile p t = (d : ℤ) := by
  cases p with
  | A => cases d <;> simp [points, profile, magnitude] <;> omega
  | B => exact pointsB_spec d t
  | C =>
    simp only [points, Finset.mem_image, pointsB_spec, profile_mirror]
    constructor
    · rintro ⟨u, hu, rfl⟩
      simpa using hu
    · intro ht
      exact ⟨-5-t, ht, by ring⟩

def lineNumber : Shape → ℕ → ℕ
  | .A, 0 => 1
  | .A, _ + 1 => 2
  | _, 0 => 1
  | _, 1 => 3
  | _, 2 => 3
  | _, _ + 3 => 2

theorem point_count (p : Shape) (d : ℕ) : (points p d).card = lineNumber p d := by
  have bcount (n : ℕ) : (pointsB n).card = lineNumber .B n := by
    cases n with
    | zero => decide
    | succ n => cases n with
      | zero => decide
      | succ n => cases n with
        | zero => decide
        | succ k =>
          have h : -(k : ℤ) - 6 ≠ (k : ℤ) + 2 := by omega
          simp [pointsB, lineNumber, h]
  cases p with
  | A =>
    cases d with
    | zero => decide
    | succ n =>
      have h : -(n : ℤ) - 1 ≠ (n : ℤ) + 1 := by omega
      simp [points, lineNumber, h]
  | B => exact bcount d
  | C =>
    change ((pointsB d).image (fun u : ℤ => -5-u)).card = _
    rw [Finset.card_image_of_injective _ (by intro x y h; dsimp at h; omega)]
    have h : lineNumber .C d = lineNumber .B d := by
      rcases d with _ | _ | _ | d <;> rfl
    rw [h]; exact bcount d

abbrev Position := List Bool × ℤ

def rootEmbedding : ℤ ↪ Position := ⟨fun t => ([], t), by intro x y h; exact congrArg Prod.snd h⟩

def branchEmbedding (j : Bool) : Position ↪ Position :=
  ⟨fun x => (j :: x.1, x.2), by rintro ⟨v,t⟩ ⟨w,u⟩ h; simpa using h⟩

def rootSet (p : Shape) (d : ℕ) := (points p d).map rootEmbedding

def extended (j : Bool) (s : Finset Position) := s.map (branchEmbedding j)

theorem root_mem (p : Shape) (d : ℕ) (v : List Bool) (t : ℤ) :
    (v,t) ∈ rootSet p d ↔ v = [] ∧ profile p t = (d : ℤ) := by
  simp only [rootSet, Finset.mem_map, points_spec]
  constructor
  · rintro ⟨u, hu, he⟩
    change ([], u) = (v, t) at he
    obtain ⟨hv, ht⟩ := Prod.mk.inj he
    exact ⟨hv.symm, ht ▸ hu⟩
  · rintro ⟨rfl, ht⟩
    exact ⟨t, ht, rfl⟩

theorem extended_mem (j : Bool) (s : Finset Position) (v : List Bool) (t : ℤ) :
    (v,t) ∈ extended j s ↔ ∃ w, v = j :: w ∧ (w,t) ∈ s := by
  simp only [extended, Finset.mem_map, branchEmbedding]
  constructor
  · rintro ⟨⟨w,u⟩, hw, h⟩
    obtain ⟨hv, ht⟩ := Prod.mk.inj h
    exact ⟨w, hv.symm, ht ▸ hw⟩
  · rintro ⟨w, rfl, hw⟩
    exact ⟨(w,t), hw, rfl⟩

def shell (p : Shape) (d : ℕ) : Finset Position :=
  let takeChild (j : Bool) :=
    if _h : weight p j ≤ d then extended j (shell (child p j) (d - weight p j)) else ∅
  rootSet p d ∪ takeChild false ∪ takeChild true
termination_by d
decreasing_by exact Nat.sub_lt (lt_of_lt_of_le (weight_pos p j) _h) (weight_pos p j)

def subShell (p : Shape) (d : ℕ) (j : Bool) : Finset Position :=
  if weight p j ≤ d then extended j (shell (child p j) (d - weight p j)) else ∅

theorem shell_unfold (p : Shape) (d : ℕ) :
    shell p d = rootSet p d ∪ subShell p d false ∪ subShell p d true := by
  rw [shell]; rfl

theorem sub_mem (p : Shape) (d : ℕ) (j : Bool) (v : List Bool) (t : ℤ) :
    (v,t) ∈ subShell p d j ↔ weight p j ≤ d ∧
      ∃ w, v = j :: w ∧ (w,t) ∈ shell (child p j) (d - weight p j) := by
  by_cases h : weight p j ≤ d <;> simp [subShell, h, extended_mem]

theorem shell_spec (p : Shape) (d : ℕ) (v : List Bool) (t : ℤ) :
    (v,t) ∈ shell p d ↔ travel p v t = (d : ℤ) := by
  induction v generalizing p d with
  | nil => simp [shell_unfold p d, root_mem, sub_mem, travel]
  | cons j w ih =>
    cases j <;> rw [shell_unfold] <;>
      simp [root_mem, sub_mem, travel, ih] <;>
      have hn := travel_nonneg (child p false) w t <;>
      have hn' := travel_nonneg (child p true) w t <;>
      omega

theorem card_shell (p : Shape) (d : ℕ) : (shell p d).card = lineNumber p d +
    (if weight p false ≤ d then (shell (child p false) (d - weight p false)).card else 0) +
    (if weight p true ≤ d then (shell (child p true) (d - weight p true)).card else 0) := by
  have separateRoot (j : Bool) : Disjoint (rootSet p d) (subShell p d j) := by
    rw [Finset.disjoint_left]
    rintro ⟨v,t⟩ hr hc
    obtain ⟨rfl, _⟩ := (root_mem _ _ _ _).mp hr
    obtain ⟨_, w, he, _⟩ := (sub_mem _ _ _ _ _).mp hc
    contradiction
  have separateBits : Disjoint (subShell p d false) (subShell p d true) := by
    rw [Finset.disjoint_left]
    rintro ⟨v,t⟩ hl hr
    obtain ⟨_, w, rfl, _⟩ := (sub_mem _ _ _ _ _).mp hl
    obtain ⟨_, v', he, _⟩ := (sub_mem _ _ _ _ _).mp hr
    simp at he
  have sizes (j : Bool) : (subShell p d j).card =
      if weight p j ≤ d then (shell (child p j) (d-weight p j)).card else 0 := by
    by_cases h : weight p j ≤ d <;> simp [subShell, h, extended]
  rw [shell_unfold, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨separateRoot true, separateBits⟩),
    Finset.card_union_of_disjoint (separateRoot false), sizes, sizes]
  simp [rootSet, point_count]

def toPoly (x : Position) := vertex x.1.reverse x.2

theorem toPoly_inj : Function.Injective toPoly := by
  rintro ⟨v,t⟩ ⟨w,u⟩ he
  obtain ⟨hv, hu⟩ := vertex_injective he
  have h := congrArg List.reverse hv
  simp at h
  exact Prod.ext h hu

theorem row_count (d : ℕ) : a242448 (d + 1) = (shell .A d).card := by
  have hrow : (iterateStep d).1 = (shell .A d).image toPoly := by
    ext p
    rw [(frontier_spec d).1, exact_coordinate, Finset.mem_image]
    constructor
    · rintro ⟨w,t,he,hg⟩
      refine ⟨(w.reverse,t), (shell_spec _ _ _ _).mpr ?_, ?_⟩
      · simpa [travel_grade] using hg
      · simpa [toPoly] using he
    · rintro ⟨⟨w,t⟩, hm, he⟩
      exact ⟨w.reverse, t, he, (travel_grade w t) ▸ (shell_spec _ _ _ _).mp hm⟩
  unfold a242448 row
  simp [hrow, Finset.card_image_of_injective _ toPoly_inj]

end A242448Distance

namespace A242448Distance

open OMA.S_oeis_a242448

def tally (p : Shape) (d : ℕ) := (shell p d).card

theorem low_counts :
    tally .A 0 = 1 ∧ tally .B 0 = 1 ∧ tally .C 0 = 1 ∧
    tally .A 1 = 3 ∧ tally .B 1 = 4 ∧ tally .C 1 = 4 := by
  have h0 (p : Shape) : tally p 0 = 1 := by
    rw [tally, card_shell]; cases p <;> rfl
  have h1 (p : Shape) : tally p 1 = lineNumber p 1 + 1 := by
    have hc (q : Shape) : (shell q 0).card = 1 := h0 q
    change (shell p 1).card = _
    rw [card_shell]
    cases p <;> norm_num [weight, extra, child, lineNumber, hc]
  exact ⟨h0 _, h0 _, h0 _, h1 _, h1 _, h1 _⟩

theorem tally_A (d : ℕ) : tally .A (d+2) = 2 + tally .A (d+1) + tally .B d := by
  unfold tally; rw [card_shell]
  simp [weight, extra, child, lineNumber]

theorem tally_B (d : ℕ) : tally .B (d+2) = lineNumber .B (d+2) + tally .B (d+1) + tally .C d := by
  unfold tally; rw [card_shell]
  simp [weight, extra, child]

theorem tally_C (d : ℕ) : tally .C (d+2) = lineNumber .C (d+2) + tally .B d + tally .C (d+1) := by
  unfold tally; rw [card_shell]
  simp [weight, extra, child]

theorem same_counts : ∀ d, tally .B d = tally .C d
  | 0 => by have h := low_counts; omega
  | 1 => by have h := low_counts; omega
  | d+2 => by
    rw [tally_B, tally_C, same_counts (d+1), same_counts d]
    have he : lineNumber .B (d+2) = lineNumber .C (d+2) := by cases d <;> rfl
    omega

theorem tally_B_later (d : ℕ) : tally .B (d+3) = 2 + tally .B (d+2) + tally .B (d+1) := by
  rw [tally_B (d+1), ← same_counts (d+1)]; rfl

theorem tally_relation (d : ℕ) : tally .B (d+2) = tally .A (d+2) + 2 := by
  induction d with
  | zero =>
    have h := low_counts
    have h2 := tally_B 0
    change tally .B 2 = 3 + tally .B 1 + tally .C 0 at h2
    have hA := tally_A 0
    change tally .A 2 = 2 + tally .A 1 + tally .B 0 at hA
    change tally .B 2 = tally .A 2 + 2
    omega
  | succ d ih =>
    have hB := tally_B_later d
    have hA := tally_A (d+1)
    change tally .A (d+3) = 2 + tally .A (d+2) + tally .B (d+1) at hA
    change tally .B (d+3) = tally .A (d+3) + 2
    omega

theorem a_fib_rule (k : ℕ) : tally .A (k+4) = tally .A (k+3) + tally .A (k+2) + 4 := by
  have ha := tally_A (k+2)
  have hb := tally_relation k
  change tally .A (k+4) = 2 + tally .A (k+3) + tally .B (k+2) at ha
  omega

end A242448Distance

theorem OMA.solution : type_of% @OMA.S_oeis_a242448.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 6 := ⟨n-6, by omega⟩
  have h := A242448Distance.a_fib_rule k
  have hs := A242448Distance.a_fib_rule (k+1)
  change A242448Distance.tally .A (k+5) = A242448Distance.tally .A (k+4) +
    A242448Distance.tally .A (k+3) + 4 at hs
  have r5 := A242448Distance.row_count (k+5)
  have r4 := A242448Distance.row_count (k+4)
  have r2 := A242448Distance.row_count (k+2)
  change _ = A242448Distance.tally .A (k+5) at r5
  change _ = A242448Distance.tally .A (k+4) at r4
  change _ = A242448Distance.tally .A (k+2) at r2
  rw [show k + 6 - 1 = (k+4)+1 by omega, show k + 6 - 3 = (k+2)+1 by omega]
  change OMA.S_oeis_a242448.a242448 ((k+5)+1) = _
  rw [r5, r4, r2]
  omega
