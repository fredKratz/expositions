import Mathlib

/-!
# OEIS A236535: the curve of half circles on the center points 2, 3, 1 (pattern 1) closes up, and its length after n rotations satisfies Barker's recurrence and g.f.

Source: https://oeis.org/A236535 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with claude-code (model claude-fable-5-2), submitted by @VestigeClub.

Entry: A236535: a(n)*Pi is the total length of irregular spiral (center points: 2, 3, 1; pattern 1) after n rotations.
The conjecture, as the entry gives it:
  Conjecture: All forms of 3 center points are non-expanded loops.
  Conjecture from Colin Barker, Jul 12 2014: a(n) = a(n-1)+a(n-3)-a(n-4). G.f.: x*(3*x^2+3*x+2) / ((x-1)^2*(x^2+x+1)).

Definition (comment of the entry): "Let points 2, 3, & 1 be placed on a straight line at intervals
of 1 unit. At point 1 make a half unit circle then at point 2 make another half circle; by
selecting radius point on the left hand side of point 1 (pattern 1); at point 3 make another half
circle and maintain continuity of circumferences. Continue using this procedure at point 1, 2, 3,
... and so on."

Formalization notes:
* The line is the integer line. The points are placed from left to right in the order 2, 3, 1:
  point 2 at coordinate 1, point 3 at coordinate 2, point 1 at coordinate 3 (`place`). The half
  circles are numbered k = 0, 1, 2, ...; half circle k is centered at point (k mod 3) + 1, that
  is, at points 1, 2, 3, 1, 2, 3, ... (`ctr`).
* A half circle centered on the line begins and ends on the line, and its end is the mirror image
  of its beginning in its center. The curve is continuous, so each half circle begins where the
  one before it ends: `start c s (k + 1) = 2 * c k - start c s k`. The radius of half circle k is
  the distance from its beginning to its center, and its length is radius * Pi.
* Pattern 1: the first half circle has center point 1 (coordinate 3) and radius 1, and the second
  half circle, centered at point 2, begins at the end of the first one that lies on the left hand
  side of point 1, which is coordinate 2. So the first half circle begins at coordinate 4.
  (The other choice, beginning at 2 and ending at 4, gives the radii 1, 3, 4, ... and not the
  listed terms.)
* One rotation is two consecutive half circles (the program the entry refers to, in A236326 with
  n = 3 and i = 231, prints the running sum of the radii after every second nonzero radius). No
  radius of this curve is 0: the radii are 1, 1, 2, 1, 1, 2, ... So a(n) is the sum of the radii
  of the first 2n half circles, the total length divided by Pi. Offset 1; `a 0` is the empty sum
  0 and is not a term. The definition gives the listed terms 2, 5, 8, 10, 13, 16, 18, 21, ... (all
  71 listed terms were checked by computation).
* First conjecture. A form of 3 center points is an order in which the points 1, 2, 3 are placed
  on the line: for a permutation σ of {0, 1, 2}, point j + 1 sits at coordinate σ(j) + 1 (the
  form 2, 3, 1 of this entry is σ = (0 -> 2, 1 -> 0, 2 -> 1)). A non-expanded loop, as opposed to
  the expanded spiral of A235088 whose radii grow without bound, is read as: the curve closes up
  and repeats itself, that is, for some p > 0 every half circle k + p has the same beginning, the
  same center and the same side of the line as half circle k (half circles alternate sides of the
  line, so the side is the parity of k). Every curve of the entry begins with a half unit circle
  at point 1, so its first half circle begins at the coordinate of point 1 plus 1 or minus 1.
  Pattern 1 is the start s = (coordinate of point 1) + 1: the first half circle then ends on the
  left hand side of point 1, as in the definition above. Pattern 2 is the mirror start
  s = (coordinate of point 1) - 1. The entry's sentence does not name a pattern, so the
  conjecture is stated for both starts, for every form.
* Barker's recurrence is stated for n >= 5, so that every index is a term (offset 1). His g.f. is
  stated with the denominator cleared, as an identity of formal power series over the rationals
  for the series of a(n) x^n over n >= 1 (coefficient 0 at x^0):
  (sum_{n >= 1} a(n) X^n) * ((X - 1)^2 * (X^2 + X + 1)) = X * (3*X^2 + 3*X + 2).
* The proof file proves the first listed terms a(1..12) = 2, 5, 8, 10, 13, 16, 18, 21, 24, 26, 29,
  32 from the definition as controls.
-/

namespace OMA.S_oeis_a236535

/-- `start c s k` is the coordinate where half circle k begins, for the curve whose half circles
have centers `c 0, c 1, ...` and whose first half circle begins at `s`: a half circle ends at the
mirror image of its beginning in its center, and the next half circle begins there. -/
def start (c : ℕ → ℤ) (s : ℤ) : ℕ → ℤ
  | 0 => s
  | (k + 1) => 2 * c k - start c s k

/-- `ctr p k` is the center of half circle k when point j + 1 sits at coordinate `p j`
(j = 0, 1, 2): the half circles are centered at points 1, 2, 3, 1, 2, 3, ... -/
def ctr (p : Fin 3 → ℤ) (k : ℕ) : ℤ := p ⟨k % 3, Nat.mod_lt k (by norm_num)⟩

/-- The form 2, 3, 1 of A236535: point 1 at coordinate 3, point 2 at coordinate 1, point 3 at
coordinate 2. -/
def place : Fin 3 → ℤ := ![3, 1, 2]

/-- A236535: the radius of half circle k; the first half circle begins at coordinate 4. -/
def radius (k : ℕ) : ℤ := |start (ctr place) 4 k - ctr place k|

/-- A236535 (offset 1): the total length of the first n rotations (2n half circles) divided by
Pi, that is, the sum of the first 2n radii. -/
def a (n : ℕ) : ℤ := ∑ k ∈ Finset.range (2 * n), radius k

/-- The form given by a permutation σ of {0, 1, 2}: point j + 1 sits at coordinate σ(j) + 1. -/
def form (σ : Equiv.Perm (Fin 3)) : Fin 3 → ℤ := fun j => ((σ j : ℕ) : ℤ) + 1

open PowerSeries in
/-- The conjecture of the entry's comment (every form of 3 center points, in pattern 1 and in
pattern 2, gives a curve that closes up), and Barker's recurrence and generating function. -/
theorem main :
    (∀ σ : Equiv.Perm (Fin 3), ∀ s : ℤ, s = form σ 0 + 1 ∨ s = form σ 0 - 1 →
      ∃ p : ℕ, 0 < p ∧ ∀ k : ℕ,
        start (ctr (form σ)) s (k + p) = start (ctr (form σ)) s k ∧
          ctr (form σ) (k + p) = ctr (form σ) k ∧ (k + p) % 2 = k % 2) ∧
    (∀ n : ℕ, 5 ≤ n → a n = a (n - 1) + a (n - 3) - a (n - 4)) ∧
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
        ((X - 1) ^ 2 * (X ^ 2 + X + 1)) =
      X * (3 * X ^ 2 + 3 * X + 2) := by
  sorry

end OMA.S_oeis_a236535
