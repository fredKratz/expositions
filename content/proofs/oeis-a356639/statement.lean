import Mathlib

/-!
# A356639: the transform S and its conjectured transformation pairs

Source: https://oeis.org/A356639

Name (from the entry): Number of integer sequences b with b(1) = 1, b(m) > 0 and
b(m+1) - b(m) > 0, of length n which transform under the map S into a nonnegative integer
sequence. The transform c = S(b) is defined by
c(m) = Product_{k=1..m} b(k) / Product_{k=2..m} (b(k) - b(k-1)).

Conjecture (from the comment section of the entry, Thomas Scheuerle, Aug 2022):
These transformation pairs are conjectured:
  A137326 <--> A------; A066332 <--> A300902; A208147 <--> A308546;
  A057895 <--> A------; A349080 <--> A------; A019442 <--> A------;
  A349079 <--> A------.
(A------ means not yet in the database.)
Some sequences in the lists above may need offset adjustment to force a beginning with
1,2,... in the transformation.

Formalization notes.
* Sequences b are functions on the indices m >= 1 (the value at 0 is never used). `S b m` is
  the transform above, computed in the rationals.
* `IsTransformPair b c` says that b is a sequence as in the name (b(1) = 1, b(m) > 0 and
  b(m+1) - b(m) > 0; positivity follows from b(1) = 1 and monotonicity) and that S(b)(m) =
  c(m) for every m >= 1, c being a sequence of nonnegative integers. A pair b <--> A------
  is read as: S(b) is a nonnegative integer sequence, i.e. there is some c with
  `IsTransformPair b c`. The map S is an involution, so the direction of a pair does not
  matter; it is stated as S(left) = right.
* Offset adjustments (each sequence is re-indexed so that it begins 1, 2, ... at index 1):
  - A137326 (offset 1, 1, 2, 6, 24, ...): unchanged. It is the square root of A139033:
    a(1) = 1 and, for n >= 2, a(n)^2 is the least square > a(n-1)^2 such that
    a(1)^2 + ... + a(n)^2 is prime. `st n` is the pair (a(n+1), a(1)^2 + ... + a(n+1)^2);
    the least term is an `sInf`, which is 0 if no such square existed.
  - A066332 (offset 1, 1, 1, 2, 6, 24, ...; a(1) = 1, a(n+1) = rad(a(n))*n): the first term
    is dropped, b(m) = A066332(m+1). A300902 (offset 0, 1, 1, 2, 3, 4, 20, ...;
    a(n) = n!/Product_{p prime < n} p): its term a(0) is dropped, so c(m) = A300902(m).
  - A208147 (offset 1, 1, 2, 6, 12, 48, ...; a(1) = 1, a(n) = A089080(n)*a(n-1)): unchanged.
    A089080 is S(infinity), where S(1) = {1,2} and S(n) = S(n-1)S'(n-1), S'(k) being S(k)
    with its single 1 replaced by the least positive integer not occurring in S(k) (the
    entry example S'(1) = {3,2} shows that positive integers are meant). `W n` is the word
    S(n+1), of length 2^(n+1), and A089080(n) is its n-th letter (S(infinity) extends every
    S(k)). A308546 (offset 0, 1, 2, 3, 6, 8, ...): the number of subsets of {1..n}
    containing twice any element whose double is <= n; c(m) = A308546(m-1).
  - A057895 (offset 0, 0, 1, 2, 6, 12, ...: nonnegative numbers m^k - m with m, k >= 0 and
    0^0 = 1, listed in increasing order): the term 0 is dropped, b(m) = A057895(m), which is
    `Nat.nth` (counting from 0) of the set at m.
  - A349080, A019442, A349079 (offset 1, each beginning 1, 2, 4, ...): unchanged,
    b(m) = `Nat.nth` of the set at m - 1. Here k$ = 1!*2!*...*k! is the superfactorial;
    for 1 <= m <= k, m! divides k$, so k$ / m! is an exact quotient. A019442 lists the
    m >= 1 for which an m x m matrix with entries +1 and -1 and H * H^T = m * I exists.
* The conjecture is the conjunction of the seven pairs, in the order of the entry.
-/

namespace OMA.S_oeis_a356639

/-- The transform of the entry:
S(b)(m) = Product_{k=1..m} b(k) / Product_{k=2..m} (b(k) - b(k-1)). -/
def S (b : ℕ → ℕ) (m : ℕ) : ℚ :=
  (∏ k ∈ Finset.Icc 1 m, (b k : ℚ)) / ∏ k ∈ Finset.Icc 2 m, ((b k : ℚ) - (b (k - 1) : ℚ))

/-- b is admissible (b(1) = 1, strictly increasing) and S(b)(m) = c(m) for all m >= 1. -/
def IsTransformPair (b c : ℕ → ℕ) : Prop :=
  b 1 = 1 ∧ (∀ m : ℕ, 1 ≤ m → b m < b (m + 1)) ∧ ∀ m : ℕ, 1 ≤ m → S b m = (c m : ℚ)

/-- One step of A137326: from (a(n), a(1)^2 + ... + a(n)^2) to (a(n+1), sum up to a(n+1)),
where a(n+1) is the least x > a(n) such that the new sum is prime. -/
noncomputable def step (p : ℕ × ℕ) : ℕ × ℕ :=
  (sInf {x : ℕ | p.1 < x ∧ (p.2 + x ^ 2).Prime},
    p.2 + (sInf {x : ℕ | p.1 < x ∧ (p.2 + x ^ 2).Prime}) ^ 2)

/-- `st n` = (a(n+1), a(1)^2 + ... + a(n+1)^2) for A137326. -/
noncomputable def st : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | n + 1 => step (st n)

/-- A137326 (offset 1): 1, 2, 6, 24, 36, 42, 48, 66, ... -/
noncomputable def A137326 (n : ℕ) : ℕ := (st (n - 1)).1

/-- The radical of n, A007947: the product of the distinct primes dividing n (rad 1 = 1). -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- A066332 (offset 1): a(1) = 1, a(n+1) = rad(a(n)) * n. -/
def A066332 : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => rad (A066332 (n + 1)) * (n + 1)

/-- A300902 (offset 0): a(n) = n! / Product_{p prime < n} p. -/
def A300902 (n : ℕ) : ℕ := n.factorial / ∏ p ∈ (Finset.range n).filter Nat.Prime, p

/-- The words of A089080: `W n` is S(n+1); S(1) = [1, 2] and S(n+1) = S(n) S'(n). -/
noncomputable def W : ℕ → List ℕ
  | 0 => [1, 2]
  | n + 1 => W n ++ (W n).map (fun x => if x = 1 then sInf {k : ℕ | 0 < k ∧ k ∉ W n} else x)

/-- A089080 (offset 1): the n-th letter of S(infinity). -/
noncomputable def A089080 (n : ℕ) : ℕ := (W n).getD (n - 1) 0

/-- A208147 (offset 1): a(1) = 1, a(n) = A089080(n) * a(n-1). -/
noncomputable def A208147 : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => A089080 (n + 2) * A208147 (n + 1)

/-- A308546 (offset 0): the number of subsets of {1..n} containing twice any element whose
double is <= n. -/
def A308546 (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).powerset.filter (fun T => ∀ x ∈ T, 2 * x ≤ n → 2 * x ∈ T)).card

/-- A057895 (offset 0): the nonnegative numbers m^k - m, m, k >= 0, 0^0 = 1, in increasing
order. -/
noncomputable def A057895 (n : ℕ) : ℕ :=
  Nat.nth (fun x : ℕ => ∃ m k : ℕ, (x : ℤ) = (m : ℤ) ^ k - m) n

/-- The superfactorial k$ = 1! * 2! * ... * k!, A000178. -/
def sf (k : ℕ) : ℕ := ∏ i ∈ Finset.Icc 1 k, i.factorial

/-- A349080 (offset 1): the k >= 1 with exactly one m, 1 <= m <= k, such that k$ / m! is a
square. -/
noncomputable def A349080 (n : ℕ) : ℕ :=
  Nat.nth (fun k : ℕ => 1 ≤ k ∧
    {m : ℕ | 1 ≤ m ∧ m ≤ k ∧ IsSquare (sf k / m.factorial)}.ncard = 1) (n - 1)

/-- A019442 (offset 1): the m >= 1 such that a Hadamard matrix of order m exists. -/
noncomputable def A019442 (n : ℕ) : ℕ :=
  Nat.nth (fun m : ℕ => 1 ≤ m ∧ ∃ H : Matrix (Fin m) (Fin m) ℤ,
    (∀ i j, H i j = 1 ∨ H i j = -1) ∧ H * H.transpose = (m : ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ))
    (n - 1)

/-- A349079 (offset 1): the k >= 1 with some m, 1 <= m <= k, such that k$ / m! is a
square. -/
noncomputable def A349079 (n : ℕ) : ℕ :=
  Nat.nth (fun k : ℕ => 1 ≤ k ∧ ∃ m : ℕ, 1 ≤ m ∧ m ≤ k ∧ IsSquare (sf k / m.factorial)) (n - 1)

/-- The seven conjectured transformation pairs of A356639. -/
theorem main :
    (∃ c : ℕ → ℕ, IsTransformPair A137326 c) ∧
    IsTransformPair (fun m => A066332 (m + 1)) A300902 ∧
    IsTransformPair A208147 (fun m => A308546 (m - 1)) ∧
    (∃ c : ℕ → ℕ, IsTransformPair A057895 c) ∧
    (∃ c : ℕ → ℕ, IsTransformPair A349080 c) ∧
    (∃ c : ℕ → ℕ, IsTransformPair A019442 c) ∧
    (∃ c : ℕ → ℕ, IsTransformPair A349079 c) := by
  sorry

end OMA.S_oeis_a356639
